/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Continuous checkpoint cut (x-bennu-cut): device state plus the guest
 * RAM pages dirtied since the previous cut, taken while the VM is stopped.
 *
 * Guest RAM must be one shared memory-backend-file; the standby keeps its
 * own copy of that file current from the pages written here. Other RAM
 * blocks must be read-only (ROMs): they are neither tracked nor saved.
 *
 * Output file, all integers little endian:
 *   <pages> x u64   page index within the shared RAM block, ascending
 *   <pages> x page  page contents, same order
 *   <blob> bytes    device state: a migration stream without RAM sections
 *                   (header, configuration, devices, EOF, vmdesc), which a
 *                   stock "migrate-incoming" loads
 *
 * Order at the cut: device state first (saving may dirty RAM), then the
 * final dirty sync (KVM bitmap and QEMU's own DMA writes, both in the
 * DIRTY_MEMORY_MIGRATION client), then copy and clear.
 */

#include "qemu/osdep.h"
#include "qemu/cutils.h"
#include "qemu/rcu.h"
#include "qapi/error.h"
#include "qapi/qapi-commands-migration.h"
#include "qobject/json-writer.h"
#include "io/channel-buffer.h"
#include "exec/target_page.h"
#include "system/memory.h"
#include "system/physmem.h"
#include "system/ramblock.h"
#include "system/ramlist.h"
#include "system/runstate.h"
#include "migration/blocker.h"
#include "migration/global_state.h"
#include "migration/misc.h"
#include "ram.h"
#include "migration.h"
#include "qemu-file.h"
#include "savevm.h"

/* Dirty tracking runs from the first cut on and is never stopped. */
static bool bennu_tracking;
/*
 * Held while tracking: a stock migration or snapshot would end with
 * memory_global_dirty_log_stop() and silently blind every later cut.
 */
static Error *bennu_blocker;

/*
 * The one shared RAM block (guest RAM), or NULL with @errp set.  Every
 * other migratable block must be read-only.
 */
static RAMBlock *bennu_shared_block(Error **errp)
{
    RAMBlock *rb, *shared = NULL;

    RCU_READ_LOCK_GUARD();
    RAMBLOCK_FOREACH_MIGRATABLE(rb) {
        if (!qemu_ram_is_shared(rb)) {
            if (!memory_region_is_rom(rb->mr)) {
                error_setg(errp, "x-bennu-cut: RAM block '%s' is neither "
                           "shared nor read-only", qemu_ram_get_idstr(rb));
                return NULL;
            }
            continue;
        }
        if (shared) {
            error_setg(errp, "x-bennu-cut: more than one shared RAM block "
                       "('%s', '%s')", qemu_ram_get_idstr(shared),
                       qemu_ram_get_idstr(rb));
            return NULL;
        }
        shared = rb;
    }
    if (!shared) {
        error_setg(errp, "x-bennu-cut: no shared RAM block");
    }
    return shared;
}

/*
 * Device state as a migration stream without RAM sections, or NULL with
 * @errp set.  Copied out before the close, which frees the buffer.
 */
static GByteArray *bennu_save_devices(Error **errp)
{
    MigrationState *ms = migrate_get_current();
    QIOChannelBuffer *bioc = qio_channel_buffer_new(1 << 20);
    QEMUFile *f = qemu_file_new_output(QIO_CHANNEL(bioc));
    GByteArray *out = NULL;

    /* The savevm helpers write the vmdesc through the migration state. */
    ms->vmdesc = json_writer_new(false);
    global_state_store_running();
    qemu_savevm_state_header(f);
    json_writer_int64(ms->vmdesc, "page_size", qemu_target_page_size());
    json_writer_start_array(ms->vmdesc, "devices");
    if (qemu_savevm_state_non_iterable_early(f, ms->vmdesc, errp) == 0 &&
        qemu_savevm_state_non_iterable(f, errp)) {
        qemu_savevm_state_end_precopy(ms, f);
        if (qemu_fflush(f) == 0) {
            out = g_byte_array_sized_new(bioc->usage);
            g_byte_array_append(out, bioc->data, bioc->usage);
        } else {
            error_setg(errp, "x-bennu-cut: device state flush failed");
        }
    }
    g_clear_pointer(&ms->vmdesc, json_writer_free);
    qemu_fclose(f);
    return out;
}

/*
 * Mark dirty again every page of @rb that @snap holds dirty, for a cut
 * that failed after physical_memory_snapshot_and_clear_dirty().
 */
static void bennu_remark_dirty(RAMBlock *rb, DirtyBitmapSnapshot *snap,
                               uint64_t npages)
{
    size_t psize = qemu_target_page_size();
    uint64_t i;

    for (i = 0; i < npages; i++) {
        ram_addr_t addr = rb->offset + i * psize;

        if (physical_memory_snapshot_get_dirty(snap, addr, psize)) {
            physical_memory_set_dirty_range(addr, psize,
                                            1 << DIRTY_MEMORY_MIGRATION);
        }
    }
}

static bool bennu_write(int fd, const void *buf, size_t len,
                        const char *what, Error **errp)
{
    if (qemu_write_full(fd, buf, len) != len) {
        error_setg_errno(errp, errno, "x-bennu-cut: write %s", what);
        return false;
    }
    return true;
}

BennuCut *qmp_x_bennu_cut(const char *filename,
                          bool has_skip_zero, bool skip_zero,
                          bool has_plant_clear_page, uint64_t plant_clear_page,
                          bool has_plant_fail_after_clear,
                          bool plant_fail_after_clear,
                          Error **errp)
{
    size_t psize = qemu_target_page_size();
    g_autoptr(GArray) idx = g_array_new(false, false, sizeof(uint64_t));
    g_autofree DirtyBitmapSnapshot *snap = NULL;
    g_autoptr(GByteArray) dev = NULL;
    BennuCut *ret = NULL;
    RAMBlock *rb;
    uint64_t npages, i, t0, t1, t2;
    uint8_t *host;
    int fd = -1;

    if (runstate_is_running()) {
        error_setg(errp, "x-bennu-cut: the VM must be stopped");
        return NULL;
    }
    if (migration_is_running()) {
        error_setg(errp, "x-bennu-cut: a migration is running");
        return NULL;
    }
    rb = bennu_shared_block(errp);
    if (!rb) {
        return NULL;
    }
    /* physical_memory_snapshot_and_clear_dirty works on whole words. */
    if (rb->offset % (psize * BITS_PER_LONG) ||
        qemu_ram_get_used_length(rb) % (psize * BITS_PER_LONG)) {
        error_setg(errp, "x-bennu-cut: RAM block '%s' is not word aligned",
                   qemu_ram_get_idstr(rb));
        return NULL;
    }
    if (!bennu_tracking) {
        error_setg(&bennu_blocker, "x-bennu-cut tracks dirty pages; a "
                   "migration or snapshot would stop that tracking");
        if (migrate_add_blocker(&bennu_blocker, errp) < 0) {
            return NULL;
        }
        /* Every page is dirty until the first sync: the first cut is whole. */
        if (!memory_global_dirty_log_start(GLOBAL_DIRTY_MIGRATION, errp)) {
            migrate_del_blocker(&bennu_blocker);
            return NULL;
        }
        bennu_tracking = true;
    }

    t0 = get_clock_realtime();
    dev = bennu_save_devices(errp);
    if (!dev) {
        goto out;
    }
    t1 = get_clock_realtime();
    memory_global_dirty_log_sync(true);
    npages = qemu_ram_get_used_length(rb) / psize;
    snap = physical_memory_snapshot_and_clear_dirty(rb->mr, 0,
                                                    npages * psize,
                                                    DIRTY_MEMORY_MIGRATION);
    t2 = get_clock_realtime();
    if (plant_fail_after_clear) {
        /* Fault for tests: the cut fails once the bitmap is cleared. */
        error_setg(errp, "x-bennu-cut: planted failure after the dirty "
                   "bitmap was cleared");
        goto fail;
    }

    ret = g_new0(BennuCut, 1);
    host = qemu_ram_get_host_addr(rb);
    for (i = 0; i < npages; i++) {
        if (!physical_memory_snapshot_get_dirty(snap, rb->offset + i * psize,
                                                psize)) {
            continue;
        }
        ret->dirty++;
        if (has_plant_clear_page && i * psize == plant_clear_page) {
            /* Planted bug: the bit is gone before the copy. */
            ret->has_plant_cleared = true;
            ret->plant_cleared = true;
            continue;
        }
        if (skip_zero && buffer_is_zero(host + i * psize, psize)) {
            continue;
        }
        g_array_append_val(idx, i);
    }
    if (has_plant_clear_page && !ret->has_plant_cleared) {
        ret->has_plant_cleared = true;
        ret->plant_cleared = false;
    }

    fd = qemu_create(filename, O_WRONLY | O_TRUNC, 0600, errp);
    if (fd < 0) {
        goto fail;
    }
    for (i = 0; i < idx->len; i++) {
        uint64_t le = cpu_to_le64(g_array_index(idx, uint64_t, i));
        if (!bennu_write(fd, &le, sizeof(le), "index", errp)) {
            goto fail;
        }
    }
    for (i = 0; i < idx->len; i++) {
        uint64_t p = g_array_index(idx, uint64_t, i);
        if (!bennu_write(fd, host + p * psize, psize, "page", errp)) {
            goto fail;
        }
    }
    if (!bennu_write(fd, dev->data, dev->len, "device state", errp)) {
        goto fail;
    }
    ret->pages = idx->len;
    ret->blob = dev->len;
    ret->ram_block = g_strdup(qemu_ram_get_idstr(rb));
    ret->save_us = (t1 - t0) / 1000;
    ret->sync_us = (t2 - t1) / 1000;
    ret->copy_us = (get_clock_realtime() - t2) / 1000;
    goto out;

fail:
    /* The bits are cleared: give them back, or the next cut misses them. */
    bennu_remark_dirty(rb, snap, npages);
    qapi_free_BennuCut(ret);
    ret = NULL;
out:
    if (fd >= 0) {
        close(fd);
    }
    return ret;
}
