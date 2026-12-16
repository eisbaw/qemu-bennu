/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * Continuous checkpoint cut (x-bennu-cut): device state plus the guest
 * RAM pages dirtied since the previous cut, taken while the VM is stopped.
 *
 * Guest RAM must be one shared memory-backend-file; the standby keeps its
 * own copy of that file current from the pages written here. Other RAM
 * blocks must be read-only (BIOS, option ROMs, ACPI blobs): a standby
 * started with -incoming leaves them empty, so they are shipped once, in
 * the cut with @blocks, and the standby loads them by name with
 * x-bennu-load-blocks before its device state.  A dirty bit in one of
 * them after that fails the cut.
 *
 * Output file, all integers little endian:
 *   <pages> x u64   page index within the shared RAM block, ascending
 *   <pages> x page  page contents, same order
 *   <blocks> bytes  with @blocks: per non-shared block, u32 name length,
 *                   name, u64 length, contents
 *   <frames> bytes  with @frames: the guest frames the output gate holds
 *                   for the epoch this cut closes, each a u32 length and
 *                   the frame (filter_bennu_filling_frames)
 *   <blob> bytes    device state: a migration stream without RAM sections
 *                   (header, configuration, devices, EOF, vmdesc), which a
 *                   stock "migrate-incoming" loads
 *
 * Order at the cut: device state first (saving may dirty RAM), then the
 * final dirty sync (KVM bitmap and QEMU's own DMA writes, both in the
 * DIRTY_MEMORY_MIGRATION client), then copy and clear.
 *
 * Live seed passes (x-bennu-seed-pass) sync and clear the same bitmap
 * while the guest runs, before the first cut, so that the first cut
 * carries only what the last pass left dirty.  x-bennu-restart starts a
 * new session for a new standby on a VM that cut before: every page is
 * dirty again and nothing counts as shipped.
 *
 * Pre-ship rounds (x-bennu-preship) sync and clear the same bitmap while
 * the guest runs.  A page they cleared is pending until it has stayed
 * clean for the round count (then its index is handed out, and the
 * caller ships its contents ahead of the cut) or until the next cut,
 * which carries every pending page as if its bit were still set.
 */

#include "qemu/osdep.h"
#include "qemu/cutils.h"
#include "qemu/host-utils.h"
#include "qemu/units.h"
#include "qemu/iov.h"
#include "qemu/rcu.h"
#include "qemu/thread.h"
#include "qapi/error.h"
#include "qapi/qapi-commands-migration.h"
#include "qobject/json-writer.h"
#include "io/channel-buffer.h"
#include "exec/target_page.h"
#include "system/memory.h"
#include "system/physmem.h"
#include "system/ramblock.h"
#include "system/ramlist.h"
#include "system/cpus.h"
#include "system/runstate.h"
#include "migration/blocker.h"
#include "block/thread-pool.h"
#include "migration/global_state.h"
#include "migration/misc.h"
#include "net/filter-bennu.h"
#include "hw/virtio/virtio.h"
#include "ram.h"
#include "migration.h"
#include "qemu-file.h"
#include "savevm.h"

/* Dirty tracking runs from the first seed pass or cut on, never stopped. */
static bool bennu_tracking;
/*
 * One session: what one standby holds or is owed, from the first seed
 * pass or cut on, until x-bennu-restart starts the next one
 * (bennu_session_reset).  Tracking, the migration blocker and the cut
 * file belong to the process and outlive sessions.
 */
typedef struct BennuSession {
    /*
     * The non-shared blocks were shipped (x-bennu-cut with @blocks); from
     * then on a cut ships them all again whenever one has a dirty page (a
     * guest reset rewrites the BIOS and ACPI blobs).  Also: a cut was
     * taken, so the standby holds a generation.
     */
    bool blocks_shipped;
    /*
     * The pages the last successful cut carried, a bit per page of the
     * shared block (NULL before the first cut).  Until the standby
     * committed that cut, they may differ from its generation:
     * x-bennu-dirty adds them.
     */
    unsigned long *last_cut;
    /*
     * Pre-ship countdown per page of the shared block (NULL before the
     * first round): 0 is not pending, else the clean rounds left before
     * it is due.  A pending page's dirty bit was cleared by a round, so
     * the cut must carry it.  Cleared by every successful cut.
     */
    uint8_t *countdown;
    uint64_t countdown_pages;
} BennuSession;

static BennuSession bennu_session;

static void bennu_session_reset(void)
{
    g_free(bennu_session.last_cut);
    g_free(bennu_session.countdown);
    bennu_session = (BennuSession){ 0 };
}
/*
 * Held while tracking: a stock migration or snapshot would end with
 * memory_global_dirty_log_stop() and silently blind every later cut.
 */
static Error *bennu_blocker;

/*
 * The cut file stays open between cuts and is written from offset 0,
 * never truncated per cut: a truncate inside the pause would free its
 * tmpfs pages and the next copy allocate them again.  Bytes past a cut's
 * length are stale; the reply's sizes say how much is the cut.  It
 * shrinks only when it is more than four times the cut just written
 * (the seed's leaves at the next cut).
 */
static int bennu_cut_fd = -1;
static char *bennu_cut_name;
static uint64_t bennu_cut_size;
/*
 * A shared mapping of the cut file,  bytes from 0, for
 * the parallel copy of large cuts (bennu_copy_parallel); kept between
 * cuts, so its page tables stay populated.  Every byte below
 *  is allocated (written or fallocated), so a store
 * through the mapping below it cannot hit a full tmpfs (SIGBUS).
 */
static uint8_t *bennu_cut_map;
static size_t bennu_cut_map_len;

static int bennu_cut_file(const char *filename, Error **errp)
{
    struct stat st;

    /* Reopened when unlinked meanwhile: the reader opens by name. */
    if (bennu_cut_fd >= 0 && !g_strcmp0(bennu_cut_name, filename) &&
        !fstat(bennu_cut_fd, &st) && st.st_nlink > 0) {
        return bennu_cut_fd;
    }
    if (bennu_cut_map) {
        munmap(bennu_cut_map, bennu_cut_map_len);
        bennu_cut_map = NULL;
        bennu_cut_map_len = 0;
    }
    if (bennu_cut_fd >= 0) {
        close(bennu_cut_fd);
    }
    g_clear_pointer(&bennu_cut_name, g_free);
    bennu_cut_size = 0;
    /* Read and write: the parallel copy maps it shared. */
    bennu_cut_fd = qemu_create(filename, O_RDWR | O_TRUNC, 0600, errp);
    if (bennu_cut_fd >= 0) {
        bennu_cut_name = g_strdup(filename);
    }
    return bennu_cut_fd;
}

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
 * Without @vmdesc the JSON description is left out: a load does not need
 * it (it reports its absence and goes on), only stream parsers do.
 */
static GByteArray *bennu_save_devices(bool vmdesc, uint64_t *cpusync_us,
                                      Error **errp)
{
    MigrationState *ms = migrate_get_current();
    QIOChannelBuffer *bioc = qio_channel_buffer_new(1 << 20);
    QEMUFile *f = qemu_file_new_output(QIO_CHANNEL(bioc));
    GByteArray *out = NULL;
    uint64_t t0 = get_clock_realtime();

    /* The save syncs too; done first here only to time it on its own. */
    cpu_synchronize_all_states();
    *cpusync_us = (get_clock_realtime() - t0) / 1000;

    /* The savevm helpers write the vmdesc through the migration state. */
    ms->vmdesc = vmdesc ? json_writer_new(false) : NULL;
    global_state_store_running();
    qemu_savevm_state_header(f);
    if (ms->vmdesc) {
        json_writer_int64(ms->vmdesc, "page_size", qemu_target_page_size());
        json_writer_start_array(ms->vmdesc, "devices");
    }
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

/* Mark dirty again every page of @rb set in @bits (page 0 at bit 0). */
static void bennu_remark_bits(RAMBlock *rb, const unsigned long *bits,
                              uint64_t npages)
{
    size_t psize = qemu_target_page_size();
    uint64_t w;

    for (w = 0; w < npages / BITS_PER_LONG; w++) {
        unsigned long word = bits[w];

        while (word) {
            uint64_t i = w * BITS_PER_LONG + ctzl(word);

            word &= word - 1;
            physical_memory_set_dirty_range(rb->offset + i * psize, psize,
                                            1 << DIRTY_MEMORY_MIGRATION);
        }
    }
}

/*
 * Mark dirty again every page of @rb that @snap holds dirty, for a cut
 * that failed after physical_memory_snapshot_and_clear_dirty().
 */
static void bennu_remark_dirty(RAMBlock *rb, DirtyBitmapSnapshot *snap,
                               uint64_t npages)
{
    bennu_remark_bits(rb, physical_memory_snapshot_bitmap(snap, rb->offset),
                      npages);
}

/*
 * The pages of bitmap word @w (pages @w * BITS_PER_LONG on) whose
 * pre-ship countdown runs, as bits; 0 without pre-ship rounds.
 */
static unsigned long bennu_countdown_word(uint64_t w)
{
    const uint8_t *c;
    unsigned long bits = 0;
    unsigned b;

    if (!bennu_session.countdown) {
        return 0;
    }
    c = bennu_session.countdown + w * BITS_PER_LONG;
    if (buffer_is_zero(c, BITS_PER_LONG)) {
        return 0;
    }
    for (b = 0; b < BITS_PER_LONG; b++) {
        bits |= (unsigned long)!!c[b] << b;
    }
    return bits;
}

/*
 * The cut and the pre-ship rounds walk the snapshot of @rb a word at a
 * time: @rb must start and end on a word of the dirty bitmap.
 */
static bool bennu_check_word_aligned(RAMBlock *rb, const char *what,
                                     Error **errp)
{
    size_t psize = qemu_target_page_size();

    if (rb->offset % (psize * BITS_PER_LONG) ||
        qemu_ram_get_used_length(rb) % (psize * BITS_PER_LONG)) {
        error_setg(errp, "%s: RAM block '%s' is not word aligned", what,
                   qemu_ram_get_idstr(rb));
        return false;
    }
    return true;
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

/*
 * All of @iov (@cnt entries, consumed) to @fd, IOV_MAX at a time.  A cut
 * with no dirty page has only an empty index entry: nothing to write.
 */
static bool bennu_writev(int fd, struct iovec *iov, unsigned int cnt,
                         Error **errp)
{
    while (cnt && iov_size(iov, cnt)) {
        ssize_t n = writev(fd, iov, MIN(cnt, IOV_MAX));

        if (n < 0 && errno == EINTR) {
            continue;
        }
        if (n <= 0) {
            error_setg_errno(errp, n < 0 ? errno : EIO,
                             "x-bennu-cut: write pages");
            return false;
        }
        iov_discard_front(&iov, &cnt, n);
    }
    return true;
}

/*
 * Every non-shared migratable block to @fd as records of u32 name length,
 * name, u64 used length and contents.  Adds the bytes written to @bytes.
 * Dirty bits are left: the caller clears them once the cut succeeded.
 */
static bool bennu_write_blocks(int fd, uint64_t *bytes, Error **errp)
{
    RAMBlock *rb;

    RCU_READ_LOCK_GUARD();
    RAMBLOCK_FOREACH_MIGRATABLE(rb) {
        const char *name = qemu_ram_get_idstr(rb);
        uint32_t nlen = cpu_to_le32(strlen(name));
        uint64_t used = qemu_ram_get_used_length(rb);
        uint64_t ule = cpu_to_le64(used);

        if (qemu_ram_is_shared(rb)) {
            continue;
        }
        if (!bennu_write(fd, &nlen, sizeof(nlen), "block name length", errp) ||
            !bennu_write(fd, name, strlen(name), "block name", errp) ||
            !bennu_write(fd, &ule, sizeof(ule), "block length", errp) ||
            !bennu_write(fd, qemu_ram_get_host_addr(rb), used, name, errp)) {
            return false;
        }
        *bytes += sizeof(nlen) + strlen(name) + sizeof(ule) + used;
    }
    return true;
}

/* Clear the dirty bits of every non-shared block, once they shipped. */
static void bennu_clear_blocks(void)
{
    RAMBlock *rb;

    RCU_READ_LOCK_GUARD();
    RAMBLOCK_FOREACH_MIGRATABLE(rb) {
        if (!qemu_ram_is_shared(rb)) {
            physical_memory_test_and_clear_dirty(rb->offset,
                                                 qemu_ram_get_used_length(rb),
                                                 DIRTY_MEMORY_MIGRATION, NULL);
        }
    }
}

/*
 * After the dirty sync: whether a non-shared block has a page written
 * since it was shipped.  Nothing is cleared.
 */
static bool bennu_blocks_dirty(void)
{
    size_t psize = qemu_target_page_size();
    RAMBlock *rb;
    uint64_t off;

    RCU_READ_LOCK_GUARD();
    RAMBLOCK_FOREACH_MIGRATABLE(rb) {
        if (qemu_ram_is_shared(rb)) {
            continue;
        }
        for (off = 0; off < qemu_ram_get_used_length(rb); off += psize) {
            if (physical_memory_get_dirty_flag(rb->offset + off,
                                               DIRTY_MEMORY_MIGRATION)) {
                return true;
            }
        }
    }
    return false;
}

/*
 * Start dirty tracking (once).  Every page is dirty until the first sync,
 * so the first seed pass, or else the first cut, carries all of RAM.
 */
static bool bennu_track_start(Error **errp)
{
    if (bennu_tracking) {
        return true;
    }
    error_setg(&bennu_blocker, "x-bennu-cut tracks dirty pages; a "
               "migration or snapshot would stop that tracking");
    if (migrate_add_blocker(&bennu_blocker, errp) < 0) {
        return false;
    }
    if (!memory_global_dirty_log_start(GLOBAL_DIRTY_MIGRATION, errp)) {
        migrate_del_blocker(&bennu_blocker);
        return false;
    }
    bennu_tracking = true;
    return true;
}

/*
 * The index and pages of a cut into  from offset 0, one vectored write
 * straight from guest RAM: a run of adjacent pages is one entry.
 */
static bool bennu_write_pages(int fd, GArray *idx, uint8_t *host,
                              size_t psize, Error **errp)
{
    g_autoptr(GArray) iov = g_array_new(false, false, sizeof(struct iovec));
    uint64_t i;

    g_array_append_val(iov, ((struct iovec) {
        .iov_base = idx->data,
        .iov_len = idx->len * sizeof(uint64_t),
    }));
    for (i = 0; i < idx->len; i++) {
        uint64_t p = le64_to_cpu(g_array_index(idx, uint64_t, i));
        struct iovec *last = &g_array_index(iov, struct iovec, iov->len - 1);

        if (i > 0 && (uint8_t *)last->iov_base + last->iov_len ==
                     host + p * psize) {
            last->iov_len += psize;
            continue;
        }
        g_array_append_val(iov, ((struct iovec) {
            .iov_base = host + p * psize,
            .iov_len = psize,
        }));
    }
    if (lseek(fd, 0, SEEK_SET) < 0) {
        error_setg_errno(errp, errno, "x-bennu-cut: seek the cut file");
        return false;
    }
    return bennu_writev(fd, (struct iovec *)iov->data, iov->len, errp);
}

/*
 * Cuts whose index and pages reach this size are copied by
 * BENNU_COPY_THREADS threads at once.  tmpfs serialises write(2) on one
 * file (the inode lock), so the threads store through a shared mapping
 * instead; one thread copies at a fraction of the memory bandwidth, and
 * the copy is most of the pause of a cut with many dirty pages.  Smaller
 * cuts keep the one writev: thread start-up would cost more than it saves.
 */
#define BENNU_COPY_PAR_MIN (16 * MiB)
#define BENNU_COPY_THREADS 4

typedef struct BennuCopyPart {
    uint8_t *dst;            /* the part's first page in the mapping */
    const uint8_t *host;     /* guest RAM */
    const uint64_t *idx;     /* the part's page indexes, little endian */
    uint64_t n;
    size_t psize;
} BennuCopyPart;

static void *bennu_copy_part(void *opaque)
{
    BennuCopyPart *p = opaque;
    uint64_t i = 0;

    /* A run of adjacent pages is one memcpy. */
    while (i < p->n) {
        uint64_t first = le64_to_cpu(p->idx[i]), run = 1;

        while (i + run < p->n &&
               le64_to_cpu(p->idx[i + run]) == first + run) {
            run++;
        }
        memcpy(p->dst + i * p->psize, p->host + first * p->psize,
               run * p->psize);
        i += run;
    }
    return NULL;
}

/*
 * The index and pages of a cut (@n pages of @psize from @host) into the
 * cut file @fd from offset 0: the bytes the writev path writes.  Leaves
 * the file offset after them.
 */
static bool bennu_copy_parallel(int fd, const uint64_t *idx, uint64_t n,
                                const uint8_t *host, size_t psize,
                                Error **errp)
{
    size_t index_len = n * sizeof(uint64_t);
    size_t len = index_len + n * psize;
    uint64_t share = DIV_ROUND_UP(n, BENNU_COPY_THREADS);
    BennuCopyPart parts[BENNU_COPY_THREADS];
    QemuThread threads[BENNU_COPY_THREADS];
    int k;

    if (bennu_cut_size < len) {
        /* Allocated now, so the stores below cannot fault on ENOSPC. */
        if (fallocate(fd, 0, 0, len) < 0) {
            error_setg_errno(errp, errno, "x-bennu-cut: allocate %zu bytes",
                             len);
            return false;
        }
        bennu_cut_size = len;
    }
    if (bennu_cut_map_len < len) {
        void *m;

        if (bennu_cut_map) {
            munmap(bennu_cut_map, bennu_cut_map_len);
            bennu_cut_map = NULL;
            bennu_cut_map_len = 0;
        }
        m = mmap(NULL, len, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
        if (m == MAP_FAILED) {
            error_setg_errno(errp, errno, "x-bennu-cut: map %zu bytes", len);
            return false;
        }
        bennu_cut_map = m;
        bennu_cut_map_len = len;
    }
    memcpy(bennu_cut_map, idx, index_len);
    for (k = 0; k < BENNU_COPY_THREADS; k++) {
        uint64_t from = MIN(n, k * share);

        parts[k] = (BennuCopyPart) {
            .dst = bennu_cut_map + index_len + from * psize,
            .host = host,
            .idx = idx + from,
            .n = MIN(n, from + share) - from,
            .psize = psize,
        };
    }
    for (k = 1; k < BENNU_COPY_THREADS; k++) {
        qemu_thread_create(&threads[k], "bennu-copy", bennu_copy_part,
                           &parts[k], QEMU_THREAD_JOINABLE);
    }
    bennu_copy_part(&parts[0]);
    for (k = 1; k < BENNU_COPY_THREADS; k++) {
        qemu_thread_join(&threads[k]);
    }
    if (lseek(fd, len, SEEK_SET) < 0) {
        error_setg_errno(errp, errno, "x-bennu-cut: seek past the pages");
        return false;
    }
    return true;
}

/*
 * The cut proper, on a stopped VM: device state, final dirty sync, then
 * the dirty pages and the device state written to @filename.  On failure
 * after the bitmap was cleared, the cleared bits are marked dirty again.
 */
static BennuCut *bennu_cut(const char *filename, bool skip_zero,
                           bool has_plant_clear_page,
                           uint64_t plant_clear_page,
                           bool plant_fail_after_clear, bool blocks,
                           bool vmdesc, bool frames, Error **errp)
{
    size_t psize = qemu_target_page_size();
    g_autoptr(GArray) idx = g_array_new(false, false, sizeof(uint64_t));
    g_autofree DirtyBitmapSnapshot *snap = NULL;
    g_autofree unsigned long *carried = NULL;
    g_autoptr(GByteArray) dev = NULL;
    g_autoptr(GByteArray) held = NULL;
    BennuCut *ret = NULL;
    RAMBlock *rb;
    const unsigned long *bits;
    uint64_t npages, i, w, t0, t1, t2;
    uint64_t blocks_bytes = 0, cpusync_us = 0;
    bool par = false;
    uint8_t *host;
    int fd = -1;
    off_t len;

    if (migration_is_running()) {
        error_setg(errp, "x-bennu-cut: a migration is running");
        return NULL;
    }
    rb = bennu_shared_block(errp);
    if (!rb) {
        return NULL;
    }
    if (!bennu_check_word_aligned(rb, "x-bennu-cut", errp)) {
        return NULL;
    }
    if (!bennu_track_start(errp)) {
        return NULL;
    }

    t0 = get_clock_realtime();
    dev = bennu_save_devices(vmdesc, &cpusync_us, errp);
    if (!dev) {
        goto out;
    }
    t1 = get_clock_realtime();
    memory_global_dirty_log_sync(true);
    if (!blocks && !bennu_session.blocks_shipped) {
        error_setg(errp, "x-bennu-cut: the non-shared RAM blocks were not "
                   "shipped yet (blocks)");
        goto out;
    }
    /* A guest reset rewrote a block: ship them all again, as a seed does. */
    blocks = blocks || bennu_blocks_dirty();
    npages = qemu_ram_get_used_length(rb) / psize;
    snap = physical_memory_snapshot_and_clear_dirty(rb->mr, 0,
                                                    npages * psize,
                                                    DIRTY_MEMORY_MIGRATION);
    t2 = get_clock_realtime();
#ifdef CONFIG_BENNU_PLANTS
    if (plant_fail_after_clear) {
        /* Fault for tests: the cut fails once the bitmap is cleared. */
        error_setg(errp, "x-bennu-cut: planted failure after the dirty "
                   "bitmap was cleared");
        goto fail;
    }
#endif

    ret = g_new0(BennuCut, 1);
    host = qemu_ram_get_host_addr(rb);
    carried = g_new(unsigned long, npages / BITS_PER_LONG);
    /* A word at a time: the dirty pages are few, the block's pages many. */
    bits = physical_memory_snapshot_bitmap(snap, rb->offset);
    for (w = 0; w < npages / BITS_PER_LONG; w++) {
        unsigned long word = bits[w] | bennu_countdown_word(w);

        carried[w] = word;

        while (word) {
            uint64_t le;

            i = w * BITS_PER_LONG + ctzl(word);
            word &= word - 1;
            ret->dirty++;
#ifdef CONFIG_BENNU_PLANTS
            if (has_plant_clear_page && i * psize == plant_clear_page) {
                /* Planted bug: the bit is gone before the copy. */
                ret->has_plant_cleared = true;
                ret->plant_cleared = true;
                continue;
            }
#endif
            if (skip_zero && buffer_is_zero(host + i * psize, psize)) {
                continue;
            }
            le = cpu_to_le64(i);
            g_array_append_val(idx, le);
        }
    }
#ifdef CONFIG_BENNU_PLANTS
    if (has_plant_clear_page && !ret->has_plant_cleared) {
        ret->has_plant_cleared = true;
        ret->plant_cleared = false;
    }
#endif

    fd = bennu_cut_file(filename, errp);
    if (fd < 0) {
        goto fail;
    }
    par = idx->len * (sizeof(uint64_t) + psize) >= BENNU_COPY_PAR_MIN;
    if (par ? !bennu_copy_parallel(fd, (const uint64_t *)idx->data, idx->len,
                                   host, psize, errp)
            : !bennu_write_pages(fd, idx, host, psize, errp)) {
        goto fail;
    }
    if (blocks && !bennu_write_blocks(fd, &blocks_bytes, errp)) {
        goto fail;
    }
    if (frames) {
        held = filter_bennu_filling_frames();
        if (!bennu_write(fd, held->data, held->len, "held frames", errp)) {
            goto fail;
        }
    }
    if (!bennu_write(fd, dev->data, dev->len, "device state", errp)) {
        goto fail;
    }
    len = lseek(fd, 0, SEEK_CUR);
    if (len < 0) {
        error_setg_errno(errp, errno, "x-bennu-cut: seek %s", filename);
        goto fail;
    }
    bennu_cut_size = MAX(bennu_cut_size, len);
    if (len > 0 && bennu_cut_size > 4 * (uint64_t)len && !ftruncate(fd, len)) {
        bennu_cut_size = len;
    }
    if (blocks) {
        /* Only now: a failed cut leaves them dirty for the retry. */
        bennu_clear_blocks();
        bennu_session.blocks_shipped = true;
    }
    ret->pages = idx->len;
    ret->blob = dev->len;
    ret->blocks = blocks_bytes;
    ret->frames = held ? held->len : 0;
    ret->ram_block = g_strdup(qemu_ram_get_idstr(rb));
    ret->save_us = (t1 - t0) / 1000;
    ret->cpusync_us = cpusync_us;
    ret->sync_us = (t2 - t1) / 1000;
    ret->copy_us = (get_clock_realtime() - t2) / 1000;
    ret->copy_threads = par ? BENNU_COPY_THREADS : 1;
    if (bennu_session.countdown) {
        memset(bennu_session.countdown, 0, bennu_session.countdown_pages);
    }
    g_free(bennu_session.last_cut);
    bennu_session.last_cut = g_steal_pointer(&carried);
    /* Last, once nothing can fail: a retried cut closes the epoch once. */
    ret->has_queue_epoch = filter_bennu_cut(&ret->queue_epoch);
    goto out;

fail:
    /* The bits are cleared: give them back, or the next cut misses them. */
    bennu_remark_dirty(rb, snap, npages);
    qapi_free_BennuCut(ret);
    ret = NULL;
out:
    return ret;
}

/*
 * When the last run-state change reached its notifiers, for the pause
 * split of a resume cut.  Registered with the highest priority, so it
 * runs first on a stop (right after the vCPUs paused) and last on a
 * resume (right before they are told to run).
 */
static uint64_t bennu_state_t;

static void bennu_stamp_state(void *opaque, bool running, RunState state)
{
    bennu_state_t = get_clock_realtime();
}

BennuCut *qmp_x_bennu_cut(BennuCutArgs *arg, Error **errp)
{
    static VMChangeStateEntry *stamps;
    uint64_t entry_t = get_clock_realtime();
    uint64_t stopped_t = 0, paused_t;
    bool resume = arg->has_resume && arg->resume;
    BennuCut *ret;

    if (resume != runstate_is_running()) {
        error_setg(errp, "x-bennu-cut: the VM must be %s",
                   resume ? "running (resume)" : "stopped");
        return NULL;
    }
    if (!stamps) {
        stamps = qemu_add_vm_change_state_handler_prio(bennu_stamp_state,
                                                       NULL, INT_MAX);
    }
    if (resume) {
        vm_stop(RUN_STATE_PAUSED);
        stopped_t = get_clock_realtime();
    }
    paused_t = bennu_state_t;
#ifdef CONFIG_BENNU_PLANTS
    virtio_plant_drop_vq = arg->has_plant_drop_vq ? arg->plant_drop_vq : -1;
    ret = bennu_cut(arg->filename, arg->has_skip_zero && arg->skip_zero,
                    arg->has_plant_clear_page, arg->plant_clear_page,
                    arg->has_plant_fail_after_clear &&
                    arg->plant_fail_after_clear,
                    arg->has_blocks && arg->blocks,
                    !arg->has_vmdesc || arg->vmdesc,
                    arg->has_frames && arg->frames, errp);
    virtio_plant_drop_vq = -1;
#else
    ret = bennu_cut(arg->filename, arg->has_skip_zero && arg->skip_zero,
                    false, 0, false, arg->has_blocks && arg->blocks,
                    !arg->has_vmdesc || arg->vmdesc,
                    arg->has_frames && arg->frames, errp);
#endif
    /*
     * A failed cut leaves the VM as it found it: one this command stopped
     * runs again.  So after a failure the caller's query-status tells it
     * apart from a refusal on a VM something else stopped.
     */
    if (!ret && resume) {
        vm_start();
    }
    if (ret && resume) {
        ret->has_stopped_t = true;
        ret->stopped_t = stopped_t;
        ret->has_cont_t = true;
        ret->cont_t = get_clock_realtime();
        vm_start();
        ret->has_started_t = true;
        ret->started_t = get_clock_realtime();
        ret->has_entry_t = true;
        ret->entry_t = entry_t;
        ret->has_paused_t = true;
        ret->paused_t = paused_t;
        ret->has_notified_t = true;
        ret->notified_t = bennu_state_t;
    }
    return ret;
}

BennuPreship *qmp_x_bennu_preship(const char *filename, uint8_t rounds,
                                  Error **errp)
{
    size_t psize = qemu_target_page_size();
    g_autoptr(GArray) idx = g_array_new(false, false, sizeof(uint64_t));
    g_autofree DirtyBitmapSnapshot *snap = NULL;
    BennuPreship *ret;
    RAMBlock *rb;
    const unsigned long *bits;
    uint64_t npages, i, w, t0, t1;
    int fd;

    if (rounds < 1 || rounds > 3) {
        error_setg(errp, "x-bennu-preship: rounds %u, want 1 to 3", rounds);
        return NULL;
    }
    if (!bennu_session.blocks_shipped) {
        error_setg(errp, "x-bennu-preship: no x-bennu-cut yet (no "
                   "generation for the standby to stage against)");
        return NULL;
    }
    rb = bennu_shared_block(errp);
    if (!rb || !bennu_check_word_aligned(rb, "x-bennu-preship", errp)) {
        return NULL;
    }
    npages = qemu_ram_get_used_length(rb) / psize;
    if (!bennu_session.countdown) {
        bennu_session.countdown = g_malloc0(npages);
        bennu_session.countdown_pages = npages;
    } else if (bennu_session.countdown_pages != npages) {
        error_setg(errp, "x-bennu-preship: RAM block '%s' is %" PRIu64
                   " pages, it was %" PRIu64, qemu_ram_get_idstr(rb), npages,
                   bennu_session.countdown_pages);
        return NULL;
    }

    t0 = get_clock_realtime();
    memory_global_dirty_log_sync(false);
    snap = physical_memory_snapshot_and_clear_dirty(rb->mr, 0, npages * psize,
                                                    DIRTY_MEMORY_MIGRATION);
    memory_global_after_dirty_log_sync();
    t1 = get_clock_realtime();

    ret = g_new0(BennuPreship, 1);
    /*
     * A word at a time, over the pages dirty now or counting down: a dirty
     * page restarts its count, a page that reaches zero is due; the rest
     * stay pending.
     */
    bits = physical_memory_snapshot_bitmap(snap, rb->offset);
    for (w = 0; w < npages / BITS_PER_LONG; w++) {
        unsigned long dirty = bits[w];
        unsigned long word = dirty | bennu_countdown_word(w);

        while (word) {
            unsigned b = ctzl(word);
            uint64_t le;

            word &= word - 1;
            i = w * BITS_PER_LONG + b;
            if (dirty & (1UL << b)) {
                ret->dirty++;
                bennu_session.countdown[i] = rounds;
                ret->pending++;
                continue;
            }
            if (--bennu_session.countdown[i]) {
                ret->pending++;
                continue;
            }
            le = cpu_to_le64(i);
            g_array_append_val(idx, le);
        }
    }

    fd = qemu_create(filename, O_WRONLY | O_TRUNC, 0600, errp);
    if (fd < 0 || !bennu_write(fd, idx->data, idx->len * sizeof(uint64_t),
                               "preship index", errp)) {
        /*
         * The due pages are no longer pending and their bits are clear:
         * pend them again, so the next cut carries them.
         */
        for (i = 0; i < idx->len; i++) {
            uint64_t p = le64_to_cpu(g_array_index(idx, uint64_t, i));

            bennu_session.countdown[p] = 1;
        }
        if (fd >= 0) {
            close(fd);
        }
        qapi_free_BennuPreship(ret);
        return NULL;
    }
    close(fd);
    ret->pages = idx->len;
    ret->sync_us = (t1 - t0) / 1000;
    ret->scan_us = (get_clock_realtime() - t1) / 1000;
    return ret;
}

/* The walk of a seed pass's snapshot, off the main loop. */
typedef struct BennuSeedScan {
    const unsigned long *bits;
    uint64_t npages;
    int fd;
    uint64_t pages;
    Error *err;
} BennuSeedScan;

/*
 * Thread pool worker: write the index of every set bit of @opaque's
 * snapshot to its file.  Touches nothing but the snapshot (owned by the
 * waiting coroutine), its own buffer and the file.
 */
static int bennu_seed_scan(void *opaque)
{
    BennuSeedScan *s = opaque;
    g_autoptr(GArray) idx = g_array_new(false, false, sizeof(uint64_t));
    uint64_t w;

    for (w = 0; w < s->npages / BITS_PER_LONG; w++) {
        unsigned long word = s->bits[w];

        while (word) {
            uint64_t le = cpu_to_le64(w * BITS_PER_LONG + ctzl(word));

            word &= word - 1;
            g_array_append_val(idx, le);
        }
    }
    s->pages = idx->len;
    return bennu_write(s->fd, idx->data, idx->len * sizeof(uint64_t),
                       "seed pass index", &s->err) ? 0 : -1;
}

/*
 * A live seed pass on a running VM, before the first cut: the pages the
 * dirty bitmap holds since the previous pass (the first pass: all of RAM)
 * are cleared and their indices written out; the caller reads them from
 * the shared RAM file and writes them straight into the standby's.  A
 * page written after the clear is dirty again, so the next pass or the
 * first cut, taken with the VM stopped, carries it.  No page is read
 * here: under the BQL, reading all of a large guest's RAM stalls it.
 *
 * The main loop is held only by the dirty sync and by each chunk of the
 * snapshot and clear: the clear write-protects the chunk's pages in KVM
 * (KVM_CLEAR_DIRTY_LOG), about 4 ms per GiB when every bit is set, so
 * whole it held the guest's frames 32 ms at 8 GiB.  Between chunks the
 * coroutine lets the main loop run.  A write between the sync and its
 * chunk's clear is in this pass if the sync saw the page dirty (its
 * contents are read after the clear) and is left set in KVM for the
 * next sync otherwise.  The walk of the bitmap and the index write
 * (about 90 ms for the 2M pages of the first pass at 8 GiB) run on the
 * thread pool while this coroutine yields.  Other commands of the QMP
 * dispatcher wait for it as before.
 */
BennuSeedPass *coroutine_fn qmp_x_bennu_seed_pass(const char *filename,
                                                  Error **errp)
{
    /* 256 MiB of 4 KiB pages: about 1 ms of clear with every bit set. */
    const uint64_t chunk_pages = 64 * 1024;
    size_t psize = qemu_target_page_size();
    g_autofree unsigned long *bits = NULL;
    BennuSeedScan scan = { .fd = -1 };
    BennuSeedPass *ret;
    RAMBlock *rb;
    uint64_t npages, p, t0, t1;

    if (migration_is_running()) {
        error_setg(errp, "x-bennu-seed-pass: a migration is running");
        return NULL;
    }
    if (bennu_session.blocks_shipped) {
        error_setg(errp, "x-bennu-seed-pass: the first cut was taken; the "
                   "standby holds a generation, pages ship in cuts (a new "
                   "standby needs x-bennu-restart first)");
        return NULL;
    }
    rb = bennu_shared_block(errp);
    if (!rb || !bennu_check_word_aligned(rb, "x-bennu-seed-pass", errp) ||
        !bennu_track_start(errp)) {
        return NULL;
    }
    npages = qemu_ram_get_used_length(rb) / psize;
    scan.fd = qemu_create(filename, O_WRONLY | O_TRUNC, 0600, errp);
    if (scan.fd < 0) {
        return NULL;
    }

    bits = bitmap_new(npages);
    t0 = get_clock_realtime();
    memory_global_dirty_log_sync(false);
    for (p = 0; p < npages; p += chunk_pages) {
        uint64_t n = MIN(chunk_pages, npages - p);
        g_autofree DirtyBitmapSnapshot *snap =
            physical_memory_snapshot_and_clear_dirty(rb->mr, p * psize,
                                                     n * psize,
                                                     DIRTY_MEMORY_MIGRATION);

        memcpy(bits + p / BITS_PER_LONG,
               physical_memory_snapshot_bitmap(snap,
                                               rb->offset + p * psize),
               n / 8);
        if (p + n < npages) {
            aio_co_schedule(qemu_get_current_aio_context(),
                            qemu_coroutine_self());
            qemu_coroutine_yield();
        }
    }
    memory_global_after_dirty_log_sync();
    t1 = get_clock_realtime();

    scan.bits = bits;
    scan.npages = npages;
    if (thread_pool_submit_co(bennu_seed_scan, &scan) < 0) {
        /* Not handed out: the next pass or the first cut must carry them. */
        bennu_remark_bits(rb, bits, npages);
        close(scan.fd);
        error_propagate(errp, scan.err);
        return NULL;
    }
    close(scan.fd);
    ret = g_new0(BennuSeedPass, 1);
    ret->pages = scan.pages;
    ret->sync_us = (t1 - t0) / 1000;
    ret->scan_us = (get_clock_realtime() - t1) / 1000;
    return ret;
}

/*
 * A new session on a VM that may have cut before, for a new standby whose
 * RAM file starts all zero: the old session's state (blocks shipped, the
 * last cut's pages, the pre-ship countdown) is forgotten, and every page
 * of the shared block is marked dirty, so the next seed pass, or else the
 * next cut, carries all of RAM.  Tracking goes on (or starts); the output
 * queue's epochs are not touched.
 */
void qmp_x_bennu_restart(Error **errp)
{
    RAMBlock *rb;

    if (migration_is_running()) {
        error_setg(errp, "x-bennu-restart: a migration is running");
        return;
    }
    rb = bennu_shared_block(errp);
    if (!rb || !bennu_check_word_aligned(rb, "x-bennu-restart", errp) ||
        !bennu_track_start(errp)) {
        return;
    }
    physical_memory_set_dirty_range(rb->offset, qemu_ram_get_used_length(rb),
                                    1 << DIRTY_MEMORY_MIGRATION);
    bennu_session_reset();
}

/*
 * On a stopped VM after a cut: every page that may differ from the
 * generation its standby holds, i.e. dirty since the last cut or carried
 * by it (the standby may not have committed it).  Nothing is cleared.
 * Covers one cut in flight; pre-ship rounds hand out pages that no set
 * here records, so they are refused.  Without @last_cut the set is the
 * dirty bitmap alone, which misses a cut the standby never committed
 * (the rejoin falsifier's negative control).
 */
BennuDirty *qmp_x_bennu_dirty(const char *filename,
                              bool has_last_cut, bool last_cut,
                              Error **errp)
{
    bool with_last = !has_last_cut || last_cut;
    size_t psize = qemu_target_page_size();
    g_autoptr(GArray) idx = g_array_new(false, false, sizeof(uint64_t));
    g_autofree DirtyBitmapSnapshot *snap = NULL;
    BennuDirty *ret;
    RAMBlock *rb;
    const unsigned long *bits;
    uint64_t npages, w, dirty = 0, last = 0;
    bool ok;
    int fd;

    if (runstate_is_running()) {
        error_setg(errp, "x-bennu-dirty: the VM must be stopped");
        return NULL;
    }
    if (!bennu_session.last_cut) {
        error_setg(errp, "x-bennu-dirty: no x-bennu-cut yet");
        return NULL;
    }
    if (bennu_session.countdown) {
        error_setg(errp, "x-bennu-dirty: pre-ship rounds ran; the pages "
                   "they handed out are not recorded");
        return NULL;
    }
    rb = bennu_shared_block(errp);
    if (!rb) {
        return NULL;
    }
    npages = qemu_ram_get_used_length(rb) / psize;

    memory_global_dirty_log_sync(false);
    snap = physical_memory_snapshot_and_clear_dirty(rb->mr, 0, npages * psize,
                                                    DIRTY_MEMORY_MIGRATION);
    memory_global_after_dirty_log_sync();
    bits = physical_memory_snapshot_bitmap(snap, rb->offset);
    for (w = 0; w < npages / BITS_PER_LONG; w++) {
        unsigned long word = bits[w] |
                             (with_last ? bennu_session.last_cut[w] : 0);

        dirty += ctpopl(bits[w]);
        last += ctpopl(bennu_session.last_cut[w]);
        while (word) {
            uint64_t le = cpu_to_le64(w * BITS_PER_LONG + ctzl(word));

            word &= word - 1;
            g_array_append_val(idx, le);
        }
    }
    /* Read, not taken: the bits go back. */
    bennu_remark_dirty(rb, snap, npages);

    fd = qemu_create(filename, O_WRONLY | O_TRUNC, 0600, errp);
    if (fd < 0) {
        return NULL;
    }
    ok = bennu_write(fd, idx->data, idx->len * sizeof(uint64_t),
                     "dirty index", errp);
    close(fd);
    if (!ok) {
        return NULL;
    }
    ret = g_new0(BennuDirty, 1);
    ret->pages = idx->len;
    ret->dirty = dirty;
    ret->last_cut = last;
    return ret;
}

void qmp_x_bennu_load_blocks(const char *filename, Error **errp)
{
    g_autofree char *buf = NULL;
    g_autoptr(GError) gerr = NULL;
    gsize len, pos = 0;
    unsigned loaded = 0, want = 0;
    RAMBlock *rb;

    if (runstate_is_running()) {
        error_setg(errp, "x-bennu-load-blocks: the VM must be stopped");
        return;
    }
    if (!g_file_get_contents(filename, &buf, &len, &gerr)) {
        error_setg(errp, "x-bennu-load-blocks: %s", gerr->message);
        return;
    }
    while (pos < len) {
        g_autofree char *name = NULL;
        uint32_t nlen;
        uint64_t used;

        if (len - pos < sizeof(nlen)) {
            goto truncated;
        }
        memcpy(&nlen, buf + pos, sizeof(nlen));
        nlen = le32_to_cpu(nlen);
        pos += sizeof(nlen);
        if (nlen == 0 || len - pos < nlen + (uint64_t)sizeof(used)) {
            goto truncated;
        }
        name = g_strndup(buf + pos, nlen);
        pos += nlen;
        memcpy(&used, buf + pos, sizeof(used));
        used = le64_to_cpu(used);
        pos += sizeof(used);
        if (len - pos < used) {
            goto truncated;
        }
        rb = qemu_ram_block_by_name(name);
        if (!rb || qemu_ram_is_shared(rb)) {
            error_setg(errp, "x-bennu-load-blocks: no non-shared RAM block "
                       "'%s' here", name);
            return;
        }
        if (qemu_ram_get_used_length(rb) != used) {
            error_setg(errp, "x-bennu-load-blocks: RAM block '%s' is 0x%"
                       PRIx64 " bytes here, 0x%" PRIx64 " in the file", name,
                       (uint64_t)qemu_ram_get_used_length(rb), used);
            return;
        }
        memcpy(qemu_ram_get_host_addr(rb), buf + pos, used);
        pos += used;
        loaded++;
    }
    WITH_RCU_READ_LOCK_GUARD() {
        RAMBLOCK_FOREACH_MIGRATABLE(rb) {
            want += !qemu_ram_is_shared(rb);
        }
    }
    if (loaded != want) {
        error_setg(errp, "x-bennu-load-blocks: %u block(s) in %s, %u "
                   "non-shared RAM block(s) here", loaded, filename, want);
    }
    return;

truncated:
    error_setg(errp, "x-bennu-load-blocks: %s is truncated at byte %zu",
               filename, (size_t)pos);
}
