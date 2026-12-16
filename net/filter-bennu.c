/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * filter-bennu: the output gate of a continuously checkpointing primary.
 *
 * Every packet the guest sends is held, tagged with the epoch that is
 * filling when it arrives.  x-bennu-cut (migration/bennu.c) closes the
 * filling epoch while the VM is stopped, so a packet's epoch is the
 * checkpoint whose state produced it.  Once the standby acknowledges
 * epoch E, x-bennu-release lets every packet of an epoch at or below E
 * leave, in the order the guest sent them.  This filter never drops a
 * held packet: it is released or held for good.  A release passes it on
 * without sent_cb, so a peer queue that is full (net/queue.c, nq_maxlen)
 * drops it uncounted.
 *
 * Bounded by tail drop: a packet that would take the bytes held above
 * max-held-bytes is dropped on arrival and counted (x-bennu-queue).  A
 * dropped packet never leaves, so output commit holds; the guest's
 * transport recovers it as loss (TCP retransmits; a tunnel such as
 * WireGuard carries TCP inside UDP).  No backpressure on the guest.
 *
 * The first packet held for an epoch emits X_BENNU_OUTPUT_HELD, the
 * trigger of a cut on output; x-bennu-queue reports what is held (the
 * stall watchdog's view).
 *
 * The epoch counters are global, not per filter: an epoch is a property
 * of the VM's checkpoints.  Switching a filter off (unprotected) is an
 * epoch boundary: it releases and closes the filling epoch, so the
 * released watermark only rises and output held again after a switch
 * back on waits for a release of its own.  No vmstate: nothing here is
 * guest state, and the standby that loads a checkpoint has no gate.
 *
 * Attach it to the guest's netdev with queue=rx: for a netdev, rx is
 * what it receives from the guest's NIC.  sent_cb is never kept: the
 * sender counts every packet sent, held or dropped.
 */

#include "qemu/osdep.h"
#include "net/filter.h"
#include "net/filter-bennu.h"
#include "net/checksum.h"
#include "net/net.h"
#include "qemu/bswap.h"
#include "standard-headers/linux/virtio_net.h"
#include "qemu/iov.h"
#include "qemu/units.h"
#include "qemu/error-report.h"
#include "qemu/queue.h"
#include "qapi/error.h"
#include "qapi/qapi-commands-net.h"
#include "qapi/qapi-events-net.h"
#include "qapi/visitor.h"
#include "qom/object.h"

#define TYPE_FILTER_BENNU "filter-bennu"

/*
 * Default max-held-bytes: room for an epoch in flight and one filling at
 * about 1 Gbit/s of guest output with a 15 ms hold, with margin; the same
 * size the rig gives sch_plug.
 */
#define FILTER_BENNU_MAX_HELD_BYTES (4 * MiB)

OBJECT_DECLARE_SIMPLE_TYPE(FilterBennuState, FILTER_BENNU)

typedef struct BennuPacket {
    QTAILQ_ENTRY(BennuPacket) next;
    NetClientState *sender;
    unsigned flags;
    uint64_t epoch;
    size_t size;
    uint8_t data[];
} BennuPacket;

struct FilterBennuState {
    NetFilterState parent_obj;
    QTAILQ_ENTRY(FilterBennuState) link;
    /* In arrival order, so epochs never go down along the list. */
    QTAILQ_HEAD(, BennuPacket) held;
    uint64_t held_packets;
    uint64_t held_bytes;
    /* Tail drop: a packet that would take held_bytes above this. */
    uint64_t max_held_bytes;
    uint64_t dropped_packets;
    uint64_t dropped_bytes;
    bool listed;
#ifdef CONFIG_BENNU_PLANTS
    /* Planted bug for tests: hold nothing. */
    bool plant_passthrough;
    /*
     * Planted bug for tests: a switch off is no epoch boundary, and a
     * switch back on lowers the released watermark below the filling
     * epoch instead.
     */
    bool plant_same_epoch;
#endif
};

static QTAILQ_HEAD(, FilterBennuState) bennu_filters =
    QTAILQ_HEAD_INITIALIZER(bennu_filters);
/* The filling epoch; epochs start at 1. */
static uint64_t bennu_epoch = 1;
/* Every epoch at or below this may leave; it only rises. */
static uint64_t bennu_released;
/* The last epoch X_BENNU_OUTPUT_HELD was emitted for. */
static uint64_t bennu_evented;

static ssize_t filter_bennu_receive_iov(NetFilterState *nf,
                                        NetClientState *sender,
                                        unsigned flags,
                                        const struct iovec *iov,
                                        int iovcnt,
                                        NetPacketSent *sent_cb)
{
    FilterBennuState *s = FILTER_BENNU(nf);
    size_t size = iov_size(iov, iovcnt);
    BennuPacket *p;

#ifdef CONFIG_BENNU_PLANTS
    if (s->plant_passthrough) {
        return 0;
    }
#endif
    if (s->held_bytes + size > s->max_held_bytes) {
        /* Tail drop: taken and never sent, like a lost frame. */
        s->dropped_packets++;
        s->dropped_bytes += size;
        return size;
    }
    p = g_malloc(sizeof(*p) + size);
    p->sender = sender;
    p->flags = flags;
    p->epoch = bennu_epoch;
    p->size = size;
    iov_to_buf(iov, iovcnt, 0, p->data, size);
    QTAILQ_INSERT_TAIL(&s->held, p, next);
    s->held_packets++;
    s->held_bytes += size;
    if (bennu_evented < bennu_epoch) {
        bennu_evented = bennu_epoch;
        qapi_event_send_x_bennu_output_held(bennu_epoch);
    }
    /* Taken: the sender counts it sent, so sent_cb is never called. */
    return size;
}

/* Send every held packet of a released epoch on; returns how many left. */
static uint64_t filter_bennu_flush(FilterBennuState *s)
{
    NetFilterState *nf = NETFILTER(s);
    BennuPacket *p, *n;
    uint64_t sent = 0;

    QTAILQ_FOREACH_SAFE(p, &s->held, next, n) {
        struct iovec iov = { .iov_base = p->data, .iov_len = p->size };

        if (p->epoch > bennu_released) {
            break;
        }
        QTAILQ_REMOVE(&s->held, p, next);
        s->held_packets--;
        s->held_bytes -= p->size;
        /*
         * Queued by the receiver if it cannot take it now; dropped
         * uncounted if that queue is full (no sent_cb).
         */
        qemu_netfilter_pass_to_next(p->sender, p->flags, &iov, 1, nf);
        g_free(p);
        sent++;
    }
    return sent;
}

bool filter_bennu_cut(uint64_t *closed)
{
    *closed = bennu_epoch++;
    return !QTAILQ_EMPTY(&bennu_filters);
}

/*
 * Append @p to @out as a plain Ethernet frame, the way it would leave the
 * tap: without the virtio-net header, its checksums filled in if the guest
 * left them to the host.  A segmentation offload frame is larger than the
 * link's MTU and is left out, with a warning (the standby cannot send it).
 */
static void filter_bennu_append_frame(GByteArray *out, NetFilterState *nf,
                                      BennuPacket *p)
{
    size_t hdr_len = p->flags & QEMU_NET_PACKET_FLAG_RAW ?
                     0 : qemu_get_vnet_hdr_len(nf->netdev);
    struct virtio_net_hdr *hdr = (struct virtio_net_hdr *)p->data;
    g_autofree uint8_t *frame = NULL;
    size_t len;
    uint32_t le;

    if (p->size <= hdr_len) {
        warn_report("filter-bennu: held packet of %zu bytes, no frame after "
                    "the %zu-byte vnet header", p->size, hdr_len);
        return;
    }
    if (hdr_len && hdr->gso_type != VIRTIO_NET_HDR_GSO_NONE) {
        warn_report("filter-bennu: held segmentation offload frame (%zu "
                    "bytes) not carried for re-emission", p->size);
        return;
    }
    len = p->size - hdr_len;
    frame = g_memdup2(p->data + hdr_len, len);
    if (hdr_len && (hdr->flags & VIRTIO_NET_HDR_F_NEEDS_CSUM)) {
        net_checksum_calculate(frame, len, CSUM_ALL);
    }
    le = cpu_to_le32(len);
    g_byte_array_append(out, (const guint8 *)&le, sizeof(le));
    g_byte_array_append(out, frame, len);
}

GByteArray *filter_bennu_filling_frames(void)
{
    GByteArray *out = g_byte_array_new();
    FilterBennuState *s;
    BennuPacket *p;

    QTAILQ_FOREACH(s, &bennu_filters, link) {
        QTAILQ_FOREACH(p, &s->held, next) {
            if (p->epoch == bennu_epoch) {
                filter_bennu_append_frame(out, NETFILTER(s), p);
            }
        }
    }
    return out;
}

BennuRelease *qmp_x_bennu_release(BennuReleaseArgs *arg, Error **errp)
{
    FilterBennuState *s;
    BennuRelease *r;
    uint64_t epoch = arg->epoch;
    uint64_t upto = epoch;

    if (epoch >= bennu_epoch) {
        error_setg(errp, "x-bennu-release: epoch %" PRIu64 " is not closed "
                   "(the filling epoch is %" PRIu64 ")", epoch, bennu_epoch);
        return NULL;
    }
#ifdef CONFIG_BENNU_PLANTS
    if (arg->has_plant_ahead && arg->plant_ahead) {
        upto = epoch + 1;
    }
#endif
    bennu_released = MAX(bennu_released, upto);
    r = g_new0(BennuRelease, 1);
    QTAILQ_FOREACH(s, &bennu_filters, link) {
        r->packets += filter_bennu_flush(s);
    }
    return r;
}

BennuQueue *qmp_x_bennu_queue(Error **errp)
{
    BennuQueue *q = g_new0(BennuQueue, 1);
    FilterBennuState *s;
    BennuPacket *p;

    q->epoch = bennu_epoch;
    q->released = bennu_released;
    QTAILQ_FOREACH(s, &bennu_filters, link) {
        q->filters++;
        q->held_packets += s->held_packets;
        q->held_bytes += s->held_bytes;
        q->dropped_packets += s->dropped_packets;
        q->dropped_bytes += s->dropped_bytes;
        q->max_held_bytes += s->max_held_bytes;
        QTAILQ_FOREACH_REVERSE(p, &s->held, next) {
            if (p->epoch != bennu_epoch) {
                break;
            }
            q->filling_packets++;
        }
    }
    return q;
}

static void filter_bennu_setup(NetFilterState *nf, Error **errp)
{
    FilterBennuState *s = FILTER_BENNU(nf);

    if (nf->direction != NET_FILTER_DIRECTION_RX) {
        error_setg(errp, "filter-bennu holds the guest's output: attach it "
                   "with queue=rx (what the netdev receives from the NIC)");
        return;
    }
    QTAILQ_INIT(&s->held);
    QTAILQ_INSERT_TAIL(&bennu_filters, s, link);
    s->listed = true;
}

static void filter_bennu_cleanup(NetFilterState *nf)
{
    FilterBennuState *s = FILTER_BENNU(nf);
    BennuPacket *p, *n;

    if (!s->listed) {
        return;
    }
    if (s->held_packets) {
        warn_report("filter-bennu %s: deleted with %" PRIu64 " packet(s) "
                    "held; they never leave",
                    object_get_canonical_path_component(OBJECT(nf)),
                    s->held_packets);
    }
    QTAILQ_FOREACH_SAFE(p, &s->held, next, n) {
        QTAILQ_REMOVE(&s->held, p, next);
        g_free(p);
    }
    QTAILQ_REMOVE(&bennu_filters, s, link);
    s->listed = false;
}

static void filter_bennu_status_changed(NetFilterState *nf, Error **errp)
{
    FilterBennuState *s = FILTER_BENNU(nf);

#ifdef CONFIG_BENNU_PLANTS
    if (s->plant_same_epoch) {
        if (!nf->on) {
            bennu_released = MAX(bennu_released, bennu_epoch);
            filter_bennu_flush(s);
        } else {
            bennu_released = MIN(bennu_released, bennu_epoch - 1);
        }
        return;
    }
#endif
    if (nf->on) {
        /*
         * Held again for a new standby: the switch off closed the epoch
         * it released, so what is held from now on is in one nothing
         * released yet.
         */
        return;
    }
    /*
     * Unprotected: the supervisor switches the queue off only once the
     * witness named its primary sole holder (no standby left to wait
     * for).  Release and close the filling epoch; every held packet
     * leaves now, in order, and later output bypasses the filter.
     */
    bennu_released = bennu_epoch++;
    QTAILQ_FOREACH(s, &bennu_filters, link) {
        filter_bennu_flush(s);
    }
}

#ifdef CONFIG_BENNU_PLANTS
static bool filter_bennu_get_passthrough(Object *obj, Error **errp)
{
    return FILTER_BENNU(obj)->plant_passthrough;
}

static void filter_bennu_set_passthrough(Object *obj, bool value,
                                         Error **errp)
{
    FILTER_BENNU(obj)->plant_passthrough = value;
}

static bool filter_bennu_get_same_epoch(Object *obj, Error **errp)
{
    return FILTER_BENNU(obj)->plant_same_epoch;
}

static void filter_bennu_set_same_epoch(Object *obj, bool value,
                                        Error **errp)
{
    FILTER_BENNU(obj)->plant_same_epoch = value;
}
#endif

static void filter_bennu_get_max_held_bytes(Object *obj, Visitor *v,
                                            const char *name, void *opaque,
                                            Error **errp)
{
    uint64_t value = FILTER_BENNU(obj)->max_held_bytes;

    visit_type_uint64(v, name, &value, errp);
}

static void filter_bennu_set_max_held_bytes(Object *obj, Visitor *v,
                                            const char *name, void *opaque,
                                            Error **errp)
{
    uint64_t value;

    if (!visit_type_uint64(v, name, &value, errp)) {
        return;
    }
    if (!value) {
        error_setg(errp, "Property '%s.%s' requires a positive value",
                   object_get_typename(obj), name);
        return;
    }
    FILTER_BENNU(obj)->max_held_bytes = value;
}

static void filter_bennu_init(Object *obj)
{
    FILTER_BENNU(obj)->max_held_bytes = FILTER_BENNU_MAX_HELD_BYTES;
}

static void filter_bennu_class_init(ObjectClass *oc, const void *data)
{
    NetFilterClass *nfc = NETFILTER_CLASS(oc);

#ifdef CONFIG_BENNU_PLANTS
    object_class_property_add_bool(oc, "x-plant-passthrough",
                                   filter_bennu_get_passthrough,
                                   filter_bennu_set_passthrough);
    object_class_property_add_bool(oc, "x-plant-same-epoch",
                                   filter_bennu_get_same_epoch,
                                   filter_bennu_set_same_epoch);
#endif
    object_class_property_add(oc, "max-held-bytes", "uint64",
                              filter_bennu_get_max_held_bytes,
                              filter_bennu_set_max_held_bytes, NULL, NULL);
    nfc->setup = filter_bennu_setup;
    nfc->cleanup = filter_bennu_cleanup;
    nfc->receive_iov = filter_bennu_receive_iov;
    nfc->status_changed = filter_bennu_status_changed;
}

static const TypeInfo filter_bennu_info = {
    .name = TYPE_FILTER_BENNU,
    .parent = TYPE_NETFILTER,
    .class_init = filter_bennu_class_init,
    .instance_init = filter_bennu_init,
    .instance_size = sizeof(FilterBennuState),
};

static void register_types(void)
{
    type_register_static(&filter_bennu_info);
}

type_init(register_types);
