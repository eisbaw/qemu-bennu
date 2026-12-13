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
 * leave, in the order the guest sent them.  Nothing is ever dropped: a
 * packet leaves on a release or is held for good.
 *
 * The first packet held for an epoch emits X_BENNU_OUTPUT_HELD, the
 * trigger of a cut on output; x-bennu-queue reports what is held (the
 * stall watchdog's view).
 *
 * The epoch counters are global, not per filter: an epoch is a property
 * of the VM's checkpoints.  No vmstate: nothing here is guest state, and
 * the standby that loads a checkpoint has no gate.
 *
 * Attach it to the guest's netdev with queue=rx: for a netdev, rx is
 * what it receives from the guest's NIC.  Not bounded, no backpressure
 * on the guest (sent_cb is not kept).
 */

#include "qemu/osdep.h"
#include "net/filter.h"
#include "net/filter-bennu.h"
#include "qemu/iov.h"
#include "qemu/error-report.h"
#include "qemu/queue.h"
#include "qapi/error.h"
#include "qapi/qapi-commands-net.h"
#include "qapi/qapi-events-net.h"
#include "qom/object.h"

#define TYPE_FILTER_BENNU "filter-bennu"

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
    bool listed;
    /* Planted bug for tests: hold nothing. */
    bool plant_passthrough;
};

static QTAILQ_HEAD(, FilterBennuState) bennu_filters =
    QTAILQ_HEAD_INITIALIZER(bennu_filters);
/* The filling epoch; epochs start at 1. */
static uint64_t bennu_epoch = 1;
/* Every epoch at or below this may leave. */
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

    if (s->plant_passthrough) {
        return 0;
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
        /* Queued by the receiver if it cannot take it now; never dropped. */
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

BennuRelease *qmp_x_bennu_release(uint64_t epoch, bool has_plant_ahead,
                                  bool plant_ahead, Error **errp)
{
    FilterBennuState *s;
    BennuRelease *r;
    uint64_t upto = epoch;

    if (epoch >= bennu_epoch) {
        error_setg(errp, "x-bennu-release: epoch %" PRIu64 " is not closed "
                   "(the filling epoch is %" PRIu64 ")", epoch, bennu_epoch);
        return NULL;
    }
    if (has_plant_ahead && plant_ahead) {
        upto = epoch + 1;
    }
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
    if (!nf->on) {
        /* Switched off, it would let output pass that no standby holds. */
        nf->on = true;
        error_setg(errp, "filter-bennu cannot be switched off");
    }
}

static bool filter_bennu_get_passthrough(Object *obj, Error **errp)
{
    return FILTER_BENNU(obj)->plant_passthrough;
}

static void filter_bennu_set_passthrough(Object *obj, bool value,
                                         Error **errp)
{
    FILTER_BENNU(obj)->plant_passthrough = value;
}

static void filter_bennu_class_init(ObjectClass *oc, const void *data)
{
    NetFilterClass *nfc = NETFILTER_CLASS(oc);

    object_class_property_add_bool(oc, "x-plant-passthrough",
                                   filter_bennu_get_passthrough,
                                   filter_bennu_set_passthrough);
    nfc->setup = filter_bennu_setup;
    nfc->cleanup = filter_bennu_cleanup;
    nfc->receive_iov = filter_bennu_receive_iov;
    nfc->status_changed = filter_bennu_status_changed;
}

static const TypeInfo filter_bennu_info = {
    .name = TYPE_FILTER_BENNU,
    .parent = TYPE_NETFILTER,
    .class_init = filter_bennu_class_init,
    .instance_size = sizeof(FilterBennuState),
};

static void register_types(void)
{
    type_register_static(&filter_bennu_info);
}

type_init(register_types);
