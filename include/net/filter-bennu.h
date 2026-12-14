/*
 * SPDX-License-Identifier: GPL-2.0-or-later
 *
 * filter-bennu: the output gate of a continuously checkpointing primary.
 */

#ifndef QEMU_NET_FILTER_BENNU_H
#define QEMU_NET_FILTER_BENNU_H

/*
 * Close the filling epoch at a checkpoint cut (the VM is stopped): later
 * packets are tagged with the next epoch.  Returns whether any
 * filter-bennu exists, and the closed epoch in @closed.
 */
bool filter_bennu_cut(uint64_t *closed);

/*
 * The held packets of the filling epoch (the one the next
 * filter_bennu_cut closes), in the order the guest sent them, each as a
 * u32 little-endian length and a plain Ethernet frame (no vnet header,
 * checksums filled in).  Read at the cut, while the VM is stopped, so
 * the epoch has every packet it will ever have.  A promoted standby
 * re-emits them, in case the old primary died before releasing them.
 */
GByteArray *filter_bennu_filling_frames(void);

#endif
