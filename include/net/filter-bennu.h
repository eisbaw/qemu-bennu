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

#endif
