// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Bus room for extra loads: a value loaded again (a reload, or one load per use) takes a
//! bus slot beyond its statement's, so it may only take one the accesses still to place do
//! not need (a kernel near its bus bound keeps every loaded value in its register).

use crate::ir::Kind;
use crate::mrt::Bus;
use crate::sched::Attempt;

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether one more access of load `l` leaves a bus slot for every access not placed yet,
    /// and a margin of a quarter of them (their times are not free).
    pub(crate) fn spare_access(&self, l: usize) -> bool {
        if !self.k.robust {
            return true;
        }
        let free = self.free_bus_slots();
        let (owed, either) = self.owed_accesses();
        let room = [free[0] - owed[0], free[1] - owed[1]];
        let margin = (owed[0] + owed[1] + either) / 4;
        let fits = self.load_buses(l).iter().any(|&b| room[bus_ix(b)] > margin);
        fits && room[0] + room[1] - either > margin
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Free DM and PM slots of instructions that may take an access.
    fn free_bus_slots(&self) -> [i32; 2] {
        let mut free = [0i32; 2];
        for s in self.mrt.slots.iter().filter(|s| s.takes_mem()) {
            free[0] += i32::from(s.dm.is_none());
            free[1] += i32::from(s.pm.is_none());
        }
        free
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Loads and stores not placed yet: per bus their region keeps, and those on either.
    fn owed_accesses(&self) -> ([i32; 2], i32) {
        let mut owed = [0i32; 2];
        let mut either = 0;
        for (o, op) in self.cx.g.ops.iter().enumerate() {
            let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = op.kind else {
                continue;
            };
            if !self.time[o].is_empty() {
                continue;
            }
            match self.region_bus[self.cx.d.objs[obj].region] {
                Some(b) => owed[bus_ix(b)] += 1,
                None => either += 1,
            }
        }
        (owed, either)
    }
}

// TRLC-LINKS: REQ-TC-781
fn bus_ix(b: Bus) -> usize {
    crate::layout::bus_ix(b)
}

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether memory op `o` addresses a place at producer-given offsets (a stream, a fixed
    /// region or a ring), whose words the engine cannot order into one post-modify walk.
    fn offset_place(&self, o: usize) -> bool {
        use crate::desc::RegionKind;
        let (Kind::Load { obj, .. } | Kind::Store { obj, .. }) = self.cx.g.ops[o].kind else {
            return false;
        };
        let r = self.cx.d.objs[obj].region;
        !matches!(
            self.cx.d.regions[r].kind,
            RegionKind::Table | RegionKind::Record | RegionKind::Scratch
        )
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Whether memory op `o` must be alone in its instruction ([`crate::sched::Knobs::pairs`]
    /// spent).
    pub(crate) fn must_be_alone(&self, o: usize) -> bool {
        self.pairs_left <= 0 && self.offset_place(o)
    }

    // TRLC-LINKS: REQ-TC-781, REQ-TC-840
    /// Book an access of op `o` placed at `t`: alone when the pairs are spent (no access may
    /// join it), else one pair fewer.
    pub(crate) fn book_access(&mut self, o: usize, t: i32) {
        if !self.offset_place(o) || self.pairs_left == i32::MAX {
            return;
        }
        if self.pairs_left <= 0 {
            self.mrt.at_mut(t).solo_mem = true;
        } else {
            self.pairs_left -= 1;
        }
    }
}
