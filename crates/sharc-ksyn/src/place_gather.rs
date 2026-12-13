// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Placing a gather (docs/design/ksyn.md 3.2): its index moved to the gather modify register
//! `lead` instructions before the load `R = DM(M, I)`, which is the only access of its
//! instruction; the windows from transfer to load of two gathers do not overlap. A broadcast
//! through a scratch DAG register (REQ-TC-842): its word loaded to the scratch register
//! alone in one instruction, the transfer to the value's data register in the next.

use crate::ir::gather_lead;
use crate::mrt::Bus;
use crate::place::Src;
use crate::sched::{Attempt, Part, PartKind};

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-819
    /// Try to place gather (or scatter) `o` with its access at `c`.
    pub(crate) fn try_gather(&mut self, o: usize, c: i32) -> bool {
        let lead = gather_lead(&self.cx.m, &self.cx.g.ops[o].kind);
        let ready = self.earliest(o, true).is_some_and(|t| t <= c);
        if c < lead || !ready || !self.gather_slots_ok(c - lead, c) {
            return false;
        }
        let Some(src) = self.gather_index(o, (c - lead, c)) else {
            return false;
        };
        if self.cx.g.ops[o].dsts.is_empty() {
            return self.try_scatter(o, (c - lead, c), src);
        }
        let Some(r) = self.pick_dst(self.cx.g.ops[o].dsts[0], c, &[]) else {
            return false;
        };
        self.commit_gather(o, (c - lead, c), (src, r));
        true
    }

    // TRLC-LINKS: REQ-TC-850
    /// Place scatter `o`: its index `src` moved at `t`, its value (a register, or a load
    /// planned to arrive) stored `DM(M, I) = R` at `c`.
    fn try_scatter(&mut self, o: usize, (t, c): (i32, i32), src: Src) -> bool {
        let v = self.cx.g.ops[o].srcs[1];
        let Some(val) = self.plan_src((o, c), (v, None), &[src]) else {
            return false;
        };
        self.commit_index(o, t, src);
        let vsrc = self.commit_srcs(c, &[val]);
        let st = Part {
            op: o,
            t: c,
            kind: PartKind::Mem(Bus::Dm),
            srcs: vec![self.vis[vsrc[0]].reg],
            vsrc,
            dsts: vec![],
            vdst: vec![],
        };
        self.commit_access(o, (t, c), st);
        true
    }

    // TRLC-LINKS: REQ-TC-819
    /// Gather `o`'s index for the transfer at `t` (load at `c`): a value in a register, or
    /// a load planned to arrive by the transfer (an index straight from memory).
    fn gather_index(&self, o: usize, (t, c): (i32, i32)) -> Option<Src> {
        let idx = self.cx.g.ops[o].srcs[0];
        match self.plan_src((o, c), (idx, None), &[]) {
            Some(src @ Src::Vi(_)) => Some(src),
            _ => self
                .plan_src((o, t), (idx, None), &[])
                .filter(|s| matches!(s, Src::Load(_))),
        }
    }

    // TRLC-LINKS: REQ-TC-819
    /// The transfer's instruction at `t` takes a register transfer (no access, transfer, call
    /// or conditional copy), the load's at `c` an access alone, and no other gather holds
    /// the modify register from `t` to `c`.
    fn gather_slots_ok(&self, t: i32, c: i32) -> bool {
        let mv = self.mrt.at(t);
        let mv_ok = mv.mem_free() && mv.control_free();
        let ld = self.mrt.at(c);
        let ld_ok = ld.mem_free() && ld.takes_mem();
        let window = c - t < self.ii && (t..=c).all(|u| self.mrt.at(u).gather.is_none());
        [mv_ok, ld_ok, window].iter().all(|x| *x)
    }

    // TRLC-LINKS: REQ-TC-819
    /// Commit gather `o`: the index read by the transfer at `t`, the result written at `c`.
    fn commit_gather(&mut self, o: usize, (t, c): (i32, i32), (src, r): (Src, u8)) {
        self.commit_index(o, t, src);
        let vdst = self.new_results(o, c, &[r]);
        let ld = Part {
            op: o,
            t: c,
            kind: PartKind::Mem(Bus::Dm),
            srcs: vec![],
            vsrc: vec![],
            dsts: vec![r],
            vdst,
        };
        self.commit_access(o, (t, c), ld);
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// The transfer of gather (scatter) `o`'s index `src` to the modify register at `t`.
    fn commit_index(&mut self, o: usize, t: i32, src: Src) {
        let vsrc = self.commit_srcs(t, &[src]);
        let mv = Part {
            op: o,
            t,
            kind: PartKind::Move,
            srcs: vec![self.vis[vsrc[0]].reg],
            vsrc,
            dsts: vec![],
            vdst: vec![],
        };
        let p = self.push_part(mv);
        self.mrt.at_mut(t).mv = Some(p);
    }

    // TRLC-LINKS: REQ-TC-819, REQ-TC-850
    /// The access part of gather (scatter) `o` at `c`, alone in its instruction, the modify
    /// register held from `t`.
    fn commit_access(&mut self, o: usize, (t, c): (i32, i32), part: Part) {
        let p = self.push_part(part);
        let s = self.mrt.at_mut(c);
        s.dm = Some(p);
        s.solo_mem = true;
        for u in t..=c {
            self.mrt.at_mut(u).gather = Some(p);
        }
        self.time[o].push(c);
    }

    // TRLC-LINKS: REQ-TC-842
    /// The load's instruction at `c - 1` takes an access alone, the transfer's at `c` a
    /// register transfer (no access, transfer, call or conditional copy).
    fn via_slots_ok(&self, c: i32) -> bool {
        let (ld, mv) = (self.mrt.at(c - 1), self.mrt.at(c));
        let ld_ok = ld.mem_free() && ld.takes_mem();
        ld_ok && mv.mem_free() && mv.control_free()
    }

    // TRLC-LINKS: REQ-TC-842
    /// Try to place broadcast `o` through the scratch DAG register with its transfer at `c`
    /// (the load at `c - 1`, the only access of its instruction; the transfer takes the
    /// memory slots of its own).
    pub(crate) fn try_via(&mut self, o: usize, c: i32) -> bool {
        let ready = self.earliest(o, true).is_some_and(|t| t < c);
        if c < 1 || !ready || c > self.latest(o) {
            return false;
        }
        if !self.via_slots_ok(c) {
            return false;
        }
        let Some(bus) = self
            .load_buses(o)
            .into_iter()
            .find(|b| self.mrt.bus_free(c - 1, *b))
        else {
            return false;
        };
        let Some(r) = self.pick_dst(self.cx.g.ops[o].dsts[0], c, &[]) else {
            return false;
        };
        let ld = Part {
            op: o,
            t: c - 1,
            kind: PartKind::Mem(bus),
            srcs: vec![],
            vsrc: vec![],
            dsts: vec![],
            vdst: vec![],
        };
        let p = self.push_part(ld);
        self.mrt.put_bus(c - 1, bus, p);
        self.mrt.at_mut(c - 1).solo_mem = true;
        self.book_access(o, c - 1);
        self.fix_region_bus(o, bus);
        let vdst = self.new_results(o, c, &[r]);
        let mv = Part {
            op: o,
            t: c,
            kind: PartKind::Move,
            srcs: vec![],
            vsrc: vec![],
            dsts: vec![r],
            vdst,
        };
        let p = self.push_part(mv);
        self.mrt.at_mut(c).mv = Some(p);
        self.time[o].push(c);
        true
    }
}
