// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Placing stores and the guard call.

use crate::ir::Kind;
use crate::place::Src;
use crate::sched::{Attempt, Part, PartKind};
use sharc_isa::machine::Hazard;

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-781
    /// Store op `o` at `c` on the first free bus its region allows.
    pub(crate) fn try_store(&mut self, o: usize, c: i32) -> bool {
        if self.earliest(o, true).is_none_or(|t| t > c) {
            return false;
        }
        if matches!(self.cx.g.ops[o].kind, Kind::Store { lane: Some(_), .. }) {
            return self.try_lane_store(o, c);
        }
        let solo = matches!(
            self.cx.g.ops[o].kind,
            Kind::Store { swap: true, .. } | Kind::Store { junk_y: true, .. }
        );
        let alone = solo || self.k.lone || self.must_be_alone(o);
        if alone && !self.mrt.at(c).mem_free() {
            return false;
        }
        let Some(bus) = self
            .load_buses(o)
            .into_iter()
            .find(|b| self.mrt.bus_free(c, *b))
        else {
            return false;
        };
        let Some(srcs) = self.plan_srcs(o, c, false) else {
            return false;
        };
        let p = self.push_use((o, c), PartKind::Mem(bus), &srcs);
        self.mrt.put_bus(c, bus, p);
        self.mrt.at_mut(c).solo_mem = solo;
        self.book_access(o, c);
        self.fix_region_bus(o, bus);
        self.time[o].push(c);
        true
    }

    // TRLC-LINKS: REQ-TC-781
    /// The guard call at `c`: an instruction of its own, no compute in the one before it,
    /// no ALU op between its flag and it, every operand in a register.
    pub(crate) fn try_guard(&mut self, o: usize, c: i32) -> bool {
        let quiet = self.cx.m.clear_dist(Hazard::CondBranchAfterCompute) > 1;
        if !self.guard_slot_ok(o, c, quiet) {
            return false;
        }
        let Some(srcs) = self.plan_srcs(o, c, false) else {
            return false;
        };
        let Some(Src::Vi(v)) = srcs.first() else {
            return false;
        };
        let flag_t = self.vis[*v].w;
        if (flag_t + 1..c).any(|t| !self.mrt.at(t).alu_free()) {
            return false;
        }
        let p = self.push_use((o, c), PartKind::Call, &srcs);
        self.mrt.at_mut(c).call = Some(p);
        self.mrt.at_mut(c - 1).no_comp = quiet;
        (flag_t + 1..c).for_each(|t| self.mrt.at_mut(t).no_alu = true);
        self.time[o].push(c);
        true
    }

    // TRLC-LINKS: REQ-TC-781
    /// Whether the guard op `o` may take the instruction at `c`: ready (its operand loads
    /// placed with it, as other ops' are), the instruction empty
    /// and, where the machine stalls a conditional call after a compute (`quiet`), no compute
    /// in the instruction before; a guard call not among the loop's last instructions
    /// ([`crate::model::Model::call_tail`]).
    fn guard_slot_ok(&self, o: usize, c: i32, quiet: bool) -> bool {
        let ready = self.earliest(o, true).is_some_and(|t| t <= c);
        let calm = !quiet || self.mrt.at(c - 1).compute_free();
        let free = !self.call_in_tail(c) && self.mrt.at(c).empty();
        ready && calm && free
    }

    // TRLC-LINKS: REQ-TC-859, REQ-TC-939, REQ-TC-978
    /// A guard at `c` would be among the loop's last instructions: a call guard's call
    /// returns with RTS, and an exit or tracked guard leaves the loop by a CALL (a
    /// counted loop's fire code) or a JUMP, which the assembler refuses there in compiler
    /// output all the same (PGR 4-55, PRM 4-41).
    fn call_in_tail(&self, c: i32) -> bool {
        self.mrt.in_tail(c, self.cx.m.call_tail())
    }

    // TRLC-LINKS: REQ-TC-781
    /// Commit the sources of op `o` at `c` and add its result-less part of `kind`.
    // TRLC-LINKS: REQ-TC-821
    /// Lane store `o` at `c`: the lane's value moved to the scratch DAG register at `c - 1`
    /// (a register transfer: no access in that instruction), the store of the scratch
    /// register at `c` (a one-word access in SIMD, alone in its instruction).
    fn try_lane_store(&mut self, o: usize, c: i32) -> bool {
        let (mv, st) = (self.mrt.at(c - 1), self.mrt.at(c));
        let mv_ok = mv.mem_free() && mv.control_free() && c >= 1;
        if !mv_ok || !st.mem_free() || !st.takes_mem() {
            return false;
        }
        let Some(bus) = self
            .load_buses(o)
            .into_iter()
            .find(|b| self.mrt.bus_free(c, *b))
        else {
            return false;
        };
        let Some(srcs) = self.plan_srcs(o, c - 1, false) else {
            return false;
        };
        let p = self.push_use((o, c - 1), PartKind::Move, &srcs);
        self.mrt.at_mut(c - 1).mv = Some(p);
        let p = self.push_use((o, c), PartKind::Mem(bus), &[]);
        self.mrt.put_bus(c, bus, p);
        self.mrt.at_mut(c).solo_mem = true;
        self.fix_region_bus(o, bus);
        self.time[o].push(c);
        true
    }

    // TRLC-LINKS: REQ-TC-781
    fn push_use(&mut self, (o, c): (usize, i32), kind: PartKind, srcs: &[Src]) -> usize {
        let vsrc = self.commit_srcs(c, srcs);
        self.push_part(Part {
            op: o,
            t: c,
            kind,
            srcs: vsrc.iter().map(|v| self.vis[*v].reg).collect(),
            vsrc,
            dsts: vec![],
            vdst: vec![],
        })
    }
}
