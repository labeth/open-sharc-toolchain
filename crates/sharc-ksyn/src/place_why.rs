// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Why an op could not be placed: the limit that blocked it at most of the times it was
//! allowed, in words (the search tallies these per II and names them when it declines).

use crate::ir::Unit;
use crate::sched::Attempt;

/// The checks [`Attempt::block_at`] reports, in the order it applies them.
const CAUSES: [&str; 8] = [
    "a guard or a select's copy holds the instruction",
    "compute field taken",
    "data bus slot taken",
    "an operand's load finds no free bus slot",
    "no register for an operand's load",
    "multifunction register groups",
    "stall hazard (fixed after float multiply, fresh multiplier operands)",
    "no register for the result",
];

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-840
    /// The cause that blocked op `o` most often over `[lo, hi]`, and the op's text.
    pub(crate) fn cause(&self, o: usize, (lo, hi): (i32, i32)) -> (String, String) {
        let mut n = [0u32; CAUSES.len()];
        for c in lo.max(0)..=hi {
            if let Some(k) = self.block_at(o, c) {
                n[k] += 1;
            }
        }
        let k = (0..n.len())
            .max_by_key(|&k| (n[k], usize::MAX - k))
            .unwrap_or(0);
        let what = match n[k] {
            0 => "its deadline came first (the iteration's latency)",
            _ => CAUSES[k],
        };
        (
            format!("{what} ({:?} op)", self.cx.unit(o)),
            self.op_text(o),
        )
    }

    // TRLC-LINKS: REQ-TC-840
    /// The first check that keeps op `o` from time `c` (an index into [`CAUSES`]).
    fn block_at(&self, o: usize, c: i32) -> Option<usize> {
        if let Some(k) = self.slot_block(o, c) {
            return Some(k);
        }
        let Some(srcs) = self.plan_srcs(o, c, false) else {
            return Some(self.operand_block(o, c));
        };
        let checks = [
            (5, self.groups_ok(o, c, &srcs)),
            (6, self.hazards_ok(o, c, &srcs)),
        ];
        Some(checks.iter().find(|x| !x.1).map_or(7, |x| x.0))
    }

    // TRLC-LINKS: REQ-TC-840
    /// Whether the instruction at `c` has no room for op `o`'s unit or bus (an index into
    /// [`CAUSES`]).
    fn slot_block(&self, o: usize, c: i32) -> Option<usize> {
        let s = self.mrt.at(c);
        let mem = matches!(self.cx.unit(o), Unit::Mem | Unit::Gather | Unit::Via);
        let checks = [
            (0, s.call.is_some() || s.cond.is_some()),
            (1, !mem && !self.compute_free_for(o, c)),
            (2, mem && !s.mem_free() && self.no_bus(o, c)),
        ];
        checks.iter().find(|x| x.1).map(|x| x.0)
    }

    // TRLC-LINKS: REQ-TC-840
    /// Whether no bus memory op `o` may use is free at `c`.
    fn no_bus(&self, o: usize, c: i32) -> bool {
        self.load_buses(o).iter().all(|b| !self.mrt.bus_free(c, *b))
    }

    // TRLC-LINKS: REQ-TC-840
    /// Why op `o`'s operands cannot be planned at `c`: a load without a bus slot, else
    /// without a register.
    fn operand_block(&self, o: usize, c: i32) -> usize {
        let no_slot = self.cx.g.ops[o].srcs.iter().any(|&v| {
            self.live[v].is_none()
                && self.cx.g.prod[v].is_some_and(|l| {
                    let lo = self.earliest(l, false).unwrap_or(0).max(c - self.k.reach);
                    let hi = (c - self.cx.m.load_lat()).min(self.latest(l));
                    !(lo.max(0)..=hi)
                        .any(|t| self.load_buses(l).iter().any(|b| self.mrt.bus_free(t, *b)))
                })
        });
        if no_slot {
            3
        } else {
            4
        }
    }

    // TRLC-LINKS: REQ-TC-840
    /// Op `o` as its description statement's values: `dsts = op srcs`.
    pub(crate) fn op_text(&self, o: usize) -> String {
        let op = &self.cx.g.ops[o];
        let name = |v: &usize| self.cx.d.vals[*v].clone();
        let d: Vec<String> = op.dsts.iter().map(name).collect();
        let s: Vec<String> = op.srcs.iter().map(name).collect();
        format!("op {o} [{} <- {}]", d.join(","), s.join(","))
    }

    // TRLC-LINKS: REQ-TC-840
    fn compute_free_for(&self, o: usize, c: i32) -> bool {
        match self.cx.unit(o) {
            Unit::Sel => self.mrt.at(c).alu_open(),
            _ => self.compute_slot_ok(o, c),
        }
    }
}
