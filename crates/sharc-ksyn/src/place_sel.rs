// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Placing a select (docs/design/ksyn.md 3.2): its compare in the ALU field of the
//! instruction before, then the conditional copy `IF cc Rd = PASS Rc` as an instruction of its
//! own, writing the register of the else operand, whose last read it is.

use crate::desc::Opc;
use crate::ir::{fixed_operand, read_early, Kind};
use crate::place::Src;
use crate::regs::{Hold, Read};
use crate::sched::{Attempt, Part, PartKind};

impl Attempt<'_, '_> {
    // TRLC-LINKS: REQ-TC-788
    /// Try to place select `o` with its conditional copy at `c` (its compare at `c - 1`).
    pub(crate) fn try_sel(&mut self, o: usize, c: i32) -> bool {
        let ready = self.earliest(o, true).is_some_and(|t| t <= c);
        if c < 1 || !ready || !self.sel_slots_ok(o, c) {
            return false;
        }
        let Some(srcs) = self.plan_sel_srcs(o, c) else {
            return false;
        };
        let Some(r) = self.else_reg(o, c, &srcs[3]) else {
            return false;
        };
        self.commit_sel(o, c, (&srcs, r));
        true
    }

    // TRLC-LINKS: REQ-TC-788
    /// The compare's instruction takes an ALU op and has no multiplier op (no multifunction
    /// partner), no guard rule against it, and no float multiply just before an integer
    /// compare; the copy's instruction is empty and inside no guard's flag window.
    fn sel_slots_ok(&self, o: usize, c: i32) -> bool {
        let copy = self.mrt.at(c);
        let copy_ok = copy.empty() && !(copy.no_alu || copy.no_comp);
        let fmul = |x: &Kind| matches!(x, Kind::Compute(Opc::FMul));
        let fixed = fixed_operand(&self.cx.g.ops[o].kind) && self.sel_near_fmul(c - 1, &fmul);
        self.compare_slot_ok(c - 1) && copy_ok && !fixed
    }

    // TRLC-LINKS: REQ-TC-788
    /// The instruction at `t` takes a compare: an ALU op is allowed there, and no multiplier
    /// op, call or conditional copy is (a compare has no multifunction partner).
    fn compare_slot_ok(&self, t: i32) -> bool {
        let s = self.mrt.at(t);
        let alone = [s.mul, s.call, s.cond].iter().all(Option::is_none);
        s.alu_open() && alone
    }

    // TRLC-LINKS: REQ-TC-788
    /// Whether a float multiply sits within the fixed-after-float-multiply stall distance
    /// before `t`.
    fn sel_near_fmul(&self, t: i32, f: &dyn Fn(&Kind) -> bool) -> bool {
        let fd = self
            .cx
            .m
            .clear_dist(sharc_isa::machine::Hazard::FmulToFixed);
        (1..fd).any(|d| {
            let s = self.mrt.at(t - d);
            [s.mul, s.alu]
                .into_iter()
                .flatten()
                .any(|p| f(&self.cx.g.ops[self.parts[p].op].kind))
        })
    }

    // TRLC-LINKS: REQ-TC-788
    /// The operands: the compared ones ready at `c - 1`, the chosen ones at `c` (a value
    /// read by both instructions is planned once and must reach `c`).
    fn plan_sel_srcs(&self, o: usize, c: i32) -> Option<Vec<Src>> {
        let mut out: Vec<Src> = Vec::new();
        for pos in 0..self.cx.g.ops[o].srcs.len() {
            let s = self.plan_sel_src((o, c), pos, &out)?;
            out.push(s);
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-788
    /// Operand `pos` of select `o` at `c`, after the operands `so_far`.
    fn plan_sel_src(&self, (o, c): (usize, i32), pos: usize, so_far: &[Src]) -> Option<Src> {
        let op = &self.cx.g.ops[o];
        let v = op.srcs[pos];
        match op.srcs[..pos].iter().position(|&x| x == v) {
            Some(k) => Some(so_far[k]).filter(|s| self.reaches(o, c, s)),
            None => self.plan_src((o, c - read_early(&op.kind, pos)), (v, None), so_far),
        }
    }

    // TRLC-LINKS: REQ-TC-788
    /// Whether operand `s`, planned for the compare, can still be read at `c`.
    fn reaches(&self, o: usize, c: i32, s: &Src) -> bool {
        match s {
            Src::Vi(vi) => self.ready_vi(o, c, *vi),
            Src::Load(l) => self.regs.fits(l.reg, l.t, c),
        }
    }

    // TRLC-LINKS: REQ-TC-788
    /// The register of the else operand when the select may write it: the operand is not
    /// pinned, every other use of its value is placed, and the register is free for the
    /// result once the operand's last read is at `c`.
    fn else_reg(&self, o: usize, c: i32, s: &Src) -> Option<u8> {
        let op = &self.cx.g.ops[o];
        let d = op.srcs[3];
        let occ = op.srcs.iter().filter(|&&v| v == d).count();
        if self.left[d] != occ || self.cx.d.is_pinned(d) {
            return None;
        }
        let mut regs = self.regs.clone();
        let r = match s {
            Src::Vi(vi) => {
                let r = self.vis[*vi].reg;
                let rd = Read {
                    vi: *vi,
                    t: c,
                    close: true,
                };
                regs.read(r, rd);
                r
            }
            Src::Load(l) => {
                let h = Hold {
                    vi: usize::MAX,
                    w: l.t,
                    e: c,
                    open: false,
                    cap: c,
                };
                regs.take(l.reg, h);
                l.reg
            }
        };
        let open = self.left[op.dsts[0]] > 0;
        let cap = regs.cap(r, c, open)?;
        (!open || cap >= self.min_cap(c)).then_some(r)
    }

    // TRLC-LINKS: REQ-TC-788
    /// Commit select `o` at `c` with operands `srcs` and result register `r`: the compare's
    /// reads at `c - 1`, the copy's at `c` (each value read as often as it is an operand).
    fn commit_sel(&mut self, o: usize, c: i32, (srcs, r): (&[Src], u8)) {
        let op = self.cx.g.ops[o].clone();
        let first = self.commit_srcs(c - 1, &srcs[..2]);
        let mut rest: Vec<Src> = srcs[2..].to_vec();
        for (k, r) in rest.iter_mut().enumerate() {
            let Some(j) = op.srcs[..2].iter().position(|&x| x == op.srcs[k + 2]) else {
                continue;
            };
            if matches!(srcs[j], Src::Load(l) if !l.share) {
                self.vis[first[j]].left += 1;
            }
            *r = Src::Vi(first[j]);
        }
        let second = self.commit_srcs(c, &rest);
        let Kind::Compute(Opc::Sel { float, cmp }) = op.kind else {
            return;
        };
        let (swap, _) = cmp.order(float);
        let (x, y) = if swap { (1, 0) } else { (0, 1) };
        let regs: Vec<u8> = first
            .iter()
            .chain(&second)
            .map(|&v| self.vis[v].reg)
            .collect();
        let cmp_part = Part {
            op: o,
            t: c - 1,
            kind: PartKind::Alu,
            srcs: vec![regs[x], regs[y]],
            vsrc: vec![first[x], first[y]],
            dsts: vec![],
            vdst: vec![],
        };
        let p = self.push_part(cmp_part);
        self.mrt.at_mut(c - 1).alu = Some(p);
        let vdst = self.new_results(o, c, &[r]);
        let copy = Part {
            op: o,
            t: c,
            kind: PartKind::Cond,
            srcs: vec![regs[2], regs[3]],
            vsrc: second,
            dsts: vec![r],
            vdst,
        };
        let p = self.push_part(copy);
        self.mrt.at_mut(c).cond = Some(p);
        self.time[o].push(c);
    }
}
