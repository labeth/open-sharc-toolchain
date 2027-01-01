// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Instruction selection for block terminators, hardware loop headers/latches, circular-buffer
//! rings in index registers, edge stubs, and parallel edge moves.

use super::hwloop::HwLoop;
use super::{Sel, VR};
use crate::legalize::Unsupported;
use crate::mir::{Cc, Class, Comp, Op1, Op2, Reg, MI};
use sir::{Inst, Opcode, Term, Type, Value};

// TRLC-LINKS: REQ-TC-053
fn loop_count_positive(c0: i64, n: i64, unsigned: bool) -> bool {
    if unsigned {
        (c0 as u32) < (n as u32)
    } else {
        (c0 as i32) < (n as i32)
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-426
    /// Whether hardware loop `l` (header `h`) stays unpipelined: it accesses volatile memory,
    /// or it is a ring's fallback, which runs only when the ring's entry test fails (pipelining
    /// it would cost code, and callee-saved registers on every call; ADR-TC-RING-COLD).
    fn not_pipelined(&self, h: u32, l: &HwLoop) -> bool {
        let vol = l
            .body
            .iter()
            .any(|b| self.f.blocks[*b as usize].insts.iter().any(|i| i.flags.vol));
        vol || sir::guard::under_fallback(self.f, h as usize, sir::guard::GuardKind::Ring)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053
    /// Selects the terminator of the current block, including hardware loop headers and latches.
    pub(super) fn term(&mut self, t: &Term) -> Result<(), Unsupported> {
        if let Some(l) = self.loops.get(&self.cur_block).cloned() {
            self.term_hw_loop_header(&l, t);
            return Ok(());
        }
        if let (Some(end), Term::Br(tg)) = (self.latch_end.get(&self.cur_block).copied(), t) {
            self.term_hw_loop_latch(end, tg);
            return Ok(());
        }
        self.plain_term(t)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-1612
    /// A terminator that is no part of a hardware loop; an open block has no code.
    fn plain_term(&mut self, t: &Term) -> Result<(), Unsupported> {
        match t {
            Term::Br(tg) => self.term_br(tg),
            Term::CondBr(c, a, b) => self.term_cond_br(*c, a, b),
            Term::Switch(v, d, cases) => self.term_switch(*v, d, cases),
            Term::Ret(v) => self.term_ret(*v),
            Term::Unreachable => self.term_unreachable(),
            Term::Open => {
                return Err(Unsupported(format!(
                    "{}: internal error: bb{} has no terminator",
                    self.f.name, self.cur_block
                )))
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-426
    /// Header of a hardware loop: test once, then `LCNTR = n - i, DO end UNTIL LCE`.
    fn term_hw_loop_header(&mut self, l: &HwLoop, t: &Term) {
        let c = match t {
            Term::CondBr(c, ..) => *c,
            _ => unreachable!(),
        };
        let (cond, a, b) = self
            .deferred
            .get(&c)
            .copied()
            .expect("loop compare is deferred");
        let h = self.cur_block;
        let known = self.known_loop_count(h, l);
        // Rings start before the trip-count test, whose zero-trip exit ends them.
        let clr = self.ring_start(h, l.latch);
        let cnt = match known {
            Some(k) => self.li(k),
            None if self.zero_start_loop(h, l) => self.emit_zero_start_count(h, l, clr),
            None => {
                let cc = self.compare(cond, a, b);
                let xl = clr.unwrap_or(self.labels[l.exit as usize]);
                self.emit(MI::Jump(Some(cc.invert()), xl, false));
                self.emit_loop_distance(h, l)
            }
        };
        let end = self.mf.new_label();
        if self.not_pipelined(h, l) {
            self.mf.no_pipeline.insert(end);
        } else {
            self.keep_loop_promises(c, end);
        }
        self.emit(MI::Do(cnt, end));
        self.latch_end.insert(l.latch, end);
    }

    // TRLC-LINKS: REQ-TC-053
    /// The trip count `n - i` of a loop whose entry test has succeeded.
    fn emit_loop_distance(&mut self, h: u32, l: &HwLoop) -> Reg {
        if let Some(step) = self.relative_loop_count(h, l) {
            return self.li(step);
        }
        let (ir, nr) = (self.as_r(l.i), self.as_r(l.n));
        self.op2(Op2::Sub, nr, ir)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-426
    /// Hands what the header's test `c` promises about the iterations on to the loop's end label.
    fn keep_loop_promises(&mut self, c: Value, end: u32) {
        let header = &self.f.blocks[self.cur_block as usize];
        let Some(test) = header.insts.iter().find(|i| i.result == Some(c)) else {
            return;
        };
        if test.flags.vector_for {
            self.mf.vector_for.insert(end);
        }
        if test.flags.streams {
            self.mf.streams.insert(end);
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// `i = start; i < start + step` runs exactly `step` times after the
    /// entry test succeeds. An unsigned wrap still takes the zero-trip exit.
    fn relative_loop_count(&self, h: u32, l: &HwLoop) -> Option<u32> {
        if !l.unsigned || !crate::target::five_stage() {
            return None;
        }
        let &(b, k) = self.defs.get(&l.n)?;
        let add = &self.f.blocks[b as usize].insts[k];
        if add.op != Opcode::Add {
            return None;
        }
        let step = u16::try_from(self.const_of(add.args[1])?).ok()?;
        let pred = self.single_pred(h, Some(l.latch))?;
        let pos = self.f.blocks[h as usize]
            .params
            .iter()
            .position(|p| *p == l.i)?;
        let edges = self.f.blocks[pred as usize].term.targets();
        (step != 0
            && edges
                .iter()
                .filter(|t| t.block.0 == h)
                .all(|t| t.args[pos] == add.args[0]))
        .then_some(u32::from(step))
    }

    // TRLC-LINKS: REQ-TC-621
    /// Emits the optional zero-trip check for a loop starting at `0`, skipping the check when
    /// a dominating unsigned range guard already proves `1 <= n <= 0x7FFF_FFFE`.
    fn emit_zero_start_count(&mut self, h: u32, l: &HwLoop, clr: Option<u32>) -> Reg {
        let nr = self.as_r(l.n);
        if !self.known_positive_bound(h, l.latch, l.n) {
            let t = self.r();
            self.comp(Comp::Op1(Op1::Pass, t, nr));
            let xl = clr.unwrap_or(self.labels[l.exit as usize]);
            let skip = if l.unsigned { Cc::Eq } else { Cc::Le };
            self.emit(MI::Jump(Some(skip), xl, false));
        }
        nr
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether every entry edge of hardware loop `h` initializes counter `l.i` to constant `0`.
    fn zero_start_loop(&self, h: u32, l: &HwLoop) -> bool {
        let Some(ipos) = self.f.blocks[h as usize]
            .params
            .iter()
            .position(|p| *p == l.i)
        else {
            return false;
        };
        let starts = self.loop_entry_starts(h, l.latch, ipos);
        !starts.is_empty() && starts.iter().all(|s| *s == Some(0))
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether every non-latch path into `h` passes a true branch `ult(sub(n, 1), K)` with
    /// `1 <= K <= 0x7FFF_FFFE`, proving `1 <= n <= K` (both signed and unsigned).
    fn known_positive_bound(&self, h: u32, latch: u32, n: Value) -> bool {
        let mut cur = h;
        let mut skip_latch = Some(latch);
        for _ in 0..16 {
            let Some(pred) = self.single_pred(cur, skip_latch.take()) else {
                return false;
            };
            if self.edge_proves_positive(pred, cur, n) {
                return true;
            }
            cur = pred;
        }
        false
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether the conditional edge `pred -> cur` proves `1 <= n <= 0x7FFF_FFFE`.
    fn edge_proves_positive(&self, pred: u32, cur: u32, n: Value) -> bool {
        let Term::CondBr(c, then_tg, else_tg) = &self.f.blocks[pred as usize].term else {
            return false;
        };
        let want = match (then_tg.block.0 == cur, else_tg.block.0 == cur) {
            (true, false) => sir::Cond::Lt,
            (false, true) => sir::Cond::Ge,
            _ => return false,
        };
        self.is_positive_range_guard(*c, want, n)
    }

    // TRLC-LINKS: REQ-TC-621
    /// The unique predecessor block of `b` (excluding `ignore` when given), if there is one.
    fn single_pred(&self, b: u32, ignore: Option<u32>) -> Option<u32> {
        let mut preds = self
            .f
            .blocks
            .iter()
            .enumerate()
            .map(|(i, blk)| (i as u32, blk))
            .filter(|(id, blk)| {
                Some(*id) != ignore && blk.term.targets().iter().any(|t| t.block.0 == b)
            })
            .map(|(id, _)| id);
        let first = preds.next()?;
        preds.next().is_none().then_some(first)
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether `c` is `cmp.<want> (sub(u32(n), 1), K)` on `Type::U32` with `1 <= K <= 0x7FFF_FFFE`.
    fn is_positive_range_guard(&self, c: Value, want: sir::Cond, n: Value) -> bool {
        let Some((lhs, rhs)) = self.u32_cmp_args(c, want) else {
            return false;
        };
        let lim_ok = self
            .const_of(rhs)
            .is_some_and(|k| (1..=0x7FFF_FFFE).contains(&k));
        lim_ok && self.is_sub_one_of(lhs, n)
    }

    // TRLC-LINKS: REQ-TC-621
    /// Operands `(lhs, rhs)` of `cmp.<want> lhs, rhs` on `Type::U32`.
    fn u32_cmp_args(&self, c: Value, want: sir::Cond) -> Option<(Value, Value)> {
        let (cb, ck) = self.defs.get(&c).copied()?;
        let ci = &self.f.blocks[cb as usize].insts[ck];
        let matched = ci.op == Opcode::Cmp && matches!(ci.imm, sir::Imm::Cond(k) if k == want);
        (matched && self.ty(ci.args[0]) == Type::U32).then(|| (ci.args[0], ci.args[1]))
    }

    // TRLC-LINKS: REQ-TC-621
    /// Whether `lhs` is `sub(n, 1)` or `sub(conv(n), 1)` for 32-bit integer `n`.
    fn is_sub_one_of(&self, lhs: Value, n: Value) -> bool {
        if !matches!(self.ty(n), Type::I32 | Type::U32) {
            return false;
        }
        let Some((sb, sk)) = self.defs.get(&lhs).copied() else {
            return false;
        };
        let si = &self.f.blocks[sb as usize].insts[sk];
        if si.op != Opcode::Sub || self.const_of(si.args[1]) != Some(1) {
            return false;
        }
        self.same_or_conv(si.args[0], n)
    }

    // TRLC-LINKS: REQ-TC-621
    fn same_or_conv(&self, base: Value, n: Value) -> bool {
        if base == n {
            return true;
        }
        let Some((vb, vk)) = self.defs.get(&base).copied() else {
            return false;
        };
        let vi = &self.f.blocks[vb as usize].insts[vk];
        vi.op == Opcode::Conv && vi.args[0] == n
    }

    // TRLC-LINKS: REQ-TC-053
    /// A constant start on every entry edge and a constant bound above it: the test is known to
    /// pass and the count is a constant.
    pub(super) fn known_loop_count(&self, h: u32, l: &HwLoop) -> Option<u32> {
        let ipos = self.f.blocks[h as usize]
            .params
            .iter()
            .position(|p| *p == l.i)?;
        let starts = self.loop_entry_starts(h, l.latch, ipos);
        let c0 = (*starts.first()?)?;
        let n = self.const_of(l.n)?;
        if !starts.iter().all(|s| *s == Some(c0)) || !loop_count_positive(c0, n, l.unsigned) {
            return None;
        }
        Some((n as u32).wrapping_sub(c0 as u32))
    }

    // TRLC-LINKS: REQ-TC-053
    fn loop_entry_starts(&self, h: u32, latch: u32, ipos: usize) -> Vec<Option<i64>> {
        self.f
            .blocks
            .iter()
            .enumerate()
            .filter(|(b, _)| *b as u32 != latch)
            .flat_map(|(_, blk)| {
                blk.term
                    .targets()
                    .iter()
                    .filter(|t| t.block.0 == h)
                    .map(|t| self.const_of(t.args[ipos]))
                    .collect::<Vec<_>>()
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-053
    /// Latch: parameter moves, end of the DO body; on loop exit continue at the exit.
    fn term_hw_loop_latch(&mut self, end: u32, tg: &sir::Target) {
        self.edge_moves(tg);
        self.emit(MI::LoopEnd(end));
        let h = tg.block.0;
        let x = self.loops[&h].exit;
        let xl = self.labels[x as usize];
        self.ring_exit(self.cur_block);
        self.emit(MI::Jump(None, xl, false));
    }

    // TRLC-LINKS: REQ-TC-052
    fn term_br(&mut self, tg: &sir::Target) {
        self.edge_moves(tg);
        let l = self.labels[tg.block.0 as usize];
        self.emit(MI::Jump(None, l, false));
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-984
    fn term_cond_br(&mut self, c: Value, a: &sir::Target, b: &sir::Target) {
        let cc = self.branch_test(c);
        let la = self.stub(a);
        self.emit(MI::Jump(Some(cc), la, false));
        self.edge_moves(b);
        let lb = self.labels[b.block.0 as usize];
        self.emit(MI::Jump(None, lb, false));
        if !self.f.attrs.cold_out_of_line {
            self.flush_stubs();
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn term_switch(&mut self, v: Value, d: &sir::Target, cases: &[(i64, sir::Target)]) {
        let x = self.as_r(v);
        let order = self.case_order(cases);
        let mut prev = None;
        for (i, &(k, tg)) in order.iter().enumerate() {
            let key = *k as u32;
            let next = order
                .get(i + 1)
                .is_some_and(|(n, _)| *n as u32 == key.wrapping_add(1));
            let by_distance = prev.is_some() || next || key <= 1;
            if self.f.attrs.opt_size && by_distance {
                let diff = self.case_distance(x, key, prev);
                prev = next.then_some(diff);
            } else {
                let kr = self.li(key);
                self.comp(Comp::Comp(x, kr));
            }
            let l = self.stub(tg);
            self.emit(MI::Jump(Some(Cc::Eq), l, false));
        }
        self.edge_moves(d);
        let l = self.labels[d.block.0 as usize];
        self.emit(MI::Jump(None, l, false));
        self.flush_stubs();
    }

    // TRLC-LINKS: REQ-TC-052
    /// The order in which a switch tests its cases. The size level sorts them into runs of
    /// adjacent keys and keeps the last case last: it can fall through after branch inversion.
    fn case_order<'t>(&self, cases: &'t [(i64, sir::Target)]) -> Vec<&'t (i64, sir::Target)> {
        let mut order: Vec<_> = cases.iter().collect();
        if let Some(&(last, _)) = cases.last().filter(|_| self.f.attrs.opt_size) {
            let first = (last as u32).wrapping_add(1);
            order.sort_by_key(|(k, _)| (*k as u32).wrapping_sub(first));
        }
        order
    }

    // TRLC-LINKS: REQ-TC-052
    /// Sets EQ when `x` is `key` and returns `x - key` (mod 2^32). In a run of adjacent keys
    /// `prev` is the distance of the key before: DEC then needs no other constant. A run starts
    /// afresh at each gap so isolated keys need no extra live register.
    fn case_distance(&mut self, x: Reg, key: u32, prev: Option<Reg>) -> Reg {
        match (prev, key) {
            (Some(r), _) => self.op1(Op1::Dec, r),
            (None, 0) => self.op1(Op1::Pass, x),
            (None, 1) => self.op1(Op1::Dec, x),
            _ => {
                let kr = self.li(key);
                self.op2(Op2::Sub, x, kr)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn term_ret(&mut self, v: Option<Value>) {
        let mut used = Vec::new();
        if let Some(v) = v {
            self.emit_ret_value(v, &mut used);
        }
        if self.f.attrs.fast_interrupt {
            used.extend([Reg::I(4), Reg::I(5)]);
        }
        self.emit(MI::Use(used));
        self.emit(MI::Ret);
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_ret_value(&mut self, v: Value, used: &mut Vec<Reg>) {
        if self.ty(v) == Type::Acc {
            let acc = self.one(v);
            let t = self.r();
            self.emit(MI::MrCopy(Reg::Mr(false), acc, t));
            used.push(Reg::Mr(false));
            return;
        }
        for (k, r) in self.vr(v).regs().iter().enumerate() {
            self.emit(MI::Mov(None, Reg::R(k as u8), *r));
            used.push(Reg::R(k as u8));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Halt here rather than run into the next function.
    fn term_unreachable(&mut self) {
        let l = self.mf.new_label();
        self.emit(MI::Label(l));
        self.emit(MI::Idle);
        self.emit(MI::Jump(None, l, false));
    }

    // TRLC-LINKS: REQ-TC-053
    /// The rings of the loop with header `h` and latch `latch` start: each in a new index
    /// register set up by `CircSet` from the entering value's three data registers. Returns
    /// the label where they end (`ring_exit`), if the loop has any.
    fn ring_start(&mut self, h: u32, latch: u32) -> Option<u32> {
        let rings = self.rings.get(&h)?.clone();
        let mut regs = Vec::new();
        for r in rings {
            let VR::Three(p, b, l) = self.vr(r.param) else {
                continue;
            };
            let v = self.mf.vreg(if r.pm { Class::I2 } else { Class::I1 });
            self.emit(MI::CircSet(v, b, p, l));
            if let Reg::V(n) = v {
                self.mf.circ.insert(n);
            }
            self.set(r.param, VR::One(v));
            let m = match r.step {
                crate::circ::RingStep::Var(s) => Some(self.step_reg(s, r.pm)),
                crate::circ::RingStep::Const(_) => None,
            };
            self.ring_reg.insert(r.param, (v, r, m));
            regs.push(v);
        }
        let clr = self.mf.new_label();
        self.ring_clr.insert(latch, (clr, regs));
        Some(clr)
    }

    // TRLC-LINKS: REQ-TC-053
    /// After the DO loop of `latch` (the pipeliner wants a jump right after its end): the
    /// label of its zero-trip exit, where the rings end (`CircClr`).
    fn ring_exit(&mut self, latch: u32) {
        let Some((clr, regs)) = self.ring_clr.remove(&latch) else {
            return;
        };
        self.emit(MI::Jump(None, clr, false));
        self.emit(MI::Label(clr));
        // Test switch `circ_no_clr`: the lengths stay set (loopcheck::check_abi rule 4).
        if crate::hooks::inject::on("circ_no_clr") {
            return;
        }
        for v in regs {
            self.emit(MI::CircClr(v));
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// A use of a ring (crate::circ): `circ.ptr` is the index register itself where it is
    /// only an address, else a copy (a linear pointer: MODIFY of the index would wrap); the
    /// latch's `circ.add` is `MODIFY(v, step)`, folded into an access later.
    pub(super) fn ring_inst(&mut self, i: &Inst) -> bool {
        let (Some(a), Some(res)) = (i.args.first(), i.result) else {
            return false;
        };
        if let Some(t) = self.ring_tap.get(a).copied() {
            // A tap's index register has L = 0: a plain pointer for any use.
            self.set(res, VR::One(t));
            return true;
        }
        let Some((v, ring, m)) = self.ring_reg.get(a).cloned() else {
            return false;
        };
        match i.op {
            Opcode::CircPtr if ring.addr_only.contains(&res) => self.set(res, VR::One(v)),
            Opcode::CircPtr => {
                let d = self.new_vr(self.ty(res)).regs()[0];
                self.emit(MI::Mov(None, d, v));
                self.set(res, VR::One(d));
            }
            Opcode::CircAdd if res == ring.next => self.ring_step((v, m), &ring, res),
            Opcode::CircAdd => self.ring_offset(v, &ring, res),
            _ => return false,
        }
        true
    }

    // TRLC-LINKS: REQ-TC-053
    /// The latch's step of ring `c` in `v` (`m`: the M register of a run-time step):
    /// `MODIFY(v, s)` or `MODIFY(v, m)`, in place.
    fn ring_step(&mut self, (v, m): (Reg, Option<Reg>), ring: &crate::circ::Ring, res: Value) {
        match (ring.step, m) {
            (crate::circ::RingStep::Const(s), _) => self.emit(MI::Modify(v, v, s)),
            (_, Some(m)) => self.emit(MI::ModifyM(v, v, m)),
            _ => unreachable!("a run-time step has its M register"),
        }
        self.set(res, VR::One(v));
    }

    // TRLC-LINKS: REQ-TC-053
    /// An offset tap `circ.add c, k` of ring `c` in `v`: `t = MODIFY(v, k)` wraps on v's B and
    /// L into a new index register of the same DAG (PGR 6-12).
    fn ring_offset(&mut self, v: Reg, ring: &crate::circ::Ring, res: Value) {
        let Some(&(_, k)) = ring.offsets.iter().find(|o| o.0 == res) else {
            unreachable!("crate::circ lists every offset tap");
        };
        let class = self.mf.class_of(v).unwrap_or(Class::I1);
        let t = self.mf.vreg(class);
        self.emit(MI::Modify(t, v, k));
        self.ring_tap.insert(res, t);
        self.set(res, VR::One(t));
    }

    // TRLC-LINKS: REQ-TC-053
    /// `circ.add c, k` of a ring of constant power-of-two length `L` that stays in its buffer
    /// (crate::circ::pow2_len) with a constant |k| < L, in data registers:
    /// `b + ((p - b + k) & (L - 1))`, the masked index ring_idioms found, without branches.
    pub(super) fn circ_add_masked(&mut self, i: &Inst, (p, b, l): (Reg, Reg, Reg)) -> Option<VR> {
        let len = crate::circ::pow2_len(self.f, i.args[0])?;
        let k = self.const_of(i.args[1])? as i32 as i64;
        if k.abs() >= len {
            return None;
        }
        let d = self.op2(Op2::Sub, p, b);
        let kr = self.li(k as u32);
        let e = self.op2(Op2::Add, d, kr);
        let mr = self.li((len - 1) as u32);
        let n = self.op2(Op2::And, e, mr);
        let p2 = self.op2(Op2::Add, b, n);
        let (b2, l2) = (self.r(), self.r());
        self.emit(MI::Mov(None, b2, b));
        self.emit(MI::Mov(None, l2, l));
        Some(VR::Three(p2, b2, l2))
    }

    // TRLC-LINKS: REQ-TC-053
    /// An M register of the DAG of `pm` loaded with the run-time step `s` before the loop.
    fn step_reg(&mut self, s: Value, pm: bool) -> Reg {
        let r = self.as_r(s);
        let m = self.m_reg(pm);
        self.emit(MI::Mov(None, m, r));
        m
    }

    // TRLC-LINKS: REQ-TC-052
    /// For a conditional edge: the label to jump to. Edges with arguments get a stub block
    /// (emitted after the terminator) that performs the moves.
    fn stub(&mut self, tg: &sir::Target) -> u32 {
        if tg.args.is_empty() {
            return self.labels[tg.block.0 as usize];
        }
        let l = self.mf.new_label();
        self.pending.push((l, tg.clone()));
        l
    }

    // TRLC-LINKS: REQ-TC-052
    pub(super) fn flush_stubs(&mut self) {
        let p = std::mem::take(&mut self.pending);
        for (l, tg) in p {
            self.emit(MI::Label(l));
            self.edge_moves(&tg);
            let t = self.labels[tg.block.0 as usize];
            self.emit(MI::Jump(None, t, false));
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Parallel copy of branch arguments into the target's parameters.
    fn edge_moves(&mut self, tg: &sir::Target) {
        let pairs = self.collect_edge_pairs(tg);
        let dests: Vec<Reg> = pairs.iter().map(|p| p.0).collect();
        if pairs.iter().any(|p| dests.contains(&p.1)) {
            self.emit_overlapping_moves(&pairs);
            return;
        }
        for (d, s, c) in pairs {
            self.copy(d, s, c);
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-621
    fn collect_edge_pairs(&self, tg: &sir::Target) -> Vec<(Reg, Reg, Class)> {
        let dead_zero = self.loops.get(&tg.block.0).and_then(|l| {
            let skip = l.dead_inc.is_some()
                && (self.known_loop_count(tg.block.0, l).is_some()
                    || self.zero_start_loop(tg.block.0, l));
            skip.then_some(l.i)
        });
        let params = &self.f.block(tg.block).params;
        let mut pairs = Vec::new();
        for (p, a) in params.iter().zip(&tg.args) {
            if Some(*p) == dead_zero {
                continue;
            }
            self.push_edge_value_pairs(*p, *a, &mut pairs);
        }
        pairs
    }

    // TRLC-LINKS: REQ-TC-052
    fn push_edge_value_pairs(&self, p: Value, a: Value, pairs: &mut Vec<(Reg, Reg, Class)>) {
        let (dv, sv) = (self.vr(p).regs(), self.vr(a).regs());
        for (d, s) in dv.into_iter().zip(sv) {
            if d != s {
                let c = self.mf.class_of(d).unwrap();
                pairs.push((d, s, c));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn emit_overlapping_moves(&mut self, pairs: &[(Reg, Reg, Class)]) {
        let mut temps = Vec::new();
        for (_, s, c) in pairs {
            let t = self.mf.vreg(*c);
            self.mf.copy_width(t, *s);
            self.copy(t, *s, *c);
            temps.push(t);
        }
        for ((d, _, c), t) in pairs.iter().zip(temps) {
            self.copy(*d, t, *c);
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn copy(&mut self, d: Reg, s: Reg, c: Class) {
        if c == Class::Mr {
            let t = self.r();
            self.emit(MI::MrCopy(d, s, t));
        } else {
            self.emit(MI::Mov(None, d, s));
        }
    }
}
