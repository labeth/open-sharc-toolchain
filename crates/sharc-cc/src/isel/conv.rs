// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Instruction selection for scalar type conversions (integer, 32-bit float, 40-bit float,
//! and Q31/UQ32 fixed-point).

use super::{Sel, VR};
use crate::legalize::Unsupported;
use crate::mir::{self, Cc, Comp, Op1, Op2, Reg, MI};
use sir::{Block, Cond, Function, Inst, Opcode, Target, Type, Value};
use std::collections::BTreeSet;

// TRLC-LINKS: REQ-TC-052
fn is_int(t: Type) -> bool {
    matches!(t, Type::I1 | Type::I32 | Type::U32 | Type::I64 | Type::U64)
}

// TRLC-LINKS: REQ-TC-052
fn unsup_conv(from: Type, to: Type) -> Unsupported {
    Unsupported(format!("conv {} -> {}", from, to))
}

// TRLC-LINKS: REQ-TC-1544
/// The `f32` to `f40` conversions of `f` that are a mere copy: `PASS` only flushes denormals
/// and makes every NaN all ones, and so does each float operation with its operands (PGR 3-38;
/// `sir::arith`'s one way to read an operand), so a value that only such operations use needs
/// none. Its source must be a value computed here, whose register has the 8 low bits clear.
pub(super) fn free_widenings(f: &Function) -> BTreeSet<Value> {
    let ty = |v: Value| f.values.get(v.0 as usize).copied();
    if !f.values.contains(&Type::F40) {
        return BTreeSet::new();
    }
    let insts = || f.blocks.iter().flat_map(|b| b.insts.iter());
    let clean: BTreeSet<Value> = insts()
        .filter(|i| clean(i))
        .filter_map(|i| i.result)
        .collect();
    let widens = |i: &&Inst| i.op == Opcode::Conv && ty(i.args[0]) == Some(Type::F32);
    let mut out: BTreeSet<Value> = insts()
        .filter(widens)
        .filter(|i| i.ty == Some(Type::F40) && clean.contains(&i.args[0]))
        .filter_map(|i| i.result)
        .collect();
    for i in insts().filter(|i| !reads_floats(i)) {
        i.args.iter().for_each(|a| {
            out.remove(a);
        });
    }
    for a in f.blocks.iter().flat_map(|b| b.term.uses()) {
        out.remove(&a);
    }
    out
}

// TRLC-LINKS: REQ-TC-1544
/// `i` computes or loads a `float` here (not a call's result, a parameter or assembly's).
fn clean(i: &Inst) -> bool {
    let op = matches!(
        i.op,
        Opcode::Load | Opcode::Const | Opcode::Add | Opcode::Sub | Opcode::Mul
    );
    op && i.ty == Some(Type::F32)
}

// TRLC-LINKS: REQ-TC-1544
/// Selected as float operations that read every `f40` operand as a number.
fn reads_floats(i: &Inst) -> bool {
    matches!(
        i.op,
        Opcode::Add
            | Opcode::Sub
            | Opcode::Mul
            | Opcode::Neg
            | Opcode::Abs
            | Opcode::Min
            | Opcode::Max
            | Opcode::Cmp
    )
}

/// A branch to `yes` when `cond(index, limit)` holds, else to `no`.
struct DeferredBranch {
    yes: Block,
    no: Block,
    cond: Cond,
    index: Value,
    limit: Value,
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-414, REQ-TC-621
    /// Selects a `conv` instruction from `from` to `to`.
    pub(super) fn conv(&mut self, i: &Inst, from: Type, to: Type) -> Result<(), Unsupported> {
        let res = i.result.unwrap();
        if matches!((from, to), (Type::N40, Type::F40) | (Type::F40, Type::N40)) {
            // The memory word of a native 40-bit object and its float: the same register
            // contents (REQ-TC-1527), so the load and the store are one data-register move.
            let (s, d) = (self.one(i.args[0]), self.r());
            self.emit(MI::Mov(None, d, s));
            self.set(res, VR::One(d));
            return Ok(());
        }
        if self.scaled_convs.contains(&res) {
            return Ok(());
        }
        let out = if self.free_widenings.contains(&res) {
            let (d, x) = (self.r(), self.one(i.args[0]));
            self.emit(MI::Mov(None, d, x));
            VR::One(d)
        } else {
            self.conv_value(i.args[0], from, to)?
        };
        self.set(res, out);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_value(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        if from == Type::F40 || to == Type::F40 {
            self.conv_f40(a, from, to)
        } else if from == Type::F32 || to == Type::F32 {
            self.conv_f32(a, from, to)
        } else if is_int(from) && is_int(to) {
            self.conv_int(a, from, to)
        } else {
            self.conv_fixed(a, from, to)
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-621
    fn conv_int(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        use Type::*;
        match (from, to) {
            (I32 | U32 | I1, I32 | U32) => Ok(self.conv_same_word_int(a)),
            (I32 | U32 | I64 | U64, I1) => self.conv_to_i1(a, from, to),
            (I32 | U32 | I1, I64 | U64) => Ok(self.conv_widen_64(a, from)),
            (I64 | U64, I32 | U32) => {
                let (l, _) = self.two(a);
                let d = self.r();
                self.emit(MI::Mov(None, d, l));
                Ok(VR::One(d))
            }
            (I64 | U64, I64 | U64) => {
                let (l, h) = self.two(a);
                let (dl, dh) = (self.r(), self.r());
                self.emit(MI::Mov(None, dl, l));
                self.emit(MI::Mov(None, dh, h));
                Ok(VR::Two(dl, dh))
            }
            _ => Err(unsup_conv(from, to)),
        }
    }

    // TRLC-LINKS: REQ-TC-621
    /// Same-width 32-bit integer conversion: reuses a virtual non-block-parameter register
    /// directly without emitting a redundant copy.
    fn conv_same_word_int(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let is_param = self.f.blocks.iter().any(|b| b.params.contains(&a));
        if !is_param && x.is_virtual() {
            return VR::One(x);
        }
        let d = self.r();
        self.emit(MI::Mov(None, d, x));
        VR::One(d)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_to_i1(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        let d = self.r();
        self.emit(MI::Li(d, mir::Imm::Num(0)));
        match self.vr(a) {
            VR::One(x) => {
                let t = self.r();
                self.comp(Comp::Op1(Op1::Pass, t, x));
            }
            VR::Two(l, h) => {
                let _ = self.op2(Op2::Or, l, h);
            }
            _ => return Err(unsup_conv(from, to)),
        }
        self.emit(MI::Comp(Some(Cc::Ne), Comp::Op1(Op1::Inc, d, d)));
        Ok(VR::One(d))
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_widen_64(&mut self, a: Value, from: Type) -> VR {
        let x = self.one(a);
        let lo = self.r();
        self.emit(MI::Mov(None, lo, x));
        let hi = if from == Type::I32 {
            self.op1(Op1::AshiftI(-31), x)
        } else {
            self.li(0)
        };
        VR::Two(lo, hi)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_f40(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        if to == Type::F40 {
            self.conv_to_f40(a, from)
        } else {
            self.conv_from_f40(a, to)
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_to_f40(&mut self, a: Value, from: Type) -> Result<VR, Unsupported> {
        match from {
            Type::F32 => {
                // PASS with RND32 set: the f32 value (denormals flushed) in 40 bits.
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::FPass, x)))
            }
            Type::I32 | Type::I1 => {
                // FLOAT rounds at the 40-bit boundary in either mode (PGR 3-37): exact here.
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::Float, x)))
            }
            Type::U32 => self.conv_u32_to_f40(a),
            _ => Err(unsup_conv(from, Type::F40)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_from_f40(&mut self, a: Value, to: Type) -> Result<VR, Unsupported> {
        match to {
            Type::F32 => {
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::Rnd, x)))
            }
            Type::I32 => self.conv_f40_to_i32(a),
            Type::U32 => self.conv_f40_to_u32(a),
            _ => Err(unsup_conv(Type::F40, to)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_f40_to_i32(&mut self, a: Value) -> Result<VR, Unsupported> {
        let x = self.one(a);
        let d = self.r();
        self.with_rnd40(|me| {
            me.comp(Comp::Op1(Op1::Trunc, d, x));
            Ok(())
        })?;
        Ok(VR::One(d))
    }

    // TRLC-LINKS: REQ-TC-052
    /// FLOAT (x XOR 2^31) as a signed integer, plus 2^31 at the 40-bit boundary: both steps
    /// exact (32 significant bits fit, PGR 3-37).
    fn conv_u32_to_f40(&mut self, a: Value) -> Result<VR, Unsupported> {
        let x = self.one(a);
        let k = self.li(0x8000_0000);
        let t = self.op2(Op2::Xor, x, k);
        let f = self.op1(Op1::Float, t);
        let f = self.wide40(f);
        let c = self.li(0x4F00_0000); // 2^31
        let d = self.r();
        self.with_rnd40(|me| {
            me.comp(Comp::Op2(Op2::FAdd, d, f, c));
            Ok(())
        })?;
        Ok(VR::One(d))
    }

    // TRLC-LINKS: REQ-TC-052
    /// As for f32 (sir::interp::convert): below 2^31 (or NaN) TRUNC x, otherwise
    /// TRUNC (x - 2^31) + 2^31; 40-bit boundary.
    fn conv_f40_to_u32(&mut self, a: Value) -> Result<VR, Unsupported> {
        let x = self.one(a);
        let c = self.li(0x4F00_0000);
        let k = self.li(0x8000_0000);
        let ra = self.r();
        let rb2 = self.r();
        self.with_rnd40(|me| {
            me.comp(Comp::Op1(Op1::Trunc, ra, x));
            let df = me.op2(Op2::FSub, x, c);
            let df = me.wide40(df);
            let rb = me.op1(Op1::Trunc, df);
            me.comp(Comp::Op2(Op2::Add, rb2, rb, k));
            me.comp(Comp::FComp(c, x));
            me.emit(MI::Mov(Some(Cc::Le), ra, rb2));
            Ok(())
        })?;
        Ok(VR::One(ra))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-414
    fn conv_f32(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        if to == Type::F32 {
            self.conv_to_f32(a, from)
        } else {
            self.conv_from_f32(a, to)
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-414
    /// A loop counter can have no global range yet be exact in its guarded body.
    /// Check the incoming edge, not just the predecessor: both arms can join here.
    fn guarded_float_index(&self, a: Value) -> bool {
        let Some((header, edge_block)) = self.guard_edge() else {
            return false;
        };
        let Some(branch) = self.deferred_branch(header) else {
            return false;
        };
        let DeferredBranch {
            yes,
            no,
            cond,
            index,
            limit,
        } = branch;
        let within = |lo, hi| self.const_of(limit).is_some_and(|n| (lo..=hi).contains(&n));
        if cond == Cond::Lt && index == a {
            return yes.0 == edge_block && within(1, (1 << 24) + 1);
        }
        let body = match cond {
            Cond::Eq => no,
            Cond::Ne | Cond::Lt => yes,
            _ => return false,
        };
        within(0, 1 << 24) && self.counts_predicates(header, body, (index, a))
    }

    // TRLC-LINKS: REQ-TC-414
    /// The branch on a deferred comparison that ends `b`, with two different targets.
    fn deferred_branch(&self, b: Block) -> Option<DeferredBranch> {
        let sir::Term::CondBr(c, yes, no) = &self.f.block(b).term else {
            return None;
        };
        let &(cond, index, limit) = self.deferred.get(c)?;
        (yes.block != no.block).then_some(DeferredBranch {
            yes: yes.block,
            no: no.block,
            cond,
            index,
            limit,
        })
    }

    // TRLC-LINKS: REQ-TC-414
    fn block_preds(&self) -> &[Vec<Block>] {
        self.preds.get_or_init(|| self.f.preds())
    }

    // TRLC-LINKS: REQ-TC-414
    /// The block whose branch alone leads to the current block, and the target of that branch:
    /// a split edge may separate the loop test from the conversion.
    fn guard_edge(&self) -> Option<(Block, u32)> {
        if self.cur_block == 0 {
            return None;
        }
        let preds = self.block_preds();
        let [p] = preds[self.cur_block as usize].as_slice() else {
            return None;
        };
        if p.0 == 0 || !matches!(self.f.block(*p).term, sir::Term::Br(_)) {
            return Some((*p, self.cur_block));
        }
        match preds[p.0 as usize].as_slice() {
            [header] => Some((*header, p.0)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-414
    /// In or after a zero-based unit-step loop over an unsigned `index`, a `count` of true
    /// predicates cannot exceed the trip count. Both initial values must be zero.
    fn counts_predicates(
        &self,
        header: Block,
        body: Block,
        (index, count): (Value, Value),
    ) -> bool {
        if self.f.ty(index) != Type::U32 {
            return false;
        }
        let Some((init, next)) = self.straight_loop_edges(header, body) else {
            return false;
        };
        let step = |v| {
            let k = self.f.block(header).params.iter().position(|&x| x == v)?;
            if self.const_of(init.args[k]) != Some(0) {
                return None;
            }
            let &(b, j) = self.defs.get(&next.args[k])?;
            let add = &self.f.blocks[b as usize].insts[j];
            (add.op == Opcode::Add && add.args[0] == v).then(|| add.args[1])
        };
        step(index).and_then(|s| self.const_of(s)) == Some(1)
            && step(count).is_some_and(|s| self.ranges.is_bool(s))
    }

    // TRLC-LINKS: REQ-TC-414
    /// The entry edge and the back edge of a loop whose `body` is one block, or a block and a
    /// single straight-line latch.
    fn straight_loop_edges(&self, header: Block, body: Block) -> Option<(&Target, &Target)> {
        let br = |b: Block| match &self.f.block(b).term {
            sir::Term::Br(t) => Some(t),
            _ => None,
        };
        let preds = self.block_preds();
        let only_from = |b: Block, p: Block| b.0 != 0 && preds[b.0 as usize] == [p];
        let after = br(body)?.block;
        let latch = match after {
            _ if after == header => body,
            _ if only_from(after, body) => after,
            _ => return None,
        };
        if header.0 == 0 || !only_from(body, header) {
            return None;
        }
        let entry = match preds[header.0 as usize].as_slice() {
            [e, l] | [l, e] if *l == latch && *e != latch => *e,
            _ => return None,
        };
        Some((br(entry)?, br(latch)?))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-414
    fn conv_to_f32(&mut self, a: Value, from: Type) -> Result<VR, Unsupported> {
        match from {
            Type::I32 | Type::I1 => Ok(self.conv_int_to_f32(a)),
            // Ranges describe signed words. A negative lower bound could
            // represent a large unsigned value needing the scale correction.
            Type::U32
                if self
                    .ranges
                    .get(a)
                    .is_some_and(|(lo, hi)| lo >= 0 && hi <= 1 << 24)
                    || self.guarded_float_index(a) =>
            {
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::Float, x)))
            }
            Type::U32 => Ok(self.conv_u32_to_f32(a)),
            Type::Q31 => {
                let x = self.one(a);
                let s = self.li((-31i32) as u32);
                let f = self.op2(Op2::FloatBy, x, s);
                let f = self.wide40(f);
                Ok(VR::One(self.op1(Op1::Rnd, f)))
            }
            _ => Err(unsup_conv(from, Type::F32)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_from_f32(&mut self, a: Value, to: Type) -> Result<VR, Unsupported> {
        match to {
            Type::I32 => {
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::Trunc, x)))
            }
            Type::U32 => Ok(self.conv_f32_to_u32(a)),
            Type::Q31 => {
                let x = self.one(a);
                let s = self.li(31);
                let d = self.r();
                self.with_alusat(|me| me.comp(Comp::Op2(Op2::FixBy, d, x, s)));
                Ok(VR::One(d))
            }
            _ => Err(unsup_conv(Type::F32, to)),
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-414
    /// FLOAT is exact at the 40-bit boundary, RND rounds once (PGR 11-37, 11-33); a value of
    /// at most 2^24 in magnitude is already binary32 (REQ-TC-414).
    fn conv_int_to_f32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let f = self.op1(Op1::Float, x);
        if self.exact_f32(a) {
            VR::One(f)
        } else {
            let f = self.wide40(f);
            VR::One(self.op1(Op1::Rnd, f))
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// MIN(MAX(x, lo), hi) with nonnegative bounds below 2^31, or NaN.
    fn clamped_index(&self, a: Value) -> bool {
        let bound = |v, op| {
            let &(b, k) = self.defs.get(&v)?;
            let i = &self.f.blocks[b as usize].insts[k];
            if i.op != op || i.ty != Some(Type::F32) {
                return None;
            }
            let bits = self.const_of(i.args[1])? as u32;
            (bits < 0x4f00_0000).then_some(i.args[0])
        };
        bound(a, Opcode::Min)
            .and_then(|x| bound(x, Opcode::Max))
            .is_some()
    }

    // TRLC-LINKS: REQ-TC-052
    /// x < 2^31: FLOAT x. Otherwise FLOAT ((x >> 1) | (x & 1)) BY 1, the dropped bit kept as
    /// sticky. Then one RND. Extract the scale directly from the unsigned sign bit and the
    /// sticky bit with FEXT (PGR 11-74), avoiding constants and a conditional scale move.
    fn conv_u32_to_f32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        if let Some(clamped) = self.converted_float(a).map(|v| self.clamped_index(v)) {
            return VR::One(self.float_of_converted(x, clamped));
        }
        let h = self.op1(Op1::LshiftI(-1), x);
        let lsb = self.op1(Op1::Fext(0, 1, false), x);
        let t = self.op2(Op2::Or, h, lsb);
        // LSHIFT sets SZ when the extracted sign bit is zero. Reuse it
        // rather than issuing a separate ALU sign test (PGR chapter 11).
        let s = self.op1(Op1::LshiftI(-31), x);
        self.emit(MI::Mov(Some(Cc::Sz), t, x));
        let f = self.op2(Op2::FloatBy, t, s);
        let f = self.wide40(f);
        VR::One(self.op1(Op1::Rnd, f))
    }

    // TRLC-LINKS: REQ-TC-052
    /// The binary32 value that `a` is the conversion of.
    fn converted_float(&self, a: Value) -> Option<Value> {
        let &(b, k) = self.defs.get(&a)?;
        let i = &self.f.blocks[b as usize].insts[k];
        (i.op == Opcode::Conv && self.f.ty(i.args[0]) == Type::F32).then(|| i.args[0])
    }

    // TRLC-LINKS: REQ-TC-052
    /// FLOAT of an unsigned word that came from a binary32 value. Above 2^31 the input spacing
    /// is already 256. The signed representative is exact except for the positive overflow
    /// sentinel INT_MAX, which needs RND before it can spill.
    fn float_of_converted(&mut self, x: Reg, clamped: bool) -> Reg {
        let f = self.op1(Op1::Float, x);
        let f = if clamped {
            f
        } else {
            let wide = self.wide40(f);
            self.op1(Op1::Rnd, wide)
        };
        let bias = self.li(0x4f80_0000);
        self.op1(Op1::Pass, x);
        if clamped {
            // Only NaN produces a negative word here (-1 rounds up after bias).
            self.emit(MI::Mov(Some(Cc::Lt), f, bias));
        } else {
            self.emit(MI::Comp(Some(Cc::Lt), Comp::Op2(Op2::FAdd, f, f, bias)));
        }
        f
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_f32_to_u32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        if self.clamped_index(a) {
            return VR::One(self.op1(Op1::Trunc, x));
        }
        let c = self.li(0x4F00_0000);
        let ra = self.op1(Op1::Trunc, x);
        let df = self.op2(Op2::FSub, x, c);
        let rb = self.op1(Op1::Trunc, df);
        let k = self.li(0x8000_0000);
        let rb2 = self.op2(Op2::Add, rb, k);
        self.comp(Comp::FComp(c, x));
        self.emit(MI::Mov(Some(Cc::Le), ra, rb2));
        VR::One(ra)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_fixed(&mut self, a: Value, from: Type, to: Type) -> Result<VR, Unsupported> {
        match to {
            Type::Q31 => self.conv_to_q31(a, from),
            Type::UQ32 => self.conv_to_uq32(a, from),
            Type::I32 => self.conv_fixed_to_i32(a, from),
            _ => Err(unsup_conv(from, to)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_to_q31(&mut self, a: Value, from: Type) -> Result<VR, Unsupported> {
        match from {
            Type::I32 => Ok(self.conv_i32_to_q31(a)),
            Type::UQ32 => {
                let x = self.one(a);
                Ok(VR::One(self.op1(Op1::LshiftI(-1), x)))
            }
            _ => Err(unsup_conv(from, Type::Q31)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_to_uq32(&mut self, a: Value, from: Type) -> Result<VR, Unsupported> {
        match from {
            Type::I32 => Ok(self.conv_i32_to_uq32(a)),
            Type::Q31 => Ok(self.conv_q31_to_uq32(a)),
            _ => Err(unsup_conv(from, Type::UQ32)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_fixed_to_i32(&mut self, a: Value, from: Type) -> Result<VR, Unsupported> {
        match from {
            Type::Q31 => Ok(self.conv_q31_to_i32(a)),
            Type::UQ32 => Ok(VR::One(self.li(0))),
            _ => Err(unsup_conv(from, Type::I32)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// 0 -> 0, negative -> 0x8000_0000, positive -> 0x7FFF_FFFF.
    fn conv_i32_to_q31(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let d = self.li(0);
        let mn = self.li(0x8000_0000);
        let mx = self.li(0x7FFF_FFFF);
        let p = self.r();
        self.comp(Comp::Op1(Op1::Pass, p, x));
        self.emit(MI::Mov(Some(Cc::Lt), d, mn));
        self.emit(MI::Mov(Some(Cc::Gt), d, mx));
        VR::One(d)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_q31_to_i32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let d = self.li(0);
        let mn = self.li(0x8000_0000);
        let m1 = self.li(u32::MAX);
        self.comp(Comp::Comp(x, mn));
        self.emit(MI::Mov(Some(Cc::Eq), d, m1));
        VR::One(d)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_i32_to_uq32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let d = self.li(0);
        let m1 = self.li(u32::MAX);
        let p = self.r();
        self.comp(Comp::Op1(Op1::Pass, p, x));
        self.emit(MI::Mov(Some(Cc::Gt), d, m1));
        VR::One(d)
    }

    // TRLC-LINKS: REQ-TC-052
    fn conv_q31_to_uq32(&mut self, a: Value) -> VR {
        let x = self.one(a);
        let d = self.op1(Op1::LshiftI(1), x);
        let z = self.li(0);
        let p = self.r();
        self.comp(Comp::Op1(Op1::Pass, p, x));
        self.emit(MI::Mov(Some(Cc::Lt), d, z));
        VR::One(d)
    }
}
