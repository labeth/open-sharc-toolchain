// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Instruction selection for scalar, 64-bit, 40-bit and 2-lane vector arithmetic operations.

use super::{Sel, VR};
use crate::legalize::Unsupported;
use crate::mir::{Cc, Class, Comp, Imm, Op1, Op2, Reg, MI};
use sir::arith::MulFmt;
use sir::{Inst, Opcode, Type, Value};

// TRLC-LINKS: REQ-TC-052
/// The one machine operation of a binary opcode without variants: Copysign, Scalb
/// (`Fn = SCALB Fx BY Ry`, PGR 11-34), And, Or, Xor.
fn plain_op2(op: Opcode) -> Op2 {
    match op {
        Opcode::Copysign => Op2::FCopysign,
        Opcode::Scalb => Op2::Scalb,
        Opcode::And => Op2::And,
        Opcode::Or => Op2::Or,
        _ => Op2::Xor,
    }
}

// TRLC-LINKS: REQ-TC-052
fn is_float_scalar(t: Type) -> bool {
    matches!(t, Type::F32 | Type::F40)
}

// TRLC-LINKS: REQ-TC-052
fn is_f40_arith_op(op: Opcode) -> bool {
    use Opcode::*;
    matches!(op, Add | Sub | Mul | Neg | Abs | Min | Max | Copysign)
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-052
    /// Selects arithmetic operations for scalar, 40-bit, 64-bit and 2-lane vector types.
    pub(super) fn arith(&mut self, i: &Inst, at: &[Type], t: Type) -> Result<(), Unsupported> {
        if t == Type::F40 {
            if !is_f40_arith_op(i.op) {
                return Err(Unsupported(sir::text::inst_str(i)));
            }
            return self.with_rnd40(|me| me.arith_lane(i, at, t));
        }
        match t {
            Type::I64 | Type::U64 | Type::F64 => self.arith_64(i, at, t),
            Type::V2(_) => self.arith_v2(i, at, t),
            _ => self.arith_lane(i, at, t),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_64(&mut self, i: &Inst, at: &[Type], t: Type) -> Result<(), Unsupported> {
        use Opcode::*;
        let a = self.two(i.args[0]);
        let b = (i.args.len() > 1 && at[1] == t).then(|| self.two(i.args[1]));
        let (lo, hi) = match (i.op, b) {
            (Add | Sub | And | Or | Xor, Some(b)) => self.arith_64_binop(i.op, a, b),
            (Not, _) => (self.op1(Op1::Not, a.0), self.op1(Op1::Not, a.1)),
            (Mul, Some(b)) if t != Type::F64 => self.arith_64_mul(i, a, b),
            (Shl | Shr, None) if t != Type::F64 => self.arith_64_shift(i, a, t)?,
            _ => return Err(Unsupported(sir::text::inst_str(i))),
        };
        self.set(i.result.unwrap(), VR::Two(lo, hi));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_64_binop(
        &mut self,
        op: Opcode,
        (al, ah): (Reg, Reg),
        (bl, bh): (Reg, Reg),
    ) -> (Reg, Reg) {
        use Opcode::*;
        match op {
            Add => {
                let l = self.op2(Op2::Add, al, bl);
                (l, self.op2(Op2::AddCi, ah, bh))
            }
            Sub => {
                let l = self.op2(Op2::Sub, al, bl);
                (l, self.op2(Op2::SubCi, ah, bh))
            }
            And => (self.op2(Op2::And, al, bl), self.op2(Op2::And, ah, bh)),
            Or => (self.op2(Op2::Or, al, bl), self.op2(Op2::Or, ah, bh)),
            _ => (self.op2(Op2::Xor, al, bl), self.op2(Op2::Xor, ah, bh)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Low 64 bits of the product (same for signed and unsigned): MRF = al * bl as unsigned
    /// integers (UUI, PGR 3-15: 64-bit product in MR1:MR0), plus cross terms al*bh + ah*bl.
    fn arith_64_mul(&mut self, i: &Inst, (al, ah): (Reg, Reg), (bl, bh): (Reg, Reg)) -> (Reg, Reg) {
        let acc = self.mf.vreg(Class::Mr);
        self.comp(Comp::MrMul(acc, al, bl, MulFmt::UUI, false));
        let l = self.r();
        self.comp(Comp::MrRead(l, acc, 0));
        let h0 = self.r();
        self.comp(Comp::MrRead(h0, acc, 1));
        let mut h = h0;
        // A zero high word (zero-extended operand) has no cross term.
        if !self.hi_zero(i.args[1]) {
            let c = self.op2(Op2::Mul(MulFmt::SSI, false), al, bh);
            h = self.op2(Op2::Add, h, c);
        }
        if !self.hi_zero(i.args[0]) {
            let c = self.op2(Op2::Mul(MulFmt::SSI, false), ah, bl);
            h = self.op2(Op2::Add, h, c);
        }
        (l, h)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Shifts by a constant 0..64 (legalize keeps only those; others are calls): the two words
    /// shifted and combined (LSHIFT by a negative amount is a logical right shift, ASHIFT an
    /// arithmetic one, PGR 11-38).
    fn arith_64_shift(
        &mut self,
        i: &Inst,
        (al, ah): (Reg, Reg),
        t: Type,
    ) -> Result<(Reg, Reg), Unsupported> {
        let Some(k) = self.const_of(i.args[1]).filter(|k| (0..64).contains(k)) else {
            return Err(Unsupported(sir::text::inst_str(i)));
        };
        let k = k as i8;
        if k == 0 {
            return Ok((self.op1(Op1::LshiftI(0), al), self.op1(Op1::LshiftI(0), ah)));
        }
        if i.op == Opcode::Shl {
            Ok(self.arith_64_shl((al, ah), k))
        } else {
            Ok(self.arith_64_shr((al, ah), k, t == Type::I64))
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_64_shl(&mut self, (al, ah): (Reg, Reg), k: i8) -> (Reg, Reg) {
        match k {
            1..=31 => {
                let h = self.op1(Op1::LshiftI(k), ah);
                let c = self.op1(Op1::LshiftI(k - 32), al);
                (self.op1(Op1::LshiftI(k), al), self.op2(Op2::Or, h, c))
            }
            32 => (self.li(0), self.mov_new(al)),
            _ => (self.li(0), self.op1(Op1::LshiftI(k - 32), al)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_64_shr(&mut self, (al, ah): (Reg, Reg), k: i8, signed: bool) -> (Reg, Reg) {
        match k {
            1..=31 => {
                let l = self.op1(Op1::LshiftI(-k), al);
                let c = self.op1(Op1::LshiftI(32 - k), ah);
                let hop = if signed {
                    Op1::AshiftI(-k)
                } else {
                    Op1::LshiftI(-k)
                };
                (self.op2(Op2::Or, l, c), self.op1(hop, ah))
            }
            32 if signed => {
                let h = self.op1(Op1::AshiftI(-31), ah);
                (self.mov_new(ah), h)
            }
            32 => (self.mov_new(ah), self.li(0)),
            _ if signed => {
                let l = self.op1(Op1::AshiftI(32 - k), ah);
                (l, self.op1(Op1::AshiftI(-31), ah))
            }
            _ => (self.op1(Op1::LshiftI(32 - k), ah), self.li(0)),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Lane-wise selection for 2-lane vectors (SIMD selection is a later pass).
    fn arith_v2(&mut self, i: &Inst, at: &[Type], t: Type) -> Result<(), Unsupported> {
        let lanes: Vec<(Reg, Reg)> = i.args.iter().map(|a| self.two(*a)).collect();
        let lat: Vec<Type> = at.iter().map(|x| x.lane()).collect();
        let lt = t.lane();
        let r0 = self.arith_v2_lane(i, &lanes, (&lat, lt, 0))?;
        let r1 = self.arith_v2_lane(i, &lanes, (&lat, lt, 1))?;
        self.set(i.result.unwrap(), VR::Two(r0, r1));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_v2_lane(
        &mut self,
        i: &Inst,
        lanes: &[(Reg, Reg)],
        (lat, lt, k): (&[Type], Type, usize),
    ) -> Result<Reg, Unsupported> {
        let mut li = i.clone();
        let mut vals = Vec::new();
        for (n, (a, b)) in lanes.iter().enumerate() {
            let v = Value(u32::MAX - n as u32);
            self.set(v, VR::One(if k == 0 { *a } else { *b }));
            vals.push(v);
        }
        li.args = vals;
        let rv = Value(u32::MAX - 100);
        li.result = Some(rv);
        li.ty = Some(lt);
        self.arith_lane(&li, lat, lt)?;
        Ok(self.one(rv))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-056, REQ-TC-621
    fn arith_lane(&mut self, i: &Inst, _at: &[Type], t: Type) -> Result<(), Unsupported> {
        let res = i.result.unwrap();
        if let Some(&(a, exp)) = self.scaled_muls.get(&res) {
            let x = self.one(a);
            let s = self.scale_regs[&exp];
            let f = self.op2(Op2::FloatBy, x, s);
            let d = if self.ty(a) != Type::U32 && self.exact_f32(a) {
                f
            } else {
                let w = self.wide40(f);
                self.op1(Op1::Rnd, w)
            };
            if self.ty(a) == Type::U32 {
                self.emit(MI::Comp(
                    Some(Cc::Lt),
                    Comp::Fixup(crate::mir::Fixup::UnsignedFloat, d, vec![x, s]),
                ));
            }
            self.set(res, VR::One(d));
            return Ok(());
        }
        let x = self.as_r(i.args[0]);
        let y = (i.args.len() > 1).then(|| self.as_r(i.args[1]));
        self.inplace = self.find_inplace_dest(i, t);
        let d = self.arith_lane_op(i, (x, y), t)?;
        self.inplace = None;
        self.set(res, VR::One(d));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-052
    /// `p = p op y` on a loop-carried parameter (accumulations): compute directly into `p`.
    fn find_inplace_dest(&self, i: &Inst, t: Type) -> Option<Reg> {
        if !self.is_inplace_eligible(i, t) {
            return None;
        }
        let r = i.result?;
        let cand = if i.op == Opcode::Sub {
            &i.args[..1]
        } else {
            &i.args[..2]
        };
        cand.iter().find_map(|p| self.in_place_r(*p, r))
    }

    // TRLC-LINKS: REQ-TC-052
    fn is_inplace_eligible(&self, i: &Inst, t: Type) -> bool {
        use Opcode::*;
        if !matches!(i.op, Add | Sub | Mul | And | Or | Xor) || i.flags.sat || i.flags.rnd {
            return false;
        }
        if !matches!(t, Type::I32 | Type::U32 | Type::F32) || i.args.len() != 2 {
            return false;
        }
        let real_val = i
            .result
            .is_some_and(|r| (r.0 as usize) < self.f.values.len());
        real_val && !self.is_int_unit_add_sub(i, t)
    }

    // TRLC-LINKS: REQ-TC-052
    fn is_int_unit_add_sub(&self, i: &Inst, t: Type) -> bool {
        if !matches!(i.op, Opcode::Add | Opcode::Sub) || !matches!(t, Type::I32 | Type::U32) {
            return false;
        }
        self.const_of(i.args[1])
            .is_some_and(|c| c as i32 == 1 || c as i32 == -1)
    }

    // TRLC-LINKS: REQ-TC-052
    fn in_place_r(&self, p: Value, r: Value) -> Option<Reg> {
        self.in_place_param(p, r, self.cur_pos)
            .filter(|ip| self.mf.class_of(*ip) == Some(Class::R))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-056
    fn arith_lane_op(
        &mut self,
        i: &Inst,
        (x, y): (Reg, Option<Reg>),
        t: Type,
    ) -> Result<Reg, Unsupported> {
        use Opcode::*;
        match (i.op, y) {
            (Add | Sub, Some(y)) => Ok(self.arith_add_sub(i, (x, y), t)),
            (Div | Sqrt, y) => self.arith_div_sqrt(i, (x, y), t),
            (Mul, Some(y)) => self.arith_mul(i, (x, y), t),
            (Neg | Abs | Not | Clz, None) => Ok(self.arith_unary(i, x, t)),
            (Min | Max | Clip | Copysign | Scalb | And | Or | Xor, Some(y)) => {
                Ok(self.arith_bin_other(i, (x, y), t))
            }
            (Shl | Shr | Rotl, Some(y)) => Ok(self.arith_shift(i, (x, y), t)),
            _ => Err(Unsupported(sir::text::inst_str(i))),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether `i` is the 32-bit integer operation `op` and the size level compiles it.
    fn is_small_word_op(&self, i: &Inst, op: Opcode) -> bool {
        self.mf.opt_size && i.op == op && matches!(i.ty, Some(Type::U32 | Type::I32))
    }

    // TRLC-LINKS: REQ-TC-052
    /// The width of the low field that `i` masks, when an extract can replace the mask register.
    fn low_mask_bits(&self, i: &Inst) -> Option<u8> {
        if !self.is_small_word_op(i, Opcode::And) {
            return None;
        }
        let mask = self.const_of(i.args[1])? as u32;
        let bits = mask.trailing_ones();
        ((1..32).contains(&bits) && mask == (1u32 << bits) - 1).then_some(bits as u8)
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_add_sub(&mut self, i: &Inst, (x, y): (Reg, Reg), t: Type) -> Reg {
        let is_add = i.op == Opcode::Add;
        if is_float_scalar(t) {
            return self.arith_add_sub_float(is_add, (x, y), i.flags.fast);
        }
        if i.flags.sat && matches!(t, Type::U32 | Type::UQ32) {
            return self.arith_add_sub_sat_unsigned(is_add, x, y);
        }
        if let Some(addr) = self.address_sum(i) {
            let d = self.r();
            self.emit(MI::Li(d, addr));
            return d;
        }
        if !i.flags.sat && self.is_int_unit_add_sub(i, t) {
            return self.arith_inc_dec(i, x);
        }
        self.arith_add_sub_int(is_add, (x, y), i.flags.sat)
    }

    // TRLC-LINKS: REQ-TC-052
    /// The link-time constant that an address cast to an integer plus a constant is.
    fn address_sum(&self, i: &Inst) -> Option<Imm> {
        if i.flags.sat || !self.is_small_word_op(i, Opcode::Add) {
            return None;
        }
        let &(b, k) = self.defs.get(&i.args[0])?;
        let c = self.const_of(i.args[1])?;
        self.integer_address(&self.f.blocks[b as usize].insts[k], c as i32)
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_add_sub_float(&mut self, is_add: bool, (x, y): (Reg, Reg), fast: bool) -> Reg {
        let d = self.op2(if is_add { Op2::FAdd } else { Op2::FSub }, x, y);
        if fast {
            self.mf.reassoc.insert(d);
        }
        d
    }

    // TRLC-LINKS: REQ-TC-052
    /// Unsigned saturation from the carry: AC = 1 on add overflow, AC = 0 on subtract borrow
    /// (PGR 11-3, 11-4).
    fn arith_add_sub_sat_unsigned(&mut self, is_add: bool, x: Reg, y: Reg) -> Reg {
        let lim = self.li(if is_add { u32::MAX } else { 0 });
        let op = if is_add { Op2::Add } else { Op2::Sub };
        let cc = if is_add { Cc::Ac } else { Cc::NotAc };
        let d = self.op2(op, x, y);
        self.emit(MI::Mov(Some(cc), d, lim));
        d
    }

    // TRLC-LINKS: REQ-TC-052
    /// `Rn = Rx + 1` / `Rn = Rx - 1` need no constant register (PGR 11-13, 11-14).
    fn arith_inc_dec(&mut self, i: &Inst, x: Reg) -> Reg {
        let res = i.result.unwrap();
        let c = self.const_of(i.args[1]).unwrap() as i32;
        let up = (i.op == Opcode::Add) == (c == 1);
        let op = if up { Op1::Inc } else { Op1::Dec };
        match self.in_place_param(i.args[0], res, self.cur_pos) {
            Some(ip) => {
                self.comp(Comp::Op1(op, ip, ip));
                ip
            }
            None => self.op1(op, x),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_add_sub_int(&mut self, is_add: bool, (x, y): (Reg, Reg), sat: bool) -> Reg {
        let op = if is_add { Op2::Add } else { Op2::Sub };
        if sat {
            let d = self.r();
            self.with_alusat(|s| s.comp(Comp::Op2(op, d, x, y)));
            d
        } else {
            self.op2(op, x, y)
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-056
    fn arith_div_sqrt(
        &mut self,
        i: &Inst,
        (x, y): (Reg, Option<Reg>),
        t: Type,
    ) -> Result<Reg, Unsupported> {
        let single = t == Type::F32;
        match (i.op, y, i.flags.fast) {
            (Opcode::Div, Some(y), false) if single => self.fdiv_exact(x, y),
            (Opcode::Div, Some(y), true) if is_float_scalar(t) => Ok(self.arith_div_fast(x, y)),
            (Opcode::Sqrt, None, true) if single => self.fsqrt_fast(x),
            (Opcode::Sqrt, None, false) if single => self.fsqrt_exact(x),
            _ => Err(Unsupported(sir::text::inst_str(i))),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// PGR 11-41: RECIPS seed and two Newton-Raphson steps (`sir::arith::fdiv_fast`).
    fn arith_div_fast(&mut self, x: Reg, y: Reg) -> Reg {
        let two = self.li(0x4000_0000);
        let s0 = self.r();
        self.comp(Comp::Op1(Op1::Recips, s0, y));
        let d1 = self.op2(Op2::FMul, s0, y);
        let n1 = self.op2(Op2::FMul, s0, x);
        let r1 = self.op2(Op2::FSub, two, d1);
        let d2 = self.op2(Op2::FMul, r1, d1);
        let n2 = self.op2(Op2::FMul, r1, n1);
        let r2 = self.op2(Op2::FSub, two, d2);
        self.op2(Op2::FMul, r2, n2)
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_mul(&mut self, i: &Inst, (x, y): (Reg, Reg), t: Type) -> Result<Reg, Unsupported> {
        match t {
            Type::F32 | Type::F40 => Ok(self.op2(Op2::FMul, x, y)),
            Type::I32 | Type::U32 => Ok(match self.word_stride(i, (x, y)) {
                Some((shift, src)) => self.op1(Op1::LshiftI(shift), src),
                None => self.op2(Op2::Mul(MulFmt::SSI, false), x, y),
            }),
            Type::Q31 | Type::UQ32 => Ok(self.arith_mul_fixed(i, (x, y), t == Type::Q31)),
            _ => Err(Unsupported(sir::text::inst_str(i))),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// LSHIFT embeds a power-of-two word stride without a factor register: the shift and the
    /// other operand. Only the low word of a wrapping product matters.
    fn word_stride(&self, i: &Inst, (x, y): (Reg, Reg)) -> Option<(i8, Reg)> {
        if !self.mf.opt_size || i.flags.sat {
            return None;
        }
        [(i.args[1], x), (i.args[0], y)]
            .into_iter()
            .find_map(|(factor, src)| {
                let n = self.const_of(factor)? as u32;
                n.is_power_of_two().then(|| (n.trailing_zeros() as i8, src))
            })
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_mul_fixed(&mut self, i: &Inst, (x, y): (Reg, Reg), is_q31: bool) -> Reg {
        let fmt = if is_q31 { MulFmt::SSF } else { MulFmt::UUF };
        if i.flags.sat {
            let acc = self.mf.vreg(Class::Mr);
            self.comp(Comp::MrMul(acc, x, y, fmt, i.flags.rnd));
            let d = self.r();
            self.comp(Comp::MrSatTo(d, acc, fmt));
            d
        } else {
            self.op2(Op2::Mul(fmt, i.flags.rnd), x, y)
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_unary(&mut self, i: &Inst, x: Reg, t: Type) -> Reg {
        match i.op {
            Opcode::Neg | Opcode::Abs => self.arith_neg_abs(i, x, t),
            Opcode::Not if t == Type::I1 => {
                let one = self.li(1);
                self.op2(Op2::Xor, x, one)
            }
            Opcode::Not => self.op1(Op1::Not, x),
            _ => self.op1(Op1::Leftz, x),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_neg_abs(&mut self, i: &Inst, x: Reg, t: Type) -> Reg {
        let is_neg = i.op == Opcode::Neg;
        if is_float_scalar(t) {
            return self.float_neg_abs(i, x, t);
        }
        let op = if is_neg { Op1::Neg } else { Op1::Abs };
        if i.flags.sat {
            let d = self.r();
            self.with_alusat(|s| s.comp(Comp::Op1(op, d, x)));
            d
        } else {
            self.op1(op, x)
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn float_neg_abs(&mut self, i: &Inst, x: Reg, t: Type) -> Reg {
        if i.op == Opcode::Neg {
            return self.op1(Op1::FNeg, x);
        }
        if t == Type::F32 && self.fuse_abs_of_sum(i.args[0], x) {
            return x;
        }
        self.op1(Op1::FAbs, x)
    }

    // TRLC-LINKS: REQ-TC-052
    /// Turns the sum or difference just emitted for `v` in `x` into ABS (Fx +/- Fy), which rounds
    /// exactly as the separate instructions do. A cast can share a register with a different,
    /// still-live value, so the single-use SSA producer is checked as well as the preceding
    /// machine instruction.
    fn fuse_abs_of_sum(&mut self, v: Value, x: Reg) -> bool {
        if self.uses.get(&v) != Some(&1) || !self.is_sum_of_block(v) {
            return false;
        }
        let Some(MI::Comp(None, Comp::Op2(op, dst, ..))) = self.mf.insts.last_mut() else {
            return false;
        };
        let fused = match op {
            Op2::FAdd => Op2::FAbsAdd,
            Op2::FSub => Op2::FAbsSub,
            _ => return false,
        };
        if *dst != x {
            return false;
        }
        *op = fused;
        self.mf.reassoc.remove(&x);
        true
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether an addition or subtraction of the current block defines `v`.
    fn is_sum_of_block(&self, v: Value) -> bool {
        self.defs.get(&v).is_some_and(|&(b, k)| {
            let op = self.f.blocks[b as usize].insts[k].op;
            b == self.cur_block && matches!(op, Opcode::Add | Opcode::Sub)
        })
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_bin_other(&mut self, i: &Inst, (x, y): (Reg, Reg), t: Type) -> Reg {
        if let Some(bits) = self.low_mask_bits(i) {
            return self.op1(Op1::Fext(0, bits, false), x);
        }
        match i.op {
            Opcode::Min | Opcode::Max => self.arith_min_max(i.op == Opcode::Min, (x, y), t),
            Opcode::Clip => self.op2(
                if is_float_scalar(t) {
                    Op2::FClip
                } else {
                    Op2::Clip
                },
                x,
                y,
            ),
            op => self.op2(plain_op2(op), x, y),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_min_max(&mut self, is_min: bool, (x, y): (Reg, Reg), t: Type) -> Reg {
        match t {
            Type::F32 | Type::F40 => self.op2(if is_min { Op2::FMin } else { Op2::FMax }, x, y),
            Type::U32 | Type::UQ32 => self.arith_min_max_unsigned(is_min, x, y),
            _ => self.op2(if is_min { Op2::Min } else { Op2::Max }, x, y),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// d = x; COMPU(x, y); IF (x >= y for min | x < y for max) d = y.
    fn arith_min_max_unsigned(&mut self, is_min: bool, x: Reg, y: Reg) -> Reg {
        let d = self.r();
        self.emit(MI::Mov(None, d, x));
        self.comp(Comp::CompU(x, y));
        let cc = if is_min { Cc::Ge } else { Cc::Lt };
        self.emit(MI::Mov(Some(cc), d, y));
        d
    }

    // TRLC-LINKS: REQ-TC-052
    fn arith_shift(&mut self, i: &Inst, (x, y): (Reg, Reg), t: Type) -> Reg {
        let signed_shr = i.op == Opcode::Shr && t.is_signed();
        if let Some(op) = self.const_shift_op(i, signed_shr) {
            return self.op1(op, x);
        }
        let amt = if i.op == Opcode::Shr {
            self.op1(Op1::Neg, y)
        } else {
            y
        };
        let op = match i.op {
            Opcode::Rotl => Op2::Rot,
            _ if signed_shr => Op2::Ashift,
            _ => Op2::Lshift,
        };
        self.op2(op, x, amt)
    }

    // TRLC-LINKS: REQ-TC-052
    fn const_shift_op(&self, i: &Inst, signed_shr: bool) -> Option<Op1> {
        let c = self.const_of(i.args[1])? as i32;
        let amount = if i.op == Opcode::Shr {
            c.wrapping_neg()
        } else {
            c
        };
        if !(-128..=127).contains(&amount) {
            return None;
        }
        let a = amount as i8;
        Some(match i.op {
            Opcode::Rotl => Op1::RotI(a),
            _ if signed_shr => Op1::AshiftI(a),
            _ => Op1::LshiftI(a),
        })
    }
}
