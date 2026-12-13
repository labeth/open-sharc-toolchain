// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! SHARC+ `double` operations inline (`-mcpu=adsp-2156x -fdouble64`): the addition,
//! subtraction, multiplication, comparison and the float and `int` conversions crate::legalize
//! keeps on this target become [`Comp::Dp`] operations on register pairs (crate::dp) instead
//! of calls to the run-time helpers of libsharc-rt `sharcplus/dp.s`, which compute them with
//! the same instructions. Division, square root, min/max and the other conversions stay
//! calls (softdouble.c).

use super::{Sel, VR};
use crate::dp::DpKind;
use crate::legalize::Unsupported;
use crate::mir::{Cc, Comp};
use sir::{Cond, Inst, Opcode, Type, Value};

// TRLC-LINKS: REQ-TC-170
/// Whether a conversion is one SHARC+ computes with one instruction: single to and from
/// double (CVT), `int` to double (FLOAT) and double to `int` (TRUNC).
pub fn native_conv(from: Type, to: Type) -> bool {
    conv_kind(from, to).is_some()
}

// TRLC-LINKS: REQ-TC-170
fn conv_kind(from: Type, to: Type) -> Option<DpKind> {
    match (from, to) {
        (Type::F32, Type::F64) => Some(DpKind::FromF32),
        (Type::F64, Type::F32) => Some(DpKind::ToF32),
        (Type::I32, Type::F64) => Some(DpKind::FromI32),
        (Type::F64, Type::I32) => Some(DpKind::TruncI32),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-170
fn arith_kind(op: Opcode, t: Type) -> Option<DpKind> {
    match (op, t) {
        (Opcode::Add, Type::F64) => Some(DpKind::Add),
        (Opcode::Sub, Type::F64) => Some(DpKind::Sub),
        (Opcode::Mul, Type::F64) => Some(DpKind::Mul),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-056, REQ-TC-170
/// The operands of a float compare for `c(a, b)` and the condition code to test after it:
/// only EQ, NE, LT and LE are tested after a float compare (an unordered one clears AZ and
/// AN, sir::arith::fcmp), so > and >= swap the operands.
fn float_order(c: Cond, a: Value, b: Value) -> (Value, Value, Cc) {
    match c {
        Cond::Gt | Cond::Ge => (b, a, cond_cc(c.swap())),
        _ => (a, b, cond_cc(c)),
    }
}

// TRLC-LINKS: REQ-TC-170
/// The condition code that tests `c` after a compare of its operands.
pub fn cond_cc(c: Cond) -> Cc {
    match c {
        Cond::Eq => Cc::Eq,
        Cond::Ne => Cc::Ne,
        Cond::Lt => Cc::Lt,
        Cond::Le => Cc::Le,
        Cond::Gt => Cc::Gt,
        Cond::Ge => Cc::Ge,
    }
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-170
    /// [`Sel::arith`], with `double` addition, subtraction and multiplication as one 64-bit
    /// operation where legalize kept them (SHARC+).
    pub(super) fn arith_any(&mut self, i: &Inst, at: &[Type], t: Type) -> Result<(), Unsupported> {
        match arith_kind(i.op, t).filter(|_| crate::target::cpu().has_dp()) {
            Some(k) => {
                let (x, y) = (self.two(i.args[0]), self.two(i.args[1]));
                let d = VR::Two(self.r(), self.r());
                self.dp_emit(k, d, &[x.0, x.1, y.0, y.1]);
                self.set(i.result.unwrap(), d);
                Ok(())
            }
            None => self.arith(i, at, t),
        }
    }

    // TRLC-LINKS: REQ-TC-170
    /// [`Sel::conv`], with the conversions of [`native_conv`] as one 64-bit operation on
    /// SHARC+.
    pub(super) fn conv_any(&mut self, i: &Inst, from: Type, to: Type) -> Result<(), Unsupported> {
        let Some(k) = conv_kind(from, to).filter(|_| crate::target::cpu().has_dp()) else {
            return self.conv(i, from, to);
        };
        let src = self.vr(i.args[0]).regs();
        let d = if to == Type::F64 {
            VR::Two(self.r(), self.r())
        } else {
            VR::One(self.r())
        };
        self.dp_emit(k, d, &src);
        self.set(i.result.unwrap(), d);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-170
    /// Emits `k` from the operand registers `src` into `d`.
    fn dp_emit(&mut self, k: DpKind, d: VR, src: &[crate::mir::Reg]) {
        let mut regs = d.regs();
        regs.extend_from_slice(src);
        self.comp(Comp::Dp(k, regs));
    }

    // TRLC-LINKS: REQ-TC-170
    /// `COMP(Fx:y, Fz:w)` for a `double` comparison (PRM 20-24); returns the condition code
    /// that holds when `c(a, b)` does (see [`float_order`]).
    pub(super) fn dp_compare(&mut self, c: Cond, a: Value, b: Value) -> Cc {
        let (x, y, cc) = float_order(c, a, b);
        let (x, y) = (self.two(x), self.two(y));
        self.comp(Comp::Dp(DpKind::Comp, vec![x.0, x.1, y.0, y.1]));
        cc
    }

    // TRLC-LINKS: REQ-TC-056, REQ-TC-170
    /// `COMP(Fx, Fy)` for a `float` or `__f40` comparison (an `__f40` one in 40-bit mode: BIT
    /// does not change ASTAT); returns the condition code that holds when `c(a, b)` does.
    pub(super) fn float_compare(&mut self, c: Cond, a: Value, b: Value) -> Cc {
        let (x, y, cc) = float_order(c, a, b);
        let (p, q) = (self.one(x), self.one(y));
        if self.ty(a) == Type::F40 {
            let _ = self.with_rnd40(|me| {
                me.comp(Comp::FComp(p, q));
                Ok(())
            });
        } else {
            self.comp(Comp::FComp(p, q));
        }
        cc
    }
}
