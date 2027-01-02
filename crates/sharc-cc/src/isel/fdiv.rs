// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! Exact inline `f32` division and square root (`div` / `sqrt` without `fast`, kept by
//! crate::legalize in the blocks of [`inline_blocks`], not at -Os): bit-identical to `sir::arith::fdiv` / `fsqrt` (FMode::ABI,
//! the run-time routines `__sharc_fdiv` / `__sharc_fsqrt`), without a call on the normal path,
//! so they also fit hardware loops.
//!
//! Division `q = RN24(A / B)` of the significands A, B in [2^23, 2^24) (design study
//! research/compiler-ideas/fdiv, DESIGN.md section 3): a Goldschmidt estimate in 40-bit mode
//! (RECIPS seed, PGR 11-41, two steps). Seed error <= 2^-8 leaves <= 2^-32 after
//! two squarings; even allowing 16 units of 2^-32 for 40-bit rounding, the scaled
//! estimate is within 1/2 of Q = A 2^k / B. Only A == B can cross a binade boundary,
//! where either scale is exact for Q. Truncating the positive estimate therefore
//! gives RN(Q) or RN(Q) - 1 without a biased 40-bit constant. One exact integer
//! test decides: `t = A 2^(k+1) - (2 q0 + 1) B` (|t| < 3B < 2^26, so exact modulo 2^32;
//! never 0: a tie would need v2(B) >= 24), `q0 += 1` iff t > 0. Compare the reduced
//! remainder t + B with B so the condition ignores overflow in the wrapping subtraction.
//! `FLOAT q0 BY e - k` then rounds nothing (q0 <= 2^24) and flushes or overflows as sir does,
//! COPYSIGN with a * b keeps the sign of a flushed zero.
//!
//! Square root (section 4): RSQRTS seed (PGR 11-43) and three Newton steps for 1/sqrt x in
//! the form `y' = 0.5 y (3 - (x y) y)`. Round the estimate to binary32 and correct
//! its encoding by at most one unit using the exact low word of the squared residual.
//!
//! Zero, denormal, infinite and NaN operands take the per-site stub of [`Comp::Fixup`]
//! (`IF GE CALL`, at the end of the sequence, which ran harmlessly on them: no float
//! exception interrupt is enabled, docs/abi.md). The constants are set once at the function
//! entry when a site is inside a loop ([`Sel::fx_consts`]; the register allocator
//! rematerialises or spills them), else at each site.

use super::Sel;
use crate::legalize::Unsupported;
use crate::mir::{Cc, Comp, Fixup, Op1, Op2, Reg, MI};
use sir::arith::MulFmt;
use sir::{Function, Opcode, Type};

/// The constants of the inline sequences, in registers from the function entry when a
/// division or square root lies on a cycle of the control flow graph (a loop), else `None`:
/// each site then sets its own (a function entry that does not divide on its common path
/// should not pay for them, libm's fmodf measured +14 %).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Consts {
    /// 23 (integer).
    k23: Option<Reg>,
    /// 2.0 (exact in a single word).
    two: Option<Reg>,
    /// 0.5 and 3.0.
    half: Option<Reg>,
    three: Option<Reg>,
    /// 0x0080_0000 and 0x7EFF_FFFF: `x - 2^23 <= 0x7EFF_FFFF` (unsigned) iff the bits of x
    /// are a positive normal number.
    kmin: Option<Reg>,
    kmax: Option<Reg>,
}

/// The operands of an inline division `a / b` in the forms its steps need.
struct DivOperands {
    a: Reg,
    b: Reg,
    /// The significands A and B, with bit 31 set.
    ma: Reg,
    mb: Reg,
    /// 2A and 2B.
    a2: Reg,
    b2: Reg,
    /// 2B as a 40-bit float.
    fd: Reg,
    early: Option<DivEarly>,
}

/// What an expanded loop computes before the estimate, a compact region after it.
struct DivEarly {
    /// The difference of the exponents.
    e: Reg,
    /// B.
    bb: Reg,
    /// 2A as a 40-bit float.
    fnum: Reg,
}

/// The estimate of a division: the quotient `q` scaled by 2^`k`, never above the exact one.
struct DivEstimate {
    k: Reg,
    q: Reg,
    /// `a * b`, which has the sign, in expanded loops; the exponent of `a` in compact regions.
    temp: Reg,
}

// TRLC-LINKS: REQ-TC-056
/// The blocks of `f` on a cycle (each reaches itself).
fn cyclic(f: &Function) -> Vec<bool> {
    let n = f.blocks.len();
    let succ: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|b| {
            b.term
                .targets()
                .iter()
                .map(|t| t.block.0 as usize)
                .collect()
        })
        .collect();
    (0..n)
        .map(|s| {
            let mut seen = vec![false; n];
            let mut stack = succ[s].clone();
            while let Some(b) = stack.pop() {
                if b == s {
                    return true;
                }
                if b < n && !seen[b] {
                    seen[b] = true;
                    stack.extend(succ[b].iter().copied());
                }
            }
            false
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-056
/// The blocks of `f` whose exact `f32` divisions and square roots crate::legalize keeps for
/// the inline expansion: those on a cycle (loops: no call in the body, so hardware loops and
/// no caller-saved spills), and those every path from the entry to a return passes through
/// (the sequence's registers are paid for only when it runs). A division on a conditional
/// path outside loops stays a call: its ~10 temporaries would cost callee-saved registers on
/// the paths that do not divide (libm tanhf +14 % on a waveshaper, fmodf +10 % measured).
pub(crate) fn inline_blocks(f: &Function) -> Vec<bool> {
    let cyc = cyclic(f);
    // Speed requested within a size build: spend words only in loops, where
    // a call also forces live accumulators across the caller-save boundary.
    if f.attrs.compact_calls {
        return cyc;
    }
    let every = on_every_path(f);
    cyc.iter().zip(every).map(|(c, e)| *c || e).collect()
}

// TRLC-LINKS: REQ-TC-056
/// The reachable blocks of `f` that dominate every return block (none if there is no return).
fn on_every_path(f: &Function) -> Vec<bool> {
    let idom = sir::verify::idoms(f);
    let rets: Vec<sir::Block> = (0..f.blocks.len())
        .filter(|&b| matches!(f.blocks[b].term, sir::Term::Ret(_)))
        .map(|b| sir::Block(b as u32))
        .collect();
    (0..f.blocks.len())
        .map(|b| {
            let reachable = b == 0 || idom[b].is_some();
            let blk = sir::Block(b as u32);
            let dominates_all = rets.iter().all(|r| sir::verify::dominates(&idom, blk, *r));
            reachable && !rets.is_empty() && dominates_all
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-056
/// Which exact `f32` operation `i` is: Some(true) a division, Some(false) a square root
/// (scalars and two-lane vectors), None neither.
fn exact_op(i: &sir::Inst) -> Option<bool> {
    let f32_lanes = matches!(i.ty, Some(Type::F32) | Some(Type::V2(sir::Scalar::F32)));
    match i.op {
        Opcode::Div if f32_lanes && !i.flags.fast => Some(true),
        Opcode::Sqrt if f32_lanes && !i.flags.fast => Some(false),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-056
/// Whether `f` has an exact `f32` division, and a square root, after legalisation
/// (crate::legalize keeps them only when they are inline) inside a loop.
fn needs_in_loop(f: &Function) -> (bool, bool) {
    let ops: Vec<bool> = f
        .blocks
        .iter()
        .zip(cyclic(f))
        .filter(|(_, on)| *on)
        .flat_map(|(b, _)| b.insts.iter().filter_map(exact_op))
        .collect();
    (ops.contains(&true), ops.contains(&false))
}

impl Sel<'_> {
    // TRLC-LINKS: REQ-TC-056
    /// Sets the constants of the function's inline divisions and square roots at its entry,
    /// when some are inside a loop.
    pub(super) fn fx_consts(&mut self) {
        let (div, sqrt) = needs_in_loop(self.f);
        if sqrt {
            self.fx.half = Some(self.li(0x3F00_0000));
            self.fx.three = Some(self.li(0x4040_0000));
            self.fx.kmin = Some(self.li(0x0080_0000));
            self.fx.kmax = Some(self.li(0x7EFF_FFFF));
        }
        if div {
            self.fx.k23 = Some(self.li(23));
            self.fx.two = Some(self.li(0x4000_0000));
        }
    }

    // TRLC-LINKS: REQ-TC-056
    /// A constant: the hoisted register, or a load here.
    fn fx_li(&mut self, c: Option<Reg>, n: u32) -> Reg {
        c.unwrap_or_else(|| self.li(n))
    }

    // TRLC-LINKS: REQ-TC-056
    /// `m = x * y; a = p - q` (independent), adjacent and with the register-group
    /// preferences of a multiplier/ALU multifunction instruction (PGR 11-92, crate::bundle),
    /// which the packer forms after allocation when they are met. (A bundle made here, before
    /// allocation, keeps all four operands live at once and spilled in measurements.)
    fn fx_pair(&mut self, (x, y): (Reg, Reg), (p, q): (Reg, Reg)) -> (Reg, Reg) {
        self.fx_mul_alu((x, y), Op2::FSub, (p, q))
    }

    // TRLC-LINKS: REQ-TC-056
    fn fx_mul_alu(&mut self, (x, y): (Reg, Reg), op: Op2, (p, q): (Reg, Reg)) -> (Reg, Reg) {
        let (m, a) = (self.r(), self.r());
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, m, x, y));
        let alu = MI::Comp(None, Comp::Op2(op, a, p, q));
        // The function-wide constants get no preference: one register group for them all
        // through the function costs more (spills) than an occasional unpaired step.
        let fixed = [self.fx.two, self.fx.half, self.fx.three];
        for (r, mask) in crate::bundle::loop_prefs(&[vec![&mul, &alu]]) {
            let Reg::V(v) = r else { continue };
            if fixed.contains(&Some(r)) {
                continue;
            }
            let w = self.mf.prefs.entry(v).or_insert(0xFFFF);
            if *w & mask != 0 {
                *w &= mask;
            }
        }
        self.emit(mul);
        self.emit(alu);
        (m, a)
    }

    // TRLC-LINKS: REQ-TC-056
    /// `a / b` for f32 operands in R registers, correctly rounded as `sir::arith::fdiv`.
    pub(super) fn fdiv_exact(&mut self, a: Reg, b: Reg) -> Result<Reg, Unsupported> {
        self.inplace = None;
        let k23 = self.fx_li(self.fx.k23, 23);
        let two = self.fx_li(self.fx.two, 0x4000_0000);
        let o = self.fdiv_operands(a, b);
        let est = self.fdiv_estimate(&o, (k23, two))?;
        let (f0, sg) = self.fdiv_round(&o, &est);
        let d = self.op2(Op2::FCopysign, f0, sg);
        // MANT is 0 (zero, denormal) or all ones (inf, NaN) for a special operand, and has
        // bit 31 set otherwise: MAX(Ma, Mb) + 1 >= 0 iff an operand is special.
        let m = self.op2(Op2::Max, o.ma, o.mb);
        let _ = self.op1(Op1::Inc, m);
        self.emit(MI::Comp(
            Some(Cc::Ge),
            Comp::Fixup(Fixup::Div, d, vec![a, b, o.ma]),
        ));
        Ok(d)
    }

    // TRLC-LINKS: REQ-TC-056
    /// An integer below 2^25 as an exact 40-bit float.
    fn fdiv_widen(&mut self, x: Reg) -> Reg {
        let f = self.op1(Op1::Float, x);
        self.wide40(f)
    }

    // TRLC-LINKS: REQ-TC-056
    /// Compact speed regions disable unrolling and inlining. The exponent and the midpoint are
    /// deferred there; the same schedule spills in expanded loops (WaveNet).
    fn fdiv_operands(&mut self, a: Reg, b: Reg) -> DivOperands {
        let ma = self.op1(Op1::Mant, a);
        let mb = self.op1(Op1::Mant, b);
        let (a2, b2, fd, early) = if self.f.attrs.compact_calls {
            let b2 = self.op1(Op1::LshiftI(-7), mb);
            let fd = self.fdiv_widen(b2);
            let a2 = self.op1(Op1::LshiftI(-7), ma);
            (a2, b2, fd, None)
        } else {
            let ea = self.op1(Op1::Fext(23, 8, false), a);
            let eb = self.op1(Op1::Fext(23, 8, false), b);
            let e = self.op2(Op2::Sub, ea, eb);
            let a2 = self.op1(Op1::LshiftI(-7), ma);
            let b2 = self.op1(Op1::LshiftI(-7), mb);
            let bb = self.op1(Op1::LshiftI(-8), mb);
            let fd = self.fdiv_widen(b2);
            let fnum = self.fdiv_widen(a2);
            (a2, b2, fd, Some(DivEarly { e, bb, fnum }))
        };
        DivOperands {
            a,
            b,
            ma,
            mb,
            a2,
            b2,
            fd,
            early,
        }
    }

    // TRLC-LINKS: REQ-TC-056
    /// The truncated quotient of the mantissas from a RECIPS seed and two refinements.
    fn fdiv_estimate(
        &mut self,
        o: &DivOperands,
        (k23, two): (Reg, Reg),
    ) -> Result<DivEstimate, Unsupported> {
        let (k, q, temp) = (self.r(), self.r(), self.r());
        let (fd, early) = (o.fd, o.early.as_ref());
        self.with_rnd40(|me| {
            // 2A is even and below 2^25, so the conversion is exact in either
            // mode. Its integer shift can fill the RND32 transition slot.
            let fnum = early.map_or_else(|| me.fdiv_widen(o.a2), |e| e.fnum);
            let s = me.op1(Op1::Recips, fd);
            let d1 = me.op2(Op2::FMul, s, fd);
            let (n1, r1) = me.fx_pair((s, fnum), (two, d1));
            let d2 = me.op2(Op2::FMul, r1, d1);
            let (n2, r2) = me.fx_pair((r1, n1), (two, d2));
            // Separate the paired results from their simultaneous use. Compact
            // loops can pair the sign product with the final FLOAT instead.
            if early.is_some() {
                me.comp(Comp::Op2(Op2::FMul, temp, o.a, o.b));
            } else {
                // LOGB is independent and avoids the fixed-after-FMUL stall.
                me.comp(Comp::Op1(Op1::Logb, temp, o.a));
            }
            let est = me.op2(Op2::FMul, r2, n2);
            let l = me.op1(Op1::Logb, est); // -1 or 0
            me.comp(Comp::Op2(Op2::Sub, k, k23, l)); // 24 if A < B, else 23
            me.comp(Comp::Op2(Op2::TruncBy, q, est, k));
            Ok(())
        })?;
        Ok(DivEstimate { k, q, temp })
    }

    // TRLC-LINKS: REQ-TC-056
    /// Rounds the quotient and scales it: the magnitude and a register with the sign.
    /// t = A 2^(k+1) - B - 2 q0 B (mod 2^32); q0 += 1 iff t > 0 (t != 0).
    fn fdiv_round(&mut self, o: &DivOperands, est: &DivEstimate) -> (Reg, Reg) {
        let &DivEstimate { k, q, temp } = est;
        let t1 = self.op2(Op2::Lshift, o.a2, k);
        let p = self.op2(Op2::Mul(MulFmt::SSI, false), q, o.b2);
        if let Some(&DivEarly { e, bb, .. }) = o.early.as_ref() {
            // Consume B before the product in expanded loops to avoid extending
            // its live range (WaveNet). PASS clears the wrapped subtraction's AV.
            let t2 = self.op2(Op2::Sub, t1, bb);
            let t3 = self.op2(Op2::Sub, t2, p);
            let _ = self.op1(Op1::Pass, t3);
            self.emit(MI::Comp(Some(Cc::Ge), Comp::Op1(Op1::Inc, q, q)));
            let ek = self.op2(Op2::Sub, e, k);
            (self.op2(Op2::FloatBy, q, ek), temp)
        } else {
            let bb = self.op1(Op1::LshiftI(-8), o.mb);
            let remainder = self.op2(Op2::Sub, t1, p);
            self.comp(Comp::Comp(remainder, bb));
            self.emit(MI::Comp(Some(Cc::Gt), Comp::Op1(Op1::Inc, q, q)));
            let eb = self.op1(Op1::Logb, o.b);
            let e = self.op2(Op2::Sub, temp, eb);
            let ek = self.op2(Op2::Sub, e, k);
            let (sg, f0) = self.fx_mul_alu((o.a, o.b), Op2::FloatBy, (q, ek));
            (f0, sg)
        }
    }

    // TRLC-LINKS: REQ-TC-056
    /// Bounded-error binary32 root, with the ABI special values. RSQRTS has four-bit
    /// accuracy (PGR 11-43); three refinements give relative error < 2^-21, including
    /// binary32 rounding (sir::arith::fsqrt_fast). No MODE1 changes or exact correction.
    pub(super) fn fsqrt_fast(&mut self, x: Reg) -> Result<Reg, Unsupported> {
        self.inplace = None;
        let half = self.li(0x3f00_0000);
        let three = self.li(0x4040_0000);
        let mut y = self.op1(Op1::Rsqrts, x);
        for _ in 0..2 {
            let g = self.op2(Op2::FMul, x, y);
            let t = self.op2(Op2::FMul, g, y);
            let (hy, r) = self.fx_pair((half, y), (three, t));
            y = self.op2(Op2::FMul, hy, r);
        }
        let g = self.op2(Op2::FMul, x, y);
        let t = self.op2(Op2::FMul, g, y);
        let (hg, r) = self.fx_pair((half, g), (three, t));
        let d = self.op2(Op2::FMul, hg, r);
        let kmin = self.li(0x0080_0000);
        let kmax = self.li(0x7eff_ffff);
        let c = self.op2(Op2::Sub, x, kmin);
        self.comp(Comp::CompU(c, kmax));
        self.emit(MI::Comp(Some(Cc::Gt), Comp::Fixup(Fixup::Sqrt, d, vec![x])));
        Ok(d)
    }

    // TRLC-LINKS: REQ-TC-056
    /// `sqrt(x)` for an f32 operand in an R register, correctly rounded as
    /// `sir::arith::fsqrt`.
    pub(super) fn fsqrt_exact(&mut self, x: Reg) -> Result<Reg, Unsupported> {
        self.inplace = None;
        let half = self.fx_li(self.fx.half, 0x3F00_0000);
        let three = self.fx_li(self.fx.three, 0x4040_0000);
        let d = self.r();
        self.with_rnd40(|me| {
            let mut y = me.op1(Op1::Rsqrts, x);
            // RSQRTS is only four-bit accurate (PGR 11-43). Two total refinements do
            // not put q within one unit; retain both updates before the final root step.
            for _ in 0..2 {
                // (x y) y, never y^2 or 0.5 x: they under/overflow at the exponent ends.
                let g = me.op2(Op2::FMul, x, y);
                let t = me.op2(Op2::FMul, g, y);
                let (hy, r) = me.fx_pair((half, y), (three, t));
                y = me.op2(Op2::FMul, hy, r);
            }
            // The last step needs sqrt(x), not another reciprocal root: reuse g = x*y.
            // Multiplication by half is exact here (g's exponent is in [-63,64]); this
            // keeps the same 40-bit error bound, but saves one multiply.
            // Floating-point rounding boundary: PGR 3-37.
            let g = me.op2(Op2::FMul, x, y);
            let t = me.op2(Op2::FMul, g, y);
            let (hg, r) = me.fx_pair((half, g), (three, t));
            let est = me.op2(Op2::FMul, hg, r);
            me.comp(Comp::Op1(Op1::Rnd, d, est));
            Ok(())
        })?;
        // MANT gives 1.31 (PGR 11-29). For q in [2^23,2^24), the exact square
        // at this scale is the input significand shifted by 23 or 24. The
        // exponent and hidden bit both shift out of the low word. An even
        // biased exponent needs one more shift; BTST sets SZ for a clear bit.
        let n = self.op1(Op1::LshiftI(23), x);
        self.comp(Comp::Btst(x, 23));
        self.emit(MI::Comp(Some(Cc::Sz), Comp::Op1(Op1::LshiftI(1), n, n)));
        let mant = self.op1(Op1::Mant, d);
        let q = self.op1(Op1::LshiftI(-8), mant);
        let pp = self.op2(Op2::Mul(MulFmt::SSI, false), q, q);
        let t = self.op2(Op2::Sub, n, pp);
        // Compare against the squared half-ULP boundaries. If RND carried
        // into the next binade, q is 2^23 rather than 2^24. Both squares
        // vanish modulo 2^32 and the last input below 4 gives t = -2^24:
        // decrementing the encoding still selects the predecessor of 2.
        self.comp(Comp::Comp(t, q));
        self.emit(MI::Comp(Some(Cc::Gt), Comp::Op1(Op1::Inc, d, d)));
        let _ = self.op2(Op2::Add, t, q);
        self.emit(MI::Comp(Some(Cc::Le), Comp::Op1(Op1::Dec, d, d)));
        let kmin = self.fx_li(self.fx.kmin, 0x0080_0000);
        let kmax = self.fx_li(self.fx.kmax, 0x7EFF_FFFF);
        let c = self.op2(Op2::Sub, x, kmin);
        self.comp(Comp::CompU(c, kmax));
        self.emit(MI::Comp(Some(Cc::Gt), Comp::Fixup(Fixup::Sqrt, d, vec![x])));
        Ok(d)
    }
}
