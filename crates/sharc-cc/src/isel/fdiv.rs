// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! Exact inline `f32` division and square root (`div` / `sqrt` without `fast`, kept by
//! crate::legalize in the blocks of [`inline_blocks`], not at -Os): bit-identical to `sir::arith::fdiv` / `fsqrt` (FMode::ABI,
//! the run-time routines `__sharc_fdiv` / `__sharc_fsqrt`), without a call on the normal path,
//! so they also fit hardware loops.
//!
//! Division `q = RN24(A / B)` of the significands A, B in [2^23, 2^24) (design study
//! research/compiler-ideas/fdiv, DESIGN.md section 3): a Goldschmidt estimate in 40-bit mode
//! (RECIPS seed, PGR 11-41, two steps) with the constant `2 - 2^-27` instead of 2, which
//! biases the estimate low by about 2^-27 relative, more than its error (seed error s <= 2^-8:
//! s^4 plus six 40-bit roundings, ~2^-29.4). So `EST 2^k` lies in (Q - 1, Q] with Q =
//! A 2^k / B in [2^23, 2^24), `q0 = FIX EST BY k` is RN(Q) or RN(Q) - 1, and one exact integer
//! test decides: `t = A 2^(k+1) - (2 q0 + 1) B` (|t| < 3B < 2^26, so exact modulo 2^32;
//! never 0: a tie would need v2(B) >= 24), `q0 += 1` iff t > 0. The sign test needs a PASS
//! first: after a subtraction whose operands wrapped, GE tests AN xor AV (PGR table 4-37).
//! `FLOAT q0 BY e - k` then rounds nothing (q0 <= 2^24) and flushes or overflows as sir does,
//! COPYSIGN with a * b keeps the sign of a flushed zero.
//!
//! Square root (section 4): RSQRTS seed (PGR 11-43) and three Newton steps for 1/sqrt x in
//! the form `y' = 0.5 y (3 - (x y) y)`, the last with `3 - 2^-25` (bias -2^-26), `EST = x y`,
//! `q0 = FIX EST BY k`; the significand squared `N = MANT x << (16 - lsb(biased exp))` is
//! Q^2 at q0's scale, so `q0 += 1` iff N > q0 (q0 + 1) (integers, no ties).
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

/// 2 - 2^-27 as 2.0 - 2^-27 (singles 0x40000000, 0x32000000), the biased Goldschmidt constant.
const TWOB: (u32, u32) = (0x4000_0000, 0x3200_0000);
/// 3 - 2^-25 (singles 0x40400000, 0x33000000), the biased last Newton step of the square root.
const THREEB: (u32, u32) = (0x4040_0000, 0x3300_0000);

/// The constants of the inline sequences, in registers from the function entry when a
/// division or square root lies on a cycle of the control flow graph (a loop), else `None`:
/// each site then sets its own (a function entry that does not divide on its common path
/// should not pay for them, libm's fmodf measured +14 %).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Consts {
    /// 23 (integer).
    k23: Option<Reg>,
    /// 2 - 2^-27 (40-bit float).
    twob: Option<Reg>,
    /// 16 (integer).
    k16: Option<Reg>,
    /// 0.5, 3.0 and 3 - 2^-25 (40-bit float).
    half: Option<Reg>,
    three: Option<Reg>,
    threeb: Option<Reg>,
    /// 0x0080_0000 and 0x7EFF_FFFF: `x - 2^23 <= 0x7EFF_FFFF` (unsigned) iff the bits of x
    /// are a positive normal number.
    kmin: Option<Reg>,
    kmax: Option<Reg>,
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
        Opcode::Sqrt if f32_lanes => Some(false),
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
        if !(div || sqrt) {
            return;
        }
        self.fx.k23 = Some(self.li(23));
        if sqrt {
            self.fx.k16 = Some(self.li(16));
            self.fx.half = Some(self.li(0x3F00_0000));
            self.fx.three = Some(self.li(0x4040_0000));
            self.fx.kmin = Some(self.li(0x0080_0000));
            self.fx.kmax = Some(self.li(0x7EFF_FFFF));
        }
        let twob = div.then(|| self.wide_pre(TWOB));
        let threeb = sqrt.then(|| self.wide_pre(THREEB));
        let _ = self.with_rnd40(|me| {
            me.fx.twob = twob.map(|w| me.wide_set(w));
            me.fx.threeb = threeb.map(|w| me.wide_set(w));
            Ok(())
        });
    }

    // TRLC-LINKS: REQ-TC-056
    /// Before a 40-bit window: the two singles whose 40-bit difference is a wide constant.
    fn wide_pre(&mut self, (a, b): (u32, u32)) -> (Reg, Reg) {
        (self.li(a), self.li(b))
    }

    // TRLC-LINKS: REQ-TC-056
    /// Inside a 40-bit window: the wide constant (exact: 27 or 25 fraction bits).
    fn wide_set(&mut self, (x, y): (Reg, Reg)) -> Reg {
        let d = self.r();
        if let Reg::V(v) = d {
            self.mf.wide.insert(v);
        }
        self.comp(Comp::Op2(Op2::FSub, d, x, y));
        d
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
        let (m, a) = (self.r(), self.r());
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, m, x, y));
        let alu = MI::Comp(None, Comp::Op2(Op2::FSub, a, p, q));
        // The function-wide constants get no preference: one register group for them all
        // through the function costs more (spills) than an occasional unpaired step.
        let fixed = [self.fx.twob, self.fx.half, self.fx.three, self.fx.threeb];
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
        let twob_src = self.fx.twob.ok_or_else(|| self.wide_pre(TWOB));
        let ma = self.op1(Op1::Mant, a);
        let mb = self.op1(Op1::Mant, b);
        let ea = self.op1(Op1::Fext(23, 8, false), a);
        let eb = self.op1(Op1::Fext(23, 8, false), b);
        let e = self.op2(Op2::Sub, ea, eb);
        let a2 = self.op1(Op1::LshiftI(-7), ma); // 2A
        let b2 = self.op1(Op1::LshiftI(-7), mb); // 2B
        let bb = self.op1(Op1::LshiftI(-8), mb); // B
        let fd = self.op1(Op1::Float, b2);
        let fd = self.wide40(fd);
        let fnum = self.op1(Op1::Float, a2);
        let fnum = self.wide40(fnum);
        let (k, q, sg) = (self.r(), self.r(), self.r());
        self.with_rnd40(|me| {
            let twob = twob_src.unwrap_or_else(|w| me.wide_set(w));
            let s = me.op1(Op1::Recips, fd);
            let d1 = me.op2(Op2::FMul, s, fd);
            let (n1, r1) = me.fx_pair((s, fnum), (twob, d1));
            let d2 = me.op2(Op2::FMul, r1, d1);
            let (n2, r2) = me.fx_pair((r1, n1), (twob, d2));
            // the sign source a * b here: the estimate's operands are then not both from
            // the previous instruction (2146x stall)
            me.comp(Comp::Op2(Op2::FMul, sg, a, b));
            let est = me.op2(Op2::FMul, r2, n2);
            let l = me.op1(Op1::Logb, est); // -1 or 0
            me.comp(Comp::Op2(Op2::Sub, k, k23, l)); // 24 if A < B, else 23
            me.comp(Comp::Op2(Op2::FixBy, q, est, k));
            Ok(())
        })?;
        // t = A 2^(k+1) - B - 2 q0 B (mod 2^32); q0 += 1 iff t > 0 (t != 0).
        let t1 = self.op2(Op2::Lshift, a2, k);
        let p = self.op2(Op2::Mul(MulFmt::SSI, false), q, b2);
        let t2 = self.op2(Op2::Sub, t1, bb);
        let t3 = self.op2(Op2::Sub, t2, p);
        let _ = self.op1(Op1::Pass, t3);
        self.emit(MI::Comp(Some(Cc::Ge), Comp::Op1(Op1::Inc, q, q)));
        let ek = self.op2(Op2::Sub, e, k);
        let f0 = self.op2(Op2::FloatBy, q, ek);
        let d = self.op2(Op2::FCopysign, f0, sg);
        // MANT is 0 (zero, denormal) or all ones (inf, NaN) for a special operand, and has
        // bit 31 set otherwise: MAX(Ma, Mb) + 1 >= 0 iff an operand is special.
        let m = self.op2(Op2::Max, ma, mb);
        let _ = self.op1(Op1::Inc, m);
        self.emit(MI::Comp(
            Some(Cc::Ge),
            Comp::Fixup(Fixup::Div, d, vec![a, b, ma]),
        ));
        Ok(d)
    }

    // TRLC-LINKS: REQ-TC-056
    /// `sqrt(x)` for an f32 operand in an R register, correctly rounded as
    /// `sir::arith::fsqrt`.
    pub(super) fn fsqrt_exact(&mut self, x: Reg) -> Result<Reg, Unsupported> {
        self.inplace = None;
        let k23 = self.fx_li(self.fx.k23, 23);
        let k16 = self.fx_li(self.fx.k16, 16);
        let half = self.fx_li(self.fx.half, 0x3F00_0000);
        let three = self.fx_li(self.fx.three, 0x4040_0000);
        let kmin = self.fx_li(self.fx.kmin, 0x0080_0000);
        let kmax = self.fx_li(self.fx.kmax, 0x7EFF_FFFF);
        let threeb_src = self.fx.threeb.ok_or_else(|| self.wide_pre(THREEB));
        let mx = self.op1(Op1::Mant, x);
        let p = self.op1(Op1::Fext(23, 1, false), x); // LSB of the biased exponent
        let s = self.op2(Op2::Sub, k16, p);
        let (k, q) = (self.r(), self.r());
        self.with_rnd40(|me| {
            let threeb = threeb_src.unwrap_or_else(|w| me.wide_set(w));
            let mut y = me.op1(Op1::Rsqrts, x);
            for c in [three, three, threeb] {
                // (x y) y, never y^2 or 0.5 x: they under/overflow at the exponent ends.
                let g = me.op2(Op2::FMul, x, y);
                let t = me.op2(Op2::FMul, g, y);
                let (hy, r) = me.fx_pair((half, y), (c, t));
                y = me.op2(Op2::FMul, hy, r);
            }
            let est = me.op2(Op2::FMul, x, y);
            let l = me.op1(Op1::Logb, est);
            me.comp(Comp::Op2(Op2::Sub, k, k23, l));
            me.comp(Comp::Op2(Op2::FixBy, q, est, k));
            Ok(())
        })?;
        // N = MANT x << s is Q^2 at q0's scale; q0 += 1 iff N > q0 (q0 + 1) (mod 2^32).
        let q1 = self.op1(Op1::Inc, q);
        let pp = self.op2(Op2::Mul(MulFmt::SSI, false), q, q1);
        let n = self.op2(Op2::Lshift, mx, s);
        let t = self.op2(Op2::Sub, n, pp);
        let _ = self.op1(Op1::Pass, t);
        self.emit(MI::Comp(Some(Cc::Gt), Comp::Op1(Op1::Inc, q, q)));
        let sc = self.op1(Op1::Neg, k); // L - 23
        let d = self.op2(Op2::FloatBy, q, sc);
        let c = self.op2(Op2::Sub, x, kmin);
        self.comp(Comp::CompU(c, kmax));
        self.emit(MI::Comp(Some(Cc::Gt), Comp::Fixup(Fixup::Sqrt, d, vec![x])));
        Ok(d)
    }
}
