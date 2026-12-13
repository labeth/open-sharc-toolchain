// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Sign-exact encodings of the rounding `f32` operations (add, subtract, multiply) for proof
//! obligations about guards (docs/design/clocking.md section 3, REQ-TC-795).
//!
//! [`crate::sem`] keeps rounding arithmetic uninterpreted, which is all a structure-preserving
//! pass needs. A superset guard needs more: "`x < y` implies `x - y` is not above zero". Here
//! every case of [`sir::arith`]'s operations that does not round is encoded exactly: NaN and
//! infinity rules, zero operands, the sign of every result, exact cancellation, a multiply
//! by one. Only the magnitude of a rounded result is an uninterpreted function, of the
//! operand magnitudes in a canonical order (so `(-a) * b` and `a * b` share it), and it is
//! never a NaN. The reference is one model of the encoding, so `unsat` is sound for the
//! reference; a `sat` answer may be spurious and proves nothing.
//!
//! Words are 32-bit patterns in the ABI float mode (round to nearest, 32-bit boundary):
//! sign bit 31, exponent bits 30..23, exponent 0 is a zero (denormals flush).

use crate::term::{Ctx, Sort, T};

const NAN: u128 = 0xFFFF_FFFF;
const INF_MAG: u128 = 0x7F80_0000;
const ONE_MAG: u128 = 0x3F80_0000;

/// The fields and classes of an operand.
struct Parts {
    neg: T,
    /// Bits 30..0.
    mag: T,
    zero: T,
    inf: T,
    nan: T,
}

// TRLC-LINKS: REQ-TC-795
fn parts(c: &mut Ctx, x: T) -> Parts {
    let neg = c.bit(x, 31);
    let mag = c.extract(30, 0, x);
    let e = c.extract(30, 23, x);
    let f = c.extract(22, 0, x);
    let (e0, e255, f0) = (c.bv(0, 8), c.bv(255, 8), c.bv(0, 23));
    let zero = c.eq(e, e0);
    let emax = c.eq(e, e255);
    let fz = c.eq(f, f0);
    let fnz = c.not(fz);
    Parts {
        neg,
        mag,
        zero,
        inf: c.and2(emax, fz),
        nan: c.and2(emax, fnz),
    }
}

// TRLC-LINKS: REQ-TC-795
/// The word with sign `neg` and magnitude bits `mag` (31 bits).
fn signed(c: &mut Ctx, neg: T, mag: T) -> T {
    let s = c.b2bv(neg, 1);
    c.concat(s, mag)
}

// TRLC-LINKS: REQ-TC-795
/// The magnitude of a rounded result: function `name` of the larger and the smaller operand
/// magnitude, with a NaN pattern replaced by infinity.
fn rounded(c: &mut Ctx, name: &str, (x, y): (&Parts, &Parts)) -> T {
    let x_hi = c.uge(x.mag, y.mag);
    let hi = c.ite(x_hi, x.mag, y.mag);
    let lo = c.ite(x_hi, y.mag, x.mag);
    let r = c.app(name, &[hi, lo], Sort::Bv(31));
    let e = c.extract(30, 23, r);
    let e255 = c.bv(255, 8);
    let over = c.eq(e, e255);
    let inf = c.bv(INF_MAG, 31);
    c.ite(over, inf, r)
}

// TRLC-LINKS: REQ-TC-795
/// `x + y` (`arith::fadd`, ABI mode) on 32-bit words.
pub fn fadd32(c: &mut Ctx, x: T, y: T) -> T {
    let (a, b) = (parts(c, x), parts(c, y));
    let same = c.eq(a.neg, b.neg);
    let differ = c.not(same);
    let both_inf = c.and(&[a.inf, b.inf, differ]);
    let nan = c.or(&[a.nan, b.nan, both_inf]);
    // Finite non-zero operands.
    let sum = rounded(c, "fx.add", (&a, &b));
    let sum = signed(c, a.neg, sum);
    let diff = rounded(c, "fx.sub", (&a, &b));
    let a_big = c.ugt(a.mag, b.mag);
    let neg = c.ite(a_big, a.neg, b.neg);
    let diff = signed(c, neg, diff);
    let cancel = c.eq(a.mag, b.mag);
    let z = c.bv(0, 32);
    let diff = c.ite(cancel, z, diff);
    let nums = c.ite(same, sum, diff);
    // Zero operands: the other operand, or a zero that is negative only if both are.
    let zneg = c.and2(a.neg, b.neg);
    let m0 = c.bv(0, 31);
    let zz = signed(c, zneg, m0);
    let az = c.ite(b.zero, zz, y);
    let r = c.ite(b.zero, x, nums);
    let r = c.ite(a.zero, az, r);
    // Infinities, then NaN.
    let inf = c.bv(INF_MAG, 31);
    let (ia, ib) = (signed(c, a.neg, inf), signed(c, b.neg, inf));
    let r = c.ite(b.inf, ib, r);
    let r = c.ite(a.inf, ia, r);
    let all = c.bv(NAN, 32);
    c.ite(nan, all, r)
}

// TRLC-LINKS: REQ-TC-795
/// `x - y` (`arith::fsub`): the sum with the sign of `y` flipped.
pub fn fsub32(c: &mut Ctx, x: T, y: T) -> T {
    let s = c.bv(1 << 31, 32);
    let ny = c.bxor(y, s);
    fadd32(c, x, ny)
}

// TRLC-LINKS: REQ-TC-795
/// `x * y` (`arith::fmul`, ABI mode) on 32-bit words.
pub fn fmul32(c: &mut Ctx, x: T, y: T) -> T {
    let (a, b) = (parts(c, x), parts(c, y));
    let neg = c.ne(a.neg, b.neg);
    let (iz, zi) = (c.and2(a.inf, b.zero), c.and2(a.zero, b.inf));
    let nan = c.or(&[a.nan, b.nan, iz, zi]);
    let r = rounded(c, "fx.mul", (&a, &b));
    // A multiply by one is exact.
    let one = c.bv(ONE_MAG, 31);
    let (a1, b1) = (c.eq(a.mag, one), c.eq(b.mag, one));
    let r = c.ite(b1, a.mag, r);
    let r = c.ite(a1, b.mag, r);
    let m0 = c.bv(0, 31);
    let any_zero = c.or2(a.zero, b.zero);
    let r = c.ite(any_zero, m0, r);
    let inf = c.bv(INF_MAG, 31);
    let any_inf = c.or2(a.inf, b.inf);
    let r = c.ite(any_inf, inf, r);
    let r = signed(c, neg, r);
    let all = c.bv(NAN, 32);
    c.ite(nan, all, r)
}
