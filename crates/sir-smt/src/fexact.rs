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

// TRLC-LINKS: REQ-TC-935
/// One stage of a 32-bit normaliser: shifts `v` left by `k` when its top `k` bits are
/// zero, returning the shifted value and a 1-bit flag for whether the shift took place.
fn norm_step(c: &mut Ctx, v: T, k: u32) -> (T, T) {
    let top = c.extract(31, 32 - k, v);
    let zk = c.bv(0, k);
    let z = c.eq(top, zk);
    let lo = c.extract(31 - k, 0, v);
    let shifted = c.concat(lo, zk);
    (c.ite(z, shifted, v), c.b2bv(z, 1))
}

// TRLC-LINKS: REQ-TC-935
/// Normalises non-zero 32-bit unsigned magnitude `mag` so bit 31 is 1, returning the
/// shifted value and the 5-bit leading-zero count.
fn normalise(c: &mut Ctx, mag: T) -> (T, T) {
    let (v, b4) = norm_step(c, mag, 16);
    let (v, b3) = norm_step(c, v, 8);
    let (v, b2) = norm_step(c, v, 4);
    let (v, b1) = norm_step(c, v, 2);
    let (v, b0) = norm_step(c, v, 1);
    let hi = c.concat(b4, b3);
    let mid = c.concat(b2, b1);
    let hm = c.concat(hi, mid);
    (v, c.concat(hm, b0))
}

// TRLC-LINKS: REQ-TC-935
/// Bit-exact `conv i32 -> f32` (`interp::int_to_float`, ABI round-to-nearest-even) on a
/// 32-bit signed integer.
pub fn i32_to_f32(c: &mut Ctx, x: T) -> T {
    let z32 = c.bv(0, 32);
    let zero = c.eq(x, z32);
    let neg = c.bit(x, 31);
    let nx = c.neg(x);
    let mag = c.ite(neg, nx, x);
    let (v, lz) = normalise(c, mag);
    let e158 = c.bv(158, 8);
    let lz8 = c.zext(lz, 3);
    let exp = c.sub(e158, lz8);
    let frac = c.extract(30, 8, v);
    let lsb = c.bit(v, 8);
    let guard = c.bit(v, 7);
    let tail = c.extract(6, 0, v);
    let z7 = c.bv(0, 7);
    let sticky = c.ne(tail, z7);
    let tie = c.or2(sticky, lsb);
    let up = c.and2(guard, tie);
    let body = c.concat(exp, frac);
    let one31 = c.bv(1, 31);
    let inc = c.add(body, one31);
    let body = c.ite(up, inc, body);
    let res = signed(c, neg, body);
    c.ite(zero, z32, res)
}

// TRLC-LINKS: REQ-TC-935
/// Bit-exact `conv f32 -> i32` (`interp::float_to_int`, SHARC `TRUNC` without saturation:
/// toward zero, overflow and NaN as `0xFFFF_FFFF`) on a 32-bit float word.
pub fn f32_to_i32(c: &mut Ctx, x: T) -> T {
    let neg = c.bit(x, 31);
    let e = c.extract(30, 23, x);
    let f = c.extract(22, 0, x);
    let one1 = c.bv(1, 1);
    let z8 = c.bv(0, 8);
    let sig24 = c.concat(one1, f);
    let sig = c.concat(sig24, z8);
    let e158 = c.bv(158, 8);
    let sh8 = c.sub(e158, e);
    let sh = c.zext(sh8, 24);
    let mag = c.lshr(sig, sh);
    let nmag = c.neg(mag);
    let val = c.ite(neg, nmag, mag);
    let e127 = c.bv(127, 8);
    let small = c.ult(e, e127);
    let z32 = c.bv(0, 32);
    let val = c.ite(small, z32, val);
    let over = c.uge(e, e158);
    let all1 = c.bv(0xFFFF_FFFF, 32);
    let val = c.ite(over, all1, val);
    let z23 = c.bv(0, 23);
    let f0 = c.eq(f, z23);
    let is158 = c.eq(e, e158);
    let min_i32 = c.and(&[neg, is158, f0]);
    let minv = c.bv(0x8000_0000, 32);
    c.ite(min_i32, minv, val)
}
