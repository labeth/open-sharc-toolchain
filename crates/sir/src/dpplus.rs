// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The `double` semantics of a target: IEEE binary64 (the soft-double helpers of the
//! ADSP-2146x and the host, [`crate::arith::f64_canon`]) or the SHARC+ 64-bit floating-point
//! hardware, which `-mcpu=adsp-2156x` code uses for `+`, `-`, `*` and the float and `int`
//! conversions (libsharc-rt sharcplus/dp.s).
//!
//! SHARC+ semantics, SHARC+ Core Programming Reference rev 1.5 ("PRM") ch. 20 and 23, in the
//! ABI's MODE1 (round to nearest, no ALU saturation, RND32 set):
//! - denormal inputs are flushed to zero of the same sign (PRM 20-22..20-36);
//! - a NaN input gives a result of all ones (PRM 20-22); for multiplies the PRM gives the
//!   sign rule of its 23-2 note (the sign of the NaN operand, the OR of both signs), taken here
//!   with the other bits all ones (docs/open-questions.md #sp-double);
//! - results are rounded to nearest with an unbounded exponent; an exponent above 1023 gives
//!   infinity and below -1022 gives zero of the result's sign ("post-rounded overflow",
//!   "post-rounded denormal", PRM 20-22);
//! - `TRUNC` (double to `int`) rounds toward zero; out of range, infinite and NaN inputs give
//!   all ones (0xFFFFFFFF, PRM 20-30..20-31, ALUSAT clear);
//! - `CVT` to single rounds to nearest; post-rounded exponents below -126 give zero, above 127
//!   infinity; NaN gives all ones (PRM 20-36);
//! - `CVT` from single and `FLOAT` from `int` are exact; a single NaN gives all ones.
//!
//! The model is per thread ([`with_model`]), as the target is in sharc-cc: the interpreter and
//! constant folding read it through [`op`] and the conversion hooks.

use crate::ir::Opcode;
use crate::Val;
use std::cell::Cell;

/// Which `double` arithmetic the interpreter uses.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum DoubleModel {
    /// IEEE 754 binary64 with subnormals, canonical NaN (the 2146x soft double).
    #[default]
    Ieee,
    /// The SHARC+ 64-bit floating-point hardware.
    SharcPlus,
}

thread_local! {
    static MODEL: Cell<DoubleModel> = const { Cell::new(DoubleModel::Ieee) };
}

// TRLC-LINKS: REQ-TC-094
/// Runs `f` with `m` as this thread's `double` model.
pub fn with_model<T>(m: DoubleModel, f: impl FnOnce() -> T) -> T {
    let prev = MODEL.with(|c| c.replace(m));
    let r = f();
    MODEL.with(|c| c.set(prev));
    r
}

// TRLC-LINKS: REQ-TC-094
/// The model in effect.
pub fn model() -> DoubleModel {
    MODEL.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-094
fn plus() -> bool {
    model() == DoubleModel::SharcPlus
}

/// All ones: the NaN result of the SHARC+ ALU.
pub const ALL_ONES: u64 = u64::MAX;
const SIGN: u64 = 1 << 63;
const EXP: u64 = 0x7FF << 52;

// TRLC-LINKS: REQ-TC-094
fn is_nan(b: u64) -> bool {
    b & EXP == EXP && b & !(SIGN | EXP) != 0
}

// TRLC-LINKS: REQ-TC-094
/// A denormal flushed to zero of its sign.
pub fn ftz(b: u64) -> u64 {
    if b & EXP == 0 {
        b & SIGN
    } else {
        b
    }
}

// TRLC-LINKS: REQ-TC-094
/// A result below the smallest normal becomes zero of its sign (the exact cases of add and
/// subtract; [`mul`] rounds with an unbounded exponent first).
fn flush_result(r: f64) -> u64 {
    if r != 0.0 && r.abs() < f64::MIN_POSITIVE {
        r.to_bits() & SIGN
    } else {
        r.to_bits()
    }
}

// TRLC-LINKS: REQ-TC-094
/// `Fm:n = Fx:y + Fz:w` (PRM 20-22). The exact sum of two normal numbers below 2^-1022 is a
/// multiple of 2^-1074, so the host's IEEE result is the unbounded-exponent one there.
pub fn add(a: u64, b: u64) -> u64 {
    if is_nan(a) || is_nan(b) {
        return ALL_ONES;
    }
    let s = f64::from_bits(ftz(a)) + f64::from_bits(ftz(b));
    if s.is_nan() {
        return ALL_ONES; // opposite infinities (AI, PRM 20-22)
    }
    flush_result(s)
}

// TRLC-LINKS: REQ-TC-094
/// `Fm:n = Fx:y - Fz:w` (PRM 20-23).
pub fn sub(a: u64, b: u64) -> u64 {
    if is_nan(b) {
        return ALL_ONES;
    }
    add(a, b ^ SIGN)
}

// TRLC-LINKS: REQ-TC-094
/// The NaN result of a multiply with a NaN operand: all ones with the sign of the NaN
/// operand, or the OR of both signs (PRM 23-2 note).
fn mul_nan(a: u64, b: u64) -> Option<u64> {
    let sign_of = |x: u64| if is_nan(x) { x & SIGN } else { 0 };
    (is_nan(a) || is_nan(b)).then(|| ALL_ONES & !SIGN | sign_of(a) | sign_of(b))
}

// TRLC-LINKS: REQ-TC-094
/// `Fm:n = Fx:y * Fz:w` (PRM 23-2): rounded with an unbounded exponent.
pub fn mul(a: u64, b: u64) -> u64 {
    if let Some(n) = mul_nan(a, b) {
        return n;
    }
    let (x, y) = (f64::from_bits(ftz(a)), f64::from_bits(ftz(b)));
    let p = x * y;
    if p.is_nan() {
        return ALL_ONES; // infinity times zero (MI, PRM 23-2)
    }
    let tiny = p.abs() < f64::MIN_POSITIVE && x != 0.0 && y != 0.0;
    if tiny {
        mul_tiny(x, y, (a ^ b) & SIGN)
    } else {
        p.to_bits()
    }
}

// TRLC-LINKS: REQ-TC-094
/// A product of normals below 2^-1022 on the host: recomputed scaled by 2^256 (exact for the
/// scaling, |x| < 2^768 since the product is this small), normal when the unbounded-exponent
/// result reaches 2^-1022, else zero of the product's sign.
fn mul_tiny(x: f64, y: f64, sign: u64) -> u64 {
    let q = (x * 2f64.powi(256)) * y;
    if q.abs() >= 2f64.powi(-1022 + 256) {
        (q * 2f64.powi(-256)).to_bits()
    } else {
        sign
    }
}

// TRLC-LINKS: REQ-TC-094
/// `Fm:n = CVT Fx` (PRM 20-35): a single (32-bit SHARC float) widened exactly.
pub fn from_f32(w: u32) -> u64 {
    let f = f32::from_bits(w);
    if f.is_nan() {
        return ALL_ONES;
    }
    if w & 0x7F80_0000 == 0 {
        return ((w as u64) & 0x8000_0000) << 32;
    }
    (f as f64).to_bits()
}

// TRLC-LINKS: REQ-TC-094
/// `Fn = CVT Fx:y` (PRM 20-36): to single, rounded to nearest with an unbounded exponent.
pub fn to_f32(b: u64) -> u32 {
    if is_nan(b) {
        return u32::MAX;
    }
    let x = f64::from_bits(ftz(b));
    let neg = (b & SIGN != 0) as u32;
    let min = f32::MIN_POSITIVE as f64;
    // the largest single below 2^-126 is 2^-126 (1 - 2^-24); the half-way point rounds up
    // (ties to even: 2^-126 has the even mantissa)
    if x.abs() < min {
        let up = x.abs() >= min * (1.0 - 2f64.powi(-25));
        return neg << 31 | if up { f32::MIN_POSITIVE.to_bits() } else { 0 };
    }
    (x as f32).to_bits()
}

// TRLC-LINKS: REQ-TC-094
/// `Rn = TRUNC Fx:y` (PRM 20-30): toward zero; NaN, infinities and out-of-range values give
/// all ones.
pub fn to_i32(b: u64) -> u32 {
    let x = f64::from_bits(ftz(b)).trunc();
    let in_range = (-2147483648.0..=2147483647.0).contains(&x);
    if in_range {
        x as i32 as u32
    } else {
        u32::MAX
    }
}

// TRLC-LINKS: REQ-TC-094
/// `COMP(Fx:y, Fz:w)` (PRM 20-24): denormal inputs compare as zeros of their sign (+0 equals
/// -0) and a NaN input is unordered (AZ and AN clear, AI set).
pub fn cmp(a: u64, b: u64) -> Option<std::cmp::Ordering> {
    if is_nan(a) || is_nan(b) {
        return None;
    }
    f64::from_bits(ftz(a)).partial_cmp(&f64::from_bits(ftz(b)))
}

// TRLC-LINKS: REQ-TC-094
/// The SHARC+ result of a `double` operation, when the SHARC+ model is in effect and the
/// hardware computes it (other operations use the soft double helpers: IEEE).
pub(crate) fn op(o: Opcode, a: &[Val]) -> Option<Val> {
    if !plus() {
        return None;
    }
    let y = || a.get(1).map_or(0, |v| v.d());
    let r = match o {
        Opcode::Add => add(a[0].d(), y()),
        Opcode::Sub => sub(a[0].d(), y()),
        Opcode::Mul => mul(a[0].d(), y()),
        _ => return None,
    };
    Some(Val::D(r))
}

// TRLC-LINKS: REQ-TC-094
/// Single to double under the model in effect, if it is SHARC+.
pub(crate) fn conv_from_f32(w: u32) -> Option<u64> {
    plus().then(|| from_f32(w))
}

// TRLC-LINKS: REQ-TC-094
/// Double to single under the model in effect, if it is SHARC+.
pub(crate) fn conv_to_f32(b: u64) -> Option<u32> {
    plus().then(|| to_f32(b))
}

// TRLC-LINKS: REQ-TC-094
/// A `double` comparison under the model in effect, if it is SHARC+ (the compiler selects
/// `COMP` for it, sharc-cc `dp.rs`).
pub(crate) fn compare(a: u64, b: u64) -> Option<Option<std::cmp::Ordering>> {
    plus().then(|| cmp(a, b))
}

// TRLC-LINKS: REQ-TC-094
/// Double to `int` under the model in effect, if it is SHARC+.
pub(crate) fn conv_to_i32(b: u64) -> Option<u32> {
    plus().then(|| to_i32(b))
}

#[cfg(test)]
mod tests;
