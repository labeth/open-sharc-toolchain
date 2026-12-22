// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Bit-exact SHARC arithmetic, shared by the IR interpreter and the backend's constant folder.
//!
//! Everything here follows the SHARC Processor Programming Reference (PGR) rev 2.4; each
//! function cites the page it models. Status flags are not modelled: the IR has no flags, and
//! code generation never reads them except through compares, whose results are modelled.
//!
//! Floating-point values travel in the 40-bit register format (PGR 3-37, C-1): sign in bit 39,
//! 8-bit biased exponent in bits 38..31, 31-bit fraction in bits 30..0. A 32-bit IEEE single
//! `s` occupies the upper 32 bits (`(s as u64) << 8`), which is how a register-file load fills
//! a register (PGR 2-2, 3-37).

/// Rounding mode, MODE1 TRUNC bit (PGR 3-38, A-5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Round {
    /// TRUNC = 0: round to nearest, ties to even.
    Nearest,
    /// TRUNC = 1: round toward zero.
    Zero,
}

/// Floating-point rounding boundary, MODE1 RND32 bit (PGR 3-37).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Boundary {
    /// RND32 = 1: IEEE single, 23 fraction bits; the 8 LSBs of inputs are cleared first.
    B32,
    /// RND32 = 0: 40-bit extended precision, 31 fraction bits.
    B40,
}

impl Boundary {
    // TRLC-LINKS: REQ-TC-050
    fn frac_bits(self) -> u32 {
        match self {
            Boundary::B32 => 23,
            Boundary::B40 => 31,
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// The input mask applied before an operation (PGR 3-37: "the computation unit sets the
    /// eight LSBs of floating-point inputs to zeros before performing the operation").
    fn input_mask(self) -> u64 {
        match self {
            Boundary::B32 => 0xFF_FFFF_FF00,
            Boundary::B40 => 0xFF_FFFF_FFFF,
        }
    }
}

/// Floating-point mode pair used by every float operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FMode {
    pub round: Round,
    pub boundary: Boundary,
}

impl FMode {
    /// The mode our ABI keeps in MODE1 at all times (see docs/abi.md): round to nearest,
    /// 32-bit boundary.
    pub const ABI: FMode = FMode {
        round: Round::Nearest,
        boundary: Boundary::B32,
    };
    pub const EXT: FMode = FMode {
        round: Round::Nearest,
        boundary: Boundary::B40,
    };
}

const MASK40: u64 = 0xFF_FFFF_FFFF;
/// "A NAN input returns an all 1s result" (PGR 11-24 and every float op).
pub const NAN40: u64 = MASK40;

// TRLC-LINKS: REQ-TC-050
/// Widens an IEEE single bit pattern into the 40-bit register format.
pub fn f32_to_40(bits: u32) -> u64 {
    (bits as u64) << 8
}

// TRLC-LINKS: REQ-TC-1520
/// The two memory words of a 40-bit float (docs/abi.md): word 0 holds bits 7-0 in its bits
/// 31-24 (its other bits are written as zeros and not read), word 1 bits 39-8. This is the
/// long-word image of PX (PX1 at the lower address, PGR 2-12), so one long-word move at an
/// even address or two 32-bit moves of PX1 and PX2 at any address transfer the value.
pub fn f40_words(v: u64) -> [u32; 2] {
    [((v & 0xFF) << 24) as u32, (v >> 8) as u32]
}

// TRLC-LINKS: REQ-TC-1520
/// The 40-bit float of two memory words ([`f40_words`]).
pub fn f40_from_words(w0: u32, w1: u32) -> u64 {
    (w1 as u64) << 8 | (w0 >> 24) as u64
}

// TRLC-LINKS: REQ-TC-050
/// Narrows a 40-bit register value to the 32 bits a store writes (upper 32 bits, PGR 3-37).
pub fn f40_to_32(v: u64) -> u32 {
    ((v & MASK40) >> 8) as u32
}

/// An unpacked operand after denormal flushing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unpacked {
    Zero(bool),
    Inf(bool),
    NaN,
    /// value = sig * 2^(exp - 31), sig has its hidden bit at bit 31.
    Num {
        neg: bool,
        exp: i32,
        sig: u64,
    },
}

// TRLC-LINKS: REQ-TC-050
fn unpack(v: u64, b: Boundary) -> Unpacked {
    let v = v & b.input_mask();
    let neg = (v >> 39) & 1 == 1;
    let e = ((v >> 31) & 0xFF) as i32;
    let f = v & 0x7FFF_FFFF;
    match e {
        // Denormal inputs flush to signed zero (PGR 3-38).
        0 => Unpacked::Zero(neg),
        255 if f == 0 => Unpacked::Inf(neg),
        255 => Unpacked::NaN,
        _ => Unpacked::Num {
            neg,
            exp: e - 127,
            sig: f | 0x8000_0000,
        },
    }
}

// TRLC-LINKS: REQ-TC-050
fn pack_zero(neg: bool) -> u64 {
    (neg as u64) << 39
}

// TRLC-LINKS: REQ-TC-050
fn pack_inf(neg: bool) -> u64 {
    pack_zero(neg) | (0xFFu64 << 31)
}

// TRLC-LINKS: REQ-TC-050
/// Largest finite value of the format (NORM.MAX, PGR 11-24).
fn pack_max(neg: bool, b: Boundary) -> u64 {
    let frac = match b {
        Boundary::B32 => 0x7FFF_FF00,
        Boundary::B40 => 0x7FFF_FFFF,
    };
    pack_zero(neg) | (0xFEu64 << 31) | frac
}

/// An exact magnitude `sig * 2^exp` with its sign, before rounding.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Exact {
    neg: bool,
    sig: u128,
    exp: i32,
}

// TRLC-LINKS: REQ-TC-050
/// The exact value `(-1)^neg * sig * 2^exp`.
pub(crate) fn exact(neg: bool, sig: u128, exp: i32) -> Exact {
    Exact { neg, sig, exp }
}

/// A finite nonzero operand: `sig * 2^(exp - 31)`, `sig` with its hidden bit at bit 31.
#[derive(Clone, Copy, Debug)]
struct Fin {
    neg: bool,
    exp: i32,
    sig: u64,
}

// TRLC-LINKS: REQ-TC-050
/// Rounds an exact magnitude to the format of `m` and packs it.
///
/// Rounding uses an unbounded exponent; a post-rounded result with unbiased exponent below
/// -126 returns signed zero, above +127 returns infinity (nearest) or NORM.MAX (zero)
/// (PGR 11-24, 3-38). This is not IEEE gradual underflow: a value that would round up to the
/// smallest normal under IEEE subnormal rounding can still flush to zero here.
pub(crate) fn round_to(x: Exact, m: FMode) -> u64 {
    if x.sig == 0 {
        return pack_zero(x.neg);
    }
    let q_e = round_sig(x, m.boundary.frac_bits() + 1, m.round);
    pack_rounded(x.neg, q_e, m)
}

// TRLC-LINKS: REQ-TC-050
/// The significand of `x` rounded to `p` bits with its exponent, renormalised after a carry.
fn round_sig(x: Exact, p: u32, r: Round) -> (u128, i32) {
    let len = 128 - x.sig.leading_zeros();
    let (q, e) = if len > p {
        shift_round(x, len - p, r)
    } else {
        (x.sig << (p - len), x.exp - (p - len) as i32)
    };
    if q >> p != 0 {
        (q >> 1, e + 1)
    } else {
        (q, e)
    }
}

// TRLC-LINKS: REQ-TC-050
/// `x.sig` shifted right by `sh` (>= 1) bits and rounded in mode `r`, with its exponent.
fn shift_round(x: Exact, sh: u32, r: Round) -> (u128, i32) {
    let q = x.sig >> sh;
    let rem = x.sig & ((1u128 << sh) - 1);
    let half = 1u128 << (sh - 1);
    let up = r == Round::Nearest && nearest_up(q & 1 == 1, rem, half);
    (q + up as u128, x.exp + sh as i32)
}

// TRLC-LINKS: REQ-TC-050
/// Round to nearest, ties to even: whether the discarded part `rem` (of which `half` is one
/// half unit) rounds a kept part that is `odd` up.
fn nearest_up(odd: bool, rem: u128, half: u128) -> bool {
    rem > half || (rem == half && odd)
}

// TRLC-LINKS: REQ-TC-050
/// Packs the rounded significand `q_e.0 * 2^q_e.1` (with its hidden bit) in the format of `m`,
/// flushing exponents below -126 to zero and overflowing above +127.
fn pack_rounded(neg: bool, q_e: (u128, i32), m: FMode) -> u64 {
    let (q, e) = q_e;
    let frac_bits = m.boundary.frac_bits();
    let unbiased = e + frac_bits as i32;
    if unbiased > 127 {
        return pack_overflow(neg, m);
    }
    if unbiased < -126 {
        return pack_zero(neg);
    }
    let frac = (q as u64) & ((1u64 << frac_bits) - 1);
    pack_zero(neg) | (((unbiased + 127) as u64) << 31) | (frac << (31 - frac_bits))
}

// TRLC-LINKS: REQ-TC-050
/// An overflowed result: infinity when rounding to nearest, NORM.MAX toward zero.
fn pack_overflow(neg: bool, m: FMode) -> u64 {
    match m.round {
        Round::Nearest => pack_inf(neg),
        Round::Zero => pack_max(neg, m.boundary),
    }
}

// TRLC-LINKS: REQ-TC-050, REQ-TC-1464
/// The float nearest (in mode `m`) to the exact value `v * 2^exp`, rounded as every float
/// operation rounds ([`round_to`]): for constant conversions that no single instruction does,
/// such as a 64-bit integer or a fixed-point value to the 40-bit format.
pub fn fround_int(v: i128, exp: i32, m: FMode) -> u64 {
    round_to(exact(v < 0, v.unsigned_abs(), exp), m)
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = Fx + Fy` (PGR 11-24).
pub fn fadd(x: u64, y: u64, m: FMode) -> u64 {
    add_core(unpack(x, m.boundary), unpack(y, m.boundary), m)
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = Fx - Fy` (PGR 11-25).
pub fn fsub(x: u64, y: u64, m: FMode) -> u64 {
    let y = match unpack(y, m.boundary) {
        Unpacked::Zero(n) => Unpacked::Zero(!n),
        Unpacked::Inf(n) => Unpacked::Inf(!n),
        Unpacked::NaN => Unpacked::NaN,
        Unpacked::Num { neg, exp, sig } => Unpacked::Num {
            neg: !neg,
            exp,
            sig,
        },
    };
    add_core(unpack(x, m.boundary), y, m)
}

// TRLC-LINKS: REQ-TC-050
/// The rounded sum of two unpacked operands.
fn add_core(a: Unpacked, b: Unpacked, m: FMode) -> u64 {
    use Unpacked::*;
    match (a, b) {
        (
            Num { neg, exp, sig },
            Num {
                neg: nb,
                exp: eb,
                sig: sb,
            },
        ) => add_nums(
            Fin { neg, exp, sig },
            Fin {
                neg: nb,
                exp: eb,
                sig: sb,
            },
            m,
        ),
        (Zero(_), Num { neg, exp, sig }) | (Num { neg, exp, sig }, Zero(_)) => {
            round_to(exact(neg, sig as u128, exp - 31), m)
        }
        _ => add_special(a, b),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The sum when an operand is NaN or infinite, or both are zero.
fn add_special(a: Unpacked, b: Unpacked) -> u64 {
    use Unpacked::*;
    match (a, b) {
        (NaN, _) | (_, NaN) => NAN40,
        (Inf(p), Inf(q)) if p != q => NAN40,
        (Inf(p), _) | (_, Inf(p)) => pack_inf(p),
        // IEEE sign rules for exact zero sums (open question: docs/open-questions.md).
        (Zero(p), Zero(q)) => pack_zero(p && q),
        _ => unreachable!("add_core handles finite nonzero operands"),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The rounded sum of two finite nonzero operands.
fn add_nums(x: Fin, y: Fin, m: FMode) -> u64 {
    // Exact alignment with a sticky bit: 72 guard bits cover a 32-bit significand.
    let (a, b) = if (x.exp, x.sig) >= (y.exp, y.sig) {
        (x, y)
    } else {
        (y, x)
    };
    let d = (a.exp - b.exp) as u32;
    let sa = (a.sig as u128) << 72;
    let sb = if d <= 72 {
        (b.sig as u128) << (72 - d)
    } else {
        1 // sticky only
    };
    let exp = a.exp - 31 - 72;
    if a.neg == b.neg {
        return round_to(exact(a.neg, sa + sb, exp), m);
    }
    let s = sa - sb;
    if s == 0 {
        pack_zero(false)
    } else {
        round_to(exact(a.neg, s, exp), m)
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = Fx * Fy` (PGR 11-50).
pub fn fmul(x: u64, y: u64, m: FMode) -> u64 {
    use Unpacked::*;
    let (a, b) = (unpack(x, m.boundary), unpack(y, m.boundary));
    let sign = |u: Unpacked| match u {
        Zero(n) | Inf(n) | Num { neg: n, .. } => n,
        NaN => false,
    };
    let neg = sign(a) != sign(b);
    match (a, b) {
        (NaN, _) | (_, NaN) => NAN40,
        (Inf(_), Zero(_)) | (Zero(_), Inf(_)) => NAN40,
        (Inf(_), _) | (_, Inf(_)) => pack_inf(neg),
        (Zero(_), _) | (_, Zero(_)) => pack_zero(neg),
        (
            Num {
                exp: ea, sig: sa, ..
            },
            Num {
                exp: eb, sig: sb, ..
            },
        ) => round_to(exact(neg, sa as u128 * sb as u128, ea + eb - 62), m),
    }
}

// TRLC-LINKS: REQ-TC-050
/// Correctly rounded division in the SHARC float format (flush-to-zero, unbounded-exponent
/// rounding as in [`round_to`]). The hardware has no divide; this is the defined result of
/// the run-time routine `__sharc_fdiv` that the backend calls (see docs/abi.md), whose
/// algorithm computes the same bits.
pub fn fdiv(x: u64, y: u64, m: FMode) -> u64 {
    use Unpacked::*;
    let (a, b) = (unpack(x, m.boundary), unpack(y, m.boundary));
    let sign = |u: Unpacked| match u {
        Zero(n) | Inf(n) | Num { neg: n, .. } => n,
        NaN => false,
    };
    let neg = sign(a) != sign(b);
    match (a, b) {
        (NaN, _) | (_, NaN) => NAN40,
        (Inf(_), Inf(_)) | (Zero(_), Zero(_)) => NAN40,
        (Inf(_), _) | (_, Zero(_)) => pack_inf(neg),
        (Zero(_), _) | (_, Inf(_)) => pack_zero(neg),
        (
            Num {
                exp: ea, sig: sa, ..
            },
            Num {
                exp: eb, sig: sb, ..
            },
        ) => {
            let n = (sa as u128) << 64;
            let q = n / sb as u128;
            let sticky = !n.is_multiple_of(sb as u128) as u128;
            round_to(exact(neg, (q << 1) | sticky, ea - eb - 65), m)
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = RECIPS Fx` (PGR 11-41): the reciprocal seed. The sign and special cases follow the
/// PGR text; the exponent (-e - 1) and the mantissa, from a ROM table indexed by the 7 MSBs
/// of the fraction that is not published, come from the model the `sharc` simulator uses too,
/// `sharc_isa::seed::recips` (table `sharc_isa::seed::RECIPS_FRAC`; open-sharc-sim
/// docs/open-questions.md #recips), so the two agree bit for bit.
pub fn frecips(x: u64, b: Boundary) -> u64 {
    match unpack(x, b) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(neg) => pack_inf(neg),
        Unpacked::Inf(neg) => pack_zero(neg),
        Unpacked::Num { neg, exp, sig } => {
            let Some((e, frac)) = sharc_isa::seed::recips(exp, sig & 0x7FFF_FFFF) else {
                return pack_zero(neg);
            };
            (neg as u64) << 39 | ((e + 127) as u64) << 31 | frac
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = RSQRTS Fx` (PGR 11-43): the reciprocal square root seed. Zero gives an infinity of
/// its sign, +inf gives +0, negative and NaN inputs the all-ones NaN; the seed of a positive
/// normal input comes from the model the `sharc` simulator uses too, `sharc_isa::seed::rsqrts`.
pub fn frsqrts(x: u64, b: Boundary) -> u64 {
    match unpack(x, b) {
        Unpacked::NaN | Unpacked::Inf(true) | Unpacked::Num { neg: true, .. } => NAN40,
        Unpacked::Zero(neg) => pack_inf(neg),
        Unpacked::Inf(false) => 0,
        Unpacked::Num { exp, sig, .. } => {
            let (e, frac) = sharc_isa::seed::rsqrts(exp, sig & 0x7FFF_FFFF);
            ((e + 127) as u64) << 31 | frac
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = MANT Fx` (PGR 11-35): the unsigned 1.31 significand with its hidden bit; zero (and a
/// flushed denormal) gives 0, infinity and NaN give all ones.
pub fn fmant(x: u64, b: Boundary) -> u32 {
    match unpack(x, b) {
        Unpacked::Zero(_) => 0,
        Unpacked::Inf(_) | Unpacked::NaN => u32::MAX,
        Unpacked::Num { sig, .. } => sig as u32,
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = LOGB Fx` (PGR 11-36), ALUSAT clear: the unbiased exponent as a fixed-point result
/// (`Ok`); zero, infinity and NaN write a float instead (`Err`: -inf, +inf, the NaN).
pub fn flogb(x: u64, b: Boundary) -> Result<i32, u64> {
    match unpack(x, b) {
        Unpacked::Zero(_) => Err(pack_inf(true)),
        Unpacked::Inf(_) => Err(pack_inf(false)),
        Unpacked::NaN => Err(NAN40),
        Unpacked::Num { exp, .. } => Ok(exp),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `div.fast`: the PGR 11-41 division sequence with two Newton-Raphson steps (the variant
/// without the indented instructions, "+-1 LSB accurate single-precision"):
/// `s = RECIPS d; d1 = s*d; n1 = s*n; r1 = 2-d1; d2 = r1*d1; n2 = r1*n1; r2 = 2-d2; q = r2*n2`,
/// every step rounded in mode `m`. Special operands follow the sequence (e.g. `x / 0` is NaN).
pub fn fdiv_fast(n: u64, d: u64, m: FMode) -> u64 {
    let two = f32_to_40(2.0f32.to_bits());
    let s = frecips(d, m.boundary);
    let d1 = fmul(s, d, m);
    let n1 = fmul(s, n, m);
    let r1 = fsub(two, d1, m);
    let d2 = fmul(r1, d1, m);
    let n2 = fmul(r1, n1, m);
    let r2 = fsub(two, d2, m);
    fmul(r2, n2, m)
}

// TRLC-LINKS: REQ-TC-050
/// Correctly rounded square root, defined like [`fdiv`] (run-time routine `__sharc_fsqrt`).
/// Negative nonzero inputs and NaN return the all-ones NaN; `sqrt(-0) = -0`.
pub fn fsqrt(x: u64, m: FMode) -> u64 {
    match unpack(x, m.boundary) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(n) => pack_zero(n),
        Unpacked::Inf(false) => pack_inf(false),
        Unpacked::Inf(true) | Unpacked::Num { neg: true, .. } => NAN40,
        Unpacked::Num { exp, sig, .. } => {
            // value = sig * 2^(exp-31); make the exponent even, scale up for precision.
            let (mut s, mut e) = (sig as u128, exp - 31);
            if e & 1 != 0 {
                s <<= 1;
                e -= 1;
            }
            s <<= 80;
            e -= 80;
            let r = isqrt(s);
            let sticky = (r * r != s) as u128;
            round_to(exact(false, (r << 1) | sticky, e / 2 - 1), m)
        }
    }
}

// TRLC-LINKS: REQ-TC-050
fn isqrt(n: u128) -> u128 {
    if n == 0 {
        return 0;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros()).div_ceil(2));
    loop {
        let y = (x + n / x) / 2;
        if y >= x {
            return x;
        }
        x = y;
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = -Fx` (PGR 11-30): sign flip; NaN gives all ones; denormals flush.
pub fn fneg(x: u64, b: Boundary) -> u64 {
    match unpack(x, b) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(n) => pack_zero(!n),
        _ => (x & b.input_mask()) ^ (1u64 << 39),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = ABS Fx` (PGR 11-31).
pub fn fabs(x: u64, b: Boundary) -> u64 {
    match unpack(x, b) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(_) => 0,
        _ => (x & b.input_mask()) & !(1u64 << 39),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = PASS Fx` (PGR 11-32): flushes denormals, NaN gives all ones.
pub fn fpass(x: u64, b: Boundary) -> u64 {
    match unpack(x, b) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(n) => pack_zero(n),
        _ => x & b.input_mask(),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = RND Fx` (PGR 11-33): rounds a 40-bit value to the 32-bit boundary.
pub fn frnd(x: u64, r: Round) -> u64 {
    match unpack(x, Boundary::B40) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(n) => pack_zero(n),
        Unpacked::Inf(n) => pack_inf(n),
        Unpacked::Num { neg, exp, sig } => {
            let m = FMode {
                round: r,
                boundary: Boundary::B32,
            };
            round_to(exact(neg, sig as u128, exp - 31), m)
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = SCALB Fx BY Ry` (PGR 11-34).
pub fn fscalb(x: u64, by: i32, m: FMode) -> u64 {
    match unpack(x, m.boundary) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(n) => pack_zero(n),
        Unpacked::Inf(n) => pack_inf(n),
        Unpacked::Num { neg, exp, sig } => {
            let e = (exp as i64 + by as i64).clamp(-1000, 1000) as i32;
            round_to(exact(neg, sig as u128, e - 31), m)
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// Float compare result used for the IR compare ops: `None` when unordered.
///
/// `COMP(Fx, Fy)` (PGR 11-29) sets AZ for equal and AN for Fx < Fy; with a NaN operand it
/// sets AI. The backend only tests EQ, LT and LE after a float compare, so unordered
/// compares evaluate false for ==, <, <=, >, >= and true for != (C semantics), whatever AZ
/// and AN hold for NaN operands.
pub fn fcmp(x: u64, y: u64, b: Boundary) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;
    let key = |u: Unpacked| -> Option<(i32, i64, u64)> {
        match u {
            Unpacked::NaN => None,
            Unpacked::Zero(_) => Some((0, 0, 0)),
            Unpacked::Inf(n) => Some((if n { -1 } else { 1 }, 1000, 0)),
            Unpacked::Num { neg, exp, sig } => Some((if neg { -1 } else { 1 }, exp as i64, sig)),
        }
    };
    let (a, c) = (key(unpack(x, b))?, key(unpack(y, b))?);
    let mag = |k: (i32, i64, u64)| (k.1, k.2);
    Some(match (a.0, c.0) {
        (sa, sc) if sa != sc => sa.cmp(&sc),
        (0, 0) => Ordering::Equal,
        (1, _) => mag(a).cmp(&mag(c)),
        _ => mag(c).cmp(&mag(a)),
    })
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = MIN(Fx, Fy)` (PGR 11-46). NaN operands give all ones; denormals are flushed to
/// zero; the MIN of +zero and -zero is -zero.
pub fn fmin(x: u64, y: u64, b: Boundary) -> u64 {
    if let (Unpacked::Zero(nx), Unpacked::Zero(ny)) = (unpack(x, b), unpack(y, b)) {
        return pack_zero(nx || ny);
    }
    match fcmp(x, y, b) {
        None => NAN40,
        Some(std::cmp::Ordering::Less) => fpass(x, b),
        Some(_) => fpass(y, b),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = MAX(Fx, Fy)` (PGR 11-47); the MAX of +zero and -zero is +zero.
pub fn fmax(x: u64, y: u64, b: Boundary) -> u64 {
    if let (Unpacked::Zero(nx), Unpacked::Zero(ny)) = (unpack(x, b), unpack(y, b)) {
        return pack_zero(nx && ny);
    }
    match fcmp(x, y, b) {
        None => NAN40,
        Some(std::cmp::Ordering::Greater) => fpass(x, b),
        Some(_) => fpass(y, b),
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = Fx COPYSIGN Fy` (PGR 11-45): magnitude of Fx, sign of Fy.
pub fn fcopysign(x: u64, y: u64, b: Boundary) -> u64 {
    // "A NAN input returns an all 1s result": either operand.
    if matches!(unpack(y, b), Unpacked::NaN) {
        return NAN40;
    }
    match unpack(x, b) {
        Unpacked::NaN => NAN40,
        Unpacked::Zero(_) => pack_zero((y >> 39) & 1 == 1),
        _ => (x & b.input_mask() & !(1u64 << 39)) | (y & (1u64 << 39)),
    }
}

/// The conversion of [`ffix`]: TRUNC (`trunc`, always toward zero) or FIX (mode rounding),
/// MODE1 ALUSAT (`sat`) and the float mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FixMode {
    pub trunc: bool,
    pub sat: bool,
    pub mode: FMode,
}

impl FixMode {
    // TRLC-LINKS: REQ-TC-050
    /// TRUNC (`trunc`) or FIX, with ALUSAT `sat`, in the float mode `mode`.
    pub fn new(trunc: bool, sat: bool, mode: FMode) -> FixMode {
        FixMode { trunc, sat, mode }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = TRUNC Fx [BY Ry]` (`fm.trunc`, always toward zero) and `Rn = FIX Fx [BY Ry]`
/// (mode rounding: nearest, or toward -infinity when TRUNC = 1), PGR 11-36. `fm.sat` is
/// MODE1 ALUSAT. Without saturation, NaN, infinity and overflow (|x| >= 2^31 after scaling,
/// including exactly -2^31) return all ones in the fixed field.
pub fn ffix(x: u64, by: i32, fm: FixMode) -> u32 {
    match unpack(x, fm.mode.boundary) {
        Unpacked::NaN => 0xFFFF_FFFF,
        Unpacked::Inf(n) => fix_overflow(n, fm.sat),
        Unpacked::Zero(_) => 0,
        Unpacked::Num { neg, exp, sig } => fix_num(Fin { neg, exp, sig }, by, fm),
    }
}

// TRLC-LINKS: REQ-TC-050
/// The fixed-point result of an overflow: all ones, or the saturated limit of the sign.
fn fix_overflow(neg: bool, sat: bool) -> u32 {
    if !sat {
        0xFFFF_FFFF
    } else if neg {
        0x8000_0000
    } else {
        0x7FFF_FFFF
    }
}

// TRLC-LINKS: REQ-TC-050
/// [`ffix`] of a finite nonzero operand scaled by `2^by`.
fn fix_num(v: Fin, by: i32, fm: FixMode) -> u32 {
    let e = v.exp as i64 + by as i64;
    // Out of range from unbiased exponent 32 on; at 31 only -2^31 fits (the range
    // checks below), as the `sharc` simulator has it: PGR 11-37 sets AV for a biased
    // exponent + scale > 157 but returns all ones only for "a result that overflows"
    // (docs/open-questions.md, compiler section 24).
    if e >= 32 {
        return fix_overflow(v.neg, fm.sat);
    }
    if e < -40 {
        // Pure underflow: the integer part is 0, the fraction nonzero.
        return fix_underflow(v.neg, fm);
    }
    // magnitude = sig * 2^(e-31)
    let mag = fix_magnitude(v, (31 - e) as u32, fm);
    fix_signed(v.neg, mag, fm.sat)
}

// TRLC-LINKS: REQ-TC-050
/// A pure fraction: 0, or -1 for a negative FIX toward -infinity.
fn fix_underflow(neg: bool, fm: FixMode) -> u32 {
    if neg && !fm.trunc && fm.mode.round == Round::Zero {
        0xFFFF_FFFF
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-050
/// The rounded integer magnitude of `v.sig * 2^-sh` (`sh` in 0..=71).
fn fix_magnitude(v: Fin, sh: u32, fm: FixMode) -> u64 {
    let s = (v.sig as u128) << 64;
    let ip = if sh >= 64 { 0 } else { v.sig >> sh };
    let rem = (s >> sh) & ((1u128 << 64) - 1); // 64-bit fraction
    let half = 1u128 << 63;
    if fm.trunc {
        return ip;
    }
    let up = match fm.mode.round {
        Round::Nearest => nearest_up(ip & 1 == 1, rem, half),
        // TRUNC = 1: toward -infinity for FIX.
        Round::Zero => v.neg && rem != 0,
    };
    ip + up as u64
}

// TRLC-LINKS: REQ-TC-050
/// The two's complement result of the magnitude `mag` with sign `neg`, or the overflow result.
fn fix_signed(neg: bool, mag: u64, sat: bool) -> u32 {
    if !neg {
        if mag > 0x7FFF_FFFF {
            fix_overflow(false, sat)
        } else {
            mag as u32
        }
    } else if mag > 0x8000_0000 {
        fix_overflow(true, sat)
    } else {
        (mag as u32).wrapping_neg()
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Fn = FLOAT Rx [BY Ry]` (PGR 11-37): rounds to the 40-bit boundary regardless of RND32.
pub fn ffloat(x: i32, by: i32, r: Round) -> u64 {
    if x == 0 {
        return 0;
    }
    let neg = x < 0;
    let mag = x.unsigned_abs() as u128;
    let e = (by as i64).clamp(-1000, 1000) as i32;
    let m = FMode {
        round: r,
        boundary: Boundary::B40,
    };
    round_to(exact(neg, mag, e), m)
}

// --- Fixed-point ALU (PGR 11-2 .. 11-22) -----------------------------------------------

// TRLC-LINKS: REQ-TC-050
/// Saturates a wide signed result to 32 bits (MODE1 ALUSAT, PGR 3-37).
fn sat32(v: i64) -> u32 {
    v.clamp(i32::MIN as i64, i32::MAX as i64) as i32 as u32
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = Rx + Ry` (PGR 11-3); `sat` = ALUSAT.
pub fn add(x: u32, y: u32, sat: bool) -> u32 {
    if sat {
        sat32(x as i32 as i64 + y as i32 as i64)
    } else {
        x.wrapping_add(y)
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = Rx - Ry` (PGR 11-4).
pub fn sub(x: u32, y: u32, sat: bool) -> u32 {
    if sat {
        sat32(x as i32 as i64 - y as i32 as i64)
    } else {
        x.wrapping_sub(y)
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = -Rx` (PGR 11-15): -0x8000_0000 overflows; saturates to 0x7FFF_FFFF with ALUSAT.
pub fn neg(x: u32, sat: bool) -> u32 {
    sub(0, x, sat)
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = ABS Rx` (PGR 11-16).
pub fn abs(x: u32, sat: bool) -> u32 {
    if (x as i32) < 0 {
        neg(x, sat)
    } else {
        x
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = MIN(Rx, Ry)` (PGR 11-22), signed.
pub fn min(x: u32, y: u32) -> u32 {
    (x as i32).min(y as i32) as u32
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = MAX(Rx, Ry)` (PGR 11-22), signed.
pub fn max(x: u32, y: u32) -> u32 {
    (x as i32).max(y as i32) as u32
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = CLIP Rx BY Ry` (PGR 11-23).
pub fn clip(x: u32, y: u32) -> u32 {
    let (x, y) = (x as i32 as i64, (y as i32 as i64).abs());
    let r = if x.abs() < y {
        x
    } else if x >= 0 {
        y
    } else {
        -y
    };
    r as u32
}

// --- Shifter (PGR 11-58 ..) ------------------------------------------------------------

// TRLC-LINKS: REQ-TC-050
/// `Rn = LSHIFT Rx BY Ry` (PGR 11-58): positive shifts left, negative right; shifts of 32
/// or more in either direction give 0. Only the 32-bit value of Ry is defined by the manual
/// (see open question on how many bits of Ry the hardware uses).
pub fn lshift(x: u32, by: i32) -> u32 {
    match by {
        0..=31 => x << by,
        -31..=-1 => x >> (-by),
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = ASHIFT Rx BY Ry` (PGR 11-60): right shifts replicate the sign bit.
pub fn ashift(x: u32, by: i32) -> u32 {
    match by {
        0..=31 => x << by,
        -31..=-1 => ((x as i32) >> (-by)) as u32,
        i32::MIN..=-32 => ((x as i32) >> 31) as u32,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = ROT Rx BY Ry` (PGR 11-62).
pub fn rot(x: u32, by: i32) -> u32 {
    x.rotate_left(by.rem_euclid(32) as u32)
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = FEXT Rx BY bit:len` (PGR 11-74) with `field = (bit, len)`, zero- or
/// sign-extended (`se`). A field past bit 31 is filled with zeros, so its sign bit is 0 and
/// it is never sign-extended (the `sharc` simulator's `shifter::fext`).
pub fn fext(x: u32, field: (u32, u32), se: bool) -> u32 {
    let (bit, len) = field;
    if len == 0 || bit >= 32 {
        return 0;
    }
    let fits = bit + len <= 32;
    let len = len.min(32 - bit);
    let f = (x as u64 >> bit) & ((1u64 << len) - 1);
    if se && fits && (f >> (len - 1)) & 1 == 1 {
        (f | (u64::MAX << len)) as u32
    } else {
        f as u32
    }
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = FDEP Rx BY bit:len` (PGR 11-66): deposits the low `len` bits of Rx at `bit` into
/// an otherwise zero word (`field = (bit, len)`); `Rn OR FDEP` is `old | fdep(..)`.
pub fn fdep(x: u32, field: (u32, u32), se: bool) -> u32 {
    let (bit, len) = field;
    if len == 0 || bit >= 32 {
        return 0;
    }
    let f = fext(x, (0, len.min(32)), se) as u64;
    ((f << bit) & 0xFFFF_FFFF) as u32
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = LEFTZ Rx` (PGR 11-80).
pub fn leftz(x: u32) -> u32 {
    x.leading_zeros()
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = LEFTO Rx` (PGR 11-81).
pub fn lefto(x: u32) -> u32 {
    x.leading_ones()
}

// --- Multiplier (PGR 3-13 .. 3-20, 11-49 .. 11-56) ------------------------------------

/// The 80-bit multiplier result register MRF/MRB (PGR 3-15), held sign-extended in an i128.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct Acc(i128);

/// Multiplier operand/result format, the `(mod1)` letters of PGR Table 3-6 without R.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MulFmt {
    pub x_signed: bool,
    pub y_signed: bool,
    pub frac: bool,
}

impl MulFmt {
    pub const SSI: MulFmt = MulFmt {
        x_signed: true,
        y_signed: true,
        frac: false,
    };
    pub const SSF: MulFmt = MulFmt {
        x_signed: true,
        y_signed: true,
        frac: true,
    };
    pub const UUI: MulFmt = MulFmt {
        x_signed: false,
        y_signed: false,
        frac: false,
    };
    pub const UUF: MulFmt = MulFmt {
        x_signed: false,
        y_signed: false,
        frac: true,
    };
    // TRLC-LINKS: REQ-TC-050
    /// The result format of a one-input operation (`SAT`/`RND`, mod2/mod3): signed when
    /// either input is signed.
    pub fn signed(self) -> bool {
        self.x_signed || self.y_signed
    }
    // TRLC-LINKS: REQ-TC-050
    /// Assembly modifier letters, e.g. `SSF`.
    pub fn letters(self) -> String {
        format!(
            "{}{}{}",
            if self.x_signed { 'S' } else { 'U' },
            if self.y_signed { 'S' } else { 'U' },
            if self.frac { 'F' } else { 'I' }
        )
    }
}

const ACC_BITS: u32 = 80;

impl Acc {
    pub const ZERO: Acc = Acc(0);
    // TRLC-LINKS: REQ-TC-050
    fn wrap(v: i128) -> Acc {
        let s = 128 - ACC_BITS;
        Acc((v << s) >> s)
    }
    // TRLC-LINKS: REQ-TC-050
    /// Raw 80-bit pattern (MR2:MR1:MR0) in the low 80 bits.
    pub fn bits(self) -> u128 {
        (self.0 as u128) & ((1u128 << ACC_BITS) - 1)
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn from_bits(b: u128) -> Acc {
        Acc::wrap(b as i128)
    }
    // TRLC-LINKS: REQ-TC-050
    pub fn value(self) -> i128 {
        self.0
    }
    // TRLC-LINKS: REQ-TC-050
    /// MR0, MR1, MR2 parts as read into the register file (PGR 3-15: MR2 sign-extended).
    pub fn parts(self) -> [u32; 3] {
        let b = self.bits();
        [
            b as u32,
            (b >> 32) as u32,
            ((self.0 >> 64) as i32 as u32 & 0xFFFF) as i16 as i32 as u32,
        ]
    }
    // TRLC-LINKS: REQ-TC-050
    /// Writing MR1 sign-extends into MR2 (PGR 3-15); MR0 and MR2 are written alone.
    pub fn set_part(self, idx: usize, v: u32) -> Acc {
        let b = self.bits();
        match idx {
            0 => Acc::from_bits((b & !0xFFFF_FFFFu128) | v as u128),
            1 => {
                let lo = b & 0xFFFF_FFFF;
                Acc::wrap(((v as i32 as i128) << 32) | lo as i128)
            }
            _ => Acc::from_bits((b & ((1u128 << 64) - 1)) | (((v & 0xFFFF) as u128) << 64)),
        }
    }
}

// TRLC-LINKS: REQ-TC-050
/// The exact product placed in MR by `MRF = Rx * Ry (mod1)` (PGR 3-14): signed-fractional
/// times signed-fractional is shifted left one bit; nothing else is.
pub fn mul_product(x: u32, y: u32, f: MulFmt) -> i128 {
    let xv = if f.x_signed {
        x as i32 as i128
    } else {
        x as i128
    };
    let yv = if f.y_signed {
        y as i32 as i128
    } else {
        y as i128
    };
    let p = xv * yv;
    if f.frac && f.x_signed && f.y_signed {
        p << 1
    } else {
        p
    }
}

// TRLC-LINKS: REQ-TC-050
/// Rounds an MR value to nearest at bit 32 (PGR 3-16 "Round MRx"), ties to even
/// (open question). Fractional formats only; integer formats are unaffected.
pub fn acc_rnd(a: Acc, f: MulFmt) -> Acc {
    if !f.frac {
        return a;
    }
    let v = a.0;
    let low = v & 0xFFFF_FFFF;
    let base = v - low;
    let half = 1i128 << 31;
    let up = low > half || (low == half && (base >> 32) & 1 == 1);
    Acc::wrap(base + if up { 1i128 << 32 } else { 0 })
}

// TRLC-LINKS: REQ-TC-050
/// `MRF = SAT MRF (mod2)` (PGR 3-17, Table 3-4).
pub fn acc_sat(a: Acc, f: MulFmt) -> Acc {
    let (lo, hi): (i128, i128) = match (f.signed(), f.frac) {
        (true, true) => (-(1i128 << 63), (1i128 << 63) - 1),
        (true, false) => (-(1i128 << 31), (1i128 << 31) - 1),
        (false, true) => (0, (1i128 << 64) - 1),
        (false, false) => (0, (1i128 << 32) - 1),
    };
    if f.signed() {
        Acc(a.0.clamp(lo, hi))
    } else {
        // Unsigned saturation views MR as an unsigned 80-bit number.
        let u = a.bits() as i128;
        Acc::wrap(if u > hi { hi } else { u })
    }
}

// TRLC-LINKS: REQ-TC-050
/// The 32-bit field a multiplier operation transfers to Rn (PGR 11-49): bits 63..32 for
/// fractional, 31..0 for integer.
pub fn acc_extract(a: Acc, f: MulFmt) -> u32 {
    if f.frac {
        (a.0 >> 32) as u32
    } else {
        a.0 as u32
    }
}

/// A multiply-accumulate's format, `sub` (`MR - Rx * Ry`) and `rnd` (the `R` modifier).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MacOp {
    pub fmt: MulFmt,
    pub sub: bool,
    pub rnd: bool,
}

impl MacOp {
    // TRLC-LINKS: REQ-TC-050
    /// The format `fmt`, subtracting when `sub`, rounding when `rnd`.
    pub fn new(fmt: MulFmt, sub: bool, rnd: bool) -> MacOp {
        MacOp { fmt, sub, rnd }
    }
}

// TRLC-LINKS: REQ-TC-050
/// `MR = MR + Rx * Ry (mod1)` / `MR = MR - Rx * Ry` with `xy = (Rx, Ry)`, with optional
/// rounding (`R` modifier, fractional only). Rounding the 80-bit sum happens at bit 32, as
/// for `RND MR`.
pub fn mac(a: Acc, xy: (u32, u32), op: MacOp) -> Acc {
    let f = op.fmt;
    let p = mul_product(xy.0, xy.1, f);
    let r = Acc::wrap(if op.sub { a.0 - p } else { a.0 + p });
    if op.rnd {
        acc_rnd(r, f)
    } else {
        r
    }
}

// TRLC-LINKS: REQ-TC-050
/// The product of `xy` in MR (`rnd`: rounded), as `MRF = Rx * Ry (mod1)`.
fn product(xy: (u32, u32), f: MulFmt, rnd: bool) -> Acc {
    mac(Acc::ZERO, xy, MacOp::new(f, false, rnd))
}

// TRLC-LINKS: REQ-TC-050
/// `Rn = Rx * Ry (mod1)` (PGR 11-49) with `xy = (Rx, Ry)`.
pub fn mul32(xy: (u32, u32), f: MulFmt, rnd: bool) -> u32 {
    acc_extract(product(xy, f, rnd), f)
}

// TRLC-LINKS: REQ-TC-050
/// Saturating fractional multiply: `MRF = Rx * Ry (SSF)`, `MRF = RND MRF` when `rnd`,
/// `Rn = SAT MRF (SF)`. This is the definition of the IR's `mul.sat` on q31.
pub fn mul32_sat(xy: (u32, u32), f: MulFmt, rnd: bool) -> u32 {
    let a = product(xy, f, rnd);
    acc_extract(acc_sat(a, f), f)
}

// --- Integer division and the 64-bit helpers (run-time routines, see docs/abi.md) -----

// TRLC-LINKS: REQ-TC-050
/// Unsigned 32-bit division as computed by the run-time's restoring divider: `x / 0` is
/// `0xFFFF_FFFF` and `x % 0` is `x`.
pub fn udiv(x: u32, y: u32) -> (u32, u32) {
    if y == 0 {
        (u32::MAX, x)
    } else {
        (x / y, x % y)
    }
}

// TRLC-LINKS: REQ-TC-050
/// Signed 32-bit division via magnitudes: quotient truncates toward zero (C11 6.5.5);
/// `INT_MIN / -1` is `INT_MIN` with remainder 0; division by zero gives the unsigned
/// result with the C sign rules applied (`x / 0` is -1 for x >= 0, 1 for x < 0; `x % 0`
/// is x).
pub fn sdiv(x: u32, y: u32) -> (u32, u32) {
    let (xi, yi) = (x as i32, y as i32);
    let (q, r) = udiv(xi.unsigned_abs(), yi.unsigned_abs());
    let q = if (xi < 0) != (yi < 0) {
        q.wrapping_neg()
    } else {
        q
    };
    let r = if xi < 0 { r.wrapping_neg() } else { r };
    (q, r)
}

// TRLC-LINKS: REQ-TC-050
/// 64-bit unsigned division, same zero-divisor convention as [`udiv`].
pub fn udiv64(x: u64, y: u64) -> (u64, u64) {
    if y == 0 {
        (u64::MAX, x)
    } else {
        (x / y, x % y)
    }
}

// TRLC-LINKS: REQ-TC-050
/// 64-bit signed division, same conventions as [`sdiv`].
pub fn sdiv64(x: u64, y: u64) -> (u64, u64) {
    let (xi, yi) = (x as i64, y as i64);
    let (q, r) = udiv64(xi.unsigned_abs(), yi.unsigned_abs());
    let q = if (xi < 0) != (yi < 0) {
        q.wrapping_neg()
    } else {
        q
    };
    let r = if xi < 0 { r.wrapping_neg() } else { r };
    (q, r)
}

// --- Soft double (binary64), the optional 64-bit `double` ------------------------------

/// The canonical NaN produced by the soft-double run-time routines.
pub const F64_NAN: u64 = 0x7FF8_0000_0000_0000;

// TRLC-LINKS: REQ-TC-094
/// Canonicalises a host binary64 result: IEEE 754 round-to-nearest-even with subnormals;
/// every NaN becomes [`F64_NAN`]. The soft-double run-time routines implement exactly this.
pub fn f64_canon(v: f64) -> u64 {
    if v.is_nan() {
        F64_NAN
    } else {
        v.to_bits()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(v: f32) -> u64 {
        f32_to_40(v.to_bits())
    }
    fn g(v: u64) -> f32 {
        f32::from_bits(f40_to_32(v))
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn float_basic_matches_ieee_for_normals() {
        let m = FMode::ABI;
        let vals = [
            1.0f32,
            -2.5,
            3.333_333_3,
            1e30,
            -1e-30,
            0.1,
            7.0e-20,
            123456.79,
        ];
        for &a in &vals {
            for &b in &vals {
                check_basic_pair(a, b, m);
            }
            if a > 0.0 {
                assert_eq!(g(fsqrt(f(a), m)), a.sqrt(), "sqrt {a}");
            }
        }
    }

    /// `a + b` and `a - b` equal IEEE single; `a * b` and `a / b` where the IEEE result is normal.
    fn check_basic_pair(a: f32, b: f32, m: FMode) {
        assert_eq!(g(fadd(f(a), f(b), m)), a + b, "{a}+{b}");
        assert_eq!(g(fsub(f(a), f(b), m)), a - b, "{a}-{b}");
        if (a * b).is_normal() {
            assert_eq!(g(fmul(f(a), f(b), m)), a * b, "{a}*{b}");
        }
        if (a / b).is_normal() {
            assert_eq!(g(fdiv(f(a), f(b), m)), a / b, "{a}/{b}");
        }
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn float_specials() {
        let m = FMode::ABI;
        let inf = f(f32::INFINITY);
        assert_eq!(fadd(inf, f(f32::NEG_INFINITY), m), NAN40);
        assert_eq!(fmul(inf, 0, m), NAN40);
        assert_eq!(f40_to_32(fadd(f(f32::NAN), f(1.0), m)), 0xFFFF_FFFF);
        // Overflow: nearest gives inf, toward zero gives NORM.MAX.
        let big = f(3.0e38);
        assert_eq!(fadd(big, big, m), inf);
        let rz = FMode {
            round: Round::Zero,
            boundary: Boundary::B32,
        };
        assert_eq!(f40_to_32(fadd(big, big, rz)), f32::MAX.to_bits());
        // Denormal input flushes to zero.
        let den = f32_to_40(1);
        assert_eq!(fadd(den, 0, m), 0);
        // Result below the normal range flushes, even where IEEE would round to MIN_POSITIVE.
        let a = f(f32::MIN_POSITIVE);
        let b = f(f32::from_bits(0x0080_0001) - f32::MIN_POSITIVE); // denormal, flushes
        assert_eq!(fadd(a, b, m), a);
        let half = f(0.5);
        assert_eq!(fmul(a, half, m), 0);
        // x - x = +0.
        assert_eq!(fsub(f(2.0), f(2.0), m), 0);
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn float_40bit_extended_keeps_more_bits() {
        let one = f(1.0);
        let tiny = f(2f32.powi(-30));
        let r = fadd(one, tiny, FMode::EXT);
        assert_ne!(r, one);
        assert_eq!(fadd(one, tiny, FMode::ABI), one);
        assert_eq!(frnd(r, Round::Nearest), one);
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn fix_and_float() {
        let fx = FixMode::new;
        let m = FMode::ABI;
        let rz = FMode {
            round: Round::Zero,
            boundary: Boundary::B32,
        };
        let cases: [(f32, i32, FixMode, u32); 11] = [
            (2.5, 0, fx(false, false, m), 2),
            (3.5, 0, fx(false, false, m), 4),
            (-2.7, 0, fx(true, false, m), -2i32 as u32),
            (-2.2, 0, fx(false, false, rz), -3i32 as u32),
            (-0.2, 0, fx(false, false, rz), -1i32 as u32),
            (3e9, 0, fx(true, false, m), 0xFFFF_FFFF),
            (3e9, 0, fx(true, true, m), 0x7FFF_FFFF),
            // -2^31 fits (AV is set, PGR 11-37, but the result does not overflow).
            (-2147483648.0, 0, fx(true, false, m), 0x8000_0000),
            (2147483648.0, 0, fx(true, false, m), 0xFFFF_FFFF),
            (-2147483648.0, 0, fx(true, true, m), 0x8000_0000),
            (0.5, 31, fx(true, false, m), 0x4000_0000),
        ];
        for (x, by, fm, want) in cases {
            assert_eq!(ffix(f(x), by, fm), want, "{x} by {by} {fm:?}");
        }
        for &i in &[0i32, 1, -1, 7, 123456789, i32::MIN, i32::MAX, 0x7FFF_FFC1] {
            let fl = frnd(ffloat(i, 0, Round::Nearest), Round::Nearest);
            assert_eq!(g(fl), i as f32, "{i}");
        }
        assert_eq!(g(ffloat(1 << 30, -31, Round::Nearest)), 0.5);
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn fixed_alu() {
        let cases: [(u32, u32); 17] = [
            (add(0x7FFF_FFFF, 1, false), 0x8000_0000),
            (add(0x7FFF_FFFF, 1, true), 0x7FFF_FFFF),
            (sub(0x8000_0000, 1, true), 0x8000_0000),
            (abs(0x8000_0000, false), 0x8000_0000),
            (abs(0x8000_0000, true), 0x7FFF_FFFF),
            (clip(-50i32 as u32, 10), -10i32 as u32),
            (clip(5, -10i32 as u32), 5),
            (lshift(0x8000_0000, -31), 1),
            (ashift(0x8000_0000, -31), 0xFFFF_FFFF),
            (ashift(0x8000_0000, -100), 0xFFFF_FFFF),
            (lshift(1, 32), 0),
            (rot(0x8000_0001, 1), 3),
            (fext(0xABCD_1234, (8, 8), false), 0x12),
            (fext(0x0000_8000, (8, 8), true), 0xFFFF_FF80),
            (fext(0x8000_0000, (31, 2), true), 1),
            (fext(0xF0F0_0F0F, (24, 16), true), 0xF0),
            (fdep(0xFF, (4, 4), false), 0xF0),
        ];
        for (k, (got, want)) in cases.into_iter().enumerate() {
            assert_eq!(got, want, "case {k}");
        }
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn multiplier() {
        let cases: [(u32, u32); 7] = [
            // 0.5 * 0.5 = 0.25 in 1.31
            (
                mul32((0x4000_0000, 0x4000_0000), MulFmt::SSF, false),
                0x2000_0000,
            ),
            // -1 * -1 overflows to 0x8000_0000 without saturation.
            (
                mul32((0x8000_0000, 0x8000_0000), MulFmt::SSF, false),
                0x8000_0000,
            ),
            (
                mul32_sat((0x8000_0000, 0x8000_0000), MulFmt::SSF, false),
                0x7FFF_FFFF,
            ),
            (
                mul32_sat((0x8000_0000, 0x8000_0000), MulFmt::SSF, true),
                0x7FFF_FFFF,
            ),
            (mul32((7, -3i32 as u32), MulFmt::SSI, false), -21i32 as u32),
            // Rounding: 1 LSB * 0.5 = half LSB -> ties to even (0).
            (mul32((1, 0x4000_0000), MulFmt::SSF, true), 0),
            (mul32((3, 0x4000_0000), MulFmt::SSF, true), 2),
        ];
        for (k, (got, want)) in cases.into_iter().enumerate() {
            assert_eq!(got, want, "case {k}");
        }
        let a = Acc::ZERO.set_part(1, 0x8000_0000);
        assert_eq!(a.parts()[2], 0xFFFF_FFFF);
        let op = MacOp::new(MulFmt::SSF, false, false);
        let a = mac(Acc::ZERO, (0x7FFF_FFFF, 0x7FFF_FFFF), op);
        let a = mac(a, (0x7FFF_FFFF, 0x7FFF_FFFF), op);
        let sat = acc_extract(acc_sat(a, MulFmt::SSF), MulFmt::SSF);
        assert_eq!(
            (sat, acc_extract(a, MulFmt::SSF)),
            (0x7FFF_FFFF, 0xFFFF_FFFC)
        );
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn fast_division_within_three_ulp() {
        // Normal operands with a normal quotient: the RECIPS + 2 Newton steps sequence is
        // within 3 ulp of the correctly rounded quotient (the PGR says "+-1 LSB"; with every
        // step rounded to 32 bits, quotients just below a power of two reach 3 ulp). The bound does not depend on the
        // seed model beyond its 8-bit accuracy (PGR 11-41), so it holds for the silicon
        // table too.
        let worst = division_pairs()
            .into_iter()
            .filter_map(|(a, b)| fast_division_ulps(a, b))
            .max()
            .unwrap_or(0);
        // Measured: 3 (12 of 200 000 random pairs, quotients just below a power of two).
        assert!(worst <= 3);
    }

    /// Every pair of the edge operands, then 200 000 pseudo-random normal pairs.
    fn division_pairs() -> Vec<(f32, f32)> {
        let mut r = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = || {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            r
        };
        let mut edge = vec![
            1.0f32,
            -1.0,
            3.0,
            0.1,
            1.0e-30,
            1.0e30,
            7.0,
            1.999_999_9,
            1.000_000_1,
        ];
        edge.extend([f32::MIN_POSITIVE * 4.0, 1.5, -2.5, 255.0, 1.0 / 3.0]);
        let mut pairs: Vec<(f32, f32)> = edge
            .iter()
            .flat_map(|a| edge.iter().map(move |b| (*a, *b)))
            .collect();
        let mut normal =
            || f32::from_bits((next() as u32 & 0x807F_FFFF) | ((next() % 200 + 28) as u32) << 23);
        for _ in 0..200_000 {
            let a = normal();
            let b = normal();
            pairs.push((a, b));
        }
        pairs
    }

    /// The ulp distance of `div.fast` from the correctly rounded `a / b` (at most 3, same
    /// sign), none when the exact quotient's exponent is out of the checked range.
    fn fast_division_ulps(a: f32, b: f32) -> Option<u32> {
        let m = FMode::ABI;
        let (x, y) = (f32_to_40(a.to_bits()), f32_to_40(b.to_bits()));
        let want = f40_to_32(fdiv(x, y, m));
        let got = f40_to_32(fdiv_fast(x, y, m));
        let we = (want >> 23) & 0xFF;
        if !(2..=253).contains(&we) {
            return None;
        }
        assert_eq!(want >> 31, got >> 31, "sign {} / {}", a, b);
        let d = (want & 0x7FFF_FFFF).abs_diff(got & 0x7FFF_FFFF);
        assert!(
            d <= 3,
            "{:e} / {:e}: fast {:08X} exact {:08X}",
            a,
            b,
            got,
            want
        );
        Some(d)
    }

    // TRLC-LINKS: REQ-TC-050
    #[test]
    fn division_conventions() {
        let cases: [((u32, u32), (u32, u32)); 2] = [
            (sdiv(-7i32 as u32, 2), (-3i32 as u32, -1i32 as u32)),
            (sdiv(i32::MIN as u32, -1i32 as u32), (i32::MIN as u32, 0)),
        ];
        for (got, want) in cases.into_iter().chain([(udiv(5, 0), (u32::MAX, 5))]) {
            assert_eq!(got, want);
        }
        let by_zero = [(sdiv(5, 0).0, u32::MAX), (sdiv(-5i32 as u32, 0).0, 1)];
        for (got, want) in by_zero {
            assert_eq!(got, want);
        }
    }
}
