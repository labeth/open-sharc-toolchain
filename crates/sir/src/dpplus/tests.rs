// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The SHARC+ `double` model against the behaviour the PRM states for the 64-bit operations
//! (ch. 20, 23), one case per stated rule, and the interpreter using it only when selected.
use super::*;

const MIN: u64 = 0x0010_0000_0000_0000; // 2^-1022, the smallest normal
const DEN: u64 = 0x0008_0000_0000_0000; // 2^-1023, a denormal
const INF: u64 = 0x7FF0_0000_0000_0000;
const NAN: u64 = 0x7FF8_0000_0000_0000;

// TRLC-LINKS: REQ-TC-094
fn d(x: f64) -> u64 {
    x.to_bits()
}

type Bin = fn(u64, u64) -> u64;

// TRLC-LINKS: REQ-TC-094
/// (operation, a, b, expected) for the rules of PRM 20-22, 20-23 and 23-2.
#[test]
fn arithmetic_rules() {
    let cases: [(Bin, u64, u64, u64); 10] = [
        // ordinary results are IEEE round-to-nearest
        (add, d(1.5), d(2.25), d(3.75)),
        (mul, d(0.1), d(3.0), d(0.1 * 3.0)),
        // denormal inputs are flushed to zero of their sign
        (add, DEN, d(0.0), 0),
        (sub, d(1.0), DEN | SIGN, d(1.0)),
        // a post-rounded denormal result is zero of its sign
        (sub, MIN + 1, MIN, 0),
        (mul, d(-0.75), MIN, SIGN),
        // ... but a product that rounds up to 2^-1022 with an unbounded exponent is normal
        (mul, d(1.0 - 2f64.powi(-53)), MIN, MIN),
        // NaN inputs give all ones; opposite infinities too
        (add, NAN, d(1.0), ALL_ONES),
        (add, INF, INF | SIGN, ALL_ONES),
        // post-rounded overflow is infinity
        (mul, d(f64::MAX), d(2.0), INF),
    ];
    for (k, (f, a, b, want)) in cases.into_iter().enumerate() {
        assert_eq!(f(a, b), want, "case {k}: {a:#x} {b:#x}");
    }
}

// TRLC-LINKS: REQ-TC-094
/// Multiply NaN signs (PRM 23-2 note) and infinity times zero.
#[test]
fn multiply_nan_rules() {
    assert_eq!(mul(NAN | SIGN, d(2.0)), ALL_ONES);
    assert_eq!(mul(NAN, d(-2.0)), ALL_ONES & !SIGN);
    assert_eq!(mul(INF, d(0.0)), ALL_ONES);
}

// TRLC-LINKS: REQ-TC-094
/// Conversions (PRM 20-30, 20-35, 20-36).
#[test]
fn conversion_rules() {
    let ints = [
        (d(-2.75), -2i32 as u32),
        (d(3e9), u32::MAX),
        (NAN, u32::MAX),
        (INF, u32::MAX),
    ];
    for (b, want) in ints {
        assert_eq!(to_i32(b), want, "{b:#x}");
    }
    let min32 = f32::MIN_POSITIVE as f64;
    let singles = [
        (d(1.0 / 3.0), (1.0f32 / 3.0).to_bits()),
        (d(min32 * 0.5), 0),
        (
            d(-min32 * (1.0 - 2f64.powi(-25))),
            f32::MIN_POSITIVE.to_bits() | 0x8000_0000,
        ),
        (d(1e300), f32::INFINITY.to_bits()),
        (NAN, u32::MAX),
    ];
    for (b, want) in singles {
        assert_eq!(to_f32(b), want, "{b:#x}");
    }
    assert_eq!(from_f32(0.5f32.to_bits()), d(0.5));
    assert_eq!(from_f32(f32::NAN.to_bits()), ALL_ONES);
    assert_eq!(from_f32(0x8000_0001), SIGN);
}

// TRLC-LINKS: REQ-TC-094
/// The interpreter (and so constant folding) uses the model only when it is selected.
#[test]
fn interpreter_follows_the_model() {
    let src =
        "func @f(f64, f64) -> f64 {\nbb0(%0: f64, %1: f64):\n  %2: f64 = sub %0, %1\n  ret %2\n}\n";
    let args = [Val::D(MIN + 1), Val::D(MIN)];
    let run = || {
        crate::interp::run_text(src, "f", &args)
            .unwrap()
            .unwrap()
            .d()
    };
    assert_eq!(run(), 1, "IEEE keeps the subnormal difference");
    assert_eq!(with_model(DoubleModel::SharcPlus, run), 0);
    assert_eq!(model(), DoubleModel::Ieee);
}

// TRLC-LINKS: REQ-TC-094
/// `COMP` (PRM 20-24): denormals compare as zeros, +0 equals -0, a NaN is unordered.
#[test]
fn compare_rules() {
    use std::cmp::Ordering::*;
    let cases = [
        (DEN, 0, Some(Equal)),
        (DEN | SIGN, DEN, Some(Equal)),
        (SIGN, 0, Some(Equal)),
        (MIN, DEN, Some(Greater)),
        (d(-1.0), d(0.5), Some(Less)),
        (INF | SIGN, d(-1e308), Some(Less)),
        (NAN, NAN, None),
        (d(1.0), ALL_ONES, None),
    ];
    for (a, b, want) in cases {
        assert_eq!(cmp(a, b), want, "{a:#x} {b:#x}");
    }
}

// TRLC-LINKS: REQ-TC-094
/// The interpreter compares doubles so only under the SHARC+ model.
#[test]
fn interpreter_compares_by_the_model() {
    let src = "func @f(f64, f64) -> i1 {\nbb0(%0: f64, %1: f64):\n  %2: i1 = cmp.gt %0, %1\n  ret %2\n}\n";
    let run = || {
        crate::interp::run_text(src, "f", &[Val::D(DEN), Val::D(0)])
            .unwrap()
            .unwrap()
            .w()
    };
    assert_eq!(run(), 1, "IEEE orders the subnormal above zero");
    assert_eq!(with_model(DoubleModel::SharcPlus, run), 0);
}
