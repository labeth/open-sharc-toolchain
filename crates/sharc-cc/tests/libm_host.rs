// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! libm on the host (docs/libm.md): the float model check (sir::arith, which the simulator and
//! the SHARC follow, equals x86 SSE with FTZ|DAZ), then every function against a binary64
//! reference: largest error in ulps, special-value classes, signed zeros, monotonicity and
//! symmetry. Unary functions are swept over every 257th encoding by default and over all 2^32
//! with `SHARC_LIBM_EXHAUSTIVE=1`; binary functions over 10^6 structured random pairs (10^8
//! exhaustive). `SHARC_LIBM_ONLY=name,...` restricts the run.

mod libmhost;

use sir::arith::{self, FMode};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// Operands that exercise the boundaries: around 2^-126 (flush), 2^128 (overflow), zeros,
    /// infinities, NaNs, plus arbitrary encodings.
    fn operand(&mut self) -> u32 {
        let r = self.next();
        let mant = (r >> 20) as u32 & 0x007f_ffff;
        let sign = ((r >> 50) as u32 & 1) << 31;
        match r % 6 {
            0 => sign | ((((r >> 8) % 6) as u32) << 23) | mant, // tiny and subnormal
            1 => sign | (((250 + (r >> 8) % 6) as u32) << 23) | mant, // huge, inf, NaN
            2 => sign | (((r >> 8) % 3) as u32 + 125) << 23 | mant, // near 1
            _ => (r >> 16) as u32,
        }
    }
}

fn sharc(op: char, a: u32, b: u32) -> u32 {
    let (x, y) = (arith::f32_to_40(a), arith::f32_to_40(b));
    arith::f40_to_32(match op {
        '+' => arith::fadd(x, y, FMode::ABI),
        '-' => arith::fsub(x, y, FMode::ABI),
        '*' => arith::fmul(x, y, FMode::ABI),
        '/' => arith::fdiv(x, y, FMode::ABI),
        _ => arith::fsqrt(x, FMode::ABI),
    })
}

fn is_nan(w: u32) -> bool {
    w & 0x7fff_ffff > 0x7f80_0000
}

/// `n` operations (`+ - * /` and square root) with their operands, a third of the products
/// and quotients near the flush boundary.
fn model_ops(n: usize) -> Vec<(char, u32, u32)> {
    let mut rng = Rng(0x5eed_1234_abcd);
    (0..n)
        .map(|k| {
            let op = ['+', '-', '*', '/', 's'][k % 5];
            let a = rng.operand();
            let near = k % 3 == 0 && matches!(op, '*' | '/');
            let b = if near {
                boundary_operand(&mut rng, op, a)
            } else {
                rng.operand()
            };
            (op, a, b)
        })
        .collect()
}

/// A second operand whose exponent puts `a op b` near the flush boundary (exponents that sum
/// to about -126).
fn boundary_operand(rng: &mut Rng, op: char, a: u32) -> u32 {
    let ea = (a >> 23) & 0xff;
    let eb = if op == '*' {
        128u32.saturating_sub(ea)
    } else {
        ea.saturating_sub(126)
    };
    (rng.next() as u32 & 0x807f_ffff) | (eb.clamp(1, 254) << 23)
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn float_model_equals_sse_ftz() {
    let n: usize = std::env::var("SHARC_LIBM_MODEL_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1_000_000);
    let ops = model_ops(n);
    let sse = libmhost::arith(&ops);
    assert_eq!(sse.len(), ops.len());
    let mut bad = Vec::new();
    for (&(op, a, b), &want) in ops.iter().zip(&sse) {
        let got = sharc(op, a, b);
        let same = got == want || (is_nan(got) && is_nan(want));
        if !same {
            bad.push(format!(
                "{op} {a:#010x} {b:#010x}: sir {got:#010x} sse {want:#010x}"
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "{} differences, first: {:?}",
        bad.len(),
        &bad[..bad.len().min(8)]
    );
}

/// The sweep reports an error injected into a correctly rounded function (sqrtf moved by two
/// encodings in harness.c).
#[test]
fn sweep_finds_an_injected_error() {
    let s = libmhost::sweep("inject_2ulp", (0x3f80_0000, 0x4080_0000), 97);
    assert!(s.max_ulp > 1.5 && s.max_ulp < 2.6, "{s}");
}

fn exhaustive() -> bool {
    std::env::var_os("SHARC_LIBM_EXHAUSTIVE").is_some_and(|v| v == "1")
}

fn selected(name: &str) -> bool {
    match std::env::var("SHARC_LIBM_ONLY") {
        Ok(v) => v.split(',').any(|n| n == name),
        Err(_) => true,
    }
}

/// (name, bound in ulps) of the unary functions; the bound is the documented one (docs/libm.md).
pub const UNARY: &[(&str, f64)] = &[
    ("fabsf", 0.0),
    ("truncf", 0.0),
    ("floorf", 0.0),
    ("ceilf", 0.0),
    ("roundf", 0.0),
    ("rintf", 0.0),
    ("nearbyintf", 0.0),
    ("lrintf", 0.0),
    ("lroundf", 0.0),
    ("modff_frac", 0.0),
    ("modff_int", 0.0),
    ("frexpf_m", 0.0),
    ("frexpf_e", 0.0),
    ("logbf", 0.0),
    ("ilogbf", 0.0),
    ("sqrtf", 0.5),
    ("expf", 1.0),
    ("exp2f", 1.0),
    ("exp10f", 1.0),
    ("logf", 1.0),
    ("log2f", 1.0),
    ("log10f", 1.0),
    ("sinf", 1.0),
    ("cosf", 1.0),
    ("tanf", 2.0),
    ("sincosf_sin", 1.0),
    ("sincosf_cos", 1.0),
    ("atanf", 2.0),
    ("asinf", 2.0),
    ("acosf", 2.0),
    ("sinhf", 2.0),
    ("coshf", 2.0),
    ("tanhf", 2.0),
    ("asinhf", 1.0),
    ("acoshf", 1.0),
    ("atanhf", 1.0),
    ("cbrtf", 1.0),
    ("expm1f", 1.5),
    ("log1pf", 1.5),
    ("sinpif", 1.0),
    ("cospif", 1.0),
];

pub const BINARY: &[(&str, f64)] = &[
    ("copysignf", 0.0),
    ("ldexpf", 0.0),
    ("scalbnf", 0.0),
    ("fmodf", 0.0),
    ("remainderf", 0.0),
    ("fminf", 0.0),
    ("fmaxf", 0.0),
    ("fdimf", 0.5),
    ("nextafterf", 0.0),
    ("atan2f", 2.0),
    ("powf", 1.0),
    ("hypotf", 1.0),
];

/// Prints a function's sweep; the failure when it exceeds its bound or has a wrong class,
/// zero sign, monotonicity or symmetry.
fn check((name, bound): (&str, f64), s: &libmhost::Stats) -> Option<String> {
    eprintln!("{name:<12} {s}");
    let anomalies = [s.bad, s.zsign, s.mono, s.sym].iter().any(|&c| c > 0);
    (s.max_ulp > bound || anomalies).then(|| format!("{name} (bound {bound}): {s}"))
}

// TRLC-LINKS: REQ-TC-062, REQ-TC-1584, REQ-TC-1585, REQ-TC-1586
#[test]
fn unary_functions_within_bounds() {
    let step = if exhaustive() { 1 } else { 257 };
    let mut fails = Vec::new();
    for &(name, bound) in UNARY.iter().filter(|(n, _)| selected(n)) {
        let s = libmhost::sweep(name, (0, u32::MAX), step);
        fails.extend(check((name, bound), &s));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// TRLC-LINKS: REQ-TC-062
#[test]
fn binary_functions_within_bounds() {
    let n = if exhaustive() { 100_000_000 } else { 1_000_000 };
    let mut fails = Vec::new();
    for &(name, bound) in BINARY.iter().filter(|(n, _)| selected(n)) {
        let s = libmhost::pairs(name, n, 1);
        fails.extend(check((name, bound), &s));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// The fast tier (<sharc_math.h>): (name, encodings lo..=hi, stride, absolute bound, relative
/// bound; 0 = not checked). Every encoding of the domain with stride 1 under
/// `SHARC_LIBM_EXHAUSTIVE=1`.
const FAST: &[(&str, u32, u32, u64, f64, f64)] = &[
    ("exp2f_fast", 0x0000_0000, 0x42fe_0000, 7, 0.0, 2.4e-7),
    ("exp2f_fast", 0x8000_0000, 0xc2fc_0000, 7, 0.0, 2.4e-7),
    ("log2f_fast", 0x0080_0000, 0x3f80_0000, 7, 4.0e-6, 0.0),
    ("log2f_fast", 0x3f80_0000, 0x7f7f_ffff, 7, 4.0e-6, 6.0e-7),
    ("sin2pif_fast", 0x0000_0000, 0x4000_0000, 7, 2.4e-7, 0.0),
    ("sin2pif_fast", 0x8000_0000, 0xc000_0000, 7, 2.4e-7, 0.0),
    ("cos2pif_fast", 0x0000_0000, 0x4000_0000, 7, 4.8e-7, 0.0),
    ("recipf_fast", 0x0100_0000, 0x7e00_0000, 7, 0.0, 2.4e-7),
    ("rsqrtf_fast", 0x0100_0000, 0x7f7f_ffff, 7, 0.0, 2.4e-7),
    ("tanhf_fast", 0x0000_0000, 0x4120_0000, 3, 4.8e-7, 0.0),
    ("softclipf_fast", 0x0000_0000, 0x4080_0000, 3, 0.0, 4.8e-7),
    ("db_to_gainf", 0x0000_0000, 0x42c8_0000, 7, 0.0, 1.0e-6),
    ("db_to_gainf", 0x8000_0000, 0xc2f0_0000, 7, 0.0, 1.0e-6),
    ("mtof_fast", 0x0000_0000, 0x42fe_0000, 7, 0.0, 1.0e-6),
];

/// A bound (0: not checked) exceeded, or a class, monotonicity or symmetry violation.
fn fast_fails(s: &libmhost::Stats, abs: f64, rel: f64) -> bool {
    let over = |v: f64, bound: f64| bound > 0.0 && v > bound;
    over(s.max_abs, abs) || over(s.max_rel, rel) || s.bad + s.mono + s.sym > 0
}

/// Fast-tier bounds, monotonicity and symmetry over dense grids of each domain.
// TRLC-LINKS: REQ-TC-062
#[test]
fn fast_tier_within_bounds() {
    let mut fails = Vec::new();
    for &(name, lo, hi, step, abs, rel) in FAST.iter().filter(|f| selected(f.0)) {
        let s = libmhost::sweep(name, (lo, hi), if exhaustive() { 1 } else { step * 64 });
        eprintln!("{name:<14} abs {:.3e} rel {:.3e} {s}", s.max_abs, s.max_rel);
        if fast_fails(&s, abs, rel) {
            fails.push(format!(
                "{name}: abs {:e} (bound {abs:e}), rel {:e} (bound {rel:e}); {s}",
                s.max_abs, s.max_rel
            ));
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}
