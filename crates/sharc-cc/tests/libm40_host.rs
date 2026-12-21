// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The 40-bit libm on the host (docs/libm.md). The library's C sources are built over a
//! bit-exact model of the 40-bit float (tests/libm40host/f40host.hpp); this file checks that
//! model against `sir::arith` in `FMode::EXT` operation by operation, then measures every
//! function against a reference of higher precision (x87 long double, and MPFR where the
//! host has it): the largest error in ulps of the exact result, result classes (NaN,
//! infinity, zero and its sign), odd and even symmetry, and monotonicity on dense runs of
//! neighbouring encodings.
//!
//! - `SHARC_LIBM40_SAMPLES=n`: random arguments per function (default 3 000 000).
//! - `SHARC_LIBM40_ONLY=name,...` restricts the run.
//! - `exhaustive_sweep` (ignored): every encoding of one function,
//!   `SHARC_LIBM40_ONLY=exp SHARC_LIBM40_STEP=1 cargo test -p sharc-cc --test libm40_host
//!   exhaustive_sweep -- --ignored --nocapture`; `SHARC_LIBM40_STEP=s` takes every s-th
//!   encoding, `SHARC_LIBM40_PART=i/n` the i-th of n equal parts (one process per core).

mod libm40host;

use libm40host::Stats;
use sir::arith::{self, Boundary, FMode, FixMode, Round};

struct Rng(u64);

/// The kinds of operand, each (first exponent, number of exponents, fraction mask, fraction
/// bits set): around the flush boundary (subnormal encodings and zeros included), around
/// overflow (infinities and NaNs included), near 1, few significant bits, a run of ones, the
/// first encodings of a binade, moderate numbers.
const OPERAND_KINDS: [(u64, u64, u64, u64); 7] = [
    (0, 6, 0x7FFF_FFFF, 0),
    (250, 6, 0x7FFF_FFFF, 0),
    (125, 5, 0x7FFF_FFFF, 0),
    (0, 256, 0x7FFF_0000, 0),
    (0, 256, 0x7FFF_FFFF, 0xFFFF),
    (0, 256, 3, 0),
    (127, 40, 0x7FFF_FFFF, 0),
];

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// A 40-bit operand: one of [`OPERAND_KINDS`] seven times in ten, else any encoding.
    fn operand(&mut self) -> u64 {
        let r = self.next();
        let Some(&(first, exponents, mask, set)) = OPERAND_KINDS.get((r % 10) as usize) else {
            return (r >> 16) & 0xFF_FFFF_FFFF;
        };
        let frac = ((r >> 20) & mask) | set;
        ((r >> 55) & 1) << 39 | (first + (r >> 8) % exponents) << 31 | frac
    }
}

const OPS: [char; 12] = ['+', '-', '*', '/', 's', 'n', 'a', 't', 'f', 'r', 'c', 'm'];

/// `sir::arith`'s result of one model operation on one operand (`libm40host::ops`).
fn sir_unary(op: char, a: u64) -> u64 {
    let m = FMode::EXT;
    match op {
        's' => arith::fsqrt(a, m),
        'n' => arith::fneg(a, Boundary::B40),
        'a' => arith::fabs(a, Boundary::B40),
        't' => arith::ffix(a, 0, FixMode::new(true, false, m)) as u64,
        'f' => arith::ffloat(a as u32 as i32, 0, Round::Nearest),
        _ => arith::frnd(a, Round::Nearest),
    }
}

/// The comparison code of the model: 0 less, 1 equal, 2 greater, 3 unordered.
fn sir_compare(a: u64, b: u64) -> u64 {
    arith::fcmp(a, b, Boundary::B40).map_or(3, |o| (o as i8 + 1) as u64)
}

/// `sir::arith`'s result of one model operation (`libm40host::ops`).
fn sir_op(op: char, a: u64, b: u64) -> u64 {
    let m = FMode::EXT;
    match op {
        '+' => arith::fadd(a, b, m),
        '-' => arith::fsub(a, b, m),
        '*' => arith::fmul(a, b, m),
        '/' => arith::fdiv(a, b, m),
        'c' => sir_compare(a, b),
        'm' => arith::fadd(arith::fmul(a, b, m), b, m),
        _ => sir_unary(op, a),
    }
}

/// `n` operations with their operands; products and quotients partly near the flush
/// boundary, sums partly of nearly opposite operands.
fn model_ops(n: usize) -> Vec<(char, u64, u64)> {
    let mut rng = Rng(0x5eed_4040_abcd);
    (0..n)
        .map(|k| {
            let op = OPS[k % OPS.len()];
            let a = rng.operand();
            let mut b = rng.operand();
            let ea = (a >> 31) & 0xFF;
            let r = rng.next();
            if k % 3 == 0 && matches!(op, '*' | '/' | 'm') {
                let eb = if op == '/' {
                    ea.saturating_sub(126)
                } else {
                    128u64.saturating_sub(ea)
                };
                b = (b & !(0xFF << 31)) | (eb.clamp(1, 254) << 31);
            } else if k % 3 == 1 && matches!(op, '+' | '-') {
                // the same exponent or one beside it, a few low bits apart
                b = (a ^ ((r & 1) << 39)) ^ ((r >> 8) & 0xFF) ^ (((r >> 20) & 1) << 31);
            }
            (op, a, b)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1480
#[test]
fn host_model_equals_sir_arith() {
    let n: usize = std::env::var("SHARC_LIBM40_MODEL_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2_000_000);
    let ops = model_ops(n);
    let got = libm40host::ops(&ops);
    assert_eq!(got.len(), ops.len());
    let bad: Vec<String> = ops
        .iter()
        .zip(&got)
        .filter(|(&(op, a, b), &g)| sir_op(op, a, b) != g)
        .take(8)
        .map(|(&(op, a, b), &g)| {
            format!(
                "{op} {a:#012x} {b:#012x}: model {g:#012x} sir {:#012x}",
                sir_op(op, a, b)
            )
        })
        .collect();
    assert!(
        bad.is_empty(),
        "the host model differs from sir::arith: {bad:?}"
    );
}

/// The sweep reports an error injected into a correctly rounded function (the square root
/// moved by two encodings in harness.cpp).
// TRLC-LINKS: REQ-TC-1486
#[test]
fn sweep_finds_an_injected_error() {
    let s = libm40host::random("inject_2ulp", 1, 20_000);
    assert!(s.max_ulp > 1.5 && s.max_ulp < 2.6, "{s}");
}

fn selected(name: &str) -> bool {
    match std::env::var("SHARC_LIBM40_ONLY") {
        Ok(v) => v.split(',').any(|n| n == name),
        Err(_) => true,
    }
}

fn samples() -> u64 {
    std::env::var("SHARC_LIBM40_SAMPLES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(3_000_000)
}

/// (name, documented bound in ulps, the largest error measured so far + 0.01: the test fails
/// above it, so a regression of a function's accuracy shows) of the unary functions.
const UNARY: &[Bound] = &[
    ("exp", 1.0, 0.54),
    ("exp2", 1.0, 0.54),
    ("exp10", 1.0, 0.55),
    ("expm1", 1.0, 0.59),
    ("log", 1.0, 0.51),
    ("log2", 1.0, 0.51),
    ("log10", 1.0, 0.51),
    ("log1p", 1.0, 0.51),
    ("sin", 1.0, 0.78),
    ("cos", 1.0, 0.78),
    ("tan", 1.0, 0.90),
    ("sincos_s", 1.0, 0.78),
    ("sincos_c", 1.0, 0.78),
    ("cbrt", 1.0, 0.54),
    ("sqrt", 0.5, 0.5),
    ("sinpi", 1.0, 0.74),
    ("cospi", 1.0, 0.74),
    ("sinh", 1.0, 0.57),
    ("cosh", 1.0, 0.55),
    ("tanh", 1.0, 0.59),
    ("asinh", 1.0, 0.52),
    ("acosh", 1.0, 0.51),
    ("atanh", 1.0, 0.52),
];

/// The binary functions, likewise.
const BINARY: &[Bound] = &[("pow", 1.0, 0.55), ("hypot", 1.0, 0.51)];

/// Dense runs of 2^14 neighbouring encodings (monotonicity; both signs) at the binade ends
/// and inside the binades of the function's domain.
fn dense(name: &str) -> Stats {
    let mut s = Stats::default();
    let mut rng = Rng(0xdead_beef_4040 ^ name.len() as u64);
    for k in 0..24u64 {
        let e = 127 - 12 + (rng.next() % 20);
        let start = match k % 3 {
            0 => (e << 31) - (1 << 13),
            _ => (e << 31) | (rng.next() & 0x7FFF_C000),
        };
        let start = start | ((k & 1) << 39);
        s = s.merge(libm40host::stride(name, (start, start + (1 << 14)), 1));
    }
    s
}

/// The three arguments of every exponent from 2^0 to 2^127 closest to a multiple of pi/2
/// (scripts/libm/gen_f40.py trigworst). The closest of all is 0xead22c36 2^96, 2^-39.63 of
/// a quarter turn from its multiple.
const TRIG_WORST: [u64; 384] = [
    0x3fc90fdaa2,
    0x3fc90fdaa3,
    0x3fc90fdaa1,
    0x40490fdaa2,
    0x40490fdaa3,
    0x40490fdaa1,
    0x40c90fdaa2,
    0x40fb53d14b,
    0x4096cbe3fa,
    0x41490fdaa2,
    0x412feddf4e,
    0x417b53d14b,
    0x41bc7edcf8,
    0x41c90fdaa2,
    0x41afeddf4e,
    0x423c7edcf8,
    0x4242c75bcd,
    0x4236365e23,
    0x428d5f25ba,
    0x42bc7edcf8,
    0x42eb9e9436,
    0x430d5f25ba,
    0x4324ef0159,
    0x433c7edcf8,
    0x438d5f25ba,
    0x43a4ef0159,
    0x43bc7edcf8,
    0x440d5f25ba,
    0x4424ef0159,
    0x443c7edcf8,
    0x448d5f25ba,
    0x44a4ef0159,
    0x44bc7edcf8,
    0x45736010c5,
    0x455bd03526,
    0x4544405987,
    0x459d07d1d1,
    0x458577f632,
    0x45b497ad70,
    0x465fc3ccea,
    0x461d07d1d1,
    0x460577f632,
    0x46dfc3ccea,
    0x46b29de18e,
    0x469d07d1d1,
    0x475fc3ccea,
    0x474930d73c,
    0x470674dc23,
    0x47d47a5213,
    0x47dfc3ccea,
    0x47c930d73c,
    0x48222e1c44,
    0x48547a5213,
    0x485fc3ccea,
    0x48a22e1c44,
    0x48f3452a66,
    0x48d47a5213,
    0x49222e1c44,
    0x494ab9a355,
    0x4973452a66,
    0x49f82581c5,
    0x49cf99fab4,
    0x49a70e73a3,
    0x4a782581c5,
    0x4a1058846b,
    0x4a4f99fab4,
    0x4ac43f0318,
    0x4af82581c5,
    0x4a9058846b,
    0x4b443f0318,
    0x4b782581c5,
    0x4b16060039,
    0x4b932f4252,
    0x4bc43f0318,
    0x4bf54ec3de,
    0x4c132f4252,
    0x4c2bb722b5,
    0x4c443f0318,
    0x4c932f4252,
    0x4cabb722b5,
    0x4cc43f0318,
    0x4d132f4252,
    0x4d2bb722b5,
    0x4d443f0318,
    0x4dfedc8fc0,
    0x4de654af5d,
    0x4dcdcccefa,
    0x4e17f62843,
    0x4e307e08a6,
    0x4e7edc8fc0,
    0x4e97f62843,
    0x4ed7ad4c33,
    0x4ef0352c96,
    0x4f37d1ba3b,
    0x4f17f62843,
    0x4f57ad4c33,
    0x4fb7d1ba3b,
    0x4fa7e3f13f,
    0x4fc7bf8337,
    0x502fdad5bd,
    0x5037d1ba3b,
    0x5027e3f13f,
    0x50b3d647fc,
    0x50afdad5bd,
    0x50b7d1ba3b,
    0x5133d647fc,
    0x512fdad5bd,
    0x5137d1ba3b,
    0x5186e0b5fd,
    0x51b3d647fc,
    0x51e0cbd9fb,
    0x5206e0b5fd,
    0x5233d647fc,
    0x5260cbd9fb,
    0x52eb0a61eb,
    0x52be14cfec,
    0x5286e0b5fd,
    0x530bfff9f5,
    0x5338f58bf4,
    0x536b0a61eb,
    0x53e87abfef,
    0x538bfff9f5,
    0x53b8f58bf4,
    0x54687abfef,
    0x543a3d5cf2,
    0x540bfff9f5,
    0x54e87abfef,
    0x54ba3d5cf2,
    0x548b5c1176,
    0x5522ccb734,
    0x557feb65ad,
    0x55687abfef,
    0x55a2ccb734,
    0x55f43312ce,
    0x55ffeb65ad,
    0x5622ccb734,
    0x564b7fe501,
    0x56743312ce,
    0x56a2ccb734,
    0x56e5b5a557,
    0x56cb7fe501,
    0x57589ac52c,
    0x572fe7975f,
    0x5707346992,
    0x57d89ac52c,
    0x57afe7975f,
    0x5795009063,
    0x58227413e1,
    0x58589ac52c,
    0x58660e48aa,
    0x58a27413e1,
    0x58d89ac52c,
    0x58df5486eb,
    0x59770afeb1,
    0x59227413e1,
    0x5940e44d66,
    0x59ccbf8949,
    0x599698d7fe,
    0x59f70afeb1,
    0x5a4cbf8949,
    0x5a1698d7fe,
    0x5a01731d4a,
    0x5a8c05faa4,
    0x5ad75266a3,
    0x5accbf8949,
    0x5b0c05faa4,
    0x5b5208f7f6,
    0x5b575266a3,
    0x5b8c05faa4,
    0x5baf07794d,
    0x5bd208f7f6,
    0x5c0c05faa4,
    0x5c2f07794d,
    0x5c5208f7f6,
    0x5c8c05faa4,
    0x5caf07794d,
    0x5cd208f7f6,
    0x5d0c05faa4,
    0x5d2f07794d,
    0x5d5208f7f6,
    0x5d8c05faa4,
    0x5daf07794d,
    0x5dd208f7f6,
    0x5e6fbc864a,
    0x5e4cbb07a1,
    0x5e29b988f8,
    0x5eefbc864a,
    0x5e9adfc1ce,
    0x5eccbb07a1,
    0x5f6fbc864a,
    0x5f454e240c,
    0x5f224ca563,
    0x5fda85552b,
    0x5fefbc864a,
    0x5fc54e240c,
    0x602931cc28,
    0x605a85552b,
    0x606fbc864a,
    0x60a931cc28,
    0x60da85552b,
    0x60fdcab23c,
    0x612931cc28,
    0x615a85552b,
    0x61537e3f32,
    0x61940b92a3,
    0x61efab8eb0,
    0x61a931cc28,
    0x624c6ead6c,
    0x62374873e7,
    0x626194e6f1,
    0x62cc6ead6c,
    0x62b74873e7,
    0x62e194e6f1,
    0x6319530211,
    0x636a641f42,
    0x634c6ead6c,
    0x63db696657,
    0x63a84dbafc,
    0x6399530211,
    0x645b696657,
    0x64284dbafc,
    0x64074288d9,
    0x64db696657,
    0x64b155f798,
    0x64a84dbafc,
    0x652cd1d94a,
    0x6502be6a8b,
    0x6556e54809,
    0x65acd1d94a,
    0x65d9275730,
    0x6582be6a8b,
    0x6642fc983d,
    0x662cd1d94a,
    0x6659275730,
    0x668cb2c271,
    0x66e31baf16,
    0x66c2fc983d,
    0x670cb2c271,
    0x677e4099fc,
    0x6727d7ad57,
    0x678cb2c271,
    0x679a4537e4,
    0x67fe4099fc,
    0x684c42e8f0,
    0x680cb2c271,
    0x6859d55e63,
    0x68cc42e8f0,
    0x68f2d436e9,
    0x688cb2c271,
    0x6919322eb4,
    0x694c42e8f0,
    0x697f53a32c,
    0x6999322eb4,
    0x69b2ba8bd2,
    0x69cc42e8f0,
    0x6a0c6e0025,
    0x6a19322eb4,
    0x6a25f65d43,
    0x6a8c6e0025,
    0x6a99322eb4,
    0x6aa5f65d43,
    0x6b7f64d3bf,
    0x6b72a0a530,
    0x6b65dc76a1,
    0x6b9f9cde45,
    0x6bac610cd4,
    0x6b92d8afb6,
    0x6c75cd64af,
    0x6c1f9cde45,
    0x6c2c610cd4,
    0x6ccab5217a,
    0x6cf5cd64af,
    0x6c9f9cde45,
    0x6d4ab5217a,
    0x6d75cd64af,
    0x6d1072d3f2,
    0x6dcab5217a,
    0x6dad93fab6,
    0x6d827bb781,
    0x6e3c248e18,
    0x6e4ab5217a,
    0x6e2d93fab6,
    0x6ec36cd7c9,
    0x6ebc248e18,
    0x6ecab5217a,
    0x6f436cd7c9,
    0x6f7275fb4f,
    0x6f1463b443,
    0x6fdaf1698c,
    0x6fc36cd7c9,
    0x6ff275fb4f,
    0x705af1698c,
    0x70436cd7c9,
    0x7004fd4689,
    0x70a4350f29,
    0x70daf1698c,
    0x70fa29322c,
    0x716a8d4ddc,
    0x7133d0f379,
    0x7124350f29,
    0x71ac030151,
    0x71ea8d4ddc,
    0x71e2bf5bb4,
    0x7266a654c8,
    0x722c030151,
    0x722fe9fa65,
    0x72adf67ddb,
    0x72e899d152,
    0x72e6a654c8,
    0x732df67ddb,
    0x7367a0130d,
    0x736899d152,
    0x73adf67ddb,
    0x73cacb4874,
    0x739121b342,
    0x742df67ddb,
    0x747687577c,
    0x744acb4874,
    0x74e0a94ff8,
    0x74adf67ddb,
    0x7498187657,
    0x7560a94ff8,
    0x752df67ddb,
    0x7523077a19,
    0x75a87efbfa,
    0x75e620d1d9,
    0x75e0a94ff8,
    0x760c69d1fb,
    0x76287efbfa,
    0x766620d1d9,
    0x76d55a7be9,
    0x76b94551ea,
    0x76f16fa5e8,
    0x77555a7be9,
    0x77394551ea,
    0x77716fa5e8,
    0x7798fe926f,
    0x77d55a7be9,
    0x77f5a13b64,
    0x78372c872c,
    0x7818fe926f,
    0x78555a7be9,
    0x78b72c872c,
    0x78f494d605,
    0x7898fe926f,
    0x7909616561,
    0x79372c872c,
    0x7964f7a8f7,
    0x7989616561,
    0x79b72c872c,
    0x79e4f7a8f7,
    0x7a09616561,
    0x7a372c872c,
    0x7a64f7a8f7,
    0x7a89616561,
    0x7ab72c872c,
    0x7ae4f7a8f7,
    0x7b09616561,
    0x7b372c872c,
    0x7b64f7a8f7,
    0x7b89616561,
    0x7bb72c872c,
    0x7bd72517d0,
    0x7c4728cf7e,
    0x7c74f3f149,
    0x7c195dadb3,
    0x7cc728cf7e,
    0x7cf4f3f149,
    0x7c915f898a,
    0x7d4728cf7e,
    0x7d2c442c84,
    0x7d620d7278,
    0x7dc728cf7e,
    0x7db9b67e01,
    0x7dd49b20fb,
    0x7e4728cf7e,
    0x7e7239da9f,
    0x7e0ea572e0,
    0x7ec728cf7e,
    0x7eaae7212f,
    0x7ef239da9f,
    0x7f6ad22c36,
    0x7f073dc477,
    0x7f4728cf7e,
];

/// A function's name, documented bound and accepted maximum (an entry of [`UNARY`] or
/// [`BINARY`]).
type Bound = (&'static str, f64, f64);

/// The failure of a measurement against the function's bound, if any: an error above the
/// documented bound or the accepted maximum, a wrong class, zero sign, order or symmetry,
/// or references that disagree.
fn check(&(name, bound, accepted): &Bound, s: &Stats) -> Option<String> {
    eprintln!("{name}: {s}");
    let counts = [s.bad, s.zsign, s.mono, s.sym];
    let ok = s.max_ulp <= bound.min(accepted) && counts == [0; 4] && s.refdiff < 1e-6;
    (!ok).then(|| format!("{name} (bound {bound}, accepted {accepted}): {s}"))
}

/// The families of the unary functions: one test each.
const EXPONENTIALS: &[&str] = &["exp", "exp2", "exp10", "expm1"];
const LOGARITHMS: &[&str] = &["log", "log2", "log10", "log1p"];
const TRIGONOMETRIC: &[&str] = &["sin", "cos", "tan", "sincos_s", "sincos_c"];
const TRIGPI: &[&str] = &["sinpi", "cospi"];
const ROOTS: &[&str] = &["cbrt", "sqrt"];
const HYPERBOLIC: &[&str] = &["sinh", "cosh", "tanh"];
const INVERSE_HYPERBOLIC: &[&str] = &["asinh", "acosh", "atanh"];

/// The measurement of the unary function `name`: random arguments, the hard cases, every
/// 1 000 003rd encoding (all classes, both signs, every exponent), dense runs, and for the
/// trigonometric functions the arguments closest to multiples of pi/2.
fn measure(name: &str) -> Stats {
    let mut s = libm40host::random(name, 1, samples());
    s = s.merge(libm40host::hard(name));
    s = s.merge(libm40host::stride(name, (0, 1 << 40), 1_000_003));
    s = s.merge(dense(name));
    if TRIGONOMETRIC.contains(&name) {
        let args: Vec<(u64, u64)> = TRIG_WORST
            .iter()
            .flat_map(|&a| [(a, 0), (a | 1 << 39, 0), (a + 1, 0), (a - 1, 0)])
            .collect();
        s = s.merge(libm40host::list(name, &args));
    }
    s
}

/// The unary functions `names` against the reference, each within its bound. One test per
/// family, so each stays short.
fn unary_within_bounds(names: &[&str]) {
    eprintln!(
        "reference: long double{}",
        if libm40host::has_mpfr() {
            " and MPFR"
        } else {
            ""
        }
    );
    let fails: Vec<String> = UNARY
        .iter()
        .filter(|b| names.contains(&b.0) && selected(b.0))
        .filter_map(|b| check(b, &measure(b.0)))
        .collect();
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// TRLC-LINKS: REQ-TC-1481, REQ-TC-1486
#[test]
fn exponentials_within_their_bounds() {
    unary_within_bounds(EXPONENTIALS);
}

// TRLC-LINKS: REQ-TC-1482, REQ-TC-1486
#[test]
fn logarithms_within_their_bounds() {
    unary_within_bounds(LOGARITHMS);
}

// TRLC-LINKS: REQ-TC-1483, REQ-TC-1486
#[test]
fn trigonometric_functions_within_their_bounds() {
    unary_within_bounds(TRIGONOMETRIC);
}

// TRLC-LINKS: REQ-TC-1512, REQ-TC-1486
#[test]
fn sinpi_and_cospi_within_their_bounds() {
    unary_within_bounds(TRIGPI);
}

// TRLC-LINKS: REQ-TC-1485, REQ-TC-1486
#[test]
fn roots_within_their_bounds() {
    unary_within_bounds(ROOTS);
}

// TRLC-LINKS: REQ-TC-1510, REQ-TC-1486
#[test]
fn hyperbolic_functions_within_their_bounds() {
    unary_within_bounds(HYPERBOLIC);
}

// TRLC-LINKS: REQ-TC-1511, REQ-TC-1486
#[test]
fn inverse_hyperbolic_functions_within_their_bounds() {
    unary_within_bounds(INVERSE_HYPERBOLIC);
}

/// Every unary function of the harness has a bound and a family test.
// TRLC-LINKS: REQ-TC-1486
#[test]
fn every_unary_function_is_measured() {
    let families = [
        EXPONENTIALS,
        LOGARITHMS,
        TRIGONOMETRIC,
        TRIGPI,
        ROOTS,
        HYPERBOLIC,
        INVERSE_HYPERBOLIC,
    ];
    let mut measured: Vec<&str> = families.concat();
    let mut all: Vec<&str> = UNARY.iter().map(|f| f.0).collect();
    measured.sort_unstable();
    all.sort_unstable();
    assert_eq!(measured, all);
}

/// An f64 with at most 32 significant bits as a 40-bit pattern.
fn f64_to40(x: f64) -> u64 {
    let b = x.to_bits();
    let (s, e, f) = (b >> 63, ((b >> 52) & 0x7FF) as i64, b & ((1 << 52) - 1));
    if x == 0.0 {
        return s << 39;
    }
    if e == 0x7FF {
        return s << 39 | 0xFF << 31 | (f != 0) as u64;
    }
    s << 39 | ((e - 1023 + 127) as u64) << 31 | f >> 21
}

/// Bases of `pow` with exact results or special cases (C11 F.10.4.4).
const POW_XS: [f64; 20] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    2.0,
    -2.0,
    0.5,
    -0.5,
    10.0,
    -10.0,
    3.0,
    1.5,
    -1.5,
    0.75,
    1e10,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    1.0000000004656613,
    0.9999999997671694,
];

/// Exponents of `pow`, likewise.
const POW_YS: [f64; 25] = [
    0.0,
    -0.0,
    1.0,
    -1.0,
    2.0,
    -2.0,
    3.0,
    -3.0,
    0.5,
    -0.5,
    1.5,
    10.0,
    31.0,
    32.0,
    127.0,
    -126.0,
    4294967295.0,
    4294967296.0,
    8589934592.0,
    1e30,
    -1e30,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::NAN,
    0.3333333334885538,
];

/// Arguments with exact results, and the special cases of C11 F.10.4.4 beyond what the
/// reference comparison meets by chance.
fn pow_cases() -> Vec<(u64, u64)> {
    POW_XS
        .iter()
        .flat_map(|&x| POW_YS.iter().map(move |&y| (f64_to40(x), f64_to40(y))))
        .collect()
}

// TRLC-LINKS: REQ-TC-1484, REQ-TC-1485, REQ-TC-1486
#[test]
fn binary_functions_within_their_bounds() {
    let mut fails = Vec::new();
    for b in BINARY.iter().filter(|f| selected(f.0)) {
        let mut s = libm40host::random(b.0, 1, samples());
        s = s.merge(libm40host::list(b.0, &pow_cases()));
        fails.extend(check(b, &s));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// A result that must be exact: the function, its arguments, and the result's encoding or
/// [`ANY_NAN`].
struct Exact {
    what: String,
    name: &'static str,
    args: (u64, u64),
    want: u64,
}

/// In [`Exact::want`]: the result must be a NaN.
const ANY_NAN: u64 = u64::MAX;

fn exact(name: &'static str, args: (u64, u64), want: u64) -> Exact {
    let what = format!("{name}({:#012x}, {:#012x})", args.0, args.1);
    Exact {
        what,
        name,
        args,
        want,
    }
}

impl Exact {
    fn holds(&self, got: u64) -> bool {
        match self.want {
            ANY_NAN => (got >> 31) & 0xFF == 255 && got & 0x7FFF_FFFF != 0,
            want => got == want,
        }
    }
}

/// Evaluates the cases on the host, one harness run per function, and fails on a result
/// that is not the expected one.
fn assert_exact(cases: &[Exact]) {
    let names: std::collections::BTreeSet<&str> = cases.iter().map(|c| c.name).collect();
    let mut bad = Vec::new();
    for name in names {
        let of: Vec<&Exact> = cases.iter().filter(|c| c.name == name).collect();
        let args: Vec<(u64, u64)> = of.iter().map(|c| c.args).collect();
        let got = libm40host::eval(name, &args);
        let wrong = of.iter().zip(got).filter(|(c, g)| !c.holds(*g));
        bad.extend(wrong.map(|(c, g)| format!("{}: {g:#012x}, expected {:#012x}", c.what, c.want)));
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// An integer as a 40-bit pattern.
fn int40(n: i32) -> u64 {
    arith::ffloat(n, 0, Round::Nearest)
}

const NEG: u64 = 1 << 39;
const INF: u64 = 0xFF << 31;

/// Powers of two and of ten are exact: exp2, log2, exp10, log10 and pow.
// TRLC-LINKS: REQ-TC-1481, REQ-TC-1482, REQ-TC-1484
#[test]
fn powers_of_two_and_ten_are_exact() {
    let mut cases = Vec::new();
    for n in -126..=127 {
        let p2 = ((n + 127) as u64) << 31;
        cases.push(exact("exp2", (int40(n), 0), p2));
        cases.push(exact("log2", (p2, 0), int40(n)));
        cases.push(exact("pow", (int40(2), int40(n)), p2));
    }
    for n in 0..=9 {
        let v = int40(10i32.pow(n as u32));
        cases.push(exact("exp10", (int40(n), 0), v));
        cases.push(exact("log10", (v, 0), int40(n)));
        cases.push(exact("pow", (int40(10), int40(n)), v));
    }
    assert_exact(&cases);
}

/// Perfect cubes and Pythagorean triples are exact: cbrt, pow and hypot.
// TRLC-LINKS: REQ-TC-1484, REQ-TC-1485
#[test]
fn cubes_and_triples_are_exact() {
    let mut cases = Vec::new();
    for n in [1, 2, 3, 5, 7, 10, 100, 1000, 1290] {
        let cube = n * n * n;
        cases.push(exact("cbrt", (int40(cube), 0), int40(n)));
        cases.push(exact("cbrt", (int40(-cube), 0), int40(-n)));
        cases.push(exact("pow", (int40(n), int40(3)), int40(cube)));
        cases.push(exact("pow", (int40(-n), int40(3)), int40(-cube)));
    }
    for (a, b, c) in [
        (3, 4, 5),
        (5, 12, 13),
        (20, 21, 29),
        (-3, 4, 5),
        (0, -7, 7),
        (65, 72, 97),
    ] {
        cases.push(exact("hypot", (int40(a), int40(b)), int40(c)));
    }
    assert_exact(&cases);
}

/// The cases of sinpi and cospi at x = n/2: sin(n pi/2) and cos(n pi/2) exactly, for both
/// signs of x (sinpi of a negative integer is -0, cospi of n + 1/2 is +0).
fn half_turn_cases(n: i64, x: u64) -> Vec<Exact> {
    let (one, minus) = (int40(1), int40(-1));
    let (s, c) = [(0, one), (one, 0), (0, minus), (minus, 0)][(n & 3) as usize];
    let mut v = vec![
        exact("sinpi", (x, 0), s),
        exact("cospi", (x, 0), c),
        exact("cospi", (x | NEG, 0), c),
    ];
    if n > 0 {
        v.push(exact("sinpi", (x | NEG, 0), s ^ NEG));
    }
    v
}

/// sinpi and cospi are exact at the multiples of one half: n/2 for n below 2^12, then large
/// integers of both parities.
// TRLC-LINKS: REQ-TC-1512
#[test]
fn sinpi_and_cospi_are_exact_at_the_multiples_of_one_half() {
    let half = int40(1) - (1 << 31);
    let halves = (0..4096i32).map(|n| (n as i64, arith::fmul(int40(n), half, FMode::EXT)));
    let large = [
        (1i64 << 31) - 2,
        (1 << 31) - 1,
        1 << 30,
        (1 << 30) + 1,
        (1 << 30) + 3,
        (1 << 30) + 2,
    ]
    .into_iter()
    .map(|v| (2 * v, arith::fround_int(v as i128, 0, FMode::EXT)));
    let mut cases: Vec<Exact> = halves
        .chain(large)
        .flat_map(|(n, x)| half_turn_cases(n, x))
        .collect();
    cases.push(exact("sinpi", (NEG, 0), NEG));
    cases.push(exact("sinpi", (INF, 0), ANY_NAN));
    cases.push(exact("cospi", (INF | NEG, 0), ANY_NAN));
    assert_exact(&cases);
}

/// The special values of the hyperbolic functions and their inverses (C11 F.10.5, F.10.2).
// TRLC-LINKS: REQ-TC-1510, REQ-TC-1511
#[test]
fn hyperbolic_special_values() {
    let (one, half) = (int40(1), int40(1) - (1 << 31));
    let cases: Vec<Exact> = [
        ("sinh", 0, 0),
        ("sinh", NEG, NEG),
        ("sinh", INF, INF),
        ("sinh", INF | NEG, INF | NEG),
        ("cosh", 0, one),
        ("cosh", NEG, one),
        ("cosh", INF | NEG, INF),
        ("tanh", NEG, NEG),
        ("tanh", INF, one),
        ("tanh", INF | NEG, int40(-1)),
        ("asinh", NEG, NEG),
        ("asinh", INF | NEG, INF | NEG),
        ("acosh", one, 0),
        ("acosh", INF, INF),
        ("acosh", half, ANY_NAN),
        ("acosh", 0, ANY_NAN),
        ("acosh", int40(-2), ANY_NAN),
        ("atanh", NEG, NEG),
        ("atanh", one, INF),
        ("atanh", int40(-1), INF | NEG),
        ("atanh", int40(2), ANY_NAN),
    ]
    .into_iter()
    .map(|(name, x, want)| exact(name, (x, 0), want))
    .collect();
    assert_exact(&cases);
}

/// Every encoding of the functions named by `SHARC_LIBM40_ONLY` (all unary functions
/// otherwise), or every `SHARC_LIBM40_STEP`-th (default 65 537, a sampled run of 2^24
/// arguments per function), in the part `SHARC_LIBM40_PART=i/n` of the encodings. The
/// release gate is step 1: 2^40 encodings per function, about 2^39 of them numbers; at
/// roughly 0.4 microseconds per argument that is 5 days of one core per function, so run
/// one part per core.
// TRLC-LINKS: REQ-TC-1486
#[test]
#[ignore = "release gate: hours per function; see the module documentation"]
fn exhaustive_sweep() {
    let step: u64 = std::env::var("SHARC_LIBM40_STEP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(65_537);
    let (i, n) = std::env::var("SHARC_LIBM40_PART")
        .ok()
        .and_then(|v| {
            let (i, n) = v.split_once('/')?;
            Some((i.parse::<u64>().ok()?, n.parse::<u64>().ok()?))
        })
        .unwrap_or((0, 1));
    assert!(n > 0 && i < n);
    let all = 1u64 << 40;
    let (lo, hi) = (
        all / n * i,
        if i + 1 == n { all } else { all / n * (i + 1) },
    );
    let mut fails = Vec::new();
    for &(name, bound, _) in UNARY.iter().filter(|f| selected(f.0)) {
        let s = libm40host::stride(name, (lo, hi), step);
        fails.extend(check(&(name, bound, bound), &s));
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}
