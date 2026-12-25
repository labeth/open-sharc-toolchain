// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The 40-bit (`-fdouble=40`) exact functions and inverse trigonometry of libsharc-rt's libm
//! (`libm/f40_round.c`, `f40_fexp.c`, `f40_minmax.c`, `f40_fmod.c`, `f40_atan.c`;
//! docs/libm.md, "40-bit double").
//!
//! The host model of the library is its C compiled by sharc-cc to IR and run in the IR
//! interpreter, whose 40-bit arithmetic is `sir::arith` in `FMode::EXT`, the definition the
//! SHARC code must meet (checked here on the simulator). The references are exact: binary64
//! for the exact functions (every 40-bit value is a binary64 value and those functions are
//! exact there too), and the big-integer arithmetic of tests/libm40ref for the inverse
//! trigonometric functions, whose errors are first measured against binary64 and then, for
//! every result above 0.4 ulp and every 64th sample, against the 192-bit reference (which
//! decides the reported maximum). `SHARC_LIBM40_SAMPLES` sets the samples per function
//! (default 20000; the measured maxima in docs/libm.md are from 10^6).

mod libm40ref;
mod simrun;

use libm40ref::*;
use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::interp::Val;
use std::sync::OnceLock;

/// The 40-bit sources, each with the wrappers the tests call (results through pointers come
/// back as values).
const FILES: &[(&str, &str)] = &[
    (
        "f40_round.c",
        "__f40 t_modf_f(__f40 x) { __f40 i; return __sharc_modf40(x, &i); }\n\
         __f40 t_modf_i(__f40 x) { __f40 i; __sharc_modf40(x, &i); return i; }\n",
    ),
    (
        "f40_fexp.c",
        "__f40 t_frexp_m(__f40 x) { int e; return __sharc_frexp40(x, &e); }\n\
         int t_frexp_e(__f40 x) { int e; __sharc_frexp40(x, &e); return e; }\n",
    ),
    ("f40_minmax.c", ""),
    (
        "f40_fmod.c",
        "int t_remquo_q(__f40 x, __f40 y) { int q; __sharc_remquo40(x, y, &q); return q; }\n",
    ),
    ("f40_atan.c", ""),
];

/// The IR of each source (with its wrappers), built once with the driver's libm options.
fn modules() -> &'static Vec<sir::Module> {
    static M: OnceLock<Vec<sir::Module>> = OnceLock::new();
    M.get_or_init(|| {
        FILES
            .iter()
            .map(|(file, wrap)| {
                let src = libsharc_rt::LIBM_F40
                    .iter()
                    .find(|(f, _)| f == file)
                    .unwrap_or_else(|| panic!("{file} is not in libsharc_rt::LIBM_F40"))
                    .1;
                let src = libsharc_rt::libm_source(src) + wrap;
                sharc_cc::c_to_sir(&src, file, &driver::libm_opts()).unwrap()
            })
            .collect()
    })
}

/// Runs the C function `name` (its C name) on each argument list in the IR interpreter.
fn host(name: &str, args: &[Vec<Val>]) -> Vec<Val> {
    let sym = format!("_{name}");
    let m = modules()
        .iter()
        .find(|m| m.funcs.iter().any(|f| f.name == sym))
        .unwrap_or_else(|| panic!("no function {name}"));
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    args.iter()
        .map(|a| {
            it.fuel = 1_000_000;
            it.call(&sym, a)
                .unwrap_or_else(|e| panic!("{name}{a:?}: {e}"))
                .unwrap()
        })
        .collect()
}

fn d(x: u64) -> Val {
    Val::D(x)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    /// A uniform f64 in [lo, hi).
    fn range(&mut self, lo: f64, hi: f64) -> f64 {
        lo + (hi - lo) * ((self.next() >> 11) as f64 / (1u64 << 53) as f64)
    }
}

const NAN: u64 = 0xff_ffff_ffff;

/// An f64 rounded to the 40-bit format (to nearest, ties to even; for test inputs).
fn to40(x: f64) -> u64 {
    if x.is_nan() {
        return NAN;
    }
    if x == 0.0 || x.is_infinite() {
        return f64_to_f40(x);
    }
    round40(&Bf::from_f64(x))
}

fn is_nan40(b: u64) -> bool {
    b >> 31 & 0xff == 0xff && b & 0x7fff_ffff != 0
}

/// Whether the 40-bit result `got` is the f64 `want`: the same value and sign (a subnormal
/// encoding reads as a zero of its sign), or both NaN.
fn same(got: u64, want: f64) -> bool {
    let g = f40_to_f64(got);
    if want.is_nan() || g.is_nan() {
        return want.is_nan() && g.is_nan();
    }
    g.to_bits() == want.to_bits()
}

const SIGN: u64 = 1 << 39;

/// Fraction patterns that meet each boundary: the 2^0 bit for every exponent below 2^31, the
/// low byte, the halves.
const FRACTIONS: [u64; 16] = [
    0,
    1,
    2,
    0x7f,
    0x80,
    0xff,
    0x100,
    0x4000_0000,
    0x3fff_ffff,
    0x4000_0001,
    0x7fff_fffe,
    0x7fff_ffff,
    0x7fff_ff00,
    0x2000_0000,
    0x5555_5555,
    0x0000_8000,
];

/// Integers around the edges of the rounding functions, with the halves beside them and the
/// 40-bit neighbours of both, as positive encodings.
fn integer_edges() -> impl Iterator<Item = u64> {
    let ints = [
        0.0,
        1.0,
        2.0,
        3.0,
        7.0,
        100.0,
        1073741824.0,
        2147483646.0,
        2147483647.0,
    ];
    ints.into_iter()
        .flat_map(|k| [k - 0.5, k, k + 0.5])
        .flat_map(|x| [-1i64, 0, 1].map(|step| (to40(x) as i64 + step) as u64 & 0x7f_ffff_ffff))
}

/// Encodings for the exact functions, of both signs: every biased exponent with each of
/// [`FRACTIONS`], and [`integer_edges`].
fn edge_inputs() -> Vec<u64> {
    (0..256u64)
        .flat_map(|be| FRACTIONS.map(|f| be << 31 | f))
        .chain(integer_edges())
        .flat_map(|x| [x, SIGN | x])
        .collect()
}

/// `n` random encodings (all exponents) and `n` random values of moderate size.
fn random_inputs(r: &mut Rng, n: usize) -> Vec<u64> {
    let mut v = Vec::new();
    for _ in 0..n {
        v.push(r.next() & 0xff_ffff_ffff);
        let m = r.range(-40.0, 40.0);
        v.push(to40(m * 2f64.powi((r.next() % 40) as i32 - 8)));
    }
    v
}

/// The host results of the unary `name` on `xs`, with the arguments.
fn host1(name: &str, xs: &[u64]) -> Vec<(u64, Val)> {
    let got = host(name, &xs.iter().map(|&x| vec![d(x)]).collect::<Vec<_>>());
    xs.iter().copied().zip(got).collect()
}

/// The binary64 references of the exact functions.
type Unary = fn(f64) -> f64;
type Binary = fn(f64, f64) -> f64;

/// The failures of `name` (C name) on `xs` against `want` (binary64).
fn check1(name: &str, xs: &[u64], want: impl Fn(f64) -> f64) -> Vec<String> {
    let mut fails = Vec::new();
    for (x, g) in host1(name, xs) {
        let w = want(f40_to_f64(x));
        if !same(g.d(), w) {
            fails.push(format!(
                "{name}({x:#012x} = {:e}) = {:#012x} = {:e}, want {w:e}",
                f40_to_f64(x),
                g.d(),
                f40_to_f64(g.d())
            ));
        }
    }
    fails
}

/// [`check1`] for a function with an int (or long) result.
fn check_int(name: &str, xs: &[u64], want: impl Fn(f64) -> i32) -> Vec<String> {
    let mut fails = Vec::new();
    for (x, g) in host1(name, xs) {
        let (g, w) = (g.w() as i32, want(f40_to_f64(x)));
        if g != w {
            fails.push(format!("{name}({x:#012x}) = {g}, want {w}"));
        }
    }
    fails
}

/// A binary64 result in the 40-bit range: below 2^-126 a zero of its sign, above the largest
/// finite value an infinity.
fn flush(x: f64) -> f64 {
    if x.abs() < pow2f(-126) {
        0.0f64.copysign(x)
    } else if x.abs() >= pow2f(128) {
        f64::INFINITY.copysign(x)
    } else {
        x
    }
}

/// C's lrint/lround on a 32-bit long: saturated, NaN gives LONG_MAX.
fn to_long(r: f64) -> i32 {
    if r.is_nan() || r >= 2147483648.0 {
        i32::MAX
    } else if r < -2147483648.0 {
        i32::MIN
    } else {
        r as i32
    }
}

fn report(fails: &[String]) {
    assert!(
        fails.is_empty(),
        "{} failures:\n{}",
        fails.len(),
        fails[..fails.len().min(30)].join("\n")
    );
}

/// The fraction part of modf: exact, with the sign of x.
fn fraction(x: f64) -> f64 {
    let f = if x.is_infinite() { 0.0 } else { x - x.trunc() };
    f.copysign(x)
}

// TRLC-LINKS: REQ-TC-1500
#[test]
fn rounding_functions_are_exact() {
    let mut xs = edge_inputs();
    xs.extend(random_inputs(&mut Rng(0x2545_f491_4f6c_dd1d), 20000));
    let functions: [(&str, Unary); 8] = [
        ("__sharc_trunc40", f64::trunc),
        ("__sharc_floor40", f64::floor),
        ("__sharc_ceil40", f64::ceil),
        ("__sharc_round40", f64::round),
        ("__sharc_rint40", f64::round_ties_even),
        ("__sharc_nearbyint40", f64::round_ties_even),
        ("t_modf_i", f64::trunc),
        ("t_modf_f", fraction),
    ];
    let mut fails = Vec::new();
    for (name, want) in functions {
        fails.extend(check1(name, &xs, want));
    }
    fails.extend(check_int("__sharc_lrint40", &xs, |x| {
        to_long(x.round_ties_even())
    }));
    fails.extend(check_int("__sharc_lround40", &xs, |x| to_long(x.round())));
    report(&fails);
}

/// frexp's significand and exponent: m in [1/2, 1) with x = m 2^e; zero, infinity, NaN with
/// exponent 0.
fn frexp(x: f64) -> (f64, i32) {
    if x == 0.0 || !x.is_finite() {
        return (x, 0);
    }
    let e = Bf::from_f64(x).ilog2() as i32 + 1;
    (x * pow2f(-e as i64), e)
}

fn logb(x: f64) -> f64 {
    if x == 0.0 {
        f64::NEG_INFINITY
    } else if x.is_finite() {
        Bf::from_f64(x).ilog2() as f64
    } else {
        x.abs()
    }
}

fn ilogb(x: f64) -> i32 {
    if x == 0.0 || x.is_nan() {
        i32::MIN
    } else if x.is_infinite() {
        i32::MAX
    } else {
        Bf::from_f64(x).ilog2() as i32
    }
}

/// The inputs of the exponent functions' tests.
fn exponent_inputs() -> Vec<u64> {
    let mut xs = edge_inputs();
    xs.extend(random_inputs(&mut Rng(0x9e37_79b9_7f4a_7c15), 10000));
    xs
}

// TRLC-LINKS: REQ-TC-1500
#[test]
fn exponent_functions_are_exact() {
    let xs = exponent_inputs();
    let mut fails = check1("t_frexp_m", &xs, |x| frexp(x).0);
    fails.extend(check_int("t_frexp_e", &xs, |x| frexp(x).1));
    fails.extend(check1("__sharc_logb40", &xs, logb));
    fails.extend(check_int("__sharc_ilogb40", &xs, ilogb));
    report(&fails);
}

/// scalbn, ldexp and scalbln: every n where the result crosses a range edge, and extremes.
// TRLC-LINKS: REQ-TC-1500
#[test]
fn scaling_functions_are_exact() {
    let mut ns: Vec<i32> = (-300..=300).step_by(7).collect();
    ns.extend([
        -254, -253, -252, -229, -228, -127, -126, -125, -1, 0, 1, 126, 127, 128, 253, 254, 255,
    ]);
    ns.extend([i32::MIN, i32::MIN + 1, -100000, 100000, i32::MAX]);
    let mut r = Rng(77);
    let mut pairs = Vec::new();
    for (k, &x) in exponent_inputs().iter().enumerate().step_by(3) {
        pairs.push((x, ns[k % ns.len()]));
        pairs.push((x, ns[(r.next() % ns.len() as u64) as usize]));
    }
    let args: Vec<Vec<Val>> = pairs
        .iter()
        .map(|&(x, n)| vec![d(x), Val::W(n as u32)])
        .collect();
    let mut fails = Vec::new();
    for name in ["__sharc_scalbn40", "__sharc_ldexp40", "__sharc_scalbln40"] {
        let bad = |(&(x, n), g): (&(u64, i32), Val)| {
            let w = flush(f40_to_f64(x) * pow2f(n.clamp(-600, 600) as i64));
            (!same(g.d(), w))
                .then(|| format!("{name}({x:#012x}, {n}) = {:#012x}, want {w:e}", g.d()))
        };
        fails.extend(pairs.iter().zip(host(name, &args)).filter_map(bad));
    }
    report(&fails);
}

/// The special and boundary values of the binary functions' arguments.
const SPECIALS: [u64; 22] = [
    0,
    SIGN,
    0x7f_8000_0000,
    0xff_8000_0000,
    NAN,
    0x7f_c000_0000,
    0x00_0000_0001,
    0x80_0000_00ff,
    0x00_8000_0000,
    0x80_8000_0000,
    0x00_8000_0001,
    0x7f_7fff_ffff,
    0xff_7fff_ffff,
    0x3f_8000_0000,
    0xbf_8000_0000,
    0x3f_8000_0001,
    0x3f_7fff_ffff,
    0x40_0000_0000,
    0x40_4000_0000,
    0xc0_c000_0000,
    0x3f_0000_0000,
    0x40_c90f_daa2,
];

/// Every exponent `ea` with a few significands against a far exponent, itself and the one
/// below, random signs.
fn exponent_pairs(r: &mut Rng, ea: u64) -> Vec<(u64, u64)> {
    let fr = [0u64, 1, 0x7fff_ffff, 0x4000_0000, 0x1234_5678, 0x7fff_ff80];
    let mut v = Vec::new();
    for (k, &fa) in fr.iter().enumerate() {
        let eb = 1 + (ea * 37 + k as u64 * 11) % 254;
        let fb = fr[(k + 1) % fr.len()];
        let a = r.next() & SIGN | ea << 31 | fa;
        let sb = r.next() & SIGN;
        v.push((a, sb | eb << 31 | fb));
        v.push((a, sb | ea << 31 | fb));
        v.push((a, sb | (ea.max(2) - 1) << 31 | fa));
    }
    v
}

/// A random encoding and one near it, any other, a moderate value, or one up to 39 binades
/// smaller.
fn random_pair(r: &mut Rng) -> (u64, u64) {
    let a = r.next() & 0xff_ffff_ffff;
    let b = match r.next() % 4 {
        0 => (a & !0x7fff_ffff) | (a.wrapping_add(r.next() % 9).wrapping_sub(4) & 0x7fff_ffff),
        1 => r.next() & 0xff_ffff_ffff,
        2 => to40(r.range(-50.0, 50.0)),
        _ => {
            let e = (a >> 31 & 0xff).saturating_sub(r.next() % 40).max(1);
            r.next() & SIGN | e << 31 | (r.next() & 0x7fff_ffff)
        }
    };
    (a, b)
}

/// Argument pairs for the binary functions: the special and boundary values against each
/// other, every exponent with a few significands against near and far exponents, and `n`
/// random pairs of any encoding and `n` of moderate values.
fn pairs(r: &mut Rng, n: usize) -> Vec<(u64, u64)> {
    let mut v: Vec<(u64, u64)> = SPECIALS
        .iter()
        .flat_map(|&a| SPECIALS.map(|b| (a, b)))
        .collect();
    v.extend((1..255).flat_map(|ea| exponent_pairs(r, ea)));
    for _ in 0..n {
        v.push(random_pair(r));
        v.push((to40(r.range(-1000.0, 1000.0)), to40(r.range(-30.0, 30.0))));
    }
    v
}

/// Whether fmod(x, y) and remainder(x, y) are NaN.
fn no_remainder(x: f64, y: f64) -> bool {
    x.is_infinite() || y == 0.0 || (x + y).is_nan()
}

fn fmod(x: f64, y: f64) -> f64 {
    if no_remainder(x, y) {
        f64::NAN
    } else {
        flush(x % y)
    }
}

/// IEEE remainder of binary64 values holding 40-bit values (exact), and the quotient's low
/// three bits.
fn remainder(x: f64, y: f64) -> (f64, u32) {
    if no_remainder(x, y) {
        return (f64::NAN, 0);
    }
    if y.is_infinite() {
        return (x, 0);
    }
    let (r, q) = nearest(x.abs(), y.abs());
    // a zero has the sign of x, as the other remainders have times their own
    let r = if r == 0.0 { 0.0 } else { r };
    (if x.is_sign_negative() { -r } else { r }, q & 7)
}

/// x - q y for the integer q nearest to x/y (ties to even), and q modulo 8 or one more;
/// x >= 0, y > 0 finite.
fn nearest(x: f64, y: f64) -> (f64, u32) {
    let r = x % (8.0 * y); // exact; the quotient's low three bits follow
    let (q, r) = ((r / y) as u32, r % y);
    if 2.0 * r > y || (2.0 * r == y && q & 1 == 1) {
        (r - y, q + 1)
    } else {
        (r, q)
    }
}

/// nextafter on the 40-bit values, from binary64 arithmetic.
fn nextafter(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        return f64::NAN;
    }
    if x == y {
        return y;
    }
    if x == 0.0 {
        return pow2f(-126).copysign(y);
    }
    let a = x.abs();
    if a == f64::INFINITY {
        return f40_to_f64(0x7f_7fff_ffff).copysign(x);
    }
    let up = (x < y) == (x > 0.0);
    flush(neighbour(a, up).copysign(x))
}

/// The value next to the positive finite `a`, above or below it.
fn neighbour(a: f64, up: bool) -> f64 {
    let e = Bf::from_f64(a).ilog2();
    if up {
        a + pow2f(e - 31)
    } else if a == pow2f(e) {
        a - pow2f(e - 32)
    } else {
        a - pow2f(e - 31)
    }
}

/// -0 is below +0, and a NaN is missing data.
fn fmin(x: f64, y: f64) -> f64 {
    let below = x < y || (x == y && x.is_sign_negative());
    if below || y.is_nan() {
        x
    } else {
        y
    }
}

fn fmax(x: f64, y: f64) -> f64 {
    -fmin(-x, -y)
}

fn fdim(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x <= y {
        0.0
    } else if x - y == f64::INFINITY {
        f64::INFINITY
    } else {
        // rounded once, from the exact difference (binary64 would round it first)
        f40_to_f64(round40(&Bf::from_f64(x).sub(&Bf::from_f64(y))))
    }
}

/// The pairs of the binary functions' tests, and as arguments.
fn binary_inputs() -> (Vec<(u64, u64)>, Vec<Vec<Val>>) {
    let ps = pairs(&mut Rng(0xdead_beef_1234_5678), 30000);
    let args = ps.iter().map(|&(a, b)| vec![d(a), d(b)]).collect();
    (ps, args)
}

// TRLC-LINKS: REQ-TC-1501, REQ-TC-1502
#[test]
fn binary_functions_are_exact() {
    let functions: [(&str, Binary); 7] = [
        ("__sharc_fmod40", fmod),
        ("__sharc_remainder40", |x, y| flush(remainder(x, y).0)),
        ("__sharc_fmin40", fmin),
        ("__sharc_fmax40", fmax),
        ("__sharc_fdim40", fdim),
        ("__sharc_copysign40", |x, y| x.abs().copysign(y)),
        ("__sharc_nextafter40", nextafter),
    ];
    let (ps, args) = binary_inputs();
    let mut fails = Vec::new();
    for (name, want) in functions {
        let bad = |(&(a, b), g): (&(u64, u64), Val)| {
            let w = want(f40_to_f64(a), f40_to_f64(b));
            (!same(g.d(), w)).then(|| {
                let v = f40_to_f64(g.d());
                format!(
                    "{name}({a:#012x}, {b:#012x}) = {:#012x} = {v:e}, want {w:e}",
                    g.d()
                )
            })
        };
        fails.extend(ps.iter().zip(host(name, &args)).filter_map(bad));
    }
    report(&fails);
}

/// remquo's quotient: its low three bits, and the sign of x/y unless it is zero.
// TRLC-LINKS: REQ-TC-1501
#[test]
fn remquo_quotients_are_exact() {
    let (ps, args) = binary_inputs();
    let mut fails = Vec::new();
    for (&(a, b), g) in ps.iter().zip(host("t_remquo_q", &args)) {
        let (r, q) = remainder(f40_to_f64(a), f40_to_f64(b));
        let g = g.w() as i32;
        let sign_ok = g == 0 || (g < 0) == ((a ^ b) & SIGN != 0);
        if !r.is_nan() && (g.unsigned_abs() & 7 != q || !sign_ok) {
            fails.push(format!(
                "remquo({a:#012x}, {b:#012x}) quotient {g}, want low bits {q}"
            ));
        }
    }
    report(&fails);
}

// TRLC-LINKS: REQ-TC-1502
#[test]
fn fabs_is_the_inline_instruction() {
    report(&check1("__sharc_fabs40", &edge_inputs(), f64::abs));
}

// ---- inverse trigonometry ----

/// A function of the accuracy sweep: C name, the binary64 and exact references, arity.
struct Trig {
    name: &'static str,
    f64ref: Binary,
    exact: fn(&Bf, &Bf) -> Bf,
    binary: bool,
}

const TRIG: &[Trig] = &[
    Trig {
        name: "__sharc_atan40",
        f64ref: |x, _| x.atan(),
        exact: |x, _| atan(x),
        binary: false,
    },
    Trig {
        name: "__sharc_asin40",
        f64ref: |x, _| x.asin(),
        exact: |x, _| asin(x),
        binary: false,
    },
    Trig {
        name: "__sharc_acos40",
        f64ref: |x, _| x.acos(),
        exact: |x, _| acos(x),
        binary: false,
    },
    Trig {
        name: "__sharc_atan240",
        f64ref: |y, x| y.atan2(x),
        exact: |y, x| atan2(y, x),
        binary: true,
    },
];

/// Samples per function (`SHARC_LIBM40_SAMPLES`, default 20000).
fn samples() -> usize {
    std::env::var("SHARC_LIBM40_SAMPLES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(20000)
}

/// A random positive argument of atan (the ratio of atan2), by region `k`: each side of every
/// reduction boundary, uniform in value and in exponent.
fn atan_arg(k: u64, r: &mut Rng) -> f64 {
    match k {
        0 => r.range(0.0, 0.2578),
        1 => r.range(0.2578, 1.0),
        2 => r.range(1.0, 4.0),
        3 => r.range(4.0, 130.0),
        _ => pow2f(r.range(-30.0, 40.0).floor() as i64) * r.range(1.0, 2.0),
    }
}

/// The same for asin and acos: [0, 1], close to 1 and close to 0.
fn asin_arg(k: u64, r: &mut Rng) -> f64 {
    match k {
        0 | 1 => r.range(0.0, 0.5),
        2 | 3 => r.range(0.5, 1.0),
        4 => 1.0 - pow2f(-((r.next() % 33) as i64)) * r.range(0.0, 1.0),
        _ => pow2f(-((r.next() % 20) as i64)) * r.range(0.5, 1.0),
    }
}

/// One random argument (pair) of an inverse trigonometric function.
fn trig_arg(t: &Trig, r: &mut Rng) -> (u64, u64) {
    let k = r.next() % 8;
    let s = r.next() & SIGN;
    let x = if t.name.contains("atan") {
        atan_arg(k, r)
    } else {
        asin_arg(k, r)
    };
    if !t.binary {
        return (s | to40(x), 0);
    }
    // atan2: x is the ratio |y|/|x|, the scale and both signs random
    let m = to40(pow2f(r.range(-60.0, 60.0).floor() as i64) * r.range(1.0, 2.0));
    (to40(f40_to_f64(m) * x) | s, m | r.next() & SIGN)
}

/// The positive arguments at every reduction boundary, with their neighbours.
fn trig_edges() -> impl Iterator<Item = u64> {
    let fixed = [-17, -90, -1, 0, 7].map(pow2f);
    let cells = (16..=64).flat_map(|j| {
        let mid = (j as f64 + 0.5) / 64.0;
        [mid, 1.0 / mid]
    });
    fixed
        .into_iter()
        .chain([33.0 / 128.0, 1.0 - pow2f(-32)])
        .chain(cells)
        .flat_map(|e| (-3i64..=3).map(move |k| (to40(e) as i64 + k) as u64))
}

/// Sample arguments: [`trig_edges`] of both signs (for atan2 against 1, either way), then
/// random ones up to `n`.
fn trig_inputs(t: &Trig, n: usize, r: &mut Rng) -> Vec<(u64, u64)> {
    const ONE: u64 = 0x3f_8000_0000;
    let edges = trig_edges().flat_map(|x| [x, SIGN | x]);
    let mut v: Vec<(u64, u64)> = if t.binary {
        edges
            .flat_map(|x| [(x, ONE), (x & SIGN | ONE, x & !SIGN)])
            .collect()
    } else {
        edges.map(|x| (x, 0)).collect()
    };
    while v.len() < n {
        v.push(trig_arg(t, r));
    }
    v
}

/// The error in ulps of the result `g` of `t` at (`a`, `b`) against binary64, or `None` where
/// the exact value is NaN, zero or flushed (the tests of the specials).
fn f64_err(t: &Trig, (a, b): (u64, u64), g: u64) -> Option<f64> {
    let (x, y) = (f40_to_f64(a), f40_to_f64(b));
    let w = (t.f64ref)(x, y);
    let zero_arg = t.binary && (x == 0.0 || y == 0.0);
    if zero_arg || !w.is_finite() || w.abs() < pow2f(-126) {
        return None;
    }
    let ulp = pow2f(Bf::from_f64(w).ilog2() - 31);
    Some(((f40_to_f64(g) - w) / ulp).abs())
}

/// The same error against the exact reference, which must agree with the binary64 figure `e`.
fn exact_err(t: &Trig, (a, b): (u64, u64), (g, e): (u64, f64)) -> f64 {
    let y = f40(b).unwrap_or_else(Bf::zero);
    let re = ulp_err(g, &(t.exact)(&f40(a).unwrap(), &y));
    assert!(
        (re - e).abs() < 1e-4,
        "{}: binary64 and exact references disagree at {a:#x}, {b:#x}: {e} {re}",
        t.name
    );
    re
}

/// The largest error of `t` over `xs`, its argument, and the number checked exactly.
fn trig_err(t: &Trig, xs: &[(u64, u64)]) -> (f64, (u64, u64), usize) {
    let args: Vec<Vec<Val>> = xs
        .iter()
        .map(|&(a, b)| {
            if t.binary {
                vec![d(a), d(b)]
            } else {
                vec![d(a)]
            }
        })
        .collect();
    let mut worst = (0.0, (0, 0));
    let mut exact = 0;
    for (k, (&at, g)) in xs.iter().zip(host(t.name, &args)).enumerate() {
        let Some(mut e) = f64_err(t, at, g.d()) else {
            continue;
        };
        if e > 0.4 || k % 64 == 0 {
            exact += 1;
            e = exact_err(t, at, (g.d(), e));
        }
        // A result that is no number is the worst one, and stays it.
        if e.is_nan() || e > worst.0 {
            worst = (e, at);
        }
    }
    (worst.0, worst.1, exact)
}

// TRLC-LINKS: REQ-TC-1503
#[test]
fn inverse_trig_within_one_ulp() {
    let n = samples();
    let mut fails = Vec::new();
    for t in TRIG {
        let xs = trig_inputs(t, n, &mut Rng(0x0123_4567_89ab_cdef ^ t.name.len() as u64));
        let (e, at, exact) = trig_err(t, &xs);
        eprintln!(
            "{}: max {e:.4} ulp at ({:#012x}, {:#012x}) over {} samples ({exact} against the exact reference)",
            t.name,
            at.0,
            at.1,
            xs.len()
        );
        if e.is_nan() || e > 1.0 {
            fails.push(format!("{}: {e} ulp at {at:x?}", t.name));
        }
    }
    report(&fails);
}

const INF: u64 = 0x7f_8000_0000;
const ONE: u64 = 0x3f_8000_0000;
/// A subnormal encoding (read as zero).
const TINY: u64 = 0x00_0000_1234;
/// The smallest and the largest normal value.
const MIN: u64 = 0x00_8000_0000;
const MAX: u64 = 0x7f_7fff_ffff;

/// `pi n / 2^k` rounded.
fn pi_times(n: i64, k: i64) -> u64 {
    round40(&pi().mul(&Bf::int(n)).scale(-k))
}

/// The failures of `name` on argument lists with the results they must give (any NaN for a NaN).
fn check_cases(name: &str, cases: &[(Vec<u64>, u64)]) -> Vec<String> {
    let args: Vec<Vec<Val>> = cases
        .iter()
        .map(|c| c.0.iter().map(|&x| d(x)).collect())
        .collect();
    let got = host(name, &args);
    cases
        .iter()
        .zip(got)
        .filter(|((_, w), g)| !same(g.d(), f40_to_f64(*w)))
        .map(|((a, w), g)| format!("{name}({a:#012x?}) = {:#012x}, want {w:#012x}", g.d()))
        .collect()
}

/// The special values of atan, asin and acos (C11 F.10.1).
// TRLC-LINKS: REQ-TC-1503
#[test]
fn inverse_trig_specials_unary() {
    let (pi, pio2) = (pi_times(1, 0), pi_times(1, 1));
    let above_one = [ONE + 1, 0x40_0000_0000, INF, NAN];
    let nans = above_one
        .into_iter()
        .flat_map(|x| [(x, NAN), (x | SIGN, NAN)]);
    let on = |v: &[(u64, u64)]| v.iter().map(|&(x, w)| (vec![x], w)).collect::<Vec<_>>();
    let atan = [
        (0, 0),
        (SIGN, SIGN),
        (INF, pio2),
        (SIGN | INF, SIGN | pio2),
        (NAN, NAN),
    ];
    let mut asin = vec![(0, 0), (SIGN, SIGN), (ONE, pio2), (SIGN | ONE, SIGN | pio2)];
    let mut acos = vec![
        (ONE, 0),
        (SIGN | ONE, pi),
        (0, pio2),
        (SIGN, pio2),
        (TINY, pio2),
    ];
    asin.extend(nans.clone());
    acos.extend(nans);
    let mut fails = check_cases("__sharc_atan40", &on(&atan));
    fails.extend(check_cases("__sharc_asin40", &on(&asin)));
    fails.extend(check_cases("__sharc_acos40", &on(&acos)));
    report(&fails);
}

/// The special values of atan2 (C11 F.10.1.4), and results at the ends of the range.
// TRLC-LINKS: REQ-TC-1503
#[test]
fn inverse_trig_specials_binary() {
    let (pi, pio2, pio4) = (pi_times(1, 0), pi_times(1, 1), pi_times(1, 2));
    let pos = 0x40_2000_0000; // 2.5
                              // y >= 0; the results for -y are the negated ones
    let cases = [
        (0, 0, 0),
        (0, SIGN, pi),
        (0, pos, 0),
        (0, SIGN | pos, pi),
        (pos, 0, pio2),
        (pos, SIGN, pio2),
        (pos, TINY, pio2),
        (TINY, SIGN | pos, pi),
        (INF, INF, pio4),
        (INF, SIGN | INF, pi_times(3, 2)),
        (pos, INF, 0),
        (pos, SIGN | INF, pi),
        (INF, pos, pio2),
        (INF, SIGN | pos, pio2),
        (MAX, MIN, pio2),
        (MIN, MAX, 0),
        (MIN, SIGN | MAX, pi),
    ];
    let nans = [(NAN, ONE), (ONE, NAN), (NAN, NAN), (INF, NAN)];
    let cases: Vec<(Vec<u64>, u64)> = cases
        .into_iter()
        .flat_map(|(y, x, w)| [(vec![y, x], w), (vec![SIGN | y, x], SIGN | w)])
        .chain(nans.map(|(y, x)| (vec![y, x], NAN)))
        .collect();
    report(&check_cases("__sharc_atan240", &cases));
}

/// atan and asin are odd, and atan2 in y: the bits of f(-x) are those of f(x) with the sign
/// changed.
// TRLC-LINKS: REQ-TC-1503
#[test]
fn inverse_trig_is_odd() {
    let mut r = Rng(5);
    let mut fails = Vec::new();
    let mut check = |f: &str, args: &[Vec<u64>]| {
        let run = |sign: u64| {
            let flip = |a: &Vec<u64>| {
                a.iter()
                    .enumerate()
                    .map(|(k, &x)| d(if k == 0 { x ^ sign } else { x }))
                    .collect()
            };
            host(f, &args.iter().map(flip).collect::<Vec<Vec<Val>>>())
        };
        let odd = run(0)
            .iter()
            .zip(run(SIGN))
            .map(|(p, n)| n.d() == p.d() ^ SIGN)
            .collect::<Vec<_>>();
        fails.extend(
            args.iter()
                .zip(odd)
                .filter(|x| !x.1)
                .map(|x| format!("{f} is not odd at {:#x?}", x.0)),
        );
    };
    let any = |r: &mut Rng| r.next() & 0x7f_7fff_ffff;
    let atan: Vec<_> = (0..2000).map(|_| vec![any(&mut r)]).collect();
    let asin: Vec<_> = (0..2000).map(|_| vec![to40(r.range(0.0, 1.0))]).collect();
    let atan2: Vec<_> = (0..2000)
        .map(|_| vec![any(&mut r), any(&mut r) | r.next() & SIGN])
        .collect();
    check("__sharc_atan40", &atan);
    check("__sharc_asin40", &asin);
    check("__sharc_atan240", &atan2);
    report(&fails);
}

// ---- constants and coefficients ----

/// Polynomial degrees (in x^2) of atan on |x| <= 33/128 and asin on |x| <= 1/2.
const ATAN_N: usize = 5;
const ASIN_N: usize = 8;

/// The generated block of f40_atan.c: pi/2, pi, pi/4, 3 pi/4 and atan(j/64) rounded from the
/// exact values (pairs: the value rounded, then the rest rounded), the Taylor coefficients
/// -1/3 and 1/5 rounded, and the polynomial fits (fit40: Remez on 192-bit arithmetic, the
/// coefficients rounded to the format one at a time from the constant term up and the rest
/// refitted), with their approximation errors.
fn generated_block() -> String {
    let mut s = String::from("/* @generated libm40b constants begin */\n");
    s +=
        "/* by crates/sharc-cc/tests/libm40b.rs, generated_block (see coefficients_reproduce) */\n";
    s += &pi_block();
    // atan: |x| <= 33/128 and a margin of 2^-10 for atan2's quotient
    let xa = Bf::ratio(33 * 1025, 128 * 1024);
    let (c, err) = fit40(&atan_tail_fn, &xa.mul(&xa), ATAN_N);
    s += &format!(
        "/* (atan x - x)/x^3 = P(x^2) for |x| <= 33/128 (1 + 2^-10), max z |P - fit| {err:.2e} (2^{:.1}) */\n",
        err.log2()
    );
    s += &format!("#define LIBM40_ATAN_POLY(z) {}\n", horner(&c));
    s += &format!(
        "#define LIBM40_ATAN_T3 {} /* -1/3 */\n#define LIBM40_ATAN_T5 {} /* 1/5 */\n",
        c_hex(round40(&Bf::ratio(-1, 3))),
        c_hex(round40(&Bf::ratio(1, 5)))
    );
    let (c, err) = fit40(&asin_tail_fn, &Bf::ratio(1, 4), ASIN_N);
    s += &format!(
        "/* (asin x - x)/x^3 = Q(x^2) for |x| <= 1/2, max z |Q - fit| {err:.2e} (2^{:.1}) */\n",
        err.log2()
    );
    s += &format!("#define LIBM40_ASIN_POLY(z) {}\n", horner(&c));
    s + &table_block() + "/* @generated libm40b constants end */\n"
}

/// `x` rounded, and the rest rounded, as C constants.
fn c_pair(x: &Bf) -> (String, String) {
    let hi = round40(x);
    let lo = round40(&x.sub(&f40(hi).unwrap()));
    (c_hex(hi), c_hex(lo))
}

/// pi/2 and pi as pairs, pi/4 and 3 pi/4.
fn pi_block() -> String {
    let mut s = String::new();
    for (name, x) in [("PIO2", pi().scale(-1)), ("PI", pi())] {
        let (h, l) = c_pair(&x);
        s += &format!("#define LIBM40_{name}_HI {h}\n#define LIBM40_{name}_LO {l}\n");
    }
    s + &format!(
        "#define LIBM40_PIO4 {}\n#define LIBM40_3PIO4 {}\n",
        c_hex(pi_times(1, 2)),
        c_hex(pi_times(3, 2))
    )
}

/// The polynomial with coefficients `c` (constant term first) in Horner's form.
fn horner(c: &[u64]) -> String {
    let (last, rest) = c.split_last().unwrap();
    let e = rest
        .iter()
        .rev()
        .fold(c_hex(*last), |e, &k| format!("{} + (z) * ({e})", c_hex(k)));
    format!("({e})")
}

/// atan(j/64) as pairs.
fn table_block() -> String {
    let (hi, lo): (Vec<_>, Vec<_>) = (0..=64).map(|j| c_pair(&atan(&Bf::ratio(j, 64)))).unzip();
    let array = |name: &str, v: Vec<String>| {
        format!(
            "static const __f40 libm40_atan_{name}[65] = {{\n    {}\n}};\n",
            v.join(",\n    ")
        )
    };
    String::from("/* atan(j/64) = hi[j] + lo[j], j = 0 .. 64 */\n")
        + &array("hi", hi)
        + &array("lo", lo)
}

/// The constants and coefficients in f40_atan.c are the generated ones (run with
/// `-- --ignored --nocapture` to print the block).
// TRLC-LINKS: REQ-TC-1503
#[test]
#[ignore = "the Remez fits take minutes; run when changing f40_atan.c"]
fn coefficients_reproduce() {
    let want = generated_block();
    eprintln!("{want}");
    let src = libsharc_rt::LIBM_F40
        .iter()
        .find(|(f, _)| *f == "f40_atan.c")
        .unwrap()
        .1;
    let end = "/* @generated libm40b constants end */\n";
    let b = src
        .find("/* @generated libm40b constants begin */")
        .unwrap();
    let e = src.find(end).unwrap() + end.len();
    assert_eq!(
        &src[b..e],
        want,
        "f40_atan.c's generated block differs (printed above)"
    );
}

// ---- simulator ----

/// One function of the simulator check: the C expression of a call on `a`, `b` (doubles,
/// `-fdouble=40`), and its host model (C name, arity, an int result).
struct Sim {
    call: &'static str,
    host: &'static str,
    binary: bool,
    int: bool,
}

impl Sim {
    /// Whether the second argument is an exponent (int or long), not a double.
    fn scales(&self) -> bool {
        self.host.contains("ldexp") || self.host.contains("scalb")
    }
}

/// A unary function: its call and its host model.
const fn un(call: &'static str, host: &'static str) -> Sim {
    Sim {
        call,
        host,
        binary: false,
        int: false,
    }
}

/// A binary function.
const fn bin(call: &'static str, host: &'static str) -> Sim {
    Sim {
        binary: true,
        ..un(call, host)
    }
}

/// `f`, whose host model gives an int.
const fn int(f: Sim) -> Sim {
    Sim { int: true, ..f }
}

const SIM: &[Sim] = &[
    un("trunc(a)", "__sharc_trunc40"),
    un("floor(a)", "__sharc_floor40"),
    un("ceil(a)", "__sharc_ceil40"),
    un("round(a)", "__sharc_round40"),
    un("rint(a)", "__sharc_rint40"),
    un("nearbyint(a)", "__sharc_nearbyint40"),
    int(un("(double)lrint(a)", "__sharc_lrint40")),
    int(un("(double)lround(a)", "__sharc_lround40")),
    un("wmodf_f(a)", "t_modf_f"),
    un("wmodf_i(a)", "t_modf_i"),
    un("wfrexp_m(a)", "t_frexp_m"),
    int(un("(double)wfrexp_e(a)", "t_frexp_e")),
    bin("ldexp(a, (int)b)", "__sharc_ldexp40"),
    bin("scalbn(a, (int)b)", "__sharc_scalbn40"),
    bin("scalbln(a, (long)b)", "__sharc_scalbln40"),
    un("logb(a)", "__sharc_logb40"),
    int(un("(double)ilogb(a)", "__sharc_ilogb40")),
    un("(fabs)(a)", "__sharc_fabs40"),
    bin("copysign(a, b)", "__sharc_copysign40"),
    bin("fmin(a, b)", "__sharc_fmin40"),
    bin("fmax(a, b)", "__sharc_fmax40"),
    bin("fdim(a, b)", "__sharc_fdim40"),
    bin("nextafter(a, b)", "__sharc_nextafter40"),
    bin("fmod(a, b)", "__sharc_fmod40"),
    bin("remainder(a, b)", "__sharc_remainder40"),
    int(bin("(double)wremquo_q(a, b)", "t_remquo_q")),
    un("atan(a)", "__sharc_atan40"),
    bin("atan2(a, b)", "__sharc_atan240"),
    un("asin(a)", "__sharc_asin40"),
    un("acos(a)", "__sharc_acos40"),
];

/// Arguments per run of the simulator's program.
const SIM_N: usize = 256;

/// The program of the simulator check: `out[i]` = function number `which` of the `n`
/// arguments `in0`, `in1` (memory words of doubles). The test writes all four into the loaded
/// program, so they have initialisers: the start-up code clears .bss.
fn sim_program() -> String {
    let mut s = format!(
        r#"#include <math.h>
typedef union {{ unsigned w[2]; double d; }} du;
volatile int which = 1, n = 1;
du in0[{SIM_N}] = {{{{{{1}}}}}}, in1[{SIM_N}] = {{{{{{1}}}}}};
double out[{SIM_N}];
static double wmodf_f(double x) {{ double i; return modf(x, &i); }}
static double wmodf_i(double x) {{ double i; modf(x, &i); return i; }}
static double wfrexp_m(double x) {{ int e; return frexp(x, &e); }}
static int wfrexp_e(double x) {{ int e; frexp(x, &e); return e; }}
static int wremquo_q(double x, double y) {{ int q; remquo(x, y, &q); return q; }}
"#
    );
    let mut cases = String::new();
    for (k, f) in SIM.iter().enumerate() {
        let b = if f.binary {
            "double b = in1[i].d; "
        } else {
            ""
        };
        s += &format!(
            "__attribute__((noinline)) static void run{k}(int m)\n{{\n    \
             for (int i = 0; i < m; i++) {{ double a = in0[i].d; {b}out[i] = {}; }}\n}}\n",
            f.call
        );
        cases += &format!("    case {k}: run{k}(n); break;\n");
    }
    s + "int main(void)\n{\n    switch (which) {\n" + &cases + "    }\n    return 0;\n}\n"
}

/// [`sim_program`] linked for `cpu` with `-fdouble=40` and the driver's libm build.
fn sim_exe(cpu: Cpu) -> sharc_obj::Object {
    let o = Opts {
        cpu,
        double: FloatFormat::F40,
        ..Default::default()
    };
    let asm = driver::to_asm(&sim_program(), "t.c", &o).unwrap();
    let obj = driver::assemble(&asm, "t.c", &o).unwrap();
    driver::link(vec![("t.c".into(), obj)], &o).unwrap().exe
}

/// Runs function number `which` of [`SIM`] on `args` (at most [`SIM_N`]): its results as
/// 40-bit patterns, and the program's cycles.
fn simulate(exe: &sharc_obj::Object, which: usize, args: &[(u64, u64)]) -> (Vec<u64>, u64) {
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    let mut sim = simrun::load(exe).unwrap();
    let words = |sel: fn(&(u64, u64)) -> u64| {
        let split = sir::arith::f40_words;
        args.iter().flat_map(|x| split(sel(x))).collect::<Vec<_>>()
    };
    for (name, data) in [
        ("_which", vec![which as u32]),
        ("_n", vec![args.len() as u32]),
        ("_in0", words(|x| x.0)),
        ("_in1", words(|x| x.1)),
    ] {
        sim.write_dm32(sym(name), &data).unwrap();
    }
    sim.core.pc = sym("_start");
    let (mut cycles, mut steps) = (0, 0);
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 20_000_000, "{}: timeout", SIM[which].call);
        cycles += sim.step(&mut sharc::NullBus).unwrap() as u64;
    }
    let out = sym("_out");
    let mut word = |k: usize| simrun::read_dm32(&mut sim, out + k as u32).unwrap() as u64;
    let got = (0..args.len())
        .map(|k| sir::arith::f40_from_words(word(2 * k) as u32, word(2 * k + 1) as u32));
    (got.collect(), cycles)
}

/// Everyday arguments of `f`, for the cycles per call: uniform in the ranges docs/libm.md
/// names.
fn typical_inputs(f: &Sim) -> Vec<(u64, u64)> {
    let mut r = Rng(0x7919_1234_5678);
    let (a, b) = match f.host {
        "__sharc_atan40" => (4.0, 0.0),
        "__sharc_asin40" | "__sharc_acos40" => (1.0, 0.0),
        _ => (100.0, 10.0),
    };
    let int = f.scales();
    (0..128)
        .map(|_| {
            let y = r.range(-b, b);
            (to40(r.range(-a, a)), to40(if int { y.trunc() } else { y }))
        })
        .collect()
}

/// `n` arguments of `f` for the simulator: specials and edges, then random values of every
/// class; the exponents of the scaling functions go round the ends of their ranges.
fn sim_inputs(f: &Sim, n: usize) -> Vec<(u64, u64)> {
    const NS: [i32; 14] = [
        -300, -254, -200, -127, -126, -60, -1, 0, 1, 31, 126, 127, 254, 300,
    ];
    let mut r = Rng(0x5eed ^ f.call.len() as u64);
    let t = TRIG.iter().find(|t| t.name == f.host);
    let mut v: Vec<(u64, u64)> = match t {
        Some(t) => trig_inputs(t, 0, &mut r).into_iter().step_by(7).collect(),
        None => pairs(&mut r, n).into_iter().step_by(11).collect(),
    };
    v.resize_with(n, || match t {
        Some(t) => trig_arg(t, &mut r),
        None => random_pair(&mut r),
    });
    if f.scales() {
        let exponents = NS.iter().cycle().map(|&e| to40(e as f64));
        v = v.iter().map(|x| x.0).zip(exponents).collect();
    }
    v
}

/// The host model's results of `f`, as the simulator's program stores them.
fn sim_want(f: &Sim, args: &[(u64, u64)]) -> Vec<u64> {
    let hargs: Vec<Vec<Val>> = args
        .iter()
        .map(|&(a, b)| match (f.binary, f.scales()) {
            (true, true) => vec![d(a), Val::W(f40_to_f64(b) as i32 as u32)],
            (true, false) => vec![d(a), d(b)],
            _ => vec![d(a)],
        })
        .collect();
    host(f.host, &hargs)
        .into_iter()
        .map(|w| {
            if f.int {
                to40(w.w() as i32 as f64)
            } else {
                w.d()
            }
        })
        .collect()
}

/// The first argument of `f` whose simulator result is not the host model's (any NaN equals
/// any NaN), as a message.
fn sim_diff(f: &Sim, args: &[(u64, u64)], got: &[u64]) -> Option<String> {
    let want = sim_want(f, args);
    let k =
        (0..args.len()).find(|&k| got[k] != want[k] && !(is_nan40(got[k]) && is_nan40(want[k])))?;
    Some(format!(
        "{}: ({:#012x}, {:#012x}): simulator {:#012x}, host {:#012x}",
        f.call, args[k].0, args[k].1, got[k], want[k]
    ))
}

/// Each function compiled for `cpu` (math.h with `-fdouble=40`, the driver's libm build)
/// gives the host model's bits on the simulator, on `SHARC_LIBM40_SIM` arguments (default
/// 1024) and on 128 everyday ones, whose cycles per call (call and loop included) it prints.
fn simulator_equals_host_on(cpu: Cpu) {
    let n: usize = std::env::var("SHARC_LIBM40_SIM")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1024);
    let exe = sim_exe(cpu);
    let mut fails = Vec::new();
    for (which, f) in SIM.iter().enumerate() {
        let typical = typical_inputs(f);
        let (got, cycles) = simulate(&exe, which, &typical);
        let (_, base) = simulate(&exe, which, &[]);
        eprintln!(
            "{cpu:?} {}: {} cycles/call",
            f.call,
            (cycles - base) / typical.len() as u64
        );
        fails.extend(sim_diff(f, &typical, &got));
        for args in sim_inputs(f, n).chunks(SIM_N) {
            fails.extend(sim_diff(f, args, &simulate(&exe, which, args).0));
        }
    }
    report(&fails);
}

// TRLC-LINKS: REQ-TC-1500, REQ-TC-1501, REQ-TC-1502, REQ-TC-1503
#[test]
fn simulator_equals_host() {
    simulator_equals_host_on(Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-1500, REQ-TC-1501, REQ-TC-1502, REQ-TC-1503
#[test]
fn simulator_equals_host_sharc_plus() {
    simulator_equals_host_on(Cpu::Adsp2156x);
}
