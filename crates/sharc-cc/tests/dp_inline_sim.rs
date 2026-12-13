// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! SHARC+ inline `double` (`-mcpu=adsp-2156x -fdouble64`, sharc-cc `dp.rs`, `isel/dp.rs`) on
//! the simulator's SHARC+ core, over edge and random operands:
//!
//! - every result equals, bit for bit, the run-time helper of libsharc-rt `sharcplus/dp.s`
//!   that the compiler called before (`__sharc_dadd` .. `__sharc_d2i`, C names `_sharc_..`) and the sir::dpplus
//!   model the interpreter uses for this target;
//! - where the hardware rules and IEEE binary64 agree (no NaN, no denormal operand, no result
//!   near the smallest normal), it equals the 2146x soft double (softdouble.c, IEEE): the
//!   differences are only the documented ones (docs/abi.md, open question #sp-double);
//! - comparisons are those of `COMP` (denormals compare as zero, NaN unordered).

mod simrun;
use sharc_cc::driver::parse_args;
use sir::dpplus;

/// Results per operand pair (25 `out` words): add, sub, mul (inline and helper, two words
/// each), compare bits, d2f, d2i (inline and helper), f2d, i2d (inline and helper).
const PROG: &str = r#"
double _sharc_dadd(double, double);
double _sharc_dsub(double, double);
double _sharc_dmul(double, double);
float _sharc_d2f(double);
int _sharc_d2i(double);
double _sharc_f2d(float);
double _sharc_i2d(int);
unsigned in_a[2 * N] = { A };
unsigned in_b[2 * N] = { B };
unsigned out[25 * N];
static void put(unsigned *o, double d) { *(double *)o = d; }
int main(void) {
    double *a = (double *)in_a, *b = (double *)in_b;
    for (int i = 0; i < N; i++) {
        unsigned *o = out + 25 * i;
        double x = a[i], y = b[i];
        float f = *(float *)&in_a[2 * i];
        int k = (int)in_a[2 * i];
        put(o, x + y); put(o + 2, _sharc_dadd(x, y));
        put(o + 4, x - y); put(o + 6, _sharc_dsub(x, y));
        put(o + 8, x * y); put(o + 10, _sharc_dmul(x, y));
        o[12] = (x < y) | (x <= y) << 1 | (x == y) << 2 | (x != y) << 3 | (x > y) << 4 | (x >= y) << 5;
        *(float *)&o[13] = (float)x; *(float *)&o[14] = _sharc_d2f(x);
        o[15] = (unsigned)(int)x; o[16] = (unsigned)_sharc_d2i(x);
        put(o + 17, (double)f); put(o + 19, _sharc_f2d(f));
        put(o + 21, (double)k); put(o + 23, _sharc_i2d(k));
    }
    return 0;
}
"#;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

/// Edge operands: zeros, denormals, the normal limits, infinities, NaNs (canonical, all
/// ones, signalling), values near one and the `int` limits, with both signs.
fn edges() -> Vec<u64> {
    let pos = [
        0u64,
        1,
        0x000F_FFFF_FFFF_FFFF,
        0x0010_0000_0000_0000,
        0x0010_0000_0000_0001,
        0x0020_0000_0000_0000,
        0x7FEF_FFFF_FFFF_FFFF,
        0x7FF0_0000_0000_0000,
        0x7FF8_0000_0000_0000,
        0x7FF0_0000_0000_0001,
        0x7FFF_FFFF_FFFF_FFFF,
        1f64.to_bits(),
        1f64.to_bits() + 1,
        1f64.to_bits() - 1,
        0.1f64.to_bits(),
        3f64.to_bits(),
        2147483647.5f64.to_bits(),
        2147483648f64.to_bits(),
        1e300f64.to_bits(),
        1e-300f64.to_bits(),
    ];
    pos.iter().flat_map(|&p| [p, p | 1 << 63]).collect()
}

/// Operand pairs: every edge against a few others, then random ones (random bits, and
/// values of nearby exponents for cancellation and rounding).
fn operands() -> Vec<(u64, u64)> {
    let e = edges();
    let mut v: Vec<(u64, u64)> = e
        .iter()
        .enumerate()
        .flat_map(|(i, &a)| (0..4).map(move |k| (a, (i * 7 + k * 11) % 40)))
        .map(|(a, j)| (a, e[j]))
        .collect();
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    for _ in 0..200 {
        let (a, b) = (r.next(), r.next());
        v.push((a, b));
        let near = |x: u64| x & 0x800F_FFFF_FFFF_FFFF | (0x3F0 + (x >> 52) % 32) << 52;
        v.push((near(a), near(b ^ r.next())));
    }
    v
}

/// The IEEE binary64 (soft double) result of `x op y`, canonical NaN.
fn ieee(op: char, x: u64, y: u64) -> u64 {
    let (a, b) = (f64::from_bits(x), f64::from_bits(y));
    let r = match op {
        '+' => a + b,
        '-' => a - b,
        _ => a * b,
    };
    sir::arith::f64_canon(r)
}

/// Whether the hardware rules and IEEE binary64 must agree: no NaN or denormal operand and a
/// result that is zero, infinite or at least twice the smallest normal.
fn regular(x: u64, y: u64, r: u64) -> bool {
    let f = f64::from_bits(r).abs();
    let result_ok = f == 0.0 || f >= 2.0 * f64::MIN_POSITIVE;
    plain(x) && plain(y) && result_ok
}

/// Neither a NaN nor a denormal.
fn plain(b: u64) -> bool {
    let f = f64::from_bits(b);
    !(f.is_nan() || f.is_subnormal())
}

/// The compare bits of `o[12]` for COMP's ordering.
fn cmp_bits(o: Option<std::cmp::Ordering>) -> u32 {
    use std::cmp::Ordering::*;
    let b = [
        o == Some(Less),
        matches!(o, Some(Less | Equal)),
        o == Some(Equal),
        o != Some(Equal),
        o == Some(Greater),
        matches!(o, Some(Greater | Equal)),
    ];
    b.iter().enumerate().map(|(k, &t)| (t as u32) << k).sum()
}

fn words(v: &[(u64, u64)], hi: bool) -> String {
    v.iter()
        .flat_map(|p| {
            let x = if hi { p.1 } else { p.0 };
            [x as u32, (x >> 32) as u32]
        })
        .map(|w| format!("{w:#x}"))
        .collect::<Vec<_>>()
        .join(",")
}

/// Runs [`PROG`] on the SHARC+ core: the `out` words of every operand pair.
fn run(ops: &[(u64, u64)]) -> (Vec<[u32; 25]>, String) {
    let src = PROG
        .replace("{ A }", &format!("{{ {} }}", words(ops, false)))
        .replace("{ B }", &format!("{{ {} }}", words(ops, true)));
    let src = format!("#define N {}\n{src}", ops.len());
    let o = parse_args(&["-O2".into(), "-mcpu=adsp-2156x".into(), "-fdouble64".into()]).unwrap();
    let asm = sharc_cc::driver::to_asm(&src, "dp.c", &o).unwrap();
    let (_, _, s, exe) = simrun::run_c_program_opts(&[("dp.c", &src)], &o).unwrap();
    let base = exe.symbols.iter().find(|x| x.name == "_out").unwrap().value;
    let out = (0..ops.len() as u32)
        .map(|i| std::array::from_fn(|k| s.read_dm32(base + 25 * i + k as u32).unwrap()))
        .collect();
    (out, asm)
}

fn d(o: &[u32], k: usize) -> u64 {
    o[k] as u64 | (o[k + 1] as u64) << 32
}

/// Addition, subtraction, multiplication of `x`, `y` (words 0..12 of `o`, inline then helper)
/// against the model; the number of results that also had to equal IEEE and did.
fn check_arith((x, y): (u64, u64), o: &[u32], ctx: &str) -> usize {
    let arith = [
        ('+', dpplus::add(x, y)),
        ('-', dpplus::sub(x, y)),
        ('*', dpplus::mul(x, y)),
    ];
    let mut agreed = 0;
    for (k, (op, want)) in arith.into_iter().enumerate() {
        assert_eq!([d(o, 4 * k), d(o, 4 * k + 2)], [want; 2], "{op}, {ctx}");
        let ieee = ieee(op, x, y);
        let must = regular(x, y, ieee);
        assert!(!must || want == ieee, "{op} against IEEE, {ctx}");
        agreed += must as usize;
    }
    agreed
}

/// Compare and conversions of `x` (words 12..25 of `o`) against the model.
fn check_compare_and_conversions((x, y): (u64, u64), o: &[u32], ctx: &str) {
    assert_eq!(o[12], cmp_bits(dpplus::cmp(x, y)), "compare, {ctx}");
    assert_eq!([o[13], o[14]], [dpplus::to_f32(x); 2], "d2f, {ctx}");
    assert_eq!([o[15], o[16]], [dpplus::to_i32(x); 2], "d2i, {ctx}");
    let f = dpplus::from_f32(x as u32);
    assert_eq!([d(o, 17), d(o, 19)], [f, f], "f2d, {ctx}");
    let i = (x as u32 as i32 as f64).to_bits();
    assert_eq!([d(o, 21), d(o, 23)], [i, i], "i2d, {ctx}");
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-094
/// The inline operations against the helpers, the model and (where they must agree) IEEE.
#[test]
fn inline_double_matches_helpers_model_and_ieee() {
    let ops = operands();
    let (out, asm) = run(&ops);
    for op in ["COMP(F", "= CVT F", "= TRUNC F", "= FLOAT R"] {
        assert!(asm.contains(op), "inline 64-bit {op}..");
    }
    let mut agreed = 0;
    for (&p, o) in ops.iter().zip(&out) {
        let ctx = format!("x {:#018x} y {:#018x}", p.0, p.1);
        agreed += check_arith(p, o, &ctx);
        check_compare_and_conversions(p, o, &ctx);
    }
    let n = 3 * ops.len();
    assert!(agreed * 2 > n, "IEEE cases {agreed} of {n}");
}
