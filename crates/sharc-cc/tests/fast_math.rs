// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-ffast-math` reductions: float sums and dot products compiled with `-ffast-math` may be
//! split into partial sums (PEx/PEy SIMD lanes), so they differ from the default build in
//! rounding only.
//!
//! - Default build: bit for bit equal between the `sir` interpreter, mirsim and the `sharc`
//!   simulator.
//! - Fast build: bit for bit equal between mirsim and the simulator (same machine code); the
//!   element-wise outputs equal the default build exactly; every reduction lies within the
//!   reassociation bound of the default result.
//!
//! Bound (Higham, "Accuracy and Stability of Numerical Algorithms", 2nd ed., eq. 4.4: any
//! summation order of n terms with unit roundoff u gives |s^ - s| <= gamma(n-1) sum |t_i|,
//! gamma(k) = k u / (1 - k u)): two orders differ by at most 2 gamma(n-1) sum |t_i|, with
//! u = 2^-24 (round to nearest, 32-bit float, PGR 3-5). SHARC flushes results below the
//! smallest normal to zero (PGR 3-6), adding at most 2^-126 per addition, so 2 (n - 1)
//! 2^-126 more. Relative to sum |t_i| the bound is about 2 (n - 1) 2^-24: 1.9e-6 for 16
//! terms, 7.6e-6 for 64.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_cc::mirsim::Sim;

const N: usize = 67;

/// For n = 0..=N, six words of `out`: dot(a, b, n), sum(a, n), the subtracting dot
/// product, a reduction next to an element-wise store, the FIR-style dot product with one
/// operand walked downwards (`h[i] * p[-i]`, SIMD through complement loads), the dot product
/// of two overlapping arrays; `iout[n]` the integer sum plus the integer downward dot product
/// (exact in any order); then the stored `y`.
const SRC: &str = r#"
#define N 67
float a[N], b[N], y[N];
int ia[N];
int iout[N + 1];
float out[6 * (N + 1) + N];
unsigned seed = 12345u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    float m = (float)((int)((seed >> 8) & 0xFFFF) - 32768) * 3.0517578125e-05f;
    int e = (int)(seed >> 28);
    for (int k = 0; k < e; k++)
        m = m * 2.0f;
    return m * 0.00390625f;
}

float dot(const float *x, const float *h, int n)
{
    float s = 0.0f;
    for (int i = 0; i < n; i++)
        s += x[i] * h[i];
    return s;
}

float sum(const float *x, int n)
{
    float s = 0.25f;
    for (int i = 0; i < n; i++)
        s = s + x[i];
    return s;
}

float dot_sub(const float *x, const float *h, int n)
{
    float s = 1.0f;
    for (int i = 0; i < n; i++)
        s -= x[i] * h[i];
    return s;
}

float gain_sum(float *o, const float *x, float g, int n)
{
    float s = 0.0f;
    for (int i = 0; i < n; i++) {
        float v = x[i] * g;
        o[i] = v;
        s += v;
    }
    return s;
}

float fir_rev(const float *h, const float *p, int n)
{
    float s = 0.0f;
    for (int i = 0; i < n; i++)
        s += h[i] * p[-i];
    return s;
}

int idot_rev(const int *h, const int *p, int n)
{
    int s = 3;
    for (int i = 0; i < n; i++)
        s += h[i] * p[-i];
    return s;
}

int isum(const int *x, int n)
{
    int s = 7;
    for (int i = 0; i < n; i++)
        s += x[i];
    return s;
}

/* Called through pointers, so the kernels are compiled once, not inlined into main. */
float (*volatile pdot)(const float *, const float *, int) = dot;
float (*volatile psum)(const float *, int) = sum;
float (*volatile pdot_sub)(const float *, const float *, int) = dot_sub;
float (*volatile pgain_sum)(float *, const float *, float, int) = gain_sum;
int (*volatile pisum)(const int *, int) = isum;
float (*volatile pfir_rev)(const float *, const float *, int) = fir_rev;
int (*volatile pidot_rev)(const int *, const int *, int) = idot_rev;

int main(void)
{
    for (int i = 0; i < N; i++) {
        a[i] = rnd();
        b[i] = rnd();
        ia[i] = (int)(seed ^ (seed << 7));
    }
    float *o = out;
    for (int n = 0; n <= N; n++) {
        o[0] = pdot(a, b, n);
        o[1] = psum(a, n);
        o[2] = pdot_sub(b, a, n);
        o[3] = pgain_sum(y, a, 0.75f, n);
        o[4] = pfir_rev(b, a + N - 1, n);
        iout[n] = pisum(ia, n) + pidot_rev(ia, ia + N - 1, n);
        o[5] = pdot(a + 1, a, n < N ? n : N - 1);
        o += 6;
    }
    for (int i = 0; i < N; i++)
        out[6 * (N + 1) + i] = y[i];
    return 7;
}
"#;

const OUT: u32 = (6 * (N + 1) + N) as u32;

fn sim(fast: bool) -> (Vec<u32>, Vec<f32>, Vec<f32>, Vec<u32>) {
    let o = Opts {
        fast_math: fast,
        ..Default::default()
    };
    let (code, _, mut s, exe) = simrun::run_c_program_opts(&[("fm.c", SRC)], &o).unwrap();
    assert_eq!(code, 7);
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    let rd = |s: &mut sharc::Sharc, a: u32, n: u32| -> Vec<u32> {
        (0..n).map(|i| s.read_dm32(a + i).unwrap()).collect()
    };
    let out = rd(&mut s, sym("_out"), OUT);
    let a = rd(&mut s, sym("_a"), N as u32);
    let b = rd(&mut s, sym("_b"), N as u32);
    let iout = rd(&mut s, sym("_iout"), N as u32 + 1);
    let f = |v: Vec<u32>| v.into_iter().map(f32::from_bits).collect();
    (out, f(a), f(b), iout)
}

/// `out` from the interpreter (`None`) or mirsim (`Some(fast)`).
fn reference(fast: bool, mir: bool) -> Vec<u32> {
    let o = Opts {
        fast_math: fast,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(SRC, "fm.c", &o).unwrap();
    if !mir {
        let mut it = sir::Interp::new(&m);
        sharc_cc::legalize::host_helpers(&mut it);
        it.fuel = 100_000_000;
        it.call("_main", &[]).unwrap();
        let mut v = it.read_global("_out", OUT).unwrap();
        v.extend(it.read_global("_iout", N as u32 + 1).unwrap());
        return v;
    }
    let (lm, funcs) = sharc_cc::compile_mir(&m).unwrap();
    let mut s = Sim::new(&lm, &funcs);
    s.fuel = 100_000_000;
    s.call("_main", &[], &[]).unwrap();
    let mut v = s.read_global("_out", OUT).unwrap();
    v.extend(s.read_global("_iout", N as u32 + 1).unwrap());
    v
}

/// 2 gamma(n - 1) sum |t| + 2 (n - 1) 2^-126 (module comment).
fn bound(terms: impl Iterator<Item = f64>, n: usize) -> f64 {
    let u = (2.0f64).powi(-24);
    let k = n.saturating_sub(1) as f64;
    let gamma = k * u / (1.0 - k * u);
    2.0 * gamma * terms.map(f64::abs).sum::<f64>() + 2.0 * k * (2.0f64).powi(-126)
}

/// Row `n` with its six reductions: (output index in the row, the exact terms, their count).
type Row = (usize, [(usize, Vec<f64>, usize); 6]);

/// The exact products or terms of the six reductions of row `n`.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn reduction_terms(a: &[f32], b: &[f32], n: usize) -> Row {
    let prods = |x: &[f32], h: &[f32], m: usize| -> Vec<f64> {
        (0..m).map(|i| x[i] as f64 * h[i] as f64).collect()
    };
    let m5 = n.min(N - 1);
    let rev: Vec<f64> = (0..n).map(|i| b[i] as f64 * a[N - 1 - i] as f64).collect();
    let checks: [(usize, Vec<f64>, usize); 6] = [
        (4, rev, n),
        (0, prods(a, b, n), n),
        (
            1,
            a[..n].iter().map(|x| *x as f64).chain([0.25]).collect(),
            n + 1,
        ),
        (2, prods(b, a, n).into_iter().chain([1.0]).collect(), n + 1),
        (3, a[..n].iter().map(|x| *x as f64 * 0.75).collect(), n),
        (5, prods(&a[1..], a, m5), m5),
    ];
    (n, checks)
}

/// The fast and default results of row `n` stay within the bound of each reduction.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
fn check_reductions(fast: &[u32], def: &[u32], (n, checks): Row) {
    let f = |w: u32| f32::from_bits(w) as f64;
    let k = 6 * n;
    for (j, terms, len) in checks {
        let (x, y) = (f(fast[k + j]), f(def[k + j]));
        let bd = bound(terms.into_iter(), len) * 1.01;
        assert!(
            (x - y).abs() <= bd,
            "reduction {} n={}: fast {:e} default {:e} differ by {:e} > bound {:e}",
            j,
            n,
            x,
            y,
            (x - y).abs(),
            bd
        );
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn fast_math_reductions() {
    let (def, a, b, idef) = sim(false);
    let cat = |x: &[u32], y: &[u32]| [x, y].concat();
    assert_eq!(
        cat(&def, &idef),
        reference(false, false),
        "default: interpreter vs simulator"
    );
    assert_eq!(
        cat(&def, &idef),
        reference(false, true),
        "default: mirsim vs simulator"
    );
    let (fast, _, _, ifast) = sim(true);
    assert_eq!(ifast, idef, "integer sums");
    assert_eq!(
        cat(&fast, &ifast),
        reference(true, true),
        "fast: mirsim vs simulator"
    );
    // Element-wise outputs and the integer sums are exact.
    let tail = 6 * (N + 1);
    assert_eq!(fast[tail..], def[tail..], "element-wise stores");
    for n in 0..=N {
        check_reductions(&fast, &def, reduction_terms(&a, &b, n));
    }
    // The fast build really reassociates somewhere (else this test checks nothing).
    assert_ne!(fast[..tail], def[..tail], "no reduction was split");
}
