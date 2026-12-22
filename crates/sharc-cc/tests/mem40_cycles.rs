// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The cost of 40-bit floats in memory (docs/perf.md, "40-bit memory"): loops over `double`
//! data, built with `-fdouble=40`, run on the `sharc` simulator for both processors. Each
//! kernel's results equal the SIR interpreter's (`sir::arith`, `FMode::EXT`), and its cycles
//! per element (the difference of two runs with different counts) stay within a budget. The
//! same source built with `-fdouble=32` is measured beside it and printed.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::Space;

/// The kernels: `which` selects one, `n` is its element count.
const PROG: &str = r#"
#define N 96
#define T 16
typedef double D;
struct pt { float g; D v; };
struct bq { D b0, b1, b2, a1, a2, z1, z2; };
/* set by the test before the run: not zero here, so that they are data the start-up code
   does not clear */
volatile int which = 9, n = 16;
D a[N + T], b[N], c[N], h[T];
float fa[N];
struct pt sp[N];
struct bq sec[N];
D res[2];

__attribute__((noinline)) static D dot(const D *restrict x, const D *restrict y, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++)
        s += x[i] * y[i];
    return s;
}
/* one sample through m second-order sections (transposed direct form II) */
__attribute__((noinline)) static D cascade(struct bq *restrict q, D x, int m)
{
    for (int i = 0; i < m; i++) {
        D y = q[i].b0 * x + q[i].z1;
        q[i].z1 = q[i].b1 * x - q[i].a1 * y + q[i].z2;
        q[i].z2 = q[i].b2 * x - q[i].a2 * y;
        x = y;
    }
    return x;
}
/* m output samples of a T-tap FIR */
__attribute__((noinline)) static void fir(D *restrict y, const D *restrict x, const D *restrict k, int m)
{
    for (int j = 0; j < m; j++) {
        D acc = 0;
        for (int i = 0; i < T; i++)
            acc += k[i] * x[j + i];
        y[j] = acc;
    }
}
__attribute__((noinline)) static void mixed(D *restrict y, const D *restrict x, const float *restrict g, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i] * g[i];
}
__attribute__((noinline)) static D members(const struct pt *restrict p, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++)
        s += p[i].v * p[i].g;
    return s;
}
__attribute__((noinline)) static D half(D x)
{
    return x * (D)0.5f;
}
/* a value live across a call: kept in the frame */
__attribute__((noinline)) static D spilled(const D *restrict x, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++) {
        D v = x[i];
        s += half(v) * v;
    }
    return s;
}
__attribute__((noinline)) static void copy(D *restrict y, const D *restrict x, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i];
}
__attribute__((noinline)) static void axpy(D *restrict y, const D *restrict x, const D *restrict z, D k, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i] * k + z[i];
}
/* The same loop where nothing is known of the pointers (called through a pointer below):
   they may point into external memory, where the long-word move does not apply. */
D dot_any(const D *x, const D *y, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++)
        s += x[i] * y[i];
    return s;
}
D (*volatile any)(const D *, const D *, int) = dot_any;
int main(void)
{
    int m = n;
    for (int i = 0; i < N + T; i++)
        a[i] = (D)(i + 1) * (D)0.0078125f + (D)(i & 3) * (D)0x1p-30f;
    for (int i = 0; i < N; i++) {
        b[i] = (D)(N - i) * (D)0.015625f - (D)0x1p-29f;
        fa[i] = (float)(i - 40) * 0.03125f;
        sp[i].g = fa[i];
        sp[i].v = b[i];
        sec[i].b0 = (D)0.25f + a[i] * (D)0x1p-8f;
        sec[i].b1 = (D)0.5f;
        sec[i].b2 = (D)0.25f;
        sec[i].a1 = (D)-0.375f - a[i] * (D)0x1p-9f;
        sec[i].a2 = (D)0.125f;
        sec[i].z1 = b[i] * (D)0x1p-4f;
        sec[i].z2 = (D)0;
    }
    for (int i = 0; i < T; i++)
        h[i] = (D)(i - 5) * (D)0.0625f + (D)0x1p-31f;
    switch (which) {
    case 0: res[0] = dot(a, b, m); break;
    case 1: res[0] = cascade(sec, a[3], m); break;
    case 2: fir(c, a, h, m); break;
    case 3: mixed(c, a, fa, m); break;
    case 4: res[0] = members(sp, m); break;
    case 5: res[0] = spilled(a, m); break;
    case 6: copy(c, a, m); break;
    case 7: axpy(c, a, b, h[1], m); break;
    case 8: res[0] = any(a, b, m); break;
    }
    return 0;
}
"#;

/// A kernel: its name and unit, and the budgets in cycles per element of the `-fdouble=40`
/// build for the ADSP-2146x and the ADSP-2156x.
struct Kernel {
    name: &'static str,
    unit: &'static str,
    budget: [f64; 2],
}

const fn k(name: &'static str, unit: &'static str, budget: [f64; 2]) -> Kernel {
    Kernel { name, unit, budget }
}

/// The budgets: the measured cycles (2026-12-22), to be lowered when they fall.
const KERNELS: [Kernel; 9] = [
    k("dot product", "element", [4.0, 4.0]),
    k("biquad cascade", "section", [39.0, 32.0]),
    k("FIR, 16 taps", "sample", [170.0, 219.0]),
    k("double times float", "element", [5.0, 6.0]),
    k("double in a structure", "element", [3.0, 3.0]),
    k("double live across a call", "element", [52.0, 69.0]),
    k("copy", "element", [4.0, 4.0]),
    k("a x + y", "element", [7.0, 8.0]),
    k("dot product, any pointers", "element", [6.0, 6.0]),
];

/// The two counts whose difference gives the cycles per element.
const COUNTS: (u32, u32) = (16, 48);

fn opts(cpu: Cpu, double: FloatFormat) -> Opts {
    Opts {
        cpu,
        double,
        ..Default::default()
    }
}

/// [`PROG`] linked for `o`.
fn exe(o: &Opts) -> sharc_obj::Object {
    let asm = driver::to_asm(PROG, "k.c", o).unwrap();
    let obj = driver::assemble(&asm, "k.c", o).unwrap();
    driver::link(vec![("k.c".into(), obj)], o).unwrap().exe
}

/// One run of the program: the kernel, its element count, and the words of a `double`.
#[derive(Clone, Copy)]
struct Run {
    which: u32,
    n: u32,
    words: u32,
}

/// Runs kernel `which` over `n` elements: the cycles of the program and the words of `res`
/// and `c`.
fn simulate(exe: &sharc_obj::Object, run: Run) -> (u64, Vec<u32>) {
    let Run { which, n, words } = run;
    let sym = |s: &str| exe.symbols.iter().find(|x| x.name == s).unwrap().value;
    let mut sim = simrun::load(exe).unwrap();
    sim.write_dm32(sym("_which"), &[which]).unwrap();
    sim.write_dm32(sym("_n"), &[n]).unwrap();
    sim.core.pc = sym("_start");
    let (mut cycles, mut steps) = (0, 0);
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 20_000_000, "kernel {which}: timeout");
        cycles += sim.step(&mut sharc::NullBus).unwrap() as u64;
    }
    let mut out = Vec::new();
    for (g, len) in [("_res", 2 * words), ("_c", 96 * words)] {
        let a = sym(g);
        out.extend((0..len).map(|k| simrun::read_dm32(&mut sim, a + k).unwrap()));
    }
    (cycles, out)
}

/// The interpreter's words of `res` and `c` for kernel `which` over `n` elements.
fn reference(m: &sir::Module, run: Run) -> Vec<u32> {
    let Run { which, n, words } = run;
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    for (g, v) in [("_which", which), ("_n", n)] {
        let a = it.addr_of(g).unwrap();
        it.mem(Space::Dm).write(a, v);
    }
    it.call("_main", &[]).unwrap();
    let mut out = it.read_global("_res", 2 * words).unwrap();
    out.extend(it.read_global("_c", 96 * words).unwrap());
    out
}

/// The cycles per element of every kernel for `cpu` in the `double` format, each result
/// checked against the interpreter.
fn measure(cpu: Cpu, double: FloatFormat) -> Vec<f64> {
    let o = opts(cpu, double);
    let words = if double == FloatFormat::F40 { 2 } else { 1 };
    let (e, m) = (exe(&o), driver::to_sir(PROG, "k.c", &o).unwrap());
    let per = |which: usize| {
        let run = |n| Run {
            which: which as u32,
            n,
            words,
        };
        let (c1, _) = simulate(&e, run(COUNTS.0));
        let (c2, got) = simulate(&e, run(COUNTS.1));
        let want = reference(&m, run(COUNTS.1));
        assert_eq!(got, want, "{} on {cpu:?}", KERNELS[which].name);
        (c2 - c1) as f64 / (COUNTS.1 - COUNTS.0) as f64
    };
    (0..KERNELS.len()).map(per).collect()
}

/// Measures every kernel for `cpu` (column `col` of the budgets) and checks the budgets.
fn check(cpu: Cpu, col: usize) {
    let c40 = measure(cpu, FloatFormat::F40);
    let c32 = measure(cpu, FloatFormat::default());
    let mut over = Vec::new();
    for (k, kn) in KERNELS.iter().enumerate() {
        eprintln!(
            "{cpu:?} {:28} {:8.2} cycles per {} with -fdouble=40 (budget {}), {:8.2} with -fdouble=32",
            kn.name, c40[k], kn.unit, kn.budget[col], c32[k]
        );
        if c40[k] > kn.budget[col] {
            over.push(format!("{}: {} > {}", kn.name, c40[k], kn.budget[col]));
        }
    }
    assert!(over.is_empty(), "over budget on {cpu:?}: {over:?}");
}

// TRLC-LINKS: REQ-TC-1522, REQ-TC-1524, REQ-TC-1525, REQ-TC-1531
#[test]
fn loop_budgets_2146x() {
    check(Cpu::Adsp2146x, 0);
}

// TRLC-LINKS: REQ-TC-1522, REQ-TC-1524, REQ-TC-1525, REQ-TC-1531
#[test]
fn loop_budgets_2156x() {
    check(Cpu::Adsp2156x, 1);
}
