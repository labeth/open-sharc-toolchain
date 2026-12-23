// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The cost of 40-bit floats in memory (docs/perf.md, "40-bit memory"): loops over `double`
//! data, built with `-fdouble=40`, run on the `sharc` simulator for both processors. Each
//! kernel's results equal the SIR interpreter's (`sir::arith`, `FMode::EXT`), and its cycles
//! per element (the difference of two runs with different counts) stay within a budget. The
//! same source built with `-fdouble=32` is measured beside it and printed. A third build keeps
//! the arrays in native 40-bit objects (`__dm40`, `__pm40`; docs/abi.md, "Native 40-bit
//! objects"), with budgets of its own.
//!
//! The `-fdouble=40` build is measured in both forms of a 40-bit access: the long-word move of
//! PX where the address is known to be even and in internal memory (two instructions a
//! value), and the two halves of PX one after the other at any address (three instructions),
//! which is what the same module gives with the alignment flags of its loads and stores
//! dropped.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::Space;

/// The kernels: `which` selects one, `n` is its element count.
const PROG: &str = r#"
#define N 96
#define T 16
typedef double D;
/* Q: the data, P: the coefficients; native 40-bit objects in the NATIVE build */
#ifdef NATIVE
#define Q __dm40
#define P __pm40
#else
#define Q
#define P
#endif
struct pt { float g; D v; };
struct bq { D b0, b1, b2, a1, a2, z1, z2; };
/* set by the test before the run: not zero here, so that they are data the start-up code
   does not clear */
volatile int which = 99, n = 16;
D Q a[N + T], c[N];
D P b[N], h[T];
D pa[N], pb[N];
float fa[N];
struct pt sp[N];
struct bq sec[N];
D res[2];

__attribute__((noinline)) static D dot(const D Q *restrict x, const D P *restrict y, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++)
        s += x[i] * y[i];
    return s;
}
/* one sample through m second-order sections (transposed direct form II) */
#ifdef NATIVE
/* a native object is no structure member: five coefficients a section in program memory,
   two state words a section in data memory */
D P coef[5 * N];
D Q state[2 * N];
__attribute__((noinline)) static D cascade(const D P *restrict k, D Q *restrict z, D x, int m)
{
    for (int i = 0; i < m; i++) {
        D y = k[0] * x + z[0];
        z[0] = k[1] * x - k[3] * y + z[1];
        z[1] = k[2] * x - k[4] * y;
        x = y;
        k += 5;
        z += 2;
    }
    return x;
}
#else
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
#endif
/* m output samples of a T-tap FIR */
__attribute__((noinline)) static void fir(D Q *restrict y, const D Q *restrict x, const D P *restrict k, int m)
{
    for (int j = 0; j < m; j++) {
        D acc = 0;
        for (int i = 0; i < T; i++)
            acc += k[i] * x[j + i];
        y[j] = acc;
    }
}
__attribute__((noinline)) static void mixed(D Q *restrict y, const D Q *restrict x, const float *restrict g, int m)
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
__attribute__((noinline)) static D spilled(const D Q *restrict x, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++) {
        D v = x[i];
        s += half(v) * v;
    }
    return s;
}
__attribute__((noinline)) static void copy(D Q *restrict y, const D Q *restrict x, int m)
{
    for (int i = 0; i < m; i++)
        y[i] = x[i];
}
__attribute__((noinline)) static void axpy(D Q *restrict y, const D Q *restrict x, const D P *restrict z, D k, int m)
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
/* a loop as long as its computations: two iterations a pass, one in each processing element
   (docs/design/simd40.md) */
__attribute__((noinline)) static void poly(D Q *restrict y, const D Q *restrict x, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i], s = v * v;
        y[i] = v * ((D)1.0f + s * ((D)-0.16666f + s * ((D)0.008333f + s * (D)-0.000198f)));
    }
}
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
        pa[i] = a[i];
        pb[i] = b[i];
#ifdef NATIVE
        coef[5 * i] = sec[i].b0;
        coef[5 * i + 1] = sec[i].b1;
        coef[5 * i + 2] = sec[i].b2;
        coef[5 * i + 3] = sec[i].a1;
        coef[5 * i + 4] = sec[i].a2;
        state[2 * i] = sec[i].z1;
        state[2 * i + 1] = sec[i].z2;
#endif
    }
    for (int i = 0; i < T; i++)
        h[i] = (D)(i - 5) * (D)0.0625f + (D)0x1p-31f;
    switch (which) {
    case 0: res[0] = dot(a, b, m); break;
#ifdef NATIVE
    case 1: res[0] = cascade(coef, state, a[3], m); break;
#else
    case 1: res[0] = cascade(sec, a[3], m); break;
#endif
    case 2: fir(c, a, h, m); break;
    case 3: mixed(c, a, fa, m); break;
    case 4: res[0] = members(sp, m); break;
    case 5: res[0] = spilled(a, m); break;
    case 6: copy(c, a, m); break;
    case 7: axpy(c, a, b, h[1], m); break;
    case 8: res[0] = any(pa, pb, m); break;
    case 9: poly(c, a, m); break;
    }
    return 0;
}
"#;

/// A kernel: its name and unit, and the budgets in cycles per element for the ADSP-2146x
/// and the ADSP-2156x: of the `-fdouble=40` build, of that build with every 40-bit access
/// through the halves of PX, and of the build with native 40-bit objects.
struct Kernel {
    name: &'static str,
    unit: &'static str,
    budget: [f64; 2],
    halves: [f64; 2],
    native: [f64; 2],
}

const fn k(names: (&'static str, &'static str), budgets: [[f64; 2]; 3]) -> Kernel {
    Kernel {
        name: names.0,
        unit: names.1,
        budget: budgets[0],
        halves: budgets[1],
        native: budgets[2],
    }
}

/// The budgets: the measured cycles (2026-12-22), to be lowered when they fall.
const KERNELS: [Kernel; 10] = [
    k(
        ("dot product", "element"),
        [[4.0, 4.0], [6.0, 6.0], [1.0, 2.0]],
    ),
    k(
        ("biquad cascade", "section"),
        [[19.0, 19.0], [31.0, 28.0], [12.0, 17.0]],
    ),
    k(
        ("FIR, 16 taps", "sample"),
        [[76.0, 77.0], [108.0, 110.0], [22.5, 25.25]],
    ),
    k(
        ("double times float", "element"),
        [[5.0, 5.0], [7.0, 7.0], [3.0, 3.0]],
    ),
    k(
        ("double in a structure", "element"),
        [[3.0, 3.0], [4.0, 4.0], [3.0, 3.0]],
    ),
    k(
        ("double live across a call", "element"),
        [[48.0, 66.0], [49.0, 67.0], [47.0, 65.0]],
    ),
    k(("copy", "element"), [[4.0, 4.0], [6.0, 6.0], [2.0, 2.0]]),
    k(("a x + y", "element"), [[6.0, 6.0], [9.0, 9.0], [2.0, 3.0]]),
    k(
        ("dot product, any pointers", "element"),
        [[6.0, 6.0], [6.0, 6.0], [6.0, 6.0]],
    ),
    // (2026-12-23; before pairing 8 and 9 in the default and the native form)
    k(
        ("polynomial, degree 7", "element"),
        [[5.0, 8.0], [6.0, 8.0], [5.0, 8.0]],
    ),
];

/// The two counts whose difference gives the cycles per element.
const COUNTS: (u32, u32) = (16, 48);

/// A build of [`PROG`]: the format of `double`, whether the arrays are native 40-bit
/// objects, and whether every 40-bit access moves through the halves of PX ([`unaligned`]).
#[derive(Clone, Copy, PartialEq)]
struct Build {
    double: FloatFormat,
    native: bool,
    halves: bool,
}

impl Build {
    /// The memory words of a `double` that is no native object.
    fn words(self) -> u32 {
        if self.double == FloatFormat::F40 {
            2
        } else {
            1
        }
    }
}

const F32: Build = Build {
    double: FloatFormat::F32,
    native: false,
    halves: false,
};
const F40: Build = Build {
    double: FloatFormat::F40,
    native: false,
    halves: false,
};
const HALVES: Build = Build {
    double: FloatFormat::F40,
    native: false,
    halves: true,
};
const NATIVE: Build = Build {
    double: FloatFormat::F40,
    native: true,
    halves: false,
};

fn opts(cpu: Cpu, b: Build) -> Opts {
    let defines = if b.native {
        vec![("NATIVE".into(), None)]
    } else {
        vec![]
    };
    Opts {
        cpu,
        double: b.double,
        defines,
        ..Default::default()
    }
}

/// The module `m` with the alignment flags of its loads and stores dropped: every 40-bit
/// access then moves through the halves of PX (a pass may drop the flag, sir::ir::Flags).
fn unaligned(m: &sir::Module) -> sir::Module {
    let mut m = m.clone();
    let insts = m.funcs.iter_mut().flat_map(|f| f.blocks.iter_mut());
    for i in insts.flat_map(|b| b.insts.iter_mut()) {
        if matches!(i.op, sir::Opcode::Load | sir::Opcode::Store) {
            i.flags.al = false;
        }
    }
    m
}

/// The module `m` of [`PROG`] linked for `o`; `halves`: [`unaligned`].
fn exe(m: &sir::Module, o: &Opts, halves: bool) -> sharc_obj::Object {
    let asm = if halves {
        sharc_cc::compile_opts(&unaligned(m), o).unwrap()
    } else {
        driver::to_asm(PROG, "k.c", o).unwrap()
    };
    let obj = driver::assemble(&asm, "k.c", o).unwrap();
    driver::link(vec![("k.c".into(), obj)], o).unwrap().exe
}

/// One run of the program: the kernel, its element count, and the build.
#[derive(Clone, Copy)]
struct Run {
    which: u32,
    n: u32,
    build: Build,
}

/// Runs kernel `which` over `n` elements: the cycles of the program and the words of `res`
/// and `c` (a native `c` has one 40-bit word a value).
fn simulate(exe: &sharc_obj::Object, run: Run) -> (u64, Vec<u64>) {
    let Run { which, n, build } = run;
    let words = build.words();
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
    let (res, c) = (sym("_res"), sym("_c"));
    out.extend((0..2 * words).map(|k| simrun::read_dm32(&mut sim, res + k).unwrap() as u64));
    if build.native {
        out.extend((0..96).map(|k| simrun::read_dm40(&mut sim, c + k).unwrap()));
    } else {
        out.extend((0..96 * words).map(|k| simrun::read_dm32(&mut sim, c + k).unwrap() as u64));
    }
    (cycles, out)
}

/// The interpreter's words of `res` and `c` for kernel `which` over `n` elements.
fn reference(m: &sir::Module, run: Run) -> Vec<u64> {
    let Run { which, n, build } = run;
    let words = build.words();
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    for (g, v) in [("_which", which), ("_n", n)] {
        let a = it.addr_of(g).unwrap();
        it.mem(Space::Dm).write(a, v);
    }
    it.call("_main", &[]).unwrap();
    let wide = |w: Vec<u32>| w.into_iter().map(u64::from);
    let mut out: Vec<u64> = wide(it.read_global("_res", 2 * words).unwrap()).collect();
    if build.native {
        out.extend(it.read_global40("_c", 96).unwrap());
    } else {
        out.extend(wide(it.read_global("_c", 96 * words).unwrap()));
    }
    out
}

/// The cycles per element of every kernel for `cpu` in `build`, each result checked against
/// the interpreter.
fn measure(cpu: Cpu, build: Build) -> Vec<f64> {
    let o = opts(cpu, build);
    let m = driver::to_sir(PROG, "k.c", &o).unwrap();
    let e = exe(&m, &o, build.halves);
    let per = |which: usize| {
        let run = |n| Run {
            which: which as u32,
            n,
            build,
        };
        let (c1, _) = simulate(&e, run(COUNTS.0));
        let (c2, got) = simulate(&e, run(COUNTS.1));
        let want = reference(&m, run(COUNTS.1));
        assert_eq!(got, want, "{} on {cpu:?}", KERNELS[which].name);
        (c2 - c1) as f64 / (COUNTS.1 - COUNTS.0) as f64
    };
    (0..KERNELS.len()).map(per).collect()
}

/// Measures every kernel for `cpu` (column `col` of the budgets) in the four builds and
/// checks the budgets of the three 40-bit ones.
fn check(cpu: Cpu, col: usize) {
    let (c40, h40) = (measure(cpu, F40), measure(cpu, HALVES));
    let (nat, c32) = (measure(cpu, NATIVE), measure(cpu, F32));
    let mut over = Vec::new();
    for (k, kn) in KERNELS.iter().enumerate() {
        eprintln!(
            "{cpu:?} {:28} {:8.2} cycles per {} with -fdouble=40 (budget {}), {:8.2} through the \
             halves (budget {}), {:8.2} with native 40-bit objects (budget {}), {:8.2} with \
             -fdouble=32",
            kn.name,
            c40[k],
            kn.unit,
            kn.budget[col],
            h40[k],
            kn.halves[col],
            nat[k],
            kn.native[col],
            c32[k]
        );
        let pairs = [
            ("", c40[k], kn.budget[col]),
            ("halves ", h40[k], kn.halves[col]),
            ("native ", nat[k], kn.native[col]),
        ];
        let high = pairs.iter().filter(|(_, got, budget)| got > budget);
        over.extend(high.map(|(what, got, budget)| format!("{what}{}: {got} > {budget}", kn.name)));
    }
    assert!(over.is_empty(), "over budget on {cpu:?}: {over:?}");
}

// TRLC-LINKS: REQ-TC-1522, REQ-TC-1524, REQ-TC-1525, REQ-TC-1527, REQ-TC-1531, REQ-TC-1565, REQ-TC-1591
#[test]
fn loop_budgets_2146x() {
    check(Cpu::Adsp2146x, 0);
}

// TRLC-LINKS: REQ-TC-1522, REQ-TC-1524, REQ-TC-1525, REQ-TC-1527, REQ-TC-1531, REQ-TC-1565, REQ-TC-1591
#[test]
fn loop_budgets_2156x() {
    check(Cpu::Adsp2156x, 1);
}
