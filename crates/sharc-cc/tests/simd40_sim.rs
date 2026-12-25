// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Paired loops of 40-bit values (docs/design/simd40.md; crate::simd, `mixed`): loops whose
//! kernel is as long as their computations run two iterations a pass, the computations in
//! both processing elements and the memory moves one value at a time, or unrolled with a
//! partial sum of their own for the second iteration. Every shape runs on the `sharc`
//! simulator for both processors, with the arrays in the default form (two words a value,
//! through PX) and as native 40-bit objects, for the trip counts 0, 1, 2, 3 and larger odd
//! and even ones, with pointers that overlap, and leaves the words the SIR interpreter
//! leaves (`sir::arith`, `FMode::EXT`), bit for bit. With `-ffast-math` the reductions run over
//! data whose sums are exact in any order, so the same holds there; without it they run over
//! data that rounds in every addition, so a sum in another order than the source's would show.
//!
//! The cycles per element of the loops that pairing makes faster are budgets here; those of
//! the loops of docs/perf.md, "40-bit memory", are in `mem40_cycles.rs`.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::Space;

/// The kernels: `which` selects one, `n` is its element count, `shift` the distance in
/// elements between the two pointers of the kernel that takes any pointers.
const PROG: &str = r#"
#define N 64
#define G 4
typedef double D;
#ifdef NATIVE
#define Q __dm40
#define P __pm40
#else
#define Q
#define P
#endif
/* set by the test before the run: not zero here, so that they are data the start-up code
   does not clear */
volatile int which = 99, n = 16, shift = 9;
D Q a[N + 2 * G], c[N + 2 * G], w[N + 2 * G], ea[N];
D P b[N], eb[N];
D res[2];

/* a polynomial of one stream: as long as its computations */
__attribute__((noinline)) static void shaper(D Q *restrict y, const D Q *restrict x, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i], s = v * v;
        y[i] = v * ((D)1.0f + s * ((D)-0.16666f + s * ((D)0.008333f + s * (D)-0.000198f)));
    }
}
/* loop invariants in registers, and a value that is stored and used again */
__attribute__((noinline)) static void twice(D Q *restrict y, D Q *restrict z, const D Q *restrict x, D k0, D k1, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i];
        D t = v * k0 + k1;
        D u = (t * v - k0) * t;
        y[i] = u;
        D q = u * u + v;
        z[i] = (q - t) * (q + u) * k1 + u * v - q;
    }
}
/* nothing is known of the pointers (called through a pointer below): they are tested
   before the loop */
void any(D Q *y, const D Q *x, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i], s = v * v;
        y[i] = v * ((D)0.5f + s * ((D)-0.25f + s * ((D)0.125f + s * (D)-0.0625f))) - s;
    }
}
void (*volatile anyp)(D Q *, const D Q *, int) = any;
/* a reduction: partial sums with -ffast-math, the source's order without */
__attribute__((noinline)) static D energy(const D Q *restrict x, const D P *restrict h, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++) {
        D v = x[i] * h[i];
        s += v * v + v;
    }
    return s;
}
/* the plain product sum: its recurrence is the bound on SHARC+ */
__attribute__((noinline)) static D dot(const D Q *restrict x, const D P *restrict h, int m)
{
    D s = 0;
    for (int i = 0; i < m; i++)
        s += x[i] * h[i];
    return s;
}
/* two neighbours of one stream */
__attribute__((noinline)) static void stencil(D Q *restrict y, const D Q *restrict x, D k, int m)
{
    for (int i = 0; i < m; i++) {
        D p = x[i], q = x[i + 1];
        D t = p * q + k;
        y[i] = (t * p - q) * t + p * k - q * q;
    }
}
/* comparisons: each processing element decides for its own iteration */
__attribute__((noinline)) static void clip(D Q *restrict y, const D Q *restrict x, D lo, D hi, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i] * x[i] - x[i] * hi;
        if (v > hi)
            v = hi;
        if (v < lo)
            v = lo;
        y[i] = v * v + v * lo - hi;
    }
}
/* pointers into one array, without restrict: tested before the loop in both forms */
__attribute__((noinline)) static void near(D Q *y, const D Q *x, int m)
{
    for (int i = 0; i < m; i++) {
        D v = x[i], s = v * v;
        y[i] = v * ((D)0.75f + s * ((D)-0.5f + s * ((D)0.25f + s * (D)-0.125f))) + s;
    }
}
int main(void)
{
    int m = n, d = shift;
    for (int i = 0; i < N + 2 * G; i++) {
        a[i] = (D)(i - 20) * (D)0.0078125f + (D)(i & 3) * (D)0x1p-30f + (D)0x1p-33f;
        c[i] = (D)(37 - i) * (D)0.015625f - (D)(i & 5) * (D)0x1p-31f;
        w[i] = (D)-1.0f;
    }
    for (int i = 0; i < N; i++) {
        b[i] = (D)(N - i) * (D)0.015625f - (D)0x1p-29f;
        /* sums of these are exact in any order */
        ea[i] = (D)(i % 5 + 1) * (D)0.5f;
        eb[i] = (D)(i % 3 - 1) * (D)0.25f;
    }
    switch (which) {
    case 0: shaper(c, a, m); break;
    case 1: twice(c, w, a, a[1], a[22], m); break;
    case 2: anyp(c + G + d, c + G, m); break;
#ifdef EXACT
    case 3: res[0] = energy(ea, eb, m); break;
    case 4: res[0] = dot(ea, eb, m); break;
#else
    case 3: res[0] = energy(a, b, m); break;
    case 4: res[0] = dot(a, b, m); break;
#endif
    case 5: stencil(c, a, b[3], m); break;
    case 6: clip(c, a, b[60], b[40], m); break;
    case 7: near(c + G + d, c + G, m); break;
    }
    return 0;
}
"#;

/// The kernels of [`PROG`] by their number.
const KERNELS: [&str; 8] = [
    "polynomial",
    "invariants and two stores",
    "any pointers",
    "sum of v * v + v",
    "dot product",
    "two neighbours",
    "clipped",
    "near pointers",
];
/// The kernels that take any pointers, and the distances of their pointers in elements: in
/// place, the destination ahead of the source by less than a pass, by a pass and by more,
/// and behind it.
const ANY: [u32; 2] = [2, 7];
const SHIFTS: [i32; 7] = [0, 1, 2, 3, -1, -2, -3];
/// The trip counts every kernel runs with.
const COUNTS: [u32; 7] = [0, 1, 2, 3, 7, 8, 33];
/// The two counts whose difference gives the cycles per element.
const TIMED: (u32, u32) = (16, 48);

/// A build of [`PROG`]: the processor, whether the arrays are native 40-bit objects, and
/// `-ffast-math`.
#[derive(Clone, Copy)]
struct Build {
    cpu: Cpu,
    native: bool,
    fast: bool,
}

fn opts(b: Build) -> Opts {
    // (`EXACT`: the reductions run over the data whose sums are exact in any order)
    let on = [(b.native, "NATIVE"), (b.fast, "EXACT")];
    let defines = on
        .iter()
        .filter(|x| x.0)
        .map(|x| (x.1.into(), None))
        .collect();
    Opts {
        cpu: b.cpu,
        double: FloatFormat::F40,
        fast_math: b.fast,
        defines,
        ..Default::default()
    }
}

/// One run: the kernel, its count and the distance of its pointers.
#[derive(Clone, Copy)]
struct Run {
    which: u32,
    n: u32,
    shift: i32,
}

/// The arrays a run leaves: `res`, `c` and `w` (40-bit words of the native arrays).
fn simulate(exe: &sharc_obj::Object, b: Build, run: Run) -> (u64, Vec<u64>) {
    let sym = |s: &str| exe.symbols.iter().find(|x| x.name == s).unwrap().value;
    let mut sim = simrun::load(exe).unwrap();
    for (g, v) in [
        ("_which", run.which),
        ("_n", run.n),
        ("_shift", run.shift as u32),
    ] {
        sim.write_dm32(sym(g), &[v]).unwrap();
    }
    sim.core.pc = sym("_start");
    let (mut cycles, mut steps) = (0, 0);
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 20_000_000, "kernel {}: timeout", run.which);
        cycles += sim.step(&mut sharc::NullBus).unwrap() as u64;
    }
    let mut out: Vec<u64> = (0..4)
        .map(|k| simrun::read_dm32(&mut sim, sym("_res") + k).unwrap() as u64)
        .collect();
    for g in ["_c", "_w"] {
        if b.native {
            out.extend((0..72).map(|k| simrun::read_dm40(&mut sim, sym(g) + k).unwrap()));
        } else {
            out.extend((0..144).map(|k| simrun::read_dm32(&mut sim, sym(g) + k).unwrap() as u64));
        }
    }
    (cycles, out)
}

/// The interpreter's words of the same arrays.
fn reference(m: &sir::Module, b: Build, run: Run) -> Vec<u64> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    for (g, v) in [
        ("_which", run.which),
        ("_n", run.n),
        ("_shift", run.shift as u32),
    ] {
        let a = it.addr_of(g).unwrap();
        it.mem(Space::Dm).write(a, v);
    }
    it.call("_main", &[]).unwrap();
    let wide = |w: Vec<u32>| w.into_iter().map(u64::from);
    let mut out: Vec<u64> = wide(it.read_global("_res", 4).unwrap()).collect();
    for g in ["_c", "_w"] {
        if b.native {
            out.extend(it.read_global40(g, 72).unwrap());
        } else {
            out.extend(wide(it.read_global(g, 144).unwrap()));
        }
    }
    out
}

/// A built program: its SIR module, assembly and executable.
struct Built {
    module: sir::Module,
    asm: String,
    exe: sharc_obj::Object,
}

fn build(b: Build) -> Built {
    let o = opts(b);
    let module = driver::to_sir(PROG, "k.c", &o).unwrap();
    let asm = driver::to_asm(PROG, "k.c", &o).unwrap();
    let obj = driver::assemble(&asm, "k.c", &o).unwrap();
    let exe = driver::link(vec![("k.c".into(), obj)], &o).unwrap().exe;
    Built { module, asm, exe }
}

/// The runs of every kernel: each count, and for the kernel that takes any pointers each
/// distance too.
fn runs() -> Vec<Run> {
    let mut v = Vec::new();
    for which in 0..KERNELS.len() as u32 {
        let shifts: &[i32] = if ANY.contains(&which) { &SHIFTS } else { &[0] };
        for &shift in shifts {
            v.extend(COUNTS.iter().map(|&n| Run { which, n, shift }));
        }
    }
    v
}

/// Every run of build `b` leaves the interpreter's words; returns the cycles per element of
/// each kernel (the difference of two runs).
fn check(b: Build) -> Vec<f64> {
    let p = build(b);
    // (`SHARC_CC_NO_PAIR40` compiles the loops unpaired: the "before" cycles of docs/perf.md)
    let unpaired = std::env::var_os("SHARC_CC_NO_PAIR40").is_some();
    for run in runs().into_iter().filter(|_| !unpaired) {
        let (_, got) = simulate(&p.exe, b, run);
        let want = reference(&p.module, b, run);
        assert_eq!(
            got, want,
            "{} with {} elements, pointers {} apart, on {:?} (native {}, fast {})",
            KERNELS[run.which as usize], run.n, run.shift, b.cpu, b.native, b.fast
        );
    }
    // The exchange between the processing elements is in the code: a loop runs in both.
    let lanes = p.asm.contains("<->");
    assert!(b.fast || unpaired || lanes, "no paired loop on {:?}", b.cpu);
    let per = |which: u32| {
        // (pointers far enough apart for every version of the loop)
        let run = |n| Run {
            which,
            n,
            shift: 20,
        };
        let (c1, _) = simulate(&p.exe, b, run(TIMED.0));
        let (c2, _) = simulate(&p.exe, b, run(TIMED.1));
        (c2 - c1) as f64 / (TIMED.1 - TIMED.0) as f64
    };
    (0..KERNELS.len() as u32).map(per).collect()
}

/// The budgets, cycles per element (measured 2026-12-23, to be lowered when they fall), for
/// the default form and the native form, without and with `-ffast-math`. Unpaired
/// (`SHARC_CC_NO_PAIR40=1`) the kernels took, default form then native: on the ADSP-2146x
/// 8, 12, 9, 4, 4, 7, 10, 9 and 8, 12, 9, 3, 1, 7, 10, 9; on the ADSP-2156x 16, 15, 18, 5, 4,
/// 8, 10, 18 and 15, 14, 17, 5, 2, 8, 10, 17.
struct Budget {
    plain: [[f64; 8]; 2],
    fast: [[f64; 8]; 2],
}

const BUDGET_2146X: Budget = Budget {
    plain: [
        [5.0, 9.0, 9.0, 4.0, 4.0, 7.0, 7.5, 6.0],
        [5.0, 6.5, 5.5, 3.0, 1.0, 5.0, 5.5, 5.5],
    ],
    fast: [
        [5.0, 9.0, 9.0, 4.0, 4.0, 7.0, 7.5, 6.0],
        [5.0, 6.5, 5.5, 2.0, 1.0, 5.0, 5.5, 5.5],
    ],
};
const BUDGET_2156X: Budget = Budget {
    plain: [
        [8.0, 10.5, 14.0, 4.0, 4.0, 8.0, 8.0, 9.0],
        [8.0, 8.5, 8.5, 3.5, 2.0, 6.0, 5.5, 8.5],
    ],
    fast: [
        [8.0, 10.5, 14.0, 4.0, 4.0, 8.0, 8.0, 9.0],
        [8.0, 8.5, 8.5, 3.5, 1.0, 6.0, 5.5, 8.5],
    ],
};

fn budgets(cpu: Cpu, fast: bool, budget: &Budget) {
    let mut over = Vec::new();
    for native in [false, true] {
        let b = Build { cpu, native, fast };
        let got = check(b);
        let want = if fast { &budget.fast } else { &budget.plain }[native as usize];
        over.extend(over_budget(
            &format!("{cpu:?} native {native} fast {fast}"),
            &got,
            &want,
        ));
    }
    // (unpaired loops are measured, not held to the budgets of the paired ones)
    let unpaired = std::env::var_os("SHARC_CC_NO_PAIR40").is_some();
    assert!(
        unpaired || over.is_empty(),
        "over budget on {cpu:?}: {over:?}"
    );
}

/// Prints the cycles per element `got` of the kernels of the build `what` with their budgets
/// `want`; returns the kernels over budget.
fn over_budget(what: &str, got: &[f64], want: &[f64]) -> Vec<String> {
    let mut over = Vec::new();
    for (k, name) in KERNELS.iter().enumerate() {
        eprintln!(
            "{what} {name:28} {:6.2} cycles per element (budget {})",
            got[k], want[k]
        );
        if got[k] > want[k] {
            over.push(format!("{name} ({what}): {} > {}", got[k], want[k]));
        }
    }
    over
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1591, REQ-TC-1592, REQ-TC-1594, REQ-TC-1595, REQ-TC-1596
#[test]
fn paired_loops_2146x() {
    budgets(Cpu::Adsp2146x, false, &BUDGET_2146X);
}

// TRLC-LINKS: REQ-TC-1590, REQ-TC-1591, REQ-TC-1592, REQ-TC-1594, REQ-TC-1595, REQ-TC-1596
#[test]
fn paired_loops_2156x() {
    budgets(Cpu::Adsp2156x, false, &BUDGET_2156X);
}

// TRLC-LINKS: REQ-TC-1593, REQ-TC-1594, REQ-TC-1596
#[test]
fn paired_loops_fast_math_2146x() {
    budgets(Cpu::Adsp2146x, true, &BUDGET_2146X);
}

// TRLC-LINKS: REQ-TC-1593, REQ-TC-1594, REQ-TC-1596
#[test]
fn paired_loops_fast_math_2156x() {
    budgets(Cpu::Adsp2156x, true, &BUDGET_2156X);
}

// TRLC-LINKS: REQ-TC-1597
/// `-ffast-math` marks the sums of 40-bit floats as reassociable and leaves their division
/// as it is; without the option nothing is marked.
#[test]
fn fast_math_marks_40_bit_sums_only() {
    const SRC: &str = "double f(double a, double b, double c) { return (a + b - c) / b; }";
    let marks = |fast: bool| {
        let o = Opts {
            double: FloatFormat::F40,
            fast_math: fast,
            ..Default::default()
        };
        let m = driver::to_sir(SRC, "f.c", &o).unwrap();
        let f = m.funcs.iter().find(|f| f.name == "_f").unwrap();
        let insts = f.blocks.iter().flat_map(|b| &b.insts);
        let fast: Vec<sir::Opcode> = insts.filter(|i| i.flags.fast).map(|i| i.op).collect();
        fast
    };
    assert_eq!(marks(true), [sir::Opcode::Add, sir::Opcode::Sub]);
    assert!(marks(false).is_empty());
}

// TRLC-LINKS: REQ-TC-1593
/// Two pointers that start at one address and step by 1 and by 2: round 3 reads what round 2 wrote,
/// so the two rounds are not paired.
#[test]
fn pointers_from_one_address_with_other_steps_keep_their_order() {
    const SRC: &str = "__f40 a[16];
        __attribute__((noinline)) void spread(__f40 *a, int n, __f40 c, __f40 d)
        {
            __f40 *p = a, *q = a;
            for (int i = 0; i < n; i++) {
                __f40 x = p[1];
                x = x * c + d; x = x * c + d; x = x * c + d;
                x = x * c + d; x = x * c + d; x = x * c + d;
                *q = x;
                p += 1; q += 2;
            }
        }
        int main(void) { spread(a, 4, 1.0w, 1.0w); return (int)a[6]; }";
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = Opts {
            cpu,
            ..Default::default()
        };
        let (code, ..) = simrun::run_c_program_opts(&[("spread.c", SRC)], &o).unwrap();
        assert_eq!(code, 12, "{cpu:?}");
    }
}
