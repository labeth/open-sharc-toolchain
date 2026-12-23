// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Two results of 40-bit values in one iteration (docs/design/simd40.md, "Two results in one
//! iteration"; crate::slp, `lanes40`): a loop that computes two results by the same
//! operations, two channels through one filter with shared coefficients, runs the two in
//! PEx and PEy where its kernel comes out shorter. Every kernel runs on the `sharc`
//! simulator for both processors, with the state in the default form (two words a value,
//! through PX) and as native 40-bit objects, for the section counts 0, 1, 2, 3 and larger
//! odd and even ones, compiled three ways: as the compiler chooses, with the pairing off
//! (the tests' switch `lanes40_off`), and with every loop paired that can be, whatever its
//! kernel (`lanes40_always`: the paired code of the loops that pairing does not make
//! faster). All three leave the words the SIR interpreter leaves (`sir::arith`,
//! `FMode::EXT`), bit for bit, without `-ffast-math`: the data rounds in every operation.
//!
//! The cycles per section of the loops that pairing makes faster are budgets here.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;
use sir::Space;

/// `n` 40-bit constants with 28 significant bits, magnitudes between 1/8 and 1, either sign.
fn lits(n: usize, seed: u32) -> String {
    let mut x = seed;
    let mut one = |i: usize| {
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12345) & 0x7fff_ffff;
        let sign = if x & 4 != 0 { "-" } else { "" };
        format!("{sign}0x{:x}p-{}", (x >> 3) | 0x800_0000, 28 + i % 3)
    };
    (0..n).map(&mut one).collect::<Vec<_>>().join(", ")
}

/// The data of [`KERNEL_SRC`]: statically initialised, so that the program is its kernels.
fn data() -> String {
    let arrays = [
        ("D P coef[5 * N]", 60),
        ("D P h[T]", 16),
        ("D Q zl[2 * N]", 24),
        ("D Q zr[2 * N]", 24),
        ("D Q zi[4 * N]", 48),
        ("D Q xl[M + T]", 40),
        ("D Q xr[M + T]", 40),
        ("struct sect sl[N]", 24),
        ("struct sect sr[N]", 24),
        ("float gw[2 * N]", 24),
    ];
    let one = |(k, (decl, n)): (usize, &(&str, usize))| {
        format!("{decl} = {{ {} }};\n", lits(*n, k as u32 + 1))
    };
    arrays.iter().enumerate().map(one).collect()
}

const HEAD: &str = r#"
#define N 12
#define T 16
#define M 24
typedef double D;
#ifdef NATIVE
#define Q __dm40
#define P __pm40
#else
#define Q
#define P
#endif
/* set by the test before the run */
volatile int which = 99, n = 4;
/* the state of one section of one channel (a structure is in the default form always) */
struct sect { D z0, z1; };
D Q yl[M], yr[M], yi[2 * M];
D res[4] = { 0x6000001p-27, -0x3000005p-27 };
"#;

/// The kernels: `which` selects one, `n` is its count of sections, frames or samples.
const KERNEL_SRC: &str = r#"
/* one stereo sample through m biquad sections with shared coefficients, a state array for
   each channel */
__attribute__((noinline)) static void cascade2(const D P *restrict k, D Q *restrict l, D Q *restrict r, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D ya = k[0] * a + l[0];
        D yb = k[0] * b + r[0];
        l[0] = k[1] * a - k[3] * ya + l[1];
        r[0] = k[1] * b - k[3] * yb + r[1];
        l[1] = k[2] * a - k[4] * ya;
        r[1] = k[2] * b - k[4] * yb;
        a = ya;
        b = yb;
        k += 5;
        l += 2;
        r += 2;
    }
    io[0] = a;
    io[1] = b;
}
/* the same with the state of both channels interleaved in one array */
__attribute__((noinline)) static void cascadei(const D P *restrict k, D Q *restrict z, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D ya = k[0] * a + z[0];
        D yb = k[0] * b + z[1];
        z[0] = k[1] * a - k[3] * ya + z[2];
        z[1] = k[1] * b - k[3] * yb + z[3];
        z[2] = k[2] * a - k[4] * ya;
        z[3] = k[2] * b - k[4] * yb;
        a = ya;
        b = yb;
        k += 5;
        z += 4;
    }
    io[0] = a;
    io[1] = b;
}
/* the state in structures, one channel after the other in the source */
__attribute__((noinline)) static void cascades(const D P *restrict k, struct sect *restrict l, struct sect *restrict r, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D ya = k[0] * a + l[i].z0;
        l[i].z0 = k[1] * a - k[3] * ya + l[i].z1;
        l[i].z1 = k[2] * a - k[4] * ya;
        D yb = k[0] * b + r[i].z0;
        r[i].z0 = k[1] * b - k[3] * yb + r[i].z1;
        r[i].z1 = k[2] * b - k[4] * yb;
        a = ya;
        b = yb;
        k += 5;
    }
    io[0] = a;
    io[1] = b;
}
/* nothing is known of the state pointers (called through a pointer below): they may be
   one array, and then the channels are not independent */
void cascadea(const D P *k, D Q *l, D Q *r, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D ya = k[0] * a + l[0];
        D yb = k[0] * b + r[0];
        l[0] = k[1] * a - k[3] * ya + l[1];
        r[0] = k[1] * b - k[3] * yb + r[1];
        l[1] = k[2] * a - k[4] * ya;
        r[1] = k[2] * b - k[4] * yb;
        a = ya;
        b = yb;
        k += 5;
        l += 2;
        r += 2;
    }
    io[0] = a;
    io[1] = b;
}
void (*volatile anyp)(const D P *, D Q *, D Q *, D *restrict, int) = cascadea;
/* m output samples of a T-tap FIR for two channels */
__attribute__((noinline)) static void fir2(D Q *restrict ol, D Q *restrict or_, const D Q *restrict il, const D Q *restrict ir, const D P *restrict k, int m)
{
    for (int j = 0; j < m; j++) {
        D sa = 0, sb = 0;
        for (int i = 0; i < T; i++) {
            sa += k[i] * il[j + i];
            sb += k[i] * ir[j + i];
        }
        ol[j] = sa;
        or_[j] = sb;
    }
}
/* gain and offset, a stream for each channel */
__attribute__((noinline)) static void gain2(D Q *restrict ol, D Q *restrict or_, const D Q *restrict il, const D Q *restrict ir, D g, D o, int m)
{
    for (int i = 0; i < m; i++) {
        ol[i] = il[i] * g + o;
        or_[i] = ir[i] * g + o;
    }
}
/* gain and offset, interleaved frames */
__attribute__((noinline)) static void gaini(D Q *restrict o, const D Q *restrict x, D g, D of, int m)
{
    for (int i = 0; i < m; i++) {
        o[2 * i] = x[2 * i] * g + of;
        o[2 * i + 1] = x[2 * i + 1] * g + of;
    }
}
/* a shared value read through the pointer of values that differ by channel, an output that
   is stored and used again, and a shared value in both channels' sums */
__attribute__((noinline)) static void cross(D Q *restrict l, D Q *restrict r, const D Q *restrict c, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D g = c[0];
        D ya = g * a + l[0];
        D yb = g * b + r[0];
        l[0] = ya;
        r[0] = yb;
        D ta = ya * c[1] - a * l[1];
        D tb = yb * c[2] - b * r[1];
        l[1] = ta * ya + g;
        r[1] = tb * yb + g;
        a = ta - ya * g;
        b = tb - yb * g;
        c += 3;
        l += 2;
        r += 2;
    }
    io[0] = a;
    io[1] = b;
}
/* a 32-bit weight for each channel beside the 40-bit state: one access moves both */
__attribute__((noinline)) static void mix32(D Q *restrict l, D Q *restrict r, const float *restrict w, D *restrict io, int m)
{
    D a = io[0], b = io[1];
    for (int i = 0; i < m; i++) {
        D ya = (l[0] * a + l[1]) * w[0];
        D yb = (r[0] * b + r[1]) * w[1];
        l[0] = ya - a * l[1];
        r[0] = yb - b * r[1];
        l[1] = ya * ya - a;
        r[1] = yb * yb - b;
        a = ya;
        b = yb;
        w += 2;
        l += 2;
        r += 2;
    }
    io[0] = a;
    io[1] = b;
}
int main(void)
{
    int m = n;
    switch (which) {
    case 0: cascade2(coef, zl, zr, res, m); break;
    case 1: cascadei(coef, zi, res, m); break;
    case 2: cascades(coef, sl, sr, res, m); break;
    case 3: anyp(coef, zl, zr, res, m); break;
    case 4: anyp(coef, zi, zi + 1, res, m); break;
    case 5: fir2(yl, yr, xl, xr, h, m); break;
    case 6: gain2(yl, yr, xl, xr, res[0], res[1], m); break;
    case 7: gaini(yi, xl, res[0], res[1], m); break;
    case 8: cross(zl, zr, xl, res, m); break;
    case 9: mix32(zl, zr, gw, res, m); break;
    }
    return 0;
}
"#;

/// The kernels of [`KERNEL_SRC`] by their number.
const KERNELS: [&str; 10] = [
    "cascade, a state array a channel",
    "cascade, interleaved state",
    "cascade, state in structures",
    "cascade, any pointers",
    "cascade, overlapping state",
    "FIR 16",
    "gain, a stream a channel",
    "gain, interleaved",
    "shared and stored values",
    "32-bit weights beside the state",
];
/// The kernels whose loop is paired by choice, with the name of their function.
const CHOSEN: [(usize, &str); 3] = [(0, "_cascade2"), (1, "_cascadei"), (2, "_cascades")];
/// The functions whose loop is paired only with `lanes40_always`.
const FORCED: [&str; 4] = ["_fir2", "_gain2", "_cross", "_mix32"];
/// The counts every kernel runs with.
const COUNTS: [u32; 6] = [0, 1, 2, 3, 5, 12];
/// The two counts whose difference gives the cycles per section.
const TIMED: (u32, u32) = (4, 12);

/// The global arrays a run leaves, with their lengths in values: those that are native
/// 40-bit objects in the native build, and those in the default form always.
const NATIVE_ARRAYS: [(&str, u32); 6] = [
    ("_zl", 24),
    ("_zr", 24),
    ("_zi", 48),
    ("_yl", 24),
    ("_yr", 24),
    ("_yi", 48),
];
const LONG_ARRAYS: [(&str, u32); 3] = [("_res", 2), ("_sl", 24), ("_sr", 24)];

/// How the loops of 40-bit values are paired in a build.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Pairing {
    Chosen,
    Off,
    Always,
}

/// A build: the processor and whether the arrays are native 40-bit objects.
#[derive(Clone, Copy, Debug)]
struct Build {
    cpu: Cpu,
    native: bool,
}

fn opts(b: Build) -> Opts {
    let defines = if b.native {
        vec![("NATIVE".into(), None)]
    } else {
        Vec::new()
    };
    Opts {
        cpu: b.cpu,
        double: FloatFormat::F40,
        defines,
        ..Default::default()
    }
}

fn source() -> String {
    format!("{HEAD}{}{KERNEL_SRC}", data())
}

/// The assembly and the executable of build `b` with the pairing `p`.
fn build(b: Build, p: Pairing) -> (String, sharc_obj::Object) {
    let o = opts(b);
    let src = source();
    let switch = |on: bool| {
        sharc_cc::hooks::inject::set("lanes40_off", on && p == Pairing::Off);
        sharc_cc::hooks::inject::set("lanes40_always", on && p == Pairing::Always);
    };
    switch(true);
    let asm = driver::to_asm(&src, "k.c", &o);
    switch(false);
    let asm = asm.unwrap();
    let obj = driver::assemble(&asm, "k.c", &o).unwrap();
    let exe = driver::link(vec![("k.c".into(), obj)], &o).unwrap().exe;
    (asm, exe)
}

/// One run: the kernel and its count.
#[derive(Clone, Copy, Debug)]
struct Run {
    which: u32,
    n: u32,
}

/// The cycles of a run and the words of the arrays it leaves.
fn simulate(exe: &sharc_obj::Object, b: Build, run: Run) -> (u64, Vec<u64>) {
    let sym = |s: &str| exe.symbols.iter().find(|x| x.name == s).unwrap().value;
    let mut sim = simrun::load(exe).unwrap();
    sim.write_dm32(sym("_which"), &[run.which]).unwrap();
    sim.write_dm32(sym("_n"), &[run.n]).unwrap();
    sim.core.pc = sym("_start");
    let (mut cycles, mut steps) = (0, 0);
    while !sim.core.idle {
        steps += 1;
        assert!(steps < 2_000_000, "{run:?}: timeout");
        cycles += sim.step(&mut sharc::NullBus).unwrap() as u64;
    }
    let mut out = Vec::new();
    for (g, n) in LONG_ARRAYS {
        out.extend((0..2 * n).map(|k| simrun::read_dm32(&mut sim, sym(g) + k).unwrap() as u64));
    }
    for (g, n) in NATIVE_ARRAYS {
        if b.native {
            out.extend((0..n).map(|k| simrun::read_dm40(&mut sim, sym(g) + k).unwrap()));
        } else {
            out.extend((0..2 * n).map(|k| simrun::read_dm32(&mut sim, sym(g) + k).unwrap() as u64));
        }
    }
    (cycles, out)
}

/// The interpreter's words of the same arrays.
fn reference(m: &sir::Module, b: Build, run: Run) -> Vec<u64> {
    let mut it = sir::Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    for (g, v) in [("_which", run.which), ("_n", run.n)] {
        let a = it.addr_of(g).unwrap();
        it.mem(Space::Dm).write(a, v);
    }
    it.call("_main", &[]).unwrap();
    let wide = |w: Vec<u32>| w.into_iter().map(u64::from);
    let mut out = Vec::new();
    for (g, n) in LONG_ARRAYS {
        out.extend(wide(it.read_global(g, 2 * n).unwrap()));
    }
    for (g, n) in NATIVE_ARRAYS {
        if b.native {
            out.extend(it.read_global40(g, n).unwrap());
        } else {
            out.extend(wide(it.read_global(g, 2 * n).unwrap()));
        }
    }
    out
}

fn runs() -> Vec<Run> {
    let mut v = Vec::new();
    for which in 0..KERNELS.len() as u32 {
        v.extend(COUNTS.iter().map(|&n| Run { which, n }));
    }
    v
}

/// The text of the function `name` (or of its specialised copy) in `asm`.
fn function<'a>(asm: &'a str, name: &str) -> &'a str {
    let start = [format!("\n{name}.cp:"), format!("\n{name}:")];
    let at = start.iter().find_map(|s| asm.find(s.as_str()));
    let at = at.unwrap_or_else(|| panic!("no function {name}"));
    let end = asm[at..].find(".size").unwrap();
    &asm[at..at + end]
}

/// Whether the function `name` of `asm` exchanges values between the processing elements:
/// a loop of it runs in both.
fn paired(asm: &str, name: &str) -> bool {
    function(asm, name).contains("<->")
}

/// Every run of the executable leaves the interpreter's words.
fn same_as_interpreter(exe: &sharc_obj::Object, m: &sir::Module, (b, p): (Build, Pairing)) {
    for run in runs() {
        let (_, got) = simulate(exe, b, run);
        let want = reference(m, b, run);
        assert_eq!(
            got, want,
            "{} with count {} on {:?} (native {}, pairing {p:?})",
            KERNELS[run.which as usize], run.n, b.cpu, b.native
        );
    }
}

/// The cycles per section of kernel `which` in the executable.
fn per_section(exe: &sharc_obj::Object, b: Build, which: usize) -> f64 {
    let cycles = |n| {
        simulate(
            exe,
            b,
            Run {
                which: which as u32,
                n,
            },
        )
        .0
    };
    (cycles(TIMED.1) - cycles(TIMED.0)) as f64 / f64::from(TIMED.1 - TIMED.0)
}

/// Build `b` three ways: every run of each leaves the interpreter's words; the loops of
/// [`CHOSEN`] are paired by choice and faster than unpaired, within `budget` cycles per
/// section; the loops of [`FORCED`] only when forced.
fn check(b: Build, budget: [f64; 3]) {
    let module = driver::to_sir(&source(), "k.c", &opts(b)).unwrap();
    let (on_asm, on) = build(b, Pairing::Chosen);
    let (off_asm, off) = build(b, Pairing::Off);
    let (all_asm, all) = build(b, Pairing::Always);
    same_as_interpreter(&on, &module, (b, Pairing::Chosen));
    same_as_interpreter(&off, &module, (b, Pairing::Off));
    same_as_interpreter(&all, &module, (b, Pairing::Always));
    for name in FORCED {
        assert!(paired(&all_asm, name), "{name} not paired when forced");
        assert!(!paired(&on_asm, name), "{name} paired by choice");
    }
    let mut over = Vec::new();
    for (k, (which, name)) in CHOSEN.iter().enumerate() {
        assert!(paired(&on_asm, name), "{name} not paired on {b:?}");
        assert!(
            !paired(&off_asm, name),
            "{name} paired with the pairing off"
        );
        let (got, plain) = (per_section(&on, b, *which), per_section(&off, b, *which));
        eprintln!(
            "{b:?} {:34} {got:6.2} cycles per section (budget {}), unpaired {plain:6.2}",
            KERNELS[*which], budget[k]
        );
        if got > budget[k] || got >= plain {
            over.push(format!(
                "{name}: {got} (budget {}, unpaired {plain})",
                budget[k]
            ));
        }
    }
    assert!(over.is_empty(), "over budget on {b:?}: {over:?}");
}

/// The budgets, cycles per stereo section (measured 2026-12-23, to be lowered when they
/// fall), for the three cascades of [`CHOSEN`]. Unpaired they took, in the same order: on
/// the ADSP-2146x 42, 42, 42 (default form) and 23, 23, 32 (native); on the ADSP-2156x 48,
/// 48, 51 and 31, 31, 42. (The cascade with its state in structures has native coefficients
/// and default-form state in the native build.)
const BUDGET_2146X_DEFAULT: [f64; 3] = [33.0, 33.0, 33.0];
const BUDGET_2146X_NATIVE: [f64; 3] = [21.0, 21.0, 29.0];
const BUDGET_2156X_DEFAULT: [f64; 3] = [37.0, 37.0, 37.0];
const BUDGET_2156X_NATIVE: [f64; 3] = [22.0, 22.0, 32.0];

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1601, REQ-TC-1602, REQ-TC-1603, REQ-TC-1604
#[test]
fn stereo_default_form_2146x() {
    let b = Build {
        cpu: Cpu::Adsp2146x,
        native: false,
    };
    check(b, BUDGET_2146X_DEFAULT);
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1601, REQ-TC-1602, REQ-TC-1603, REQ-TC-1604
#[test]
fn stereo_native_2146x() {
    let b = Build {
        cpu: Cpu::Adsp2146x,
        native: true,
    };
    check(b, BUDGET_2146X_NATIVE);
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1601, REQ-TC-1602, REQ-TC-1603, REQ-TC-1604
#[test]
fn stereo_default_form_2156x() {
    let b = Build {
        cpu: Cpu::Adsp2156x,
        native: false,
    };
    check(b, BUDGET_2156X_DEFAULT);
}

// TRLC-LINKS: REQ-TC-1600, REQ-TC-1601, REQ-TC-1602, REQ-TC-1603, REQ-TC-1604
#[test]
fn stereo_native_2156x() {
    let b = Build {
        cpu: Cpu::Adsp2156x,
        native: true,
    };
    check(b, BUDGET_2156X_NATIVE);
}

/// A cascade whose state is volatile, and one compiled for size.
const QUIET_SRC: &str = r#"
typedef double D;
D __pm40 coef[20];
volatile D __dm40 vl[8], vr[8];
D __dm40 zl[8], zr[8];
D res[2];
#define BODY(l, r)                                   \
    D a = res[0], b = res[1];                        \
    for (int i = 0; i < 4; i++) {                    \
        const D __pm40 *k = coef + 5 * i;            \
        D ya = k[0] * a + l[2 * i];                  \
        D yb = k[0] * b + r[2 * i];                  \
        l[2 * i] = k[1] * a - k[3] * ya + l[2 * i + 1]; \
        r[2 * i] = k[1] * b - k[3] * yb + r[2 * i + 1]; \
        l[2 * i + 1] = k[2] * a - k[4] * ya;         \
        r[2 * i + 1] = k[2] * b - k[4] * yb;         \
        a = ya;                                      \
        b = yb;                                      \
    }                                                \
    res[0] = a;                                      \
    res[1] = b;
void plain(void) { BODY(zl, zr) }
void vol(void) { BODY(vl, vr) }
"#;

// TRLC-LINKS: REQ-TC-1606
/// Accesses of volatile objects keep their count and order, and `-Os` its size: neither
/// loop is paired.
#[test]
fn volatile_state_and_size_builds_are_not_paired() {
    let o = Opts {
        double: FloatFormat::F40,
        ..Default::default()
    };
    let asm = driver::to_asm(QUIET_SRC, "q.c", &o).unwrap();
    assert!(
        !paired(&asm, "_vol"),
        "a loop of volatile accesses is paired"
    );
    let small = Opts {
        opt_size: true,
        ..o
    };
    let asm = driver::to_asm(QUIET_SRC, "q.c", &small).unwrap();
    assert!(!paired(&asm, "_plain"), "a loop is paired with -Os");
}
