// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Native 40-bit objects (`__dm40`, `__pm40`; docs/abi.md, "Native 40-bit objects"): one C
//! program with such arrays and scalars, static initialisers, pointers to them passed between
//! functions and returned, and values moved between them and ordinary two-word `double`
//! objects, runs on the `sharc` simulator for both processors and leaves the words the SIR
//! interpreter leaves (`sir::arith`, `FMode::EXT`). It is built three ways, so the linker
//! places 40-bit data for data memory, for program memory and for both, with the default
//! memory files; the start-up code sets the IMDW bits of the blocks the linker names. The
//! program uses both memory forms at once: a recursive function keeps two-word 40-bit arrays
//! in deep frames while it reads native objects, which is right only when the stack and the
//! ordinary data are in blocks that are not 40 bits wide.

mod simrun;

use sharc_cc::driver::{FloatFormat, Opts};
use sharc_isa::target::Cpu;

/// `Q` qualifies the data, `P` the coefficients.
const PROG: &str = r#"
#include <sharc40.h>
#define N 12
double Q x[N] = { 0x1.99999998p-4, 0x1.55555556p-2, 0x1.4p+1, -0x1.dp+2, 0x1.2a05f2p+33, 0x1.81ccp+13,
                  0x1.00000002p+0, -0x1.fffffffep+126, 0x1p-126, 0x1.23456788p+3 };
double P h[N] = { 0.5, -0x1.00000002p-1, 0x1.fffffffep-3, 3.0, [7] = -0x1.23456786p+2, [11] = 0x1p-40 };
static double Q y[N];
double Q acc = 0x1.00000002p+0;
double plain[N];
float f[N] = { 1.5f, -0.25f, 3.0f, 0x1.fffffep+3f };
double out[4];
int iout[4];

__attribute__((noinline)) static double dot(const double Q *a, const double P *b, int n)
{
    double s = 0;
    for (int i = 0; i < n; i++)
        s += a[i] * b[i];
    return s;
}
__attribute__((noinline)) static void scale(double Q *restrict d, const double Q *restrict s, double k, int n)
{
    for (int i = 0; i < n; i++)
        d[i] = s[i] * k;
}
__attribute__((noinline)) static void to_plain(double *restrict d, const double Q *restrict s, int n)
{
    for (int i = 0; i < n; i++)
        d[i] = s[i];
}
__attribute__((noinline)) static void from_plain(double Q *restrict d, const double *restrict s, int n)
{
    for (int i = n - 1; i >= 0; i--)
        d[i] = s[i] + s[i];
}
__attribute__((noinline)) static double Q *pick(double Q *p, int i)
{
    return p + i;
}
__attribute__((noinline)) static void taps(double P *k, const double Q *s, int n)
{
    for (int i = 0; i < n; i++)
        k[2 * i] = s[i] - k[2 * i + 1];
}
/* Frames with 40-bit arrays at every level, read and written with long-word moves, while the
   native objects are read: the stack and the ordinary data are in blocks that are not 40 bits
   wide. */
__attribute__((noinline)) static double deep(const double Q *s, const double *restrict d, int n, int level)
{
    double t[40];
    for (int i = 0; i < n; i++)
        t[i] = s[i] * (double)(level + 1) + d[i];
    if (level == 0)
        return t[0] + t[n - 1];
    double r = deep(s + 1, t, n, level - 1);
    return r * t[1] + t[n - 2] - s[0];
}
int main(void)
{
    plain[2] = 0x1.00000002p-1;
    out[3] = deep(x, plain, 6, 5);
    out[0] = dot(x, h, N);
    scale(y, x, h[1], N);
    to_plain(plain, y, N);
    from_plain(y, plain, 5);
    acc = acc + *pick(y, 3);
    out[1] = acc;
    *pick(y, 6) = -acc;
    y[N - 1] = (double)f[3] * x[2] + (double)f[1];
    f[5] = (float)y[1];
    taps(h, y, 3);
    out[2] = dot(y, h, N);
    iout[0] = sizeof x;
    iout[1] = (int)(pick(y, 7) - y);
    iout[2] = sizeof(double Q) + 10 * sizeof(double);
    iout[3] = (int)y[2];
    return 0;
}
"#;

/// A build: the qualifiers of the data and of the coefficients, and the IMDW bits the linker
/// then names (block 3: 0x1000, block 2: 0x800).
#[derive(Clone, Copy)]
struct Build {
    q: &'static str,
    p: &'static str,
    imdw: u32,
}

const BOTH: Build = Build {
    q: "DOUBLE_DM",
    p: "DOUBLE_PM",
    imdw: 0x1800,
};
const DM: Build = Build {
    q: "DOUBLE_DM",
    p: "DOUBLE_DM",
    imdw: 0x1000,
};
const PM: Build = Build {
    q: "",
    p: "DOUBLE_PM",
    imdw: 0x800,
};

/// The objects compared: name, values, and which qualifier it has ('q', 'p' or none).
const OBJECTS: &[(&str, u32, char)] = &[
    ("x", 12, 'q'),
    ("h", 12, 'p'),
    ("acc", 1, 'q'),
    ("plain", 12, ' '),
    ("out", 4, ' '),
];

fn opts(cpu: Cpu, b: Build) -> Opts {
    Opts {
        cpu,
        double: FloatFormat::F40,
        defines: vec![
            ("Q".into(), Some(b.q.into())),
            ("P".into(), Some(b.p.into())),
        ],
        ..Default::default()
    }
}

/// Whether an object with qualifier `kind` is native in build `b`.
fn native(b: Build, kind: char) -> bool {
    match kind {
        'q' => !b.q.is_empty(),
        'p' => true,
        _ => false,
    }
}

/// The interpreter's values of [`OBJECTS`], then `iout` and `f`.
fn reference(o: &Opts, b: Build) -> (Vec<Vec<u64>>, Vec<u32>) {
    let m = sharc_cc::driver::to_sir(PROG, "n.c", o).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.call("_main", &[]).unwrap();
    let objs = OBJECTS.iter().map(|&(g, n, kind)| {
        let name = format!("_{g}");
        if native(b, kind) {
            it.read_global40(&name, n).unwrap()
        } else {
            let w = it.read_global(&name, 2 * n).unwrap();
            w.chunks(2)
                .map(|c| sir::arith::f40_from_words(c[0], c[1]))
                .collect()
        }
    });
    let objs = objs.collect();
    let mut words = it.read_global("_iout", 4).unwrap();
    words.extend(it.read_global("_f", 12).unwrap());
    (objs, words)
}

/// A finished run: the processor, the build, the simulator and the executable.
struct Ran {
    cpu: Cpu,
    b: Build,
    s: sharc::Sharc,
    exe: sharc_obj::Object,
}

impl Ran {
    fn sym(&self, n: &str) -> u32 {
        let s = self.exe.symbols.iter().find(|x| x.name == n);
        s.unwrap_or_else(|| panic!("no symbol {n}")).value
    }

    /// The linker's bits, and SYSCTL after the run: those bits, and IIVT on the ADSP-2146x
    /// (crt0's own change). Nothing but the start-up code sets them.
    fn check_sysctl(&self) {
        let (cpu, b) = (self.cpu, self.b);
        assert_eq!(self.sym("__sharc_imdw"), b.imdw);
        assert_ne!(self.sym("_start"), self.sym("__sharc_start"));
        let (mask, iivt) = if cpu == Cpu::Adsp2146x {
            (0x1E04, 4)
        } else {
            (0x1E00, 0)
        };
        let sysctl = self.s.core.sysctl;
        assert_eq!(
            sysctl & mask,
            b.imdw | iivt,
            "SYSCTL {sysctl:#x} on {cpu:?}"
        );
    }

    /// The block split: the stack and the ordinary data are in blocks without an IMDW bit,
    /// every native object in one with it.
    fn check_blocks(&self) {
        // the ADSP-2156x boot ROM starts at an entry divisible by 4 (HWR 40-39)
        assert_eq!(self.exe.entry % 4, 0, "entry {:#x}", self.exe.entry);
        let (cpu, b) = (self.cpu, self.b);
        let imdw_of = |a: u32| 1u32 << (9 + ((a - 0x8_0000) >> 17));
        for g in [
            "__stack_start",
            "__stack_end",
            "_plain",
            "_out",
            "_f",
            "_iout",
        ] {
            let a = self.sym(g) - u32::from(g == "__stack_end");
            assert_eq!(imdw_of(a) & b.imdw, 0, "{g} at {a:#x} on {cpu:?}");
        }
        for &(g, _, kind) in OBJECTS {
            let wide = imdw_of(self.sym(&format!("_{g}"))) & b.imdw != 0;
            assert_eq!(wide, native(b, kind), "{g} on {cpu:?}");
        }
    }

    /// The 40-bit values of object `g` (`n` of them, of qualifier `kind`).
    fn values(&mut self, (g, n, kind): (&str, u32, char)) -> Vec<u64> {
        let a = self.sym(&format!("_{g}"));
        let s = &mut self.s;
        if native(self.b, kind) {
            return (0..n)
                .map(|k| simrun::read_dm40(s, a + k).unwrap())
                .collect();
        }
        let mut word = |k: u32| simrun::read_dm32(s, a + k).unwrap();
        let mut val = |k| sir::arith::f40_from_words(word(2 * k), word(2 * k + 1));
        (0..n).map(&mut val).collect()
    }

    /// The words of `iout` and `f`.
    fn words(&mut self) -> Vec<u32> {
        let (iout, f) = (self.sym("_iout"), self.sym("_f"));
        let addrs = (0..4).map(|k| iout + k).chain((0..12).map(|k| f + k));
        addrs
            .map(|a| simrun::read_dm32(&mut self.s, a).unwrap())
            .collect()
    }
}

fn check(cpu: Cpu, b: Build) {
    let o = opts(cpu, b);
    let (want, want_words) = reference(&o, b);
    let (code, cycles, s, exe) = simrun::run_c_program_opts(&[("n.c", PROG)], &o).unwrap();
    assert_eq!(code, 0);
    eprintln!("{cpu:?} Q={:?} P={:?}: {cycles} cycles", b.q, b.p);
    let mut ran = Ran { cpu, b, s, exe };
    ran.check_sysctl();
    ran.check_blocks();
    for (&obj, w) in OBJECTS.iter().zip(&want) {
        let got = ran.values(obj);
        assert_eq!(&got, w, "{} on {cpu:?}, Q={:?} P={:?}", obj.0, b.q, b.p);
    }
    assert_eq!(ran.words(), want_words, "iout and f on {cpu:?}");
    // sizeof: one word a native value, two an ordinary one.
    let q = if native(b, 'q') { 1 } else { 2 };
    assert_eq!(&want_words[..3], &[12 * q, 7, q + 20]);
    // The static initialisers and the values are not trivial: a low byte is in use.
    let low_byte = |k: usize| want[k].iter().any(|v| v & 0xFF != 0);
    assert!([0, 1, 4].into_iter().all(low_byte), "{want:x?}");
}

// TRLC-LINKS: REQ-TC-1527, REQ-TC-1528, REQ-TC-1529
#[test]
fn native_objects_2146x() {
    for b in [BOTH, DM, PM] {
        check(Cpu::Adsp2146x, b);
    }
}

// TRLC-LINKS: REQ-TC-1527, REQ-TC-1528, REQ-TC-1529
#[test]
fn native_objects_2156x() {
    for b in [BOTH, DM, PM] {
        check(Cpu::Adsp2156x, b);
    }
}

// TRLC-LINKS: REQ-TC-1529, REQ-TC-1532
/// A program without native objects does not get the start-up member: no `__sharc_imdw`, and
/// `_start` is crt0's own.
#[test]
fn a_program_without_native_objects_has_no_imdw_start_up() {
    let src = "double a[4] = { 1.5 }; int main(void) { a[1] = a[0] * a[0]; return (int)a[1]; }";
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = Opts {
            cpu,
            double: FloatFormat::F40,
            ..Default::default()
        };
        let asm = sharc_cc::driver::to_asm(src, "p.c", &o).unwrap();
        let obj = sharc_cc::driver::assemble(&asm, "p.c", &o).unwrap();
        let exe = sharc_cc::driver::link(vec![("p.c".into(), obj)], &o)
            .unwrap()
            .exe;
        let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).map(|x| x.value);
        assert_eq!(sym("__sharc_imdw"), None);
        assert_eq!(sym("__sharc_imdw_init"), None);
        assert_eq!(sym("_start"), sym("__sharc_start"));
        assert!(sym("_start").is_some());
    }
}

/// Constants stored to native objects at run time (not static initialisers), and one read
/// back through the store: the conversion of a constant to the native word folds.
const CONSTS: &str = r#"
#include <sharc40.h>
double Q w[4];
double Q one;
volatile double Q v;
double back[1];
int same;
__attribute__((noinline)) static void fill(double Q *p, int n)
{
    for (int i = 0; i < n; i++)
        p[i] = -1.0;
}
int main(void)
{
    fill(w, 2);
    w[2] = 0x1.00000002p+0;
    w[3] = 2.5;
    one = 0x1.fffffffep-3;
    v = -0x1.23456786p+2;
    back[0] = w[3] * 2.0;
    double Q *p = &one;
    *p = 0.75;
    same = *p == 0.75;
    return 0;
}
"#;

/// The words of the native objects of [`CONSTS`]. They are written down here, not taken from
/// the interpreter: it shared the fault the test is for (a constant's low 32 bits only).
const CONST_WORDS: [(&str, &[u64]); 3] = [
    (
        "_w",
        &[
            0xBF_8000_0000,
            0xBF_8000_0000,
            0x3F_8000_0001,
            0x40_2000_0000,
        ],
    ),
    ("_one", &[0x3F_4000_0000]),
    ("_v", &[0xC0_91A2_B3C3]),
];

fn check_constants(cpu: Cpu, q: &'static str) {
    let o = opts(cpu, Build { q, ..BOTH });
    let m = sharc_cc::driver::to_sir(CONSTS, "k.c", &o).unwrap();
    let mut it = sir::Interp::new(&m);
    it.call("_main", &[]).unwrap();
    let (code, _, mut s, exe) = simrun::run_c_program_opts(&[("k.c", CONSTS)], &o).unwrap();
    assert_eq!(code, 0);
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    for (g, want) in CONST_WORDS {
        let n = want.len() as u32;
        let interp = it.read_global40(g, n).unwrap();
        assert_eq!(interp, want, "interpreter: {g}, {q} on {cpu:?}");
        let words = (0..n).map(|k| simrun::read_dm40(&mut s, sym(g) + k).unwrap());
        assert_eq!(words.collect::<Vec<_>>(), want, "{g}, {q} on {cpu:?}");
    }
    let mut word = |n: &str, k| simrun::read_dm32(&mut s, sym(n) + k).unwrap();
    let back = sir::arith::f40_from_words(word("_back", 0), word("_back", 1));
    assert_eq!(back, 0x40_A000_0000, "a value read back, {q} on {cpu:?}");
    assert_eq!(word("_same", 0), 1, "{q} on {cpu:?}");
}

// TRLC-LINKS: REQ-TC-1527
#[test]
fn constants_stored_to_native_objects() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        check_constants(cpu, "DOUBLE_DM");
        check_constants(cpu, "DOUBLE_PM");
    }
}
