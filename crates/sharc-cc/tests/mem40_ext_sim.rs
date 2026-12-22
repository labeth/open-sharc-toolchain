// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! 40-bit floating-point values in external memory (docs/abi.md, "Alignment and the long-word
//! move"): the long-word move of PX does not apply to external memory (ADSP-214xx Hardware
//! Reference 4-170), so an object in a `.ext` section, an object another unit defines and
//! the target of a pointer parameter move through the halves of PX. One program keeps
//! `double` arrays in internal and in external memory, in two translation units, and passes
//! pointers into both to the same functions; it runs on the `sharc` simulator for both
//! processors (whose ADSP-2146x halts on a long-word access to external memory) and leaves
//! the words the SIR interpreter leaves. The listings have no `(LW)` where the address may be
//! external, and the linker refuses a long-word object that a memory description puts in
//! external memory.

mod simrun;

use sharc_cc::driver::{self, FloatFormat, Opts};
use sharc_isa::target::Cpu;

/// The objects of the second unit: one in internal memory, one in external memory.
const DEFS: &str = r#"
double xi[8] = { 0x1.00000002p+0, -0x1.8p+1, 0x1.55555556p-2, 0x1.4p+1,
                 0x1.99999998p-4, -0x1.dp+2, 0x1.23456788p+3, 0x1p-3 };
__attribute__((section(".ext"))) double xe[8];
"#;

/// The first unit. `ea`, `eb` and `es` are in external memory, `xe` too but only the other
/// unit says so; `ia`, `ib`, `out` and `xi` are internal.
const PROG: &str = r#"
extern double xi[8], xe[8];
struct rec { int tag; double v[3]; };
__attribute__((section(".ext"))) double ea[8];
__attribute__((section(".ext"))) double eb[8];
__attribute__((section(".ext"))) struct rec es;
double ia[8] = { 0x1.8p+0, 0x1.00000002p+0, -0x1.4p+2, 0x1.55555556p-2,
                 0x1.2a05f2p+13, 0x1.81ccp+3, -0x1.fffffffep+6, 0x1.99999998p-4 };
double ib[8];
double out[16];
volatile int n = 8;

__attribute__((noinline)) double dot_p(const double *a, const double *b, int n)
{
    double s = 0;
    for (int i = 0; i < n; i++)
        s += a[i] * b[i];
    return s;
}
__attribute__((noinline)) void axpy_p(double *restrict y, const double *restrict x, double k, int n)
{
    for (int i = 0; i < n; i++)
        y[i] = y[i] + k * x[i];
}
__attribute__((noinline)) void put_p(double *p, double v)
{
    *p = v;
}
/* Only objects that are, or may be, in external memory. */
__attribute__((noinline)) double sum_ext(int n)
{
    double s = 0;
    for (int i = 0; i < n; i++) {
        eb[i] = ea[i] * xe[i] + xi[i];
        s += eb[i];
    }
    es.v[1] = s;
    es.tag = n;
    return s + es.v[1];
}
/* Only objects of this unit in internal memory. */
__attribute__((noinline)) double sum_int(int n)
{
    double s = 0;
    for (int i = 0; i < n; i++) {
        ib[i] = ia[i] * ia[n - 1 - i];
        s += ib[i];
    }
    return s;
}
/* A pointer that is one of two internal objects, and one that may be external. */
__attribute__((noinline)) double pick_int(int c, int i)
{
    const double *p = c ? ia : ib;
    return p[i];
}
__attribute__((noinline)) double pick_any(int c, int i)
{
    const double *p = c ? ia : ea;
    return p[i];
}
int main(void)
{
    int k = n;
    for (int i = 0; i < k; i++) {
        ea[i] = ia[i] * 0x1.00000002p+0 - xi[i];
        xe[i] = xi[k - 1 - i] * 0x1.8p-1;
    }
    out[0] = sum_int(k);
    out[1] = sum_ext(k);
    out[2] = dot_p(ia, ea, k);
    out[3] = dot_p(ea, xe, k);
    out[4] = dot_p(xi, ib, k);
    out[5] = dot_p(eb + 1, ia + 1, k - 1);
    axpy_p(eb, ia, 0x1.8p+0, k);
    axpy_p(ib, ea, -0x1.4p+0, k);
    axpy_p(es.v, xe, 0x1.00000002p+1, 3);
    axpy_p(xe, eb, 0x1p-1, k);
    put_p(&es.v[2], out[3]);
    put_p(&out[6], es.v[1]);
    put_p(&ea[7], out[5]);
    out[7] = dot_p(xe, eb, k) + es.v[0] + es.v[2] + ea[7];
    out[7] += pick_int(k & 1, 2) + pick_int(k & 8, 3) + pick_any(k & 1, 4) + pick_any(k & 8, 5);
    for (int i = 0; i < k; i++)
        out[8 + i] = ib[i] + eb[i] * xe[i];
    return 0;
}
"#;

/// The objects compared, with their sizes in words.
const GLOBALS: &[(&str, u32)] = &[
    ("out", 32),
    ("ib", 16),
    ("ea", 16),
    ("eb", 16),
    ("xe", 16),
    ("es", 8),
];

fn opts(cpu: Cpu) -> Opts {
    Opts {
        cpu,
        double: FloatFormat::F40,
        ..Default::default()
    }
}

/// The interpreter's words of every object of [`GLOBALS`] after `main`, both units as one.
fn reference(o: &Opts) -> Vec<Vec<u32>> {
    let m = driver::to_sir(&format!("{PROG}{DEFS}"), "m.c", o).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.call("_main", &[]).unwrap();
    GLOBALS
        .iter()
        .map(|(g, n)| it.read_global(&format!("_{g}"), *n).unwrap())
        .collect()
}

/// The listing of function `name` in `asm`.
fn function<'a>(asm: &'a str, name: &str) -> &'a str {
    let from = asm
        .find(&format!("\n{name}:"))
        .unwrap_or_else(|| panic!("no {name}"));
    let len = asm[from..].find(&format!(".size {name},")).unwrap();
    &asm[from..from + len]
}

/// Runs the program on the simulator for `cpu`, compares every object with the
/// interpreter's, and checks where the listing has long-word moves.
fn check(cpu: Cpu) {
    let o = opts(cpu);
    let want = reference(&o);
    let units = [("m.c", PROG), ("x.c", DEFS)];
    let (code, cycles, mut s, exe) = simrun::run_c_program_opts(&units, &o).unwrap();
    assert_eq!(code, 0);
    eprintln!("{cpu:?}: {cycles} cycles");
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    for ((g, n), w) in GLOBALS.iter().zip(&want) {
        let a = sym(&format!("_{g}"));
        let got: Vec<u32> = (0..*n)
            .map(|k| simrun::read_dm32(&mut s, a + k).unwrap())
            .collect();
        assert_eq!(&got, w, "{g} on {cpu:?}");
    }
    // Something was computed, and the external objects are where the test means them.
    assert!(want[0].iter().filter(|w| **w != 0).count() > 16);
    let internal = sym("_ia");
    for g in ["_ea", "_eb", "_es", "_xe"] {
        assert!(sym(g) >= 0x20_0000 && sym(g) > internal, "{g} on {cpu:?}");
    }
    let asm = driver::to_asm(PROG, "m.c", &o).unwrap();
    // A pointer parameter, an object in .ext, an object of another unit and a pointer that
    // may be one of them: the halves.
    for f in ["_dot_p", "_axpy_p", "_put_p", "_sum_ext", "_pick_any"] {
        let text = function(&asm, f);
        assert!(!text.contains("(LW)"), "{f} on {cpu:?}:\n{text}");
        assert!(
            text.contains("PX1") && text.contains("PX2"),
            "{f} on {cpu:?}"
        );
    }
    // Objects of this unit in internal memory: the long word.
    for f in ["_sum_int", "_pick_int"] {
        assert!(function(&asm, f).contains("(LW)"), "{f} on {cpu:?}");
    }
    // The linker is told which objects those are: no external one, no other unit's.
    let listed = asm.split_once(".section .sharc.lw").unwrap().1;
    assert!(listed.contains(".word _ia;") && listed.contains(".word _ib;"));
    for g in ["_ea", "_eb", "_es", "_xe", "_xi"] {
        assert!(!listed.contains(&format!(".word {g};")), "{g} on {cpu:?}");
    }
}

// TRLC-LINKS: REQ-TC-1533, REQ-TC-1524, REQ-TC-1525
#[test]
fn external_objects_move_through_the_halves_2146x() {
    check(Cpu::Adsp2146x);
}

// TRLC-LINKS: REQ-TC-1533, REQ-TC-1524, REQ-TC-1525
#[test]
fn external_objects_move_through_the_halves_2156x() {
    check(Cpu::Adsp2156x);
}

// TRLC-LINKS: REQ-TC-1533
/// A memory description that puts `.data` and `.bss` in external memory: the link fails and
/// names the object and the memory.
#[test]
fn the_linker_refuses_a_long_word_object_in_external_memory() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = opts(cpu);
        let text = driver::default_mem(cpu);
        let line = text
            .lines()
            .find(|l| l.starts_with("place .data "))
            .unwrap();
        let moved = text.replace(
            line,
            "place .data .data.* .rodata .rodata.* .bss .bss.* EXT",
        );
        assert_ne!(moved, text);
        let dir = std::env::temp_dir().join(format!("mem40-ext-{}-{cpu:?}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("ext.mem");
        std::fs::write(&file, moved).unwrap();
        let o2 = Opts {
            memfile: Some(file.to_str().unwrap().to_string()),
            ..o.clone()
        };
        let objs = |o: &Opts| {
            [("m.c", PROG), ("x.c", DEFS)]
                .map(|(n, src)| {
                    let asm = driver::to_asm(src, n, o).unwrap();
                    (n.to_string(), driver::assemble(&asm, n, o).unwrap())
                })
                .to_vec()
        };
        assert!(driver::link(objs(&o), &o).is_ok());
        let e = driver::link(objs(&o2), &o2).err().unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(
            e.contains("long-word") && e.contains("external memory") && e.contains("_i"),
            "{cpu:?}: {e}"
        );
    }
}
