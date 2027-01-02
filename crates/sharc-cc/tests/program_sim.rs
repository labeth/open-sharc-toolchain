// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Whole C programs linked with crt0 and libsharc-rt, run from reset in the simulator.

mod simrun;

use sharc_cc::driver::{FloatFormat, Opts};

// TRLC-LINKS: REQ-TC-060, REQ-TC-070, REQ-TC-226
#[test]
fn hello_program_runs_from_reset() {
    let main_c = r#"
#include <stdint.h>
int counter;                 /* .bss: cleared by crt0 */
int table[5] = {5, 4, 3, 2, 1};
extern int scale(int x, int d);
static unsigned fib(unsigned n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }
int main(void) {
    int s = 0;
    for (int i = 0; i < 5; i++) s += scale(table[i], 3);
    counter += 7;
    long long big = (long long)s * 1000000007LL;
    return (int)(big % 1000) + counter + (int)fib(15) * 1000;
}
"#;
    let lib_c = r#"
int scale(int x, int d) { return x * 100 / d - x % d; }
"#;
    let (code, steps, _, _) =
        simrun::run_c_program(&[("main.c", main_c), ("lib.c", lib_c)]).unwrap();
    let s: i64 = [5, 4, 3, 2, 1].iter().map(|x| x * 100 / 3 - x % 3).sum();
    let want = ((s * 1000000007) % 1000) as i32 + 7 + 610 * 1000;
    assert_eq!(code as i32, want, "after {} steps", steps);
}

/// `-g`: statements carry `.loc` lines and the object gets a DWARF line table; the code
/// computes the same result.
// TRLC-LINKS: REQ-TC-052
#[test]
fn line_info_with_g() {
    let src = "int f(int n) {\n    int s = 0;\n    for (int i = 0; i < n; i++)\n        s += i * i;\n    return s;\n}\nint main(void) { return f(10); }\n";
    let o = Opts {
        debug: true,
        ..Default::default()
    };
    let asm = sharc_cc::driver::to_asm(src, "g.c", &o).unwrap();
    assert!(
        asm.contains(".file 1 \"g.c\"") && asm.contains(".loc 1 4 9"),
        "{}",
        asm
    );
    let obj = sharc_cc::driver::assemble(&asm, "g.s", &o).unwrap();
    assert!(
        obj.sections.iter().any(|s| s.name == ".debug_line"),
        "no .debug_line"
    );
    let (code, _, _, _) = simrun::run_c_program(&[("g.c", src)]).unwrap();
    assert_eq!(code, 285);
}

/// An interrupt taken while MODE1.PEYEN (SIMD) is set: the dispatcher must run the handler
/// in SISD mode (PGR 3-41: in SIMD every register move also moves the PEy complement, so a
/// push would also write the adjacent word) and restore SIMD on return.
// TRLC-LINKS: REQ-TC-060, REQ-TC-070
#[test]
fn interrupt_inside_simd_code() {
    let src = r#"
#include <sharc.h>
volatile int hits;
volatile int mode_in_handler;
static void h(void) {
    hits++;
    mode_in_handler = (int)__builtin_sysreg_read(SYSREG_MODE1);
}
int main(void) {
    volatile int guard[8];
    for (int i = 0; i < 8; i++) guard[i] = 100 + i;
    sharc_install_isr(38, h);                       /* SFT0I, IRPTL bit 28 (PGR B-4) */
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 28);
    asm("BIT SET MODE1 0x200000; NOP; BIT SET IRPTL 0x10000000; NOP; NOP; NOP; NOP; BIT CLR MODE1 0x200000; NOP");
    int bad = 0;
    for (int i = 0; i < 8; i++) bad += guard[i] != 100 + i;
    return hits * 1000 + bad * 10 + ((mode_in_handler >> 21) & 1);
}
"#;
    let (code, _, _, _) = simrun::run_c_program(&[("simd_irq.c", src)]).unwrap();
    assert_eq!(
        code, 1000,
        "hits*1000 + corrupted words*10 + PEYEN seen in handler"
    );
}

/// Calls through a declaration without a prototype (`int f();`, or an implicit declaration)
/// pass the promoted arguments as a prototyped call would (C11 6.5.2.2p6). They used to stop
/// the compiler (`call @_f with 2 arguments`: the extern had no parameters). Found by
/// sharc-faust difftest: Faust's C output calls `max`/`min` that an architecture file
/// defines.
// TRLC-LINKS: REQ-TC-060, REQ-TC-070
#[test]
fn unprototyped_calls_pass_their_arguments() {
    let main_c = r#"
int f();
int fl();
int main(void) { return f(3, 4) + h(5) + fl(2.5f); }
"#;
    let lib_c = r#"
int f(int a, int b) { return a * 10 + b; }
int h(int x) { return x * 100; }
int fl(float x) { return (int)(x * 4.0f); }
"#;
    let (code, _, _, _) = simrun::run_c_program(&[("main.c", main_c), ("lib.c", lib_c)]).unwrap();
    assert_eq!(code, 34 + 500 + 10);
}

/// Old-style functions, called before and after their definitions and from another file.
const OLD_STYLE: &str = r#"
int id();
int mixed();
int big();
int truth();
double half(double);
struct pair { int a, b; } swap();
int before(void) {
    return id(7) + mixed((char)3, (short)-4, 2.5f) + big(6) + truth(4);
}
int id(a) int a; { return a; }
int mixed(c, s, x) char c; short s; float x; { return c * 100 + s * 10 + (int)(x * 4.0f); }
int big(u) unsigned u; { return u - 7 > 5; }
int truth(b) _Bool b; { return b; }
double half(x) float x; { return x / 2; }
struct pair swap(p, x) struct pair p; float x; {
    struct pair q = {p.b, p.a + (int)x};
    return q;
}
int id();
int after(void) {
    struct pair p = {1, 2};
    p = swap(p, 8.5f);
    return id(8) + mixed((char)3, (short)-4, 2.5f) + big(9) + truth(-2)
        + (int)half(6.0f) + p.a * 10 + p.b;
}
"#;

/// A definition with a parameter list but no prototype completes `int f();`, and its
/// parameters arrive in the promoted types, whatever the format of `double` (C11 6.2.7p3,
/// 6.5.2.2p6, 6.7.6.3p15, 6.9.1p10).
// TRLC-LINKS: REQ-TC-051, REQ-TC-060, REQ-TC-070
#[test]
fn old_style_definitions_take_promoted_arguments() {
    let main_c = r#"
int before(void), after(void), mixed();
int main(void) {
    return before() * 1000000 + after() * 1000 + mixed((char)3, (short)-4, 2.5f);
}
"#;
    let mixed = 300 - 40 + 10;
    let before = 7 + mixed + 1 + 1;
    let after = 8 + mixed + 1 + 3 + 29;
    for double in [FloatFormat::F32, FloatFormat::F40, FloatFormat::F64] {
        for no_opt in [false, true] {
            let o = Opts {
                double,
                no_opt,
                ..Default::default()
            };
            let files = [("main.c", main_c), ("old.c", OLD_STYLE)];
            let (code, _, _, _) = simrun::run_c_program_opts(&files, &o).unwrap();
            let want = before * 1_000_000 + after * 1000 + mixed;
            assert_eq!(code, want, "{double:?}, no_opt {no_opt}");
        }
    }
}

/// `__attribute__((section(".ext")))` places an object in that output section, here DDR2 (the
/// 21469 map's `.ext`), for data larger than internal memory. The attribute used to be
/// accepted and ignored, so such an object overflowed the internal DATA region. Found by
/// sharc-faust difftest on Faust reverbs, whose delay lines exceed internal memory.
// TRLC-LINKS: REQ-TC-060, REQ-TC-070
#[test]
fn section_attribute_places_data() {
    let src = r#"
float big[70000] __attribute__((section(".ext")));
__attribute__((section(".ext"))) static int tab[3] = {1, 2, 3};
int small;
int main(void) {
    for (int i = 0; i < 70000; i++)
        big[i] = (float)i;
    small = tab[2];
    return (int)big[69999] - (int)big[1000] + tab[0] + small;
}
"#;
    let (code, _, _, exe) = simrun::run_c_program(&[("main.c", src)]).unwrap();
    assert_eq!(code, 69999 - 1000 + 1 + 3);
    let addr = |n: &str| {
        exe.symbols
            .iter()
            .find(|s| s.name == n || s.name.starts_with(&format!("{}.", n)))
            .map(|s| s.value)
            .unwrap()
    };
    assert!(addr("_big") >= 0x200000, "big at {:#x}", addr("_big"));
    assert!(addr("_tab") >= 0x200000, "tab at {:#x}", addr("_tab"));
    assert!(addr("_small") < 0x200000, "small at {:#x}", addr("_small"));
}

/// `__attribute__((section(".exttext")))` on a function places its code in DDR2 (the 21469
/// map's external code region), for programs larger than internal memory; it runs from there
/// and calls back into internal code. Found by sharc-faust difftest: larger Faust
/// programs (fdnRev) exceed the internal CODE region.
// TRLC-LINKS: REQ-TC-060, REQ-TC-070
#[test]
fn section_attribute_places_code() {
    let src = r#"
static int twice(int x) { return 2 * x; }
__attribute__((section(".exttext"))) __attribute__((noinline)) int far_sum(int n)
{
    int s = 0;
    for (int i = 0; i < n; i++)
        s += twice(i);
    return s;
}
int main(void) { return far_sum(10) + 1; }
"#;
    let (code, _, _, exe) = simrun::run_c_program(&[("main.c", src)]).unwrap();
    assert_eq!(code, 91);
    let addr = |n: &str| exe.symbols.iter().find(|s| s.name == n).unwrap().value;
    assert!(
        addr("_far_sum") >= 0x200000,
        "far_sum at {:#x}",
        addr("_far_sum")
    );
    assert!(addr("_main") < 0x200000, "main at {:#x}", addr("_main"));
}

/// The C of [`simd_trial_that_cannot_allocate_is_rejected`].
const MIX5: &str = r#"
void mix(const float *c, float **in, float **out, int count)
{
    float *o0 = out[0], *o1 = out[1], *o2 = out[2], *o3 = out[3], *o4 = out[4];
    float *i0 = in[0], *i1 = in[1], *i2 = in[2], *i3 = in[3], *i4 = in[4];
    float g00 = c[0], g01 = c[1], g02 = c[2], g03 = c[3], g04 = c[4];
    float g10 = c[5], g11 = c[6], g12 = c[7], g13 = c[8], g14 = c[9];
    float g20 = c[10], g21 = c[11], g22 = c[12], g23 = c[13], g24 = c[14];
    float g30 = c[15], g31 = c[16], g32 = c[17], g33 = c[18], g34 = c[19];
    float g40 = c[20], g41 = c[21], g42 = c[22], g43 = c[23], g44 = c[24];
    for (int i = 0; i < count; i++) {
        float x0 = i0[i], x1 = i1[i], x2 = i2[i], x3 = i3[i], x4 = i4[i];
        o0[i] = g00 * x0 + g01 * x1 + g02 * x2 + g03 * x3 + g04 * x4;
        o1[i] = g10 * x0 + g11 * x1 + g12 * x2 + g13 * x3 + g14 * x4;
        o2[i] = g20 * x0 + g21 * x1 + g22 * x2 + g23 * x3 + g24 * x4;
        o3[i] = g30 * x0 + g31 * x1 + g32 * x2 + g33 * x3 + g34 * x4;
        o4[i] = g40 * x0 + g41 * x1 + g42 * x2 + g43 * x3 + g44 * x4;
    }
}
float c[25], ib[5][16], ob[5][16];
int main(void)
{
    float *in[5], *out[5];
    for (int k = 0; k < 25; k++)
        c[k] = (float)(k % 7 - 3);
    for (int j = 0; j < 5; j++) {
        in[j] = ib[j];
        out[j] = ob[j];
        for (int i = 0; i < 16; i++)
            ib[j][i] = (float)((i * 3 + j * 5) % 11 - 5);
    }
    mix(c, in, out, 16);
    unsigned s = 0;
    for (int j = 0; j < 5; j++)
        for (int i = 0; i < 16; i++)
            s = s * 3u + (unsigned)(int)ob[j][i];
    return (int)(s & 0x7fffu);
}
"#;

/// What [`MIX5`]'s main returns: its checksum of the mix, in exact integer arithmetic.
fn mix5_checksum() -> u32 {
    // Output j at frame i: sum over k of gain c[5j+k] times input k at frame i.
    let out = |j: i32, i: i32| -> i32 {
        (0..5)
            .map(|k| ((j * 5 + k) % 7 - 3) * ((i * 3 + k * 5) % 11 - 5))
            .sum()
    };
    let s = (0..80).fold(0i32, |s, n| {
        s.wrapping_mul(3).wrapping_add(out(n / 16, n % 16))
    });
    (s & 0x7fff) as u32
}

/// A 5x5 mixing matrix (25 loop-invariant gains, five input and five output streams):
/// allocating its SIMD form never converged (every round spilled the reloads the last round
/// put into the SIMD region), and that stopped the whole function (`register allocation did
/// not converge`) instead of only rejecting the SIMD trial. Found by
/// sharc-faust difftest on Faust's misc/matrix.dsp (8x8); main fails the same way.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn simd_trial_that_cannot_allocate_is_rejected() {
    let (code, _, _, _) = simrun::run_c_program(&[("main.c", MIX5)]).unwrap();
    assert_eq!(code, mix5_checksum());
}

/// Sections of any name, as GCC takes them: a function in `mycode` or `seg_pmco` (names the
/// assembler takes for data), data in `mydata`/`myconst`, names with `-` and `$`
/// (`.data.my-buf`, `.text.hot-path`). The compiler gives the assembler the section's kind
/// (flags "ax" or "aw") when the name alone would give the other one, and quotes names that
/// are not one assembler name; the 21469 map's `orphan` rules put code with `.text` and data
/// with `.data`. Functions in `mycode` used to fail to assemble ("instruction in a non-code
/// section"). The kernel's results equal the x86 build's.
// TRLC-LINKS: REQ-TC-052, REQ-TC-020, REQ-TC-071
#[test]
fn section_attribute_any_name() {
    let src = r#"
unsigned out[10];
int zbuf[4] __attribute__((section("mydata")));
int ibuf[2] __attribute__((section("mydata"))) = {7, 9};
const int cbuf[2] __attribute__((section("myconst"))) = {3, 4};
int a __attribute__((section(".data.my-buf"))) = 1;
int b __attribute__((section(".ext$x"))) = 2;
int t __attribute__((section(".text.tab"))) = 5;
__attribute__((section("mycode"))) __attribute__((noinline)) int addk(int x, int k) { return x + k; }
__attribute__((section("seg_pmco"))) __attribute__((noinline)) int mul(int x, int k) { return x * k; }
__attribute__((section(".text.hot-path"))) __attribute__((noinline)) int f(void) { return a + b + t; }
void bench_init(void) {}
void bench_run(void) {
    for (int i = 0; i < 4; i++) out[i] = zbuf[i];
    out[4] = ibuf[0]; out[5] = ibuf[1];
    out[6] = addk(cbuf[0], cbuf[1]);
    zbuf[1] = 5; out[7] = zbuf[1];
    out[8] = mul(f(), 3);
    out[9] = addk(mul(2, 3), 1);
}
"#;
    let host = sharc_bench::host::run(src, "sec.c", 10).unwrap();
    for o in [
        Opts::default(),
        sharc_cc::driver::parse_args(&["-mcpu=adsp-2156x".to_string()]).unwrap(),
    ] {
        let sim = sharc_bench::sim::run((src, "sec.c"), (10, 0), &o).unwrap();
        assert_eq!(sim.out, host);
    }
    assert_eq!(host, [0, 0, 0, 0, 7, 9, 7, 5, 24, 7]);
    // Where the 21469 map puts them: code in internal CODE, data in internal DATA.
    let main = "int main(void) { return 0; }\n";
    let exe =
        sharc_bench::sim::build(&[("sec.c", src), ("main.c", main)], &Default::default()).unwrap();
    let sec = |n: &str| {
        let s = &exe.sections[exe.section_index(n).unwrap_or_else(|| panic!("no {n}"))];
        (s.addr, s.flags.exec)
    };
    for n in ["mycode", "seg_pmco", ".text.hot-path"] {
        let (a, x) = sec(n);
        assert!(x && (0x8C100..0x94000).contains(&a), "{n} at {a:#x}");
    }
    for n in ["mydata", "myconst", ".data.my-buf"] {
        let (a, x) = sec(n);
        assert!(!x && (0xB2000..0xBE000).contains(&a), "{n} at {a:#x}");
    }
    // Data in a section named like code: data (not executable), placed by its name's rule.
    assert!(!sec(".text.tab").1);
}

/// One section cannot hold a function and an object (GCC: "section type conflict"); the
/// compiler says so instead of the assembler failing on it.
// TRLC-LINKS: REQ-TC-052, REQ-TC-227
#[test]
fn section_type_conflict_is_an_error() {
    let src = "int d __attribute__((section(\"mix\"))) = 1;\n\
               __attribute__((section(\"mix\"))) int g(void) { return d; }\n";
    let e = sharc_cc::driver::to_asm(src, "mix.c", &Default::default()).unwrap_err();
    assert!(e.contains("section type conflict"), "{e}");
    assert!(e.contains("'g'") && e.contains("'d'"), "{e}");
}

/// `--emit-sir` output of a program with section names holding `-` parses back into the same
/// module (the names print quoted).
// TRLC-LINKS: REQ-TC-050, REQ-TC-052, REQ-TC-226
#[test]
fn emit_sir_round_trips_section_names() {
    let src = "int a __attribute__((section(\".data.my-buf\"))) = 1;\n\
               int b __attribute__((section(\".ext$x\"))) = 2;\n\
               __attribute__((section(\".text.hot-path\"))) int f(void) { return a + b; }\n";
    let m = sharc_cc::driver::to_sir(src, "secname.c", &Default::default()).unwrap();
    let text = m.to_string();
    assert!(text.contains("section \".data.my-buf\""), "{text}");
    let back = sir::parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    assert_eq!(back.to_string(), text);
    assert_eq!(
        back.funcs[0].attrs.section.as_deref(),
        Some(".text.hot-path")
    );
}

/// A function `start` is not the program's entry `_start`, called or through a pointer.
// TRLC-LINKS: REQ-TC-051, REQ-TC-052
#[test]
fn a_function_may_be_called_start() {
    let unit = "int start(int x) { return x + 1; }\n";
    let main = "int start(int);\nint (*volatile f)(int) = start;\n\
                int main(void) { return start(40) + f(1); }\n";
    for family in ["adsp-2146x", "adsp-2137x", "adsp-21489", "adsp-2156x"] {
        let args = [format!("-mcpu={family}"), "-Os".into()];
        let opts = sharc_cc::driver::parse_args(&args).unwrap();
        let sources = [("unit.c", unit), ("main.c", main)];
        let (status, ..) = sharc_bench::simrun::run_c_program_opts(&sources, &opts).unwrap();
        assert_eq!(status, 43, "{family}");
    }
}
