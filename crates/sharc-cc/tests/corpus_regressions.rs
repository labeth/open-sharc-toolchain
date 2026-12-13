// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Regressions found by compiling C test corpora and libraries and comparing with x86
//! (bug hunt B). Each program is minimised and written for this repository; it runs from
//! reset in the simulator and returns 0 when the compiled code is right.

mod simrun;

/// Runs `files` at `-O2` and `-Os` and expects `main` to return 0.
fn returns_zero(files: &[(&str, &str)]) {
    for os in [false, true] {
        let o = sharc_cc::driver::Opts {
            opt_size: os,
            ..Default::default()
        };
        let (code, _, _, _) = simrun::run_c_program_opts(files, &o).unwrap();
        assert_eq!(code, 0, "opt_size {}", os);
    }
}

/// `long long` bit-fields (at most 32 bits wide, docs/abi.md): reads widen the 32-bit field
/// value to 64 bits and stores reduce the 64-bit value modulo 2^32, instead of failing the IR
/// verifier with a bitcast between 64- and 32-bit types.
// TRLC-LINKS: REQ-TC-051, REQ-TC-070
#[test]
fn long_long_bit_fields() {
    let src = r#"
struct s { unsigned long long a : 8, b : 32; long long c : 12; };
struct s g = { 200, 0x89abcdefu, -5 };
static struct s pass(struct s x) { x.b = 0xcdef1234u; x.c -= 2000; return x; }
int main(void) {
    struct s l = g;
    l.a += 60;                            /* 260 wraps to 4 in 8 bits */
    unsigned long long big = 0x123456789ull;
    l.b = big;                            /* keeps the low 32 bits */
    if (l.a != 4 || l.b != 0x23456789u || l.c != -5)
        return 1;
    long long w = l.c;                    /* sign-extended to 64 bits */
    if (w != -5 || (unsigned long long)w >> 32 != 0xffffffffu)
        return 2;
    struct s r = pass(g);
    if (r.a != 200 || r.b != 0xcdef1234u || r.c != -2005)
        return 3;
    return 0;
}
"#;
    returns_zero(&[("bf.c", src)]);
}

/// A scalar member of a structure returned by a call (`f().x`, not an lvalue) is read from
/// the returned temporary instead of being rejected as "expected a scalar value".
// TRLC-LINKS: REQ-TC-051, REQ-TC-070
#[test]
fn member_of_returned_structure() {
    let src = r#"
typedef struct { int hours, day; unsigned flag : 3; float f; } T;
static T make(int h) { T t = { h, h + 1, 5, 0.5f }; return t; }
int main(void) {
    if (make(1).hours != 1 || make(1).day != 2 || make(7).flag != 5)
        return 1;
    float x = make(2).f * 4.0f;
    return x != 2.0f;
}
"#;
    returns_zero(&[("member.c", src)]);
}

/// `va_arg` of a structure type reads the address of the caller's copy, as the ABI passes
/// structures (docs/abi.md), and advances by one word.
// TRLC-LINKS: REQ-TC-051, REQ-TC-070
#[test]
fn va_arg_of_structure() {
    let src = r#"
#include <stdarg.h>
typedef struct { int a, b, c; } T;
static int sum(int n, ...) {
    va_list ap;
    va_start(ap, n);
    int s = 0;
    for (int i = 0; i < n; i++) {
        T t = va_arg(ap, T);
        int w = va_arg(ap, int);
        s += (t.a + t.b + t.c) * w;
    }
    va_end(ap);
    return s;
}
int main(void) {
    T x = { 1, 2, 3 }, y = { 10, 20, 30 };
    return sum(2, x, 2, y, 3) - (6 * 2 + 60 * 3);
}
"#;
    returns_zero(&[("va.c", src)]);
}

/// `va_start` inside a loop at `-O2`: the `va_list` address made from I6 used to be given a
/// DAG2 register, and the move between DAGs copied I6, which the ABI check rejects as an
/// "unsupported" compile failure.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn va_start_in_a_loop() {
    let src = r#"
#include <stdarg.h>
static int count(int first, ...) {
    va_list ap;
    int n = 0;
    for (int pass = 0; pass < 2; pass++) {
        va_start(ap, first);
        for (;;) {
            const int *p = va_arg(ap, const int *);
            if (!p)
                break;
            n += *p;
        }
        va_end(ap);
    }
    return n;
}
int main(void) {
    static const int a = 1, b = 20, c = 300;
    return count(0, &a, &b, &c, (const int *)0) - 642;
}
"#;
    returns_zero(&[("valoop.c", src)]);
}

/// Zero-initialising, copying and passing a large structure use a loop: a straight line of
/// one access per word grew the code and the compile time with the object (GCC's C torture
/// test pr28982b, 64K words, compiled for minutes). The results stay right.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn large_structure_zero_and_copy() {
    let src = r#"
struct big { int i[1000]; };
static int sum(struct big b) { int s = 0; for (int k = 0; k < 1000; k++) s += b.i[k] * (k + 1); return s; }
int main(void) {
    struct big a = {}, c;
    for (int k = 0; k < 1000; k += 7) a.i[k] = k;
    c = a;
    struct big z = { .i[999] = 5 };
    return sum(c) - sum(a) + z.i[0] + z.i[998] + z.i[999] - 5 + (sum(a) != 47333286);
}
"#;
    returns_zero(&[("big.c", src)]);
    let o = sharc_cc::driver::Opts::default();
    let huge = "struct h { int i[65536]; };\nint use(struct h *p);\n\
                int f(void) { struct h x = {}; return use(&x); }\n";
    let asm = sharc_cc::driver::to_asm(huge, "huge.c", &o).unwrap();
    assert!(asm.lines().count() < 200, "{} lines", asm.lines().count());
}

/// A program that declares library functions itself after <math.h> (as Faust's C output and
/// Soundpipe's zitarev do: `float sqrtf(float);`) declares the builtin the header's macro names;
/// calls still use the builtin instead of an undefined `___builtin_sqrtf`.
// TRLC-LINKS: REQ-TC-051, REQ-TC-070
#[test]
fn declared_library_function_behind_a_builtin_macro() {
    let src = r#"
#include <math.h>
float sqrtf(float dummy0);
float fabsf(float dummy0);
int main(void) {
    volatile float x = 2.25f;
    return !(sqrtf(x) == 1.5f && fabsf(-x) == 2.25f);
}
"#;
    returns_zero(&[("decl.c", src)]);
}
