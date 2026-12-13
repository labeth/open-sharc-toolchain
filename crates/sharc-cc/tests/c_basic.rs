// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! C programs: frontend + IR optimisation + backend, checked against expected values in
//! the interpreter (unoptimised and optimised IR) and in mirsim.

mod common;
use sir::interp::Val;

fn lower(src: &str, opt: bool) -> sir::Module {
    let tu = cfront::parse(src, "t.c", &cfront::Options::default()).unwrap_or_else(|d| {
        panic!(
            "{}",
            d.iter()
                .map(|x| x.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    let mut m = cfront::lower::lower(&tu).unwrap_or_else(|e| panic!("{}", e));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{}\n{}", e, m));
    if opt {
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap_or_else(|e| panic!("after opt: {}\n{}", e, m));
    }
    m
}

/// A C source under test.
struct Prog<'a>(&'a str);

impl Prog<'_> {
    /// Runs `_f(args)` everywhere (interpreter on unoptimised and optimised IR, mirsim);
    /// all must equal `want` (low word).
    // TRLC-LINKS: REQ-TC-051
    fn check(&self, f: &str, args: &[Val], want: u32) {
        let name = format!("_{}", f);
        for opt in [false, true] {
            let m = lower(self.0, opt);
            let mut it = sir::Interp::new(&m);
            sharc_cc::legalize::host_helpers(&mut it);
            let r = it
                .call(&name, args)
                .unwrap_or_else(|e| panic!("{:?}\n{}", e, m));
            assert_eq!(common::words_of(r).0, want, "interp (opt={})\n{}", opt, m);
            let got = common::Diff(&m).check(&name, args, &[]);
            assert_eq!(got.0, want);
        }
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn loops_and_arrays() {
    let src = r#"
int sum(int n) {
    int a[10];
    for (int i = 0; i < 10; i++) a[i] = i * i;
    int s = 0;
    while (n > 0) { s += a[n % 10]; n--; }
    return s;
}
"#;
    Prog(src).check("sum", &[Val::i32(0)], 0);
    Prog(src).check("sum", &[Val::i32(3)], 14);
    Prog(src).check(
        "sum",
        &[Val::i32(25)],
        (1 + 4 + 9 + 16 + 25 + 36 + 49 + 64 + 81) * 2 + (1 + 4 + 9 + 16 + 25),
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn chars_are_words() {
    let src = r#"
#include <limits.h>
#include <stdint.h>
char msg[] = "hello";
int t(void) {
    int n = 0;
    for (char *p = msg; *p; p++) n++;
    if (sizeof(char) != 1 || sizeof(int) != 1 || sizeof(long long) != 2) return -1;
    if (CHAR_BIT != 32) return -2;
    unsigned char c = 255; c++;
    if (c != 256) return -3;
    int32_t x = INT32_MAX;
    return n + (int)sizeof(msg) * 10 + (x > 0);
}
"#;
    Prog(src).check("t", &[], 5 + 60 + 1);
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn structs_pointers_calls() {
    let src = r#"
struct pt { int x, y; };
struct box { struct pt a, b; unsigned flags : 3, kind : 5; };
static int area(const struct box *b) { return (b->b.x - b->a.x) * (b->b.y - b->a.y); }
struct pt mid(struct box b) { struct pt p = { (b.a.x + b.b.x) / 2, (b.a.y + b.b.y) / 2 }; return p; }
int t(int k) {
    struct box b = { {1, 2}, {11, 22}, 5, 17 };
    b.flags += k;
    struct pt m = mid(b);
    return area(&b) + m.x * 1000 + m.y * 100000 + b.flags * 10000000 + b.kind;
}
"#;
    Prog(src).check(
        "t",
        &[Val::i32(1)],
        (200 + 6 * 1000 + 12 * 100000 + 6 * 10000000 + 17) as u32,
    );
    Prog(src).check(
        "t",
        &[Val::i32(3)],
        (200 + 6 * 1000 + 12 * 100000 + 17) as u32,
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn switch_goto_logic() {
    let src = r#"
int classify(int x) {
    switch (x) {
    case 0: return 100;
    case 1: case 2: x *= 3; break;
    case 7: goto seven;
    default: x = -x;
    }
    return x && (x > 5 || x < -100) ? x : 42;
seven:
    return 777;
}
"#;
    for (x, w) in [
        (0, 100),
        (1, 42),
        (2, 6),
        (7, 777),
        (-200, 200),
        (9, 42),
        (-101, 101),
        (-3, 42),
    ] {
        Prog(src).check("classify", &[Val::i32(x)], w as u32);
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn floats_and_long_long() {
    let src = r#"
float poly(float x) { return ((2.0f * x + 3.0f) * x - 1.0f) / (x + 0.5f); }
long long mul64(long long a, long long b) { return a * b + (a >> 3) - (b / 7); }
unsigned t(int i) {
    float f = poly((float)i);
    long long m = mul64(1000000007LL * i, -12345LL);
    return (unsigned)(int)f ^ (unsigned)m ^ (unsigned)(m >> 32);
}
"#;
    for i in [1, 2, 17, -3] {
        let f = ((2.0f32 * i as f32 + 3.0) * i as f32 - 1.0) / (i as f32 + 0.5);
        let a = 1000000007i64 * i as i64;
        let m = a.wrapping_mul(-12345) + (a >> 3) - (-12345i64 / 7);
        let want = (f as i32 as u32) ^ (m as u32) ^ ((m >> 32) as u32);
        Prog(src).check("t", &[Val::i32(i)], want);
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn fixed_point_types() {
    let src = r#"
#include <stdfix.h>
fract gain(fract x, fract g) { return x * g; }
sat fract boost(sat fract x) { return x + x + x; }
int t(void) {
    fract a = 0.5r, b = 0.25r;
    fract c = gain(a, b);
    sat fract d = boost(0.4r);
    return (c == 0.125r) * 1 + (d == FRACT_MAX) * 2 + ((int)(a * 4) == 0) * 4;
}
"#;
    Prog(src).check("t", &[], 7);
}

/// Pointer-valued stores in counted loops: the immediate post-modify forms (type 4) take only
/// data registers, so an index-register datum keeps `DM(0, Ix)` + MODIFY (PGR 9-17). Every
/// emitted program must assemble.
#[test]
fn pointer_stores_in_loops_assemble() {
    let src = r#"
int a, b;
void f(int **dst, int n) { for (int k = 0; k < n; k++) { *dst = &a; dst++; } }
void g(int **dst, int *const *src, int n) { for (int k = 0; k < n; k++) dst[k] = src[k]; }
int *h(int *const *src, int n) { int *p = 0; for (int k = 0; k < n; k++) { p = *src; src++; } return p; }
float tmp[64];
void t(float **out, unsigned n, unsigned stride) {
    for (unsigned i = 0; i < n; i++) out[i] = &tmp[i * stride];
}
"#;
    let o = sharc_cc::driver::Opts::default();
    let asm = sharc_cc::driver::to_asm(src, "p.c", &o).unwrap();
    sharc_cc::driver::assemble(&asm, "p.c", &o).unwrap_or_else(|e| panic!("{}\n{}", e, asm));
}

/// Wraparound counters (`sir::opt::rem_counters`): `(head + p) % P` with a run-time `P`, and
/// `/`, `%` by constant powers of two (`div_pow2`), against the C semantics (truncating
/// division, `x % 0 == x` as the IR defines it).
const RING_SRC: &str = r#"
int ring(int head, int n, int P) {
    int s = 0;
    for (int p = 0; p < n; p++) s = s * 3 + (head + p) % P;
    return s;
}
unsigned uring(unsigned head, unsigned n, unsigned P) {
    unsigned s = 0;
    for (unsigned p = 0; p < n; p++) s = s * 3u + (head + p) % P;
    return s;
}
int pow2(int x) { return x / 8 + (x % 16) * 100 + x / 1 - x % 2; }
"#;

/// `ring` and `uring` of [`RING_SRC`] on the host: C semantics, with `x % 0 == x` as the IR
/// defines it.
// TRLC-LINKS: REQ-TC-051
fn ring_model(head: i32, n: i32, p: i32) -> (i32, u32) {
    let crem = |x: i32, p: i32| if p == 0 { x } else { x.wrapping_rem(p) };
    let mut s = 0i32;
    let mut us = 0u32;
    for k in 0..n {
        s = s
            .wrapping_mul(3)
            .wrapping_add(crem(head.wrapping_add(k), p));
        let x = (head as u32).wrapping_add(k as u32);
        us = us
            .wrapping_mul(3)
            .wrapping_add(if p == 0 { x } else { x % p as u32 });
    }
    (s, us)
}

/// Wraparound counters (`sir::opt::rem_counters`): `(head + p) % P` with a run-time `P`, and
/// `/`, `%` by constant powers of two (`div_pow2`), against the C semantics (truncating
/// division, `x % 0 == x` as the IR defines it).
// TRLC-LINKS: REQ-TC-051
#[test]
fn ring_indices_and_power_of_two_division() {
    let src = RING_SRC;
    for (head, n, p) in [
        (5, 20, 7),
        (-9, 20, 4),
        (0, 13, 1),
        (3, 9, -3),
        (-2, 6, 0),
        (i32::MAX - 3, 8, 5),
    ] {
        let (s, us) = ring_model(head, n, p);
        Prog(src).check(
            "ring",
            &[Val::i32(head), Val::i32(n), Val::i32(p)],
            s as u32,
        );
        Prog(src).check(
            "uring",
            &[Val::W(head as u32), Val::W(n as u32), Val::W(p as u32)],
            us,
        );
    }
    for x in [0i32, 7, -7, 15, -16, -17, i32::MIN, i32::MAX] {
        let want = (x / 8)
            .wrapping_add((x % 16).wrapping_mul(100))
            .wrapping_add(x)
            .wrapping_sub(x % 2);
        Prog(src).check("pow2", &[Val::i32(x)], want as u32);
    }
}

/// Type punning through locals (unions, pointer casts): promoted to registers with bitcasts
/// (`sir::opt::mem2reg`), same bits as through memory.
// TRLC-LINKS: REQ-TC-051
#[test]
fn type_punning_locals() {
    let src = r#"
union fb { float f; unsigned u; int i; };
unsigned bits(float x) { union fb v; v.f = x; v.u ^= 0x80000000u; return v.u + (unsigned)v.i; }
float neg(float x) { unsigned u = *(unsigned *)&x; u ^= 0x80000000u; return *(float *)&u; }
unsigned t(void) {
    union fb a; a.u = 0x3F800000u;
    float y = neg(a.f * 2.0f);
    return bits(y) ^ (*(unsigned *)&y);
}
"#;
    let b = |x: f32| {
        let u = x.to_bits() ^ 0x8000_0000;
        u.wrapping_add(u)
    };
    Prog(src).check("bits", &[Val::W(1.5f32.to_bits())], b(1.5));
    Prog(src).check("neg", &[Val::W(2.5f32.to_bits())], (-2.5f32).to_bits());
    Prog(src).check("t", &[], b(-2.0) ^ (-2.0f32).to_bits());
}
