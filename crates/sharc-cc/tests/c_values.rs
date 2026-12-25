// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! C programs whose value the standard fixes: initialisers (C11 6.7.9) and fixed-point
//! arithmetic (ISO/IEC TR 18037, 4.1). Each expected value is worked out from the paragraph
//! named beside it. The programs run in the interpreter, before and after optimisation, and as
//! compiled code.

mod common;
use sir::interp::Val;

fn lower(src: &str, opt: bool) -> sir::Module {
    let tu = cfront::parse(src, "v.c", &cfront::Options::default())
        .unwrap_or_else(|d| panic!("{}\n{src}", d[0]));
    let mut m = cfront::lower::lower(&tu).unwrap_or_else(|e| panic!("{e}\n{src}"));
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e}\n{m}"));
    if opt {
        sir::opt::optimize(&mut m);
        sir::verify_module(&m).unwrap_or_else(|e| panic!("after opt: {e}\n{m}"));
    }
    m
}

/// `int t(void)` of `src` in the interpreter and as compiled code, not optimised and optimised.
fn values(src: &str) -> [u32; 4] {
    let mut out = [0; 4];
    for (k, opt) in [false, true].into_iter().enumerate() {
        let m = lower(src, opt);
        let mut it = sir::Interp::new(&m);
        sharc_cc::legalize::host_helpers(&mut it);
        let r = it.call("_t", &[] as &[Val]);
        out[2 * k] = common::words_of(r.unwrap_or_else(|e| panic!("{e:?}\n{m}"))).0;
        out[2 * k + 1] = common::Diff(&m).check("_t", &[], &[]).0;
    }
    out
}

/// Each `(expression, value)` of type `int`, after the declarations `head`; every wrong one is
/// reported.
fn check(head: &str, cases: &[(&str, i64)]) {
    let wrong: Vec<String> = cases
        .iter()
        .filter_map(|(e, want)| {
            let got = values(&format!("{head}\nint t(void) {{ return {e}; }}\n"));
            let bad = got.iter().any(|g| *g != *want as u32);
            bad.then(|| format!("{e}: {got:x?}, expected {:#x}", *want as u32))
        })
        .collect();
    assert!(!cases.is_empty());
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// Operands in objects that another unit could change, so that nothing folds, and the bits of a
/// `_Fract`.
const FIXED: &str = r#"
#include <stdfix.h>
fract half = 0.5r, quarter = 0.25r, mhalf = -0.5r, least = FRACT_MIN, most = FRACT_MAX;
fract ulp = FRACT_EPSILON;
unsigned fract uhalf = 0.5ur, u34 = 0.75ur, uulp = UFRACT_EPSILON, umost = UFRACT_MAX;
sat fract shalf = 0.5r, smhalf = -0.5r, sleast = FRACT_MIN;
sat unsigned fract su34 = 0.75ur, suulp = UFRACT_EPSILON;
int m3 = -3, m2 = -2, m1 = -1, i0 = 0, i1 = 1, i2 = 2, i3 = 3;
unsigned u0 = 0, u1 = 1, u2 = 2, big = 3000000000u;
long long ll1 = 1, llbig = 1LL << 32, llm = -(1LL << 32);
unsigned long long ullbig = 1ULL << 63;
static int bits(fract x) { union { fract f; int i; } v; v.f = x; return v.i; }
static int ubits(unsigned fract x) { union { unsigned fract f; int i; } v; v.f = x; return v.i; }
"#;

/// C11 6.7.9p21: "fewer characters in a string literal used to initialize an array of known size
/// than there are elements in the array": the rest is zero, in an automatic array as well.
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_string_shorter_than_its_array_leaves_zeros() {
    let head = r#"
int i7 = 7, i3 = 3, i2 = 2, i1 = 1, i99 = 99;
__attribute__((noinline)) int fill(void) {
    int a[160]; for (int i = 0; i < 160; i++) a[i] = 9; return a[i7] - 9;
}
__attribute__((noinline)) int plain(int i) { char b[8] = "ab"; return b[i]; }
__attribute__((noinline)) int braced(int i) { char b[8] = {"ab"}; return b[i]; }
__attribute__((noinline)) int wide(int i) { int b[8] = L"ab"; return b[i]; }
__attribute__((noinline)) int named(int i) { typedef char n[8]; n b = "ab"; return b[i]; }
__attribute__((noinline)) int large(int i) { char b[100] = "ab"; return b[i]; }
__attribute__((noinline)) int full(int i) { char b[2] = "ab"; return b[i]; }
__attribute__((noinline)) int sum(void) {
    char b[8] = "ab"; int s = 0; for (int i = 0; i < 8; i++) s += b[i]; return s;
}
"#;
    check(
        head,
        &[
            ("fill() + plain(i7)", 0),
            ("fill() + plain(i3)", 0),
            ("fill() + plain(i2)", 0),
            ("fill() + plain(i1)", 98),
            ("fill() + braced(i7)", 0),
            ("fill() + wide(i7)", 0),
            ("fill() + named(i7)", 0),
            ("fill() + large(i99)", 0),
            ("fill() + large(i1)", 98),
            ("fill() + full(i1)", 98),
            ("fill() + sum()", 97 + 98),
        ],
    );
}

/// Objects of which later initializers name parts that earlier ones have set.
const REPLACED: &str = r#"
struct p { int a, b; };
struct q { struct p in; int c; };
struct f { unsigned x : 4, y : 5; int z; };
union v { int one; struct p two; };
int i5 = 5;
struct p t1[1] = { [0] = {1, 2}, [0] = {3} };
struct q t2 = { .in = {1, 2}, .c = 3, .in = {4} };
struct f t3[1] = { [0] = {1, 2, 3}, [0] = {4} };
char t4[1][4] = { [0] = "abc", [0] = "x" };
union v t5 = { .two = {1, 2}, .one = 3 };
struct p t6[1] = { [0] = {1, 2}, [0].a = 3 };
struct p t7[1] = { [0].a = 1, [0].b = 2 };
int t8[2][2] = { [0][1] = 7, [0] = {5}, [1] = {8, 9} };
static int l1(void) { struct p t[1] = { [0] = {i5, 2}, [0] = {3} }; return t[0].a * 16 + t[0].b; }
static int l2(void) {
    struct p s = {i5, 6}; struct q t = { .in = s, .c = 3, .in = {4} };
    return t.in.a * 256 + t.in.b * 16 + t.c;
}
static int l3(void) {
    struct q s = {{i5, 6}, 7}; struct q t[1] = { [0] = s, [0].in = {4} };
    return t[0].in.a * 256 + t[0].in.b * 16 + t[0].c;
}
static int l4(void) { char t[1][4] = { [0] = "abc", [0] = "x" }; return t[0][0] * 256 + t[0][1] + t[0][2]; }
struct r { int k, l, a[2]; };
struct s { int i; struct r t; };
static int l6(int n) {
    struct r x = {.l = 43, .k = 42, .a[1] = i5, .a[0] = 18};
    struct s l = {1, .t = x, .t.l = 41, .t.a[1] = 17};
    return n ? l.t.k : l.t.a[0] * 256 + l.t.a[1];
}
static int l5(void) { union v t = { .two = {i5, 2}, .one = 3 }; return t.one; }
"#;

/// C11 6.7.9p19: an initializer for a sub-object overrides every earlier one for the same
/// sub-object, and what the later one leaves out is zero; p20: without a brace of its own a
/// list only initialises the members it reaches; footnote 149: a union holds one member.
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_later_initializer_replaces_the_whole_sub_object() {
    check(
        REPLACED,
        &[
            ("t1[0].a * 16 + t1[0].b", 0x30),
            ("t2.in.a * 256 + t2.in.b * 16 + t2.c", 0x403),
            ("t3[0].x * 256 + t3[0].y * 16 + t3[0].z", 0x400),
            ("t4[0][0] * 256 + t4[0][1] + t4[0][2]", 0x7800),
            ("t5.one", 3),
            ("t6[0].a * 16 + t6[0].b", 0x32),
            ("t7[0].a * 16 + t7[0].b", 0x12),
            ("t8[0][0] * 16 + t8[0][1]", 0x50),
            ("t8[1][0] * 16 + t8[1][1]", 0x89),
            ("l1()", 0x30),
            ("l2()", 0x403),
            ("l3()", 0x407),
            ("l4()", 0x7800),
            ("l5()", 3),
            // Defect report 413: what the later designators leave alone stays.
            ("l6(1)", 42),
            ("l6(0)", 18 * 256 + 17),
        ],
    );
}

/// TR 18037 4.1.4: a conversion keeps the value; here every value is exact.
// TRLC-LINKS: REQ-TC-051
#[test]
fn an_unsigned_accum_constant_has_its_value() {
    let head = &format!(
        "{FIXED}
unsigned accum stored = 0.25uk;
static fract local(void) {{ unsigned accum a = 0.25uk; if (i0) a = 0; return a; }}
static fract other(void) {{ unsigned accum a = 1.5uk; if (i1) a = 0.5uk; return a; }}
static fract tiny(void) {{ unsigned accum a = 0.0000000004656612873077392578125uk; return a; }}
static fract mixed(void) {{ unsigned accum a = i1; accum b = a; b = __builtin_msub(b, half, half); return b; }}"
    );
    check(
        head,
        &[
            ("bits(stored)", 0x2000_0000),
            ("bits(local())", 0x2000_0000),
            ("bits(other())", 0x4000_0000),
            ("bits(tiny())", 1),
            ("bits(mixed())", 0x6000_0000),
            (
                "(int)sizeof(char[UACCUM_FBIT + UACCUM_IBIT <= 80 ? 1 : -1])",
                1,
            ),
            ("UACCUM_MAX >= 65535.5uk && UACCUM_EPSILON > 0.0uk", 1),
        ],
    );
}

/// TR 18037 4.1.4: "the result of the operation is calculated using the values of the two
/// operands, with their full precision"; 4.1.3 leaves the direction of rounding open (here
/// toward zero, as in constant expressions).
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_fract_divided_by_an_integer_keeps_its_value() {
    check(
        FIXED,
        &[
            ("ubits(u34 / i2)", 0x6000_0000),
            ("ubits(u34 / i3)", 0x4000_0000),
            ("ubits(u34 / u2)", 0x6000_0000),
            ("ubits(umost / i1)", -1),
            ("ubits(u34 / big)", 1),
            ("ubits(u34 / llbig)", 0),
            ("bits(half / i2)", 0x2000_0000),
            ("bits(mhalf / i2)", 0xe000_0000),
            ("bits(half / m2)", 0xe000_0000),
            ("bits(half / big)", 0),
            ("bits(mhalf / big)", 0),
            ("bits(half / llbig)", 0),
            ("bits(least / llm)", 0),
            ("bits(half / ullbig)", 0),
            // 4.1.3, _Sat: 1.0 becomes the largest value.
            ("bits(sleast / m1)", 0x7fff_ffff),
        ],
    );
}

/// TR 18037 4.1.4: the sum is the exact one, so `1 - 0.25r` is `0.75r`; 4.1.3 for `_Sat`.
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_fract_plus_or_minus_an_integer_is_exact() {
    check(
        FIXED,
        &[
            ("bits(i1 - quarter)", 0x6000_0000),
            ("bits(1 - quarter)", 0x6000_0000),
            ("bits(mhalf + i1)", 0x4000_0000),
            ("bits(i1 + mhalf)", 0x4000_0000),
            ("bits(mhalf - m1)", 0x4000_0000),
            ("bits(half - i1)", 0xc000_0000),
            ("bits(half + m1)", 0xc000_0000),
            ("bits(mhalf + ll1)", 0x4000_0000),
            ("bits(half + i0)", 0x4000_0000),
            ("ubits(i1 - u34)", 0x4000_0000),
            ("ubits(u34 + i0)", 0xc000_0000),
            // 4.1.3, _Sat: outside the range the nearest limit.
            ("bits(shalf + i1)", 0x7fff_ffff),
            ("bits(sleast + i2)", 0x7fff_ffff),
            ("bits(sleast + i3)", 0x7fff_ffff),
            ("bits(smhalf - i2)", 0x8000_0000),
            ("bits(shalf - i3)", 0x8000_0000),
            ("ubits(su34 + m1)", 0),
            ("ubits(su34 + i1)", -1),
        ],
    );
}

/// TR 18037 4.1.4 (example `f * i` with `0.25r * 3 == 0.75r`), 4.1.3 for `_Sat`, and 4.1.6.2.2:
/// a shift is a multiplication or division by a power of two, "including the resulting rounding
/// and overflow behavior".
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_fract_times_an_integer_or_a_power_of_two_is_exact_or_saturated() {
    check(
        FIXED,
        &[
            ("bits(quarter * i3)", 0x6000_0000),
            ("bits(i3 * quarter)", 0x6000_0000),
            ("bits(quarter * m3)", 0xa000_0000),
            ("ubits(uulp * big)", 3_000_000_000),
            ("bits(shalf * i2)", 0x7fff_ffff),
            ("bits(shalf * m3)", 0x8000_0000),
            ("bits(shalf * big)", 0x7fff_ffff),
            ("ubits(su34 * i2)", -1),
            ("ubits(su34 * m1)", 0),
            ("ubits(suulp * big)", 3_000_000_000),
            ("bits(shalf * llbig)", 0x7fff_ffff),
            ("bits(shalf << i1)", 0x7fff_ffff),
            ("bits(smhalf << i1)", 0x8000_0000),
            ("bits(smhalf << i3)", 0x8000_0000),
            ("ubits(su34 << i1)", -1),
            ("bits(quarter << i1)", 0x4000_0000),
            ("ubits(suulp << i3)", 8),
        ],
    );
}

/// TR 18037 4.1.6.2.3: "the values are compared directly; the values of the operands are not
/// converted before the comparison is made".
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_fract_is_compared_with_the_value_of_the_other_operand() {
    check(
        FIXED,
        &[
            ("most < i1", 1),
            ("most == i1", 0),
            ("most >= u1", 0),
            ("i1 > most", 1),
            ("most < 1", 1),
            ("least > m2", 1),
            ("least == m2", 0),
            ("least == m1", 1),
            ("least < i0", 1),
            ("mhalf > m1", 1),
            ("mhalf < u0", 1),
            ("least < big", 1),
            ("half > ll1", 0),
            ("half < llbig", 1),
            ("half > llm", 1),
            ("half < ullbig", 1),
            ("umost < i1", 1),
            ("umost == i1", 0),
            ("uulp > i0", 1),
            ("uulp > m1", 1),
            ("(0.0ur + uulp - uulp) > m1", 1),
            ("(uulp - uulp) == m1", 0),
            ("(uulp - uulp) == i0", 1),
            ("mhalf < uhalf", 1),
            ("mhalf == (uulp - uulp)", 0),
            ("(uulp - uulp) > mhalf", 1),
            ("half == uhalf", 1),
            ("half == uhalf + uulp", 0),
            ("half < uhalf + uulp", 1),
            ("uhalf + uulp > half", 1),
            // 6.3.1.8: with a floating operand both are floating.
            ("half < 0.75f", 1),
            ("0.25f > uhalf", 0),
        ],
    );
}

/// TR 18037 4.1.3: a conversion to a `_Sat` type gives the nearest limit for a value out of
/// range; 4.1.5: 1 as a `_Fract` out of range by one step is the largest value.
// TRLC-LINKS: REQ-TC-051
#[test]
fn a_conversion_to_a_saturating_type_takes_the_nearest_limit() {
    let head = &format!(
        "{FIXED}
int large = 65536, low = -65537, fits = -65536;
static int word(sat accum a, int k) {{ union {{ sat accum a; int w[3]; }} v; v.a = a; return v.w[k]; }}
static int uword(sat unsigned accum a, int k) {{ union {{ sat unsigned accum a; int w[3]; }} v; v.a = a; return v.w[k]; }}"
    );
    check(
        head,
        &[
            ("bits((sat fract)big)", 0x7fff_ffff),
            ("bits((sat fract)llbig)", 0x7fff_ffff),
            ("bits((sat fract)llm)", 0x8000_0000),
            ("ubits((sat unsigned fract)big)", -1),
            ("ubits((sat unsigned fract)m1)", 0),
            ("bits((sat fract)ll1)", 0x7fff_ffff),
            ("word(large, 2)", 0x7fff),
            ("word(large, 0)", -1),
            ("word(big, 2)", 0x7fff),
            ("word(low, 2)", -0x8000),
            ("word(low, 1)", 0),
            ("word(fits, 2)", -0x8000),
            ("word(i3, 1)", 0x8000_0000),
            ("word(i3, 2)", 1),
            ("uword(m1, 2)", 0),
            ("uword(m1, 1)", 0),
            ("uword(mhalf, 1)", 0),
            ("uword(half, 1)", 0x4000_0000),
            ("uword(large, 2)", 0x7fff),
        ],
    );
}
