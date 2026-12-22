// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The floating data model (`-fdouble=32|40|64`, `-flong-double=`): the formats of `double`
//! and `long double`, the rule between them, the predefined macros, the exact `<float.h>`
//! limits of each format, and 40-bit `double` constants (literals and folding).

use cfront::ast::*;
use cfront::types::{f40_bits_to_f64, f64_to_f40_bits};
use cfront::{parse, preprocess, FloatFormat, Options};
use sir::arith::{self, FMode};

fn opts(d: FloatFormat, ld: Option<FloatFormat>) -> Options {
    Options {
        double: d,
        long_double: ld,
        ..Default::default()
    }
}

fn unit(src: &str, o: &Options) -> TranslationUnit {
    parse(src, "t.c", o).unwrap_or_else(|e| {
        panic!(
            "{}",
            e.iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()
                .join("\n")
        )
    })
}

/// The words of a static object, zeros included.
fn words(t: &TranslationUnit, name: &str) -> Vec<u32> {
    let s = t.symbols.iter().find(|s| s.name == name).unwrap();
    let init = s.init.as_ref().unwrap();
    let mut w = vec![0u32; init.size as usize];
    for i in &init.items {
        if let StaticValue::Word(v) = i.value {
            w[i.offset as usize] = v;
        }
    }
    w
}

/// The value of a static floating object of `bits` bits (32, 40, 64).
fn value(t: &TranslationUnit, name: &str, bits: u32) -> f64 {
    let w = words(t, name);
    match bits {
        32 => f32::from_bits(w[0]) as f64,
        40 => f40_bits_to_f64(arith::f40_from_words(w[0], w[1])),
        _ => f64::from_bits((w[1] as u64) << 32 | w[0] as u64),
    }
}

// TRLC-LINKS: REQ-TC-1460
/// `long double` follows `double` unless `-flong-double=N` names a format, which may not be
/// narrower: `-fdouble=64 -flong-double=40` and `-fdouble=40 -flong-double=32` are errors.
#[test]
fn long_double_is_never_narrower_than_double() {
    use FloatFormat::*;
    let ok = [
        (F32, None, F32),
        (F40, None, F40),
        (F64, None, F64),
        (F32, Some(F40), F40),
        (F40, Some(F40), F40),
        (F32, Some(F32), F32),
    ];
    for (d, ld, want) in ok {
        assert_eq!(opts(d, ld).float_formats(), Ok((d, want)));
    }
    for (d, ld) in [(F64, F40), (F40, F32), (F64, F32)] {
        let e = opts(d, Some(ld)).float_formats().unwrap_err();
        assert!(e.contains("narrower than double"), "{e}");
        let r = parse("int x;", "t.c", &opts(d, Some(ld)));
        assert!(r.unwrap_err()[0].msg.contains("narrower"));
    }
}

// TRLC-LINKS: REQ-TC-1461
/// The predefined macros of each model.
#[test]
fn predefined_macros_name_the_formats() {
    use FloatFormat::*;
    let q = "__SHARC_DOUBLE_BITS__ __SHARC_LONG_DOUBLE_BITS__ __SIZEOF_DOUBLE__ \
             __SIZEOF_LONG_DOUBLE__ __DOUBLES_ARE_FLOATS__ __LONG_DOUBLE_F40__";
    let cases = [
        (F32, None, "32 32 1 1 1 __LONG_DOUBLE_F40__"),
        (F32, Some(F40), "32 40 1 2 1 1"),
        (F40, None, "40 40 2 2 __DOUBLES_ARE_FLOATS__ 1"),
        (
            F64,
            None,
            "64 64 2 2 __DOUBLES_ARE_FLOATS__ __LONG_DOUBLE_F40__",
        ),
    ];
    for (d, ld, want) in cases {
        let t = preprocess(q, "t.c", &opts(d, ld)).unwrap();
        let got: Vec<&str> = t.iter().map(|t| t.text.as_str()).collect();
        assert_eq!(got.join(" "), want, "{d:?} {ld:?}");
    }
}

/// The limits C11 5.2.4.2.2 defines for a binary format of `p` significand bits and
/// normal exponents `emin..=emax` (value 1.f 2^e), with no subnormals.
struct Limits {
    mant_dig: i64,
    dig: i64,
    decimal_dig: i64,
    min_exp: i64,
    max_exp: i64,
    min_10_exp: i64,
    max_10_exp: i64,
    max: f64,
    epsilon: f64,
    min: f64,
}

fn limits(f: FloatFormat) -> Limits {
    let (p, emin, emax) = match f {
        FloatFormat::F32 => (24, -126, 127),
        FloatFormat::F40 => (32, -126, 127),
        FloatFormat::F64 => (53, -1022, 1023),
    };
    let l2 = 2f64.log10();
    let max = (2.0 - 2f64.powi(1 - p)) * 2f64.powi(emax);
    Limits {
        mant_dig: p as i64,
        dig: ((p - 1) as f64 * l2).floor() as i64,
        decimal_dig: (1.0 + p as f64 * l2).ceil() as i64,
        min_exp: emin as i64 + 1,
        max_exp: emax as i64 + 1,
        min_10_exp: (emin as f64 * l2).ceil() as i64,
        max_10_exp: max.log10().floor() as i64,
        max,
        epsilon: 2f64.powi(1 - p),
        min: 2f64.powi(emin),
    }
}

/// `<float.h>`'s `P_*` limits (P = `DBL` or `LDBL`) under `o` against those of format `f`.
fn check_limits(o: &Options, p: &str, f: FloatFormat) {
    let ty = if p == "DBL" { "double" } else { "long double" };
    let src = format!(
        "#include <float.h>\n\
         int ints[] = {{ {p}_MANT_DIG, {p}_DIG, {p}_DECIMAL_DIG, {p}_MIN_EXP, {p}_MAX_EXP,\n\
             {p}_MIN_10_EXP, {p}_MAX_10_EXP, {p}_HAS_SUBNORM }};\n\
         {ty} vmax = {p}_MAX, veps = {p}_EPSILON, vmin = {p}_MIN, vtrue = {p}_TRUE_MIN;\n\
         _Static_assert({p}_MAX > 0 && {p}_EPSILON > 0, \"constant\");\n"
    );
    let t = unit(&src, o);
    let l = limits(f);
    let ints: Vec<i64> = words(&t, "ints").iter().map(|w| *w as i32 as i64).collect();
    let want = [
        l.mant_dig,
        l.dig,
        l.decimal_dig,
        l.min_exp,
        l.max_exp,
        l.min_10_exp,
        l.max_10_exp,
        0,
    ];
    assert_eq!(ints, want, "{p} {f:?}");
    let b = f.bits();
    assert_eq!(value(&t, "vmax", b), l.max, "{p}_MAX {f:?}");
    assert_eq!(value(&t, "veps", b), l.epsilon, "{p}_EPSILON {f:?}");
    assert_eq!(value(&t, "vmin", b), l.min, "{p}_MIN {f:?}");
    assert_eq!(value(&t, "vtrue", b), l.min, "{p}_TRUE_MIN {f:?}");
}

// TRLC-LINKS: REQ-TC-1461
/// `<float.h>` gives each format's exact limits for `double` and `long double` in every
/// model (the 40-bit `long double` of `-flong-double=40` too, which had float's), and
/// `DECIMAL_DIG` follows `long double`.
#[test]
fn float_h_limits_are_the_formats() {
    use FloatFormat::*;
    for (d, ld) in [(F32, None), (F32, Some(F40)), (F40, None), (F64, None)] {
        let o = opts(d, ld);
        let (d, ld) = o.float_formats().unwrap();
        check_limits(&o, "DBL", d);
        check_limits(&o, "LDBL", ld);
        let t = unit("#include <float.h>\nint dd = DECIMAL_DIG;", &o);
        assert_eq!(words(&t, "dd")[0] as i64, limits(ld).decimal_dig);
    }
    // The 40-bit format misses C's DBL_DIG minimum of 10 by one (docs/abi.md).
    assert_eq!(limits(F40).dig, 9);
}

// TRLC-LINKS: REQ-TC-1460, REQ-TC-1463, REQ-TC-1464
/// Under `-fdouble=40`, `double` is the 40-bit format: its size, the usual arithmetic
/// conversions (float widens to it; with `__f40`, the same width, the later kind), and
/// constants folded as the SHARC computes them.
#[test]
fn double_is_the_40_bit_format() {
    let o = opts(FloatFormat::F40, None);
    let t = unit(
        r#"
        _Static_assert(sizeof(double) == 2 && sizeof(long double) == 2, "two words");
        _Static_assert(_Generic(1.0f + 1.0, double: 1, default: 0), "float + double");
        _Static_assert(_Generic(1.0 + 1.0w, __f40: 1, default: 0), "double + __f40");
        _Static_assert(_Generic(1.0 + 1.0L, long double: 1, default: 0), "double + long double");
        double third = 1.0 / 3.0;
        double big = 9007199254740993LL;
        double sum = 0.1 + 0.2;
        double prod = 1.1 * 1.1;
        double fr = 0.75r;
        float narrow = (float)(1.0 / 3.0);
        "#,
        &o,
    );
    let e = FMode::EXT;
    let x = |v: f64| f64_to_f40_bits(v);
    let one = x(1.0);
    let three = x(3.0);
    assert_eq!(x(value(&t, "third", 40)), arith::fdiv(one, three, e));
    // 2^53 + 1 to 32 bits once: 2^53 (through binary64 also 2^53 here; the unit tests of
    // cfront::fpconst cover the ties).
    assert_eq!(value(&t, "big", 40), 9007199254740992.0);
    let (p1, p2) = (x(0.1f64), x(0.2f64));
    // 0.1 and 0.2 as 40-bit literals, then one 40-bit addition.
    let lit = |s: &str| {
        let t = unit(&format!("double v = {s};"), &o);
        x(value(&t, "v", 40))
    };
    assert_eq!(lit("0.1"), p1);
    assert_eq!(x(value(&t, "sum", 40)), arith::fadd(p1, p2, e));
    let l11 = lit("1.1");
    assert_eq!(x(value(&t, "prod", 40)), arith::fmul(l11, l11, e));
    assert_eq!(value(&t, "fr", 40), 0.75);
    let n = arith::frnd(arith::fdiv(one, three, e), arith::Round::Nearest);
    assert_eq!(words(&t, "narrow")[0], arith::f40_to_32(n));
}

// TRLC-LINKS: REQ-TC-1467
/// Under `-fdouble=40` `<math.h>` maps the double functions to `__sharc_<name>40`, declared
/// with 40-bit `double` (calls of `sqrt` and `fabs` inline); the float functions and the
/// default model are unchanged.
#[test]
fn math_h_names_the_40_bit_functions() {
    let src = "#include <math.h>\nsin(x) sqrt(x) pow(x, y) sinf(x) fabsf(x)";
    let text = |d| {
        let t = preprocess(src, "t.c", &opts(d, None)).unwrap();
        let all: Vec<&str> = t.iter().map(|t| t.text.as_str()).collect();
        all[all.len() - 22..].join(" ")
    };
    assert_eq!(
        text(FloatFormat::F40),
        "__sharc_sin40 ( x ) __builtin_sqrtf40 ( x ) __sharc_pow40 ( x , y ) sinf ( x ) \
         __builtin_fabsf ( x )"
    );
    assert_eq!(
        text(FloatFormat::F32),
        "sinf ( x ) __builtin_sqrtf ( x ) powf ( x , y ) sinf ( x ) __builtin_fabsf ( x )"
    );
    let t = unit(
        "#include <math.h>\n_Static_assert(_Generic(sin(1.0), double: 1, default: 0) && sizeof(sin(1.0)) == 2, \"40\");\n\
         double (*p)(double) = cos;",
        &opts(FloatFormat::F40, None),
    );
    let p = t.symbols.iter().find(|s| s.name == "p").unwrap();
    let init = p.init.as_ref().unwrap();
    let target = init.items.iter().find_map(|i| match i.value {
        StaticValue::Addr {
            target: AddrTarget::Symbol(id),
            ..
        } => Some(t.symbols[id as usize].name.clone()),
        _ => None,
    });
    assert_eq!(target.as_deref(), Some("__sharc_cos40"));
}

// TRLC-LINKS: REQ-TC-1523
/// The 40-bit type is aligned to two words: `_Alignof`, the padding of structures and unions
/// and their sizes; a 32-bit or a 64-bit `double` keeps alignment 1.
#[test]
fn the_40_bit_type_is_aligned_to_two_words() {
    let src = r#"
        #include <stddef.h>
        struct s { int tag; double a; char c; double b[3]; };
        struct t { char c; struct s s; int z; };
        union u { int i[3]; double d; };
        struct plain { int a; float f; long long l; };
        int v[] = { _Alignof(double), _Alignof(struct s), _Alignof(union u), _Alignof(struct plain),
                    sizeof(struct s), offsetof(struct s, a), offsetof(struct s, c), offsetof(struct s, b),
                    sizeof(struct t), offsetof(struct t, s), offsetof(struct t, z),
                    sizeof(union u), sizeof(struct plain), _Alignof(double[4]), _Alignof(__f40) };
        "#;
    let v = |o: &Options| words(&unit(src, o), "v");
    assert_eq!(
        v(&opts(FloatFormat::F40, None)),
        [2, 2, 2, 1, 12, 2, 4, 6, 16, 2, 14, 4, 4, 2, 2]
    );
    assert_eq!(
        v(&opts(FloatFormat::F32, None)),
        [1, 1, 1, 1, 6, 1, 2, 3, 8, 1, 7, 3, 4, 1, 2]
    );
    assert_eq!(
        v(&opts(FloatFormat::F64, None)),
        [1, 1, 1, 1, 10, 1, 3, 4, 12, 1, 11, 3, 4, 1, 2]
    );
}

// TRLC-LINKS: REQ-TC-1526, REQ-TC-1530
/// Native 40-bit objects: one word a value, alignment 1, `wide` globals whose accesses are
/// `n40` loads and stores; `<sharc40.h>` names the qualifiers for a 40-bit `double` and
/// nothing (and `__pm`) for a 32-bit one.
#[test]
fn native_40_bit_objects_are_one_word_a_value() {
    let src = r#"
        #include <sharc40.h>
        double DOUBLE_DM x[8] = { 1.5, -2.25 };
        double DOUBLE_PM h[4] = { 0.5 };
        static double DOUBLE_DM acc;
        int v[] = { sizeof x, sizeof x[0], _Alignof(x), sizeof h, sizeof(double DOUBLE_DM *),
                    (int)(&x[5] - &x[2]) };
        double get(const double DOUBLE_DM *p, const double DOUBLE_PM *k, int i)
        {
            acc = p[i] * k[i];
            return acc;
        }
        "#;
    let o40 = opts(FloatFormat::F40, None);
    let t = unit(src, &o40);
    assert_eq!(words(&t, "v"), [8, 1, 1, 4, 1, 3]);
    let m = cfront::lower::lower(&t).unwrap();
    let g = |n: &str| m.globals.iter().find(|g| g.name == n).unwrap();
    assert!(g("_x").wide && g("_h").wide && !g("_v").wide);
    assert!(m.globals.iter().any(|g| g.name.contains("acc") && g.wide));
    assert_eq!(
        (g("_x").words, g("_x").align, g("_x").space),
        (8, 1, sir::Space::Dm)
    );
    assert_eq!((g("_h").words, g("_h").space), (4, sir::Space::Pm));
    let x0 = sir::InitWord::Wide(f64_to_f40_bits(1.5));
    assert_eq!(g("_x").init.as_ref().unwrap()[0], x0);
    let text = m.to_string();
    assert!(
        text.contains(": n40 = load") && text.contains(": n40 = conv"),
        "{text}"
    );
    assert!(!text.contains("f40 = load"), "{text}");
    let back = sir::text::parse_module(&text).unwrap();
    assert_eq!(
        back.globals, m.globals,
        "the text form of the globals round-trips"
    );
    assert_eq!(back.to_string(), text);
    // A 32-bit double: ordinary objects, the coefficients in program memory.
    let t = unit(src, &opts(FloatFormat::F32, None));
    assert_eq!(words(&t, "v"), [8, 1, 1, 4, 1, 3]);
    let m = cfront::lower::lower(&t).unwrap();
    assert!(m.globals.iter().all(|g| !g.wide));
    let h = m.globals.iter().find(|g| g.name == "_h").unwrap();
    assert_eq!(h.space, sir::Space::Pm);
}

/// Sources the compiler rejects for their native 40-bit qualifiers, each with a part of its
/// error.
const NATIVE40_REJECTED: &[(&str, &str)] = &[
    ("int __dm40 a[4];", "40-bit floating type only"),
    ("float __dm40 a[4];", "need a 40-bit floating type"),
    ("struct s { double __dm40 m; };", "member cannot be"),
    (
        "void f(void) { double __dm40 t[4]; t[0] = 1; }",
        "has static storage",
    ),
    ("double f(double __dm40 a);", "parameter or return value"),
    ("double __dm40 x[4]; double *p = x;", "native 40-bit object"),
    (
        "double __dm40 x[4]; double __pm40 *p = x;",
        "native 40-bit object",
    ),
    (
        "double y[4]; void f(double __dm40 *p); void g(void) { f(y); }",
        "native 40-bit object",
    ),
    ("double __dm40 x[4]; void *p = x;", "native 40-bit object"),
    ("double __dm40 __pm40 x[4];", "conflicting address-space"),
    (
        "double __dm40 x[4]; double (*p)[4] = &x;",
        "native 40-bit object",
    ),
    (
        "double __dm40 x[4]; double __dm40 *q = x; double **pp = &q;",
        "native 40-bit object",
    ),
    (
        "double __dm40 x[4]; double *f(void) { return x; }",
        "native 40-bit object",
    ),
    (
        "double __dm40 x[4]; double y[4]; double f(int c) { double *p = c ? x : y; return *p; }",
        "native 40-bit object",
    ),
    (
        "__attribute__((section(\".ext.x\"))) double __dm40 x[4];",
        "cannot be in a named section",
    ),
    (
        "double __pm40 x[4] __attribute__((section(\"mine\")));",
        "cannot be in a named section",
    ),
];

// TRLC-LINKS: REQ-TC-1526
/// What `__dm40` and `__pm40` do not qualify, and the pointer conversions that are errors.
#[test]
fn native_40_bit_qualifiers_are_checked() {
    let o40 = opts(FloatFormat::F40, None);
    for &(src, want) in NATIVE40_REJECTED {
        let e = parse(src, "t.c", &o40)
            .err()
            .unwrap_or_else(|| panic!("accepted: {src}"));
        let all: Vec<String> = e.iter().map(|d| d.to_string()).collect();
        assert!(all.iter().any(|m| m.contains(want)), "{src}: {all:?}");
    }
}

// TRLC-LINKS: REQ-TC-1526
/// What the qualifiers allow: `__f40` with a 32-bit `double`, casts, pointers of one kind,
/// static locals and extern declarations.
#[test]
fn native_40_bit_qualifiers_accept_objects_with_static_storage() {
    let o40 = opts(FloatFormat::F40, None);
    // With a 32-bit double the qualifiers themselves are an error; __f40 takes them.
    let o32 = opts(FloatFormat::F32, None);
    assert!(parse("double __dm40 a[4];", "t.c", &o32).is_err());
    unit(
        "__f40 __dm40 a[4]; static __f40 __pm40 k[2]; __f40 f(void) { return a[1] * k[0]; }",
        &o32,
    );
    // A cast converts on the author's word.
    unit(
        "double __dm40 x[4]; void *f(void) { return (void *)x; }",
        &o40,
    );
    // Pointers to native objects of one kind convert as other pointers do.
    unit(
        "typedef double __dm40 nd; nd x[4]; nd (*pa)[4] = &x; struct s { nd *p; } t = { x };
         nd *q = x; nd **pp = &q; double f(void) { return t.p[0] + (*pa)[1] + **pp; }",
        &o40,
    );
    // A static local and an extern declaration are objects with static storage.
    unit("extern double __dm40 e[]; double f(int i) { static double __dm40 s[4]; return s[i] + e[i]; }", &o40);
}
