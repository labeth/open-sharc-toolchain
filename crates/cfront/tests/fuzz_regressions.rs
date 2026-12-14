// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Inputs the fuzzer (`fuzz/fuzz_targets/cfront.rs`) found: each must give diagnostics (or
//! parse) quickly, never hang or panic.

use std::time::{Duration, Instant};

fn quick_bytes(name: &str, src: &[u8]) {
    quick(name, &String::from_utf8_lossy(src));
}

fn quick(name: &str, src: &str) {
    let t = Instant::now();
    let _ = cfront::parse(src, name, &cfront::Options::default());
    let dt = t.elapsed();
    assert!(dt < Duration::from_secs(5), "{}: {:?}", name, dt);
}

// TRLC-LINKS: REQ-TC-051
/// CI fuzz run 46083136990, artifact timeout-7b90586a.
#[test]
fn timeout_7b90586a() {
    quick("fuzz.c", include_str!("fuzz/timeout-7b90586a.c"));
}

// TRLC-LINKS: REQ-TC-051
/// Its two causes, reduced: brace elision into an empty struct and a member of incomplete
/// struct type consumed no entry, so the designated list never advanced.
#[test]
fn elision_into_aggregates_without_elements() {
    for src in [
        "struct p { };\nstruct r { struct p tl, br; };\nstatic struct r r1 = { .br = 1 };\n",
        "struct r { struct q br; };\nstatic struct r r1 = { .br = 1 };\n",
        "struct z { int a[0]; int b; } zz = { .a = 1, 2 };\n",
    ] {
        quick("min.c", src);
        assert!(cfront::parse(src, "min.c", &cfront::Options::default()).is_err());
    }
}

// TRLC-LINKS: REQ-TC-051
/// CI fuzz run 46100803419, artifact crash-e67bcaab (a stack overflow): a union redefined
/// inside its own body contained itself.
#[test]
fn crash_e67bcaab() {
    quick_bytes("fuzz.c", include_bytes!("fuzz/crash-e67bcaab.c"));
}

// TRLC-LINKS: REQ-TC-051
/// Deep nesting of every recursive construct ends in a diagnostic, not a stack overflow
/// (the parser's depth limit; C11 5.2.4.1 requires 63 levels).
#[test]
fn deep_nesting_is_diagnosed() {
    let n = 5_000;
    let cases = [
        format!("int x = {}1{};", "(".repeat(n), ")".repeat(n)),
        format!("int {}x{};", "(".repeat(n), ")".repeat(n)),
        format!("int {}x;", "*".repeat(n)),
        format!("int x{};", "[1]".repeat(n)),
        format!("void f(void) {{ {} }}", "{".repeat(n)),
        format!("int x = {}0;", "-".repeat(n)),
        format!("int x = {{{}0{}}};", "{".repeat(n), "}".repeat(n)),
        format!(
            "struct a {{ {} int z; {} }};",
            "struct {".repeat(n),
            "} m;".repeat(n)
        ),
        format!("int f(void) {{ return {}0; }}", "f(), ".repeat(n)),
    ];
    for c in &cases {
        quick("deep.c", c);
    }
}

/// Parses `src` quickly and expects exactly one diagnostic: an error on `line` whose message
/// contains `msg`.
fn one_error(src: &str, line: u32, msg: &str) {
    let t = Instant::now();
    let r = cfront::parse(src, "deep.c", &cfront::Options::default());
    let dt = t.elapsed();
    assert!(dt < Duration::from_secs(5), "{msg}: {dt:?}");
    let d = r.err().unwrap_or_else(|| panic!("{msg}: accepted"));
    assert_eq!(d.len(), 1, "{msg}: {:?}", d);
    assert_eq!(d[0].level, cfront::Level::Error, "{:?}", d[0]);
    assert_eq!(d[0].file, "deep.c", "{:?}", d[0]);
    assert_eq!(d[0].line, line, "{:?}", d[0]);
    assert!(d[0].msg.contains(msg), "{msg}: {:?}", d[0]);
}

fn accepted(src: &str) {
    if let Err(d) = cfront::parse(src, "ok.c", &cfront::Options::default()) {
        panic!("{:?}", d);
    }
}

// TRLC-LINKS: REQ-TC-924
/// CI fuzz run 49228250549, artifact crash-4f3230c4 (a stack overflow): a member of the
/// struct's own type, incomplete in its body, was kept, so the struct contained itself and
/// initialising it recursed without end.
#[test]
fn crash_4f3230c4() {
    quick_bytes("fuzz.c", include_bytes!("fuzz/crash-4f3230c4.c"));
    let src = include_bytes!("fuzz/crash-4f3230c4.c");
    let src = String::from_utf8_lossy(src);
    assert!(cfront::parse(&src, "fuzz.c", &cfront::Options::default()).is_err());
}

// TRLC-LINKS: REQ-TC-924
/// Its cause, reduced: members of incomplete type, the struct's own included, are reported
/// and are not members.
#[test]
fn incomplete_members_are_not_members() {
    for src in [
        "struct list { struct list k; int v; };\nstruct list n = { 0, 2 };\n",
        "struct s { int n; struct s a[]; };\nstruct s x = { 1, { 0 } };\n",
        "typedef struct t T;\nstruct t { T x; };\nstruct t y = { { { 0 } } };\n",
    ] {
        quick("min.c", src);
        let d = cfront::parse(src, "min.c", &cfront::Options::default()).unwrap_err();
        assert!(
            d.iter()
                .any(|d| d.msg.contains("field has incomplete type")),
            "{:?}",
            d
        );
    }
}

/// `head`, `open` `n` times, `mid`, `close` `n` times and `tail`.
fn nest(n: usize, (head, open, mid, close, tail): (&str, &str, &str, &str, &str)) -> String {
    format!("{head}{}{mid}{}{tail}", open.repeat(n), close.repeat(n))
}

// TRLC-LINKS: REQ-TC-921
/// Every recursive construct of the C grammar nested beyond the bound gives one error at the
/// place, not a stack overflow or a cascade.
#[test]
fn nesting_beyond_the_bound_is_one_error() {
    for shape in [
        ("int x = ", "(", "1", ")", ";"),
        ("int ", "(", "x", ")", ";"),
        ("int x", "[1]", "", "", ";"),
        ("void f(void) { ", "{", "", "", " }"),
        ("int x = ", "- ", "0", "", ";"),
        ("int x = ", "sizeof ", "0", "", ";"),
        ("int x = ", "(int)", "0", "", ";"),
        ("int f(int a) { return ", "a ? 1 : ", "0", "", "; }"),
        ("int f(int a) { ", "a = ", "a", "", "; }"),
        ("int f(int a) { return ", "++", "a", "", "; }"),
        ("int x = ", "{", "0", "}", ";"),
        ("struct a { ", "struct {", " int z; ", "} m;", " };"),
    ] {
        one_error(&nest(5_000, shape), 1, "nested too deeply");
    }
}

// TRLC-LINKS: REQ-TC-921
/// Chains of binary, comma and postfix operators beyond the bound give one error.
#[test]
fn chains_beyond_the_bound_are_one_error() {
    let long = "expression too long";
    one_error(&nest(5_000, ("int x = 1", "", "", " + 1", ";")), 1, long);
    one_error(
        &nest(5_000, ("int f(int a) { return a", "", "", ", a", "; }")),
        1,
        long,
    );
    let members = (
        "struct s { struct s *n; } *p;\nvoid f(void) { p",
        "",
        "",
        "->n",
        "; }",
    );
    one_error(&nest(5_000, members), 2, long);
}

// TRLC-LINKS: REQ-TC-921
/// Typedefs and struct members derive types without nesting in the source: beyond the bound
/// one error, on the declaration that goes too deep.
#[test]
fn derived_types_beyond_the_bound_are_one_error() {
    let n = 2_000;
    let ptr = (1..n).fold("typedef int *T0;\n".to_string(), |s, i| {
        s + &format!("typedef T{} *T{i};\n", i - 1)
    });
    one_error(&ptr, 1025, "type derived too deeply");
    let rec = (1..n).fold("struct S0 { int a; };\n".to_string(), |s, i| {
        s + &format!("struct S{i} {{ struct S{} a; }};\n", i - 1)
    });
    one_error(&rec, 1025, "type derived too deeply");
}

// TRLC-LINKS: REQ-TC-921, REQ-TC-922
/// The translation limits of C17 5.2.4.1 are well inside the bounds.
#[test]
fn translation_limits_are_accepted() {
    let p = 63;
    accepted(&format!("int x = {}1{};", "(".repeat(p), ")".repeat(p)));
    accepted(&format!("int {}x{};", "(".repeat(p), ")".repeat(p)));
    accepted(&format!("int {}x[1][1][1][1][1][1];", "*".repeat(6)));
    accepted(&format!(
        "void f(void) {{ {}{} }}",
        "{".repeat(p),
        "}".repeat(p)
    ));
    accepted(&format!(
        "struct a {{ {} int z; {} }};",
        "struct {".repeat(p),
        "} m;".repeat(p)
    ));
    accepted(&format!(
        "{}int x;\n{}",
        "#if 1\n".repeat(p),
        "#endif\n".repeat(p)
    ));
    accepted(&format!(
        "#if {}1{}\nint x;\n#endif\n",
        "(".repeat(p),
        ")".repeat(p)
    ));
    accepted(&format!(
        "int f(int a) {{ return a{}; }}",
        " + a".repeat(4000)
    ));
    accepted(&format!(
        "#define F(x) (x)\nint x = {}1{};\n",
        "F(".repeat(p),
        ")".repeat(p)
    ));
}

// TRLC-LINKS: REQ-TC-922
/// `#if` expressions nested beyond the bound give one error.
#[test]
fn if_expression_nesting_is_one_error() {
    let n = 5_000;
    for e in [
        format!("{}1{}", "(".repeat(n), ")".repeat(n)),
        format!("{}1", "- ".repeat(n)),
        format!("{}1", "!".repeat(n)),
        format!("{}1", "0 ? 1 : ".repeat(n)),
    ] {
        one_error(
            &format!("int a;\n#if {e}\n#endif\n"),
            2,
            "#if expression nested too deeply",
        );
    }
}

// TRLC-LINKS: REQ-TC-923
/// Macros that use each other repeatedly, arguments that double per level and invocations
/// nested deeply in arguments give one error, quickly, and nothing is parsed.
#[test]
fn macro_expansion_is_bounded() {
    let too_large = "macro expansion too large";
    let doubling = (1..40).fold("#define A0 1 + 1\n".to_string(), |s, i| {
        s + &format!("#define A{i} A{} + A{}\n", i - 1, i - 1)
    });
    one_error(&(doubling + "int x = A39;\n"), 41, too_large);
    one_error(
        &format!(
            "#define D(x) x x\nint x = {}1{};\n",
            "D(".repeat(40),
            ")".repeat(40)
        ),
        2,
        too_large,
    );
    one_error(
        &format!(
            "#define F(x) x\nint x = {}1{};\n",
            "F(".repeat(300),
            ")".repeat(300)
        ),
        2,
        "macro invocations nested too deeply",
    );
    one_error(
        &format!(
            "#define A0 1\n{}#if A39\n#endif\n",
            (1..40).fold(String::new(), |s, i| {
                s + &format!("#define A{i} A{} + A{}\n", i - 1, i - 1)
            })
        ),
        41,
        too_large,
    );
}
