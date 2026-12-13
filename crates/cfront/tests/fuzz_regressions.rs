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
