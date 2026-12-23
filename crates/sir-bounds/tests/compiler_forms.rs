//! Code shapes of the optimising middle end the analysis must see through: selects from
//! if-conversion and divisions by a constant as magic-number multiplies (the forms the
//! firmware's C takes after sharc-cc's if-conversion and division passes; each was proven
//! before those passes and must stay proven).

use std::path::Path;

use sir_bounds::analyze::{Access, AccessKind, Verdict};
use sir_bounds::config::Config;

fn analyse(c: &str, cfg: &str) -> Vec<Access> {
    let o = sharc_cc::driver::Opts {
        debug: true,
        ..Default::default()
    };
    let m = sharc_cc::c_to_sir(c, "t.c", &o).expect("compiles");
    let m = sir_bounds::link::merge(vec![("t.c".into(), m)]).unwrap();
    let cfg = Config::parse(cfg, Path::new(".")).unwrap();
    sir_bounds::analyze_module(&m, &cfg).unwrap().results
}

fn oob(r: &[Access]) -> Vec<&Access> {
    r.iter()
        .filter(|a| matches!(a.kind, AccessKind::Load | AccessKind::Store))
        .filter(|a| matches!(a.verdict, Verdict::Oob(..)))
        .collect()
}

// TRLC-LINKS: REQ-TC-120
/// `n = len < 251 ? len : 251` becomes a select: the loop bound is at most 251.
#[test]
fn select_of_a_minimum_bounds_the_loop() {
    let c = "float a[251]; unsigned len, n;\n\
             void f(void) { n = len < 251u ? len : 251u; }\n\
             void g(void) { unsigned i; for (i = 0; i < n; i++) a[i] = 0.0f; }\n";
    let r = analyse(c, "entry f\nentry g\nhavoc len\n");
    assert!(oob(&r).is_empty(), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
/// `pos = pos + 1 == 5 ? 0 : pos + 1`: the arm is a second `pos + 1`, equal to the compared
/// one.
#[test]
fn select_arm_equal_to_the_compared_value() {
    let c = "float h[5]; unsigned pos;\n\
             void f(float x) { h[pos] = x; pos = pos + 1u == 5u ? 0u : pos + 1u; }\n";
    let r = analyse(c, "entry f\n");
    assert!(oob(&r).is_empty(), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
/// `e = i > 100 ? i - 50 : 50`: the arm is the compared value minus a constant, so e >= 50.
#[test]
fn select_arm_offset_from_the_compared_value() {
    let c = "float h[462]; unsigned top, lo = 50u;\n\
             void f(void) { unsigned t = top & 511u; lo = t > 100u ? t - 50u : 50u; }\n\
             void g(void) { h[lo - 50u] = 0.0f; }\n";
    let r = analyse(c, "entry f\nentry g\nhavoc top\n");
    assert!(oob(&r).is_empty(), "{:#?}", r);
}

// TRLC-LINKS: REQ-TC-120
/// `(i - 9) / 7` and `% 7` at -O2 are magic-number multiplies that use `i - 9` twice.
#[test]
fn division_by_a_constant_stays_exact() {
    let c = "float rf[4]; float p[37];\n\
             void f(unsigned i, float v) { if (i < 37u) p[i] = v;\n\
               if (i >= 9u && i < 37u && (i - 9u) % 7u <= 1u) rf[(i - 9u) / 7u] = v; }\n";
    let r = analyse(c, "entry f\n");
    assert!(oob(&r).is_empty(), "{:#?}", r);
}
