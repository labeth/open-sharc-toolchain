// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Replay through external calls (REQ-TC-550), reduced from the Faust program
//! `mirror_taps` (sharc-bench tests/faust_mirror.rs), whose `promote_loop_memory` step
//! sir-tv reported as a counterexample: a loop that stores a state word, then calls `_sinf`
//! (`call.nomem`), then writes an output word. The solver's model let the output pointer
//! (loaded from memory) point at the state word, which breaks the state's `noalias` promise
//! only at the output store; the replay stopped at `_sinf` (no body in the interpreter) in
//! both runs and compared the memories there, where the source had stored the state word and
//! the promoted loop had not yet. With stand-ins for external functions both runs reach
//! their end and the source run breaks the promise (UNKNOWN). The seeded wrong rewrite (the
//! promoted loop writes the state's old value back) must still be a counterexample, which
//! needs the replay to get past the call.

use sir_tv::{validate, Config, Side, Verdict};

/// The source: `%0` the state (an i32, counts the trips), `%1` the trip count, `@outp` holds
/// the output pointer (read after the call: a model can break the state's promise only there).
const BEFORE: &str = "extern func @_sinf(f32) -> f32
global @outp: dm 1
func @f(ptr.dm noalias 1, i32) export {
bb0(%0: ptr.dm, %1: i32):
  %3: i32 = const 0
  %2: ptr.dm = addr @outp
  %4: i32 = const 1
  br bb1(%3)
bb1(%10: i32):
  %11: i1 = cmp.lt %10, %1
  cbr %11, bb2(), bb3()
bb2():
  %12: i32 = load %0
  %14: i32 = add %12, %4
  store %0, %14
  %13: f32 = conv %14
  %15: f32 = call.nomem @_sinf(%13)
  %6: ptr.dm = load %2
  %16: ptr.dm = ptradd %6, %10
  store %16, %15
  %17: i32 = add %10, %4
  br bb1(%17)
bb3():
  ret
}
";

// TRLC-LINKS: REQ-TC-550
/// [`BEFORE`] after `promote_loop_memory`: the state word in a block parameter, stored once
/// after the loop (`EXIT` the value stored).
fn after(exit: &str) -> String {
    format!(
        "extern func @_sinf(f32) -> f32
global @outp: dm 1
func @f(ptr.dm noalias 1, i32) export {{
bb0(%0: ptr.dm, %1: i32):
  %3: i32 = const 0
  %2: ptr.dm = addr @outp
  %4: i32 = const 1
  %20: i32 = load %0
  br bb1(%3, %20)
bb1(%10: i32, %21: i32):
  %11: i1 = cmp.lt %10, %1
  cbr %11, bb2(), bb3()
bb2():
  %14: i32 = add %21, %4
  %13: f32 = conv %14
  %15: f32 = call.nomem @_sinf(%13)
  %6: ptr.dm = load %2
  %16: ptr.dm = ptradd %6, %10
  store %16, %15
  %17: i32 = add %10, %4
  br bb1(%17, %14)
bb3():
  store %0, {exit}
  ret
}}
"
    )
}

// TRLC-LINKS: REQ-TC-550
/// `f` of [`BEFORE`] or [`after`] with the state and the output in globals (no pointer of a
/// model can make them overlap).
fn in_globals(f: &str) -> String {
    let f = f
        .replace("ptr.dm noalias 1, i32", "i32")
        .replace("%0: ptr.dm, %1: i32", "%1: i32")
        .replace(
            "  %3: i32 = const 0\n",
            "  %3: i32 = const 0\n  %0: ptr.dm = addr @st\n",
        )
        .replace("%6: ptr.dm = load %2", "%6: ptr.dm = addr @out");
    format!("global @st: dm 1\nglobal @out: dm 8\n{f}")
}

// TRLC-LINKS: REQ-TC-550
/// [`BEFORE`] storing the state after the call (a replay that stops at the call sees no store
/// on either side).
fn late_store(f: &str) -> String {
    let call = "  %15: f32 = call.nomem @_sinf(%13)\n";
    f.replace("  store %0, %14\n", "")
        .replace(call, &format!("{call}  store %0, %14\n"))
}

// TRLC-LINKS: REQ-TC-550
/// Validates `@f` of `after` against `@f` of `before`.
fn check(before: &str, after: &str) -> Verdict {
    let parse = |s: &str| {
        let m = sir::parse_module(s).unwrap();
        sir::verify_module(&m).unwrap();
        m
    };
    let (mb, ma) = (parse(before), parse(after));
    let side = |m| Side {
        m,
        f: m.func("f").unwrap(),
    };
    let v = validate(side(&mb), side(&ma), Config::default());
    eprintln!("{v}");
    v
}

// TRLC-LINKS: REQ-TC-550
#[test]
fn promotion_past_an_external_call_is_no_counterexample() {
    if !sir_smt::solver::available() {
        eprintln!("solvers not found; skipped");
        return;
    }
    let v = check(BEFORE, &after("%21"));
    assert!(!v.is_cex(), "{v}");
    let v = check(&in_globals(BEFORE), &in_globals(&after("%21")));
    assert!(!v.is_cex(), "{v}");
}

// TRLC-LINKS: REQ-TC-550, REQ-TC-101
#[test]
fn a_stale_store_back_past_an_external_call_is_a_counterexample() {
    if !sir_smt::solver::available() {
        eprintln!("solvers not found; skipped");
        return;
    }
    let wrong = in_globals(&after("%20"));
    for before in [in_globals(BEFORE), in_globals(&late_store(BEFORE))] {
        let v = check(&before, &wrong);
        assert!(v.is_cex(), "{v}");
    }
}
