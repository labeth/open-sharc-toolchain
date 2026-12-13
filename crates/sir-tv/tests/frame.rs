// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The stack frame model: escaping slots sit below a symbolic frame pointer at a layout
//! shared by both sides, the frame is fresh at the call (no argument or initial memory word
//! points into it) and dead after the return (its words and dangling pointers into it are
//! not compared). The false counterexamples of the 2026-12-04 bug hunt (triage `tv-alias`,
//! 18 Csmith programs) validate; real miscompiles involving stack addresses are still
//! counterexamples.

use sir::Space;
use sir_tv::{replay, validate, Cex, Config, Pair, Side, Verdict};

fn modules(before: &str, after: &str) -> (sir::Module, sir::Module) {
    let mb = sir::parse_module(before).unwrap();
    sir::verify_module(&mb).unwrap();
    let ma = sir::parse_module(after).unwrap();
    sir::verify_module(&ma).unwrap();
    (mb, ma)
}

fn check(before: &str, after: &str, name: &str) -> Verdict {
    let (mb, ma) = modules(before, after);
    let b = Side {
        m: &mb,
        f: mb.func(name).unwrap(),
    };
    let a = Side {
        m: &ma,
        f: ma.func(name).unwrap(),
    };
    let v = validate(b, a, Config::default());
    eprintln!("{}: {}", name, v);
    v
}

fn solvers() -> bool {
    let ok = sir_smt::solver::available();
    if !ok {
        eprintln!("solvers not found; skipped");
    }
    ok
}

fn proven(v: &Verdict) -> bool {
    matches!(v, Verdict::Proven)
}

/// `triage/tv-alias/r.c` before and after mem2reg: `x` escapes before (its address is
/// stored into `p`'s slot) and not after, `keep` escapes on both sides (`gp = &keep`).
const ALIAS_BEFORE: &str = r#"
global @gp: dm 1
func @f(i32) -> i32 {
bb0(%0: i32):
  %2: ptr.dm = stack 1
  %3: ptr.dm = stack 1
  %4: ptr.dm = stack 1
  %8: i32 = const 1
  %9: i32 = add %0, %8
  store %2, %9
  store %3, %0
  store %4, %2
  %15: ptr.dm = addr @gp
  store %15, %3
  %16: ptr.dm = load %4
  %17: i32 = load %16
  %19: ptr.dm = load %15
  %20: i32 = load %19
  %21: i32 = add %17, %20
  ret %21
}
"#;

const ALIAS_AFTER: &str = r#"
global @gp: dm 1
func @f(i32) -> i32 {
bb0(%0: i32):
  %3: ptr.dm = stack 1
  %8: i32 = const 1
  %9: i32 = add %0, %8
  store %3, %0
  %15: ptr.dm = addr @gp
  store %15, %3
  %19: ptr.dm = load %15
  %20: i32 = load %19
  %21: i32 = add %9, %20
  ret %21
}
"#;

// TRLC-LINKS: REQ-TC-100
/// The address of a local stored in a global differs only by the stack layout: proven.
#[test]
fn local_address_in_global_is_not_a_difference() {
    if !solvers() {
        return;
    }
    let v = check(ALIAS_BEFORE, ALIAS_AFTER, "f");
    assert!(proven(&v), "{}", v);
}

/// `s` escapes before (its address is stored into the slot `%2`, which mem2reg removes),
/// and the function reads through its pointer argument: the argument cannot point into
/// the new frame (s1116).
const ARG_BEFORE: &str = r#"
func @f(ptr.dm) -> i32 {
bb0(%0: ptr.dm):
  %1: ptr.dm = stack 1
  %2: ptr.dm = stack 1
  %3: i32 = const 5
  store %1, %3
  store %2, %1
  %4: i32 = load %0
  ret %4
}
"#;

const ARG_AFTER: &str = r#"
func @f(ptr.dm) -> i32 {
bb0(%0: ptr.dm):
  %4: i32 = load %0
  ret %4
}
"#;

/// The same, through a pointer read from a global (s1123).
const INIT_BEFORE: &str = r#"
global @gq: dm 1
func @f() -> i32 {
bb0():
  %1: ptr.dm = stack 1
  %2: ptr.dm = stack 1
  %3: i32 = const 5
  store %1, %3
  store %2, %1
  %5: ptr.dm = addr @gq
  %6: ptr.dm = load %5
  %4: i32 = load %6
  ret %4
}
"#;

const INIT_AFTER: &str = r#"
global @gq: dm 1
func @f() -> i32 {
bb0():
  %5: ptr.dm = addr @gq
  %6: ptr.dm = load %5
  %4: i32 = load %6
  ret %4
}
"#;

// TRLC-LINKS: REQ-TC-100
/// Arguments and initial memory words do not point into the fresh frame: proven.
#[test]
fn inputs_do_not_point_into_the_new_frame() {
    if !solvers() {
        return;
    }
    let v = check(ARG_BEFORE, ARG_AFTER, "f");
    assert!(proven(&v), "{}", v);
    let v = check(INIT_BEFORE, INIT_AFTER, "f");
    assert!(proven(&v), "{}", v);
}

/// `g` reads `*gp` while the frame of `f` is live; `f` stores `&keep` (before) or `&x`
/// (the injected bug) into `gp` before the call.
fn live_pointer(stored: &str) -> String {
    format!(
        r#"
global @gp: dm 1
global @gx: dm 1
global @out: dm 1
func @g() {{
bb0():
  %0: ptr.dm = addr @gp
  %1: ptr.dm = load %0
  %2: i32 = load %1
  %3: ptr.dm = addr @out
  store %3, %2
  ret
}}
func @f() -> i32 {{
bb0():
  %1: ptr.dm = stack 1
  %2: ptr.dm = stack 1
  %3: i32 = const 1
  store %1, %3
  %4: i32 = const 2
  store %2, %4
  %5: ptr.dm = addr @gx
  store %5, %1
  %6: ptr.dm = addr @gp
  store %6, {}
  call @g()
  ret %3
}}
"#,
        stored
    )
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// A pass that stores the address of the wrong local while the frame is live is caught.
#[test]
fn wrong_local_address_is_a_counterexample() {
    if !solvers() {
        return;
    }
    let v = check(&live_pointer("%2"), &live_pointer("%2"), "f");
    assert!(proven(&v), "{}", v);
    let v = check(&live_pointer("%2"), &live_pointer("%1"), "f");
    assert!(v.is_cex(), "{}", v);
}

/// The source stores 0 into `gp`; the injected bug leaks the address of a local there.
const LEAK_BEFORE: &str = r#"
global @gp: dm 1
func @f(i32) -> i32 {
bb0(%0: i32):
  %1: ptr.dm = stack 1
  %2: ptr.dm = addr @gp
  store %2, %1
  %3: ptr.dm = const 0
  store %2, %3
  ret %0
}
"#;

const LEAK_AFTER: &str = r#"
global @gp: dm 1
func @f(i32) -> i32 {
bb0(%0: i32):
  %1: ptr.dm = stack 1
  %2: ptr.dm = addr @gp
  store %2, %1
  ret %0
}
"#;

/// The source returns its argument; the injected bug returns the address of a local.
const RET_AFTER: &str = r#"
global @gp: dm 1
func @f(i32) -> i32 {
bb0(%0: i32):
  %1: ptr.dm = stack 1
  %2: ptr.dm = addr @gp
  store %2, %1
  %3: ptr.dm = const 0
  store %2, %3
  %4: i32 = bitcast %1
  ret %4
}
"#;

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// A dead-frame address where the source has an ordinary value is a difference: only
/// the source's own dangling pointers are indeterminate.
#[test]
fn leaked_frame_address_is_a_counterexample() {
    if !solvers() {
        return;
    }
    let v = check(LEAK_BEFORE, LEAK_AFTER, "f");
    assert!(v.is_cex(), "{}", v);
    let v = check(LEAK_BEFORE, RET_AFTER, "f");
    assert!(v.is_cex(), "{}", v);
}

/// Two non-escaping slots before (the interpreter lays them out below its stack top),
/// none after: the interpreter's dead frame is not compared in the replay (s1149).
const DEAD_BEFORE: &str = r#"
global @gv: dm 1
func @f() -> i32 {
bb0():
  %1: ptr.dm = stack 1
  %2: ptr.dm = stack 1
  %3: i32 = const 0x5a5a
  store %1, %3
  store %2, %3
  %4: i32 = load %1
  ret %4
}
"#;

const DEAD_AFTER: &str = r#"
global @gv: dm 1
func @f() -> i32 {
bb0():
  %4: i32 = const 0x5a5a
  ret %4
}
"#;

const DEAD_AFTER_BUG: &str = r#"
global @gv: dm 1
func @f() -> i32 {
bb0():
  %4: i32 = const 0x5a5a
  %5: ptr.dm = addr @gv
  store %5, %4
  ret %4
}
"#;

// TRLC-LINKS: REQ-TC-100, REQ-TC-101
/// A model whose compared address lies in the interpreter's frame is not confirmed; the
/// same model with a real difference outside the frame is.
#[test]
fn replay_ignores_the_dead_interpreter_frame() {
    let (mb, ma) = modules(DEAD_BEFORE, DEAD_AFTER);
    let p = Pair {
        before: Side {
            m: &mb,
            f: mb.func("f").unwrap(),
        },
        after: Side {
            m: &ma,
            f: ma.func("f").unwrap(),
        },
    };
    let top = 0xE_8000;
    let cex = |addr: u32, mem: Vec<(Space, u32, u32)>| Cex {
        args: vec![],
        mem,
        addr: Some(addr),
        fp: Some(top),
        what: "DM contents".into(),
    };
    let v = replay::confirm(p, cex(top - 1, vec![]));
    assert!(matches!(v, Verdict::Unknown(_)), "{}", v);
    // An input pointing into the interpreter's frame is not a calling context: replayed at
    // another stack top.
    let v = replay::confirm(p, cex(top - 1, vec![(Space::Dm, 0xB_2000, top - 2)]));
    assert!(matches!(v, Verdict::Unknown(_)), "{}", v);
    // A real difference (a global) is confirmed.
    let (mb, mx) = modules(DEAD_BEFORE, DEAD_AFTER_BUG);
    let p = Pair {
        before: Side {
            m: &mb,
            f: mb.func("f").unwrap(),
        },
        after: Side {
            m: &mx,
            f: mx.func("f").unwrap(),
        },
    };
    let v = replay::confirm(p, cex(top - 1, vec![]));
    assert!(v.is_cex(), "{}", v);
}
