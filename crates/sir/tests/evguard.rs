// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Event-guard control flow (research asm-ref/trk/GAP2.md row G): speculated loads inside a
//! `noalias` object (`sir::ifconv`), cold blocks implied by event flags (`sir::freq`) and
//! versioned guard runs (`sir::evchain`), each against the original through the
//! interpreter.

use sir::{Opcode, Space, Term, Val};

/// Two diamonds that test the same operands; the first one chooses `%5`.
const REPEATED_GUARDS: &str = r#"
global @a: dm 2 = [0, 0] export
func @f(ptr.dm, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 1
  %3: ptr.dm = ptradd %0, %2
  %4: i1 = cmp.lt %1, %2
  cbr %4, bb1(), bb2()
bb1():
  store.vol %0, %1
  br bb3(%1)
bb2():
  store.vol %0, %2
  br bb3(%2)
bb3(%5: i32):
  %6: i1 = cmp.lt %1, %2
  cbr %6, bb4(), bb5()
bb4():
  store.vol %3, %2
  br bb6(%2)
bb5():
  store.vol %3, %1
  br bb6(%1)
bb6(%7: i32):
  %8: i32 = sub %5, %7
  ret %8
}
"#;

// TRLC-LINKS: REQ-TC-204
#[test]
fn repeated_guards_keep_both_results_on_each_path() {
    let src = REPEATED_GUARDS;
    let store = src.replace(
        "  %6: i1 = cmp.lt",
        "  %9: ptr.dm = ptradd %0, %2\n  store.vol %9, %5\n  %6: i1 = cmp.lt",
    );
    for (input, branches) in [
        (src.to_owned(), 1),
        (src.replace("%6: i1 = cmp.lt", "%6: i1 = cmp.le"), 2),
        (
            store
                .replace("sub %5, %7", "sub %1, %7")
                .replace("store.vol %3,", "store.vol %0,"),
            1,
        ),
        (store, 2), // %5 escapes the join, so duplicating the store alone is unsafe.
    ] {
        let m = sir::parse_module(&input).unwrap();
        let mut o = m.clone();
        sir::opt::optimize(&mut o);
        sir::verify_module(&o).unwrap();
        assert_eq!(
            o.funcs[0]
                .blocks
                .iter()
                .filter(|b| matches!(b.term, Term::CondBr(..)))
                .count(),
            branches,
            "{o}"
        );
        for v in [-3, 1, 7] {
            assert_eq!(run(&o, (v, &[5, 8])), run(&m, (v, &[5, 8])));
        }
    }
}

/// Runs `f` of `m` with its first argument pointing at the global `@a` (holding `mem`), and
/// returns the result and `@a` afterwards.
fn run(m: &sir::Module, (arg, mem): (i32, &[u32])) -> (Option<Val>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("a").unwrap();
    for (k, w) in mem.iter().enumerate() {
        it.mem(Space::Dm).write(base + k as u32, *w);
    }
    let r = it.call("f", &[Val::W(base), Val::i32(arg)]).unwrap();
    (r, it.read_global("a", mem.len() as u32).unwrap())
}

/// Applies `pass`, verifies, and compares with the original on every (argument, memory).
fn check(
    src: &str,
    pass: fn(&mut sir::Function) -> bool,
    cases: &[(i32, Vec<u32>)],
) -> sir::Module {
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    assert!(pass(&mut m1.funcs[0]), "pass did nothing:\n{}", m1);
    sir::opt::remove_unreachable(&mut m1.funcs[0]);
    sir::opt::dce(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for (a, mem) in cases {
        assert_eq!(
            run(&m0, (*a, mem)),
            run(&m1, (*a, mem)),
            "{} {:?}\n{}",
            a,
            mem,
            m1
        );
    }
    m1
}

/// The conditional branches of `@f`.
fn branches(m: &sir::Module) -> usize {
    let bs = &m.funcs[0].blocks;
    bs.iter()
        .filter(|b| matches!(b.term, Term::CondBr(..)))
        .count()
}

/// `x < 0 ? x : p[off]` with `p` a `noalias 8` object: a triangle whose arm loads a word
/// the head never touches.
fn triangle(off: i32) -> String {
    format!(
        "global @a: dm 16
func @f(ptr.dm noalias 8, i32) -> i32 export {{
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const {off}
  %4: i1 = cmp.lt %1, %2
  cbr %4, bb2(%1), bb1()
bb1():
  %5: ptr.dm = ptradd %0, %3
  %6: i32 = load %5
  br bb2(%6)
bb2(%7: i32):
  ret %7
}}
"
    )
}

/// A load inside the `noalias` extent is speculated: the triangle becomes a select.
// TRLC-LINKS: REQ-TC-300
#[test]
fn load_inside_noalias_extent_is_speculated() {
    let cases: Vec<(i32, Vec<u32>)> = [-3, 0, 5].map(|a| (a, (0..16).collect())).to_vec();
    let m = check(&triangle(7), sir::ifconv::if_convert, &cases);
    assert_eq!(branches(&m), 0, "{}", m);
}

/// A load past the extent stays under its branch.
// TRLC-LINKS: REQ-TC-300
#[test]
fn load_past_noalias_extent_stays() {
    let mut m = sir::parse_module(&triangle(8)).unwrap();
    assert!(!sir::ifconv::if_convert(&mut m.funcs[0]), "{}", m);
}

/// An arm that needs the extent rule and costs more than the branch's cheaper path stays a
/// branch even inside the always-convert size (it may be the rare side of an event).
// TRLC-LINKS: REQ-TC-300
#[test]
fn wide_arm_slower_than_a_path_stays() {
    let src = "global @a: dm 16
func @f(ptr.dm noalias 8, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 3
  %4: i1 = cmp.lt %1, %2
  cbr %4, bb1(), bb2()
bb1():
  %5: ptr.dm = ptradd %0, %3
  %6: i32 = load %5
  %7: i32 = add %6, %1
  %8: i32 = mul %7, %6
  %9: i32 = add %8, %1
  %10: i32 = mul %9, %7
  br bb3(%10)
bb2():
  br bb3(%1)
bb3(%11: i32):
  ret %11
}
";
    let mut m = sir::parse_module(src).unwrap();
    assert!(!sir::ifconv::if_convert(&mut m.funcs[0]), "{}", m);
}

/// A loop over `n` samples with event flags `f = a[i & 7]` and `g = a[8 + (i & 7)]`: an
/// event region on `f`, a branch on `f * g` (implied by `f`), an event region on `g`.
const EVENTS: &str = "global @a: dm 16
func @f(ptr.dm noalias 16, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 7
  %5: i32 = const 8
  br bb1(%2, %2)
bb1(%6: i32, %7: i32):
  %8: i1 = cmp.lt %6, %1
  cbr %8, bb2(), bb10()
bb2():
  %9: i32 = and %6, %4
  %10: ptr.dm = ptradd %0, %9
  %11: i32 = load %10
  %12: i32 = add %9, %5
  %13: ptr.dm = ptradd %0, %12
  %14: i32 = load %13
  %15: i1 = cmp.ne %11, %2
  cbr.p50 %15, bb3(), bb4()
bb3():
  %16: i32 = add %7, %11
  store %10, %16
  br bb4()
bb4():
  %17: i32 = add %7, %3
  %18: i32 = mul %11, %14
  %19: i1 = cmp.ne %18, %2
  cbr %19, bb5(), bb6()
bb5():
  %20: i32 = add %17, %14
  br bb7(%20)
bb6():
  br bb7(%17)
bb7(%21: i32):
  %22: i1 = cmp.ne %14, %2
  cbr.p50 %22, bb8(), bb9()
bb8():
  store %13, %21
  br bb9()
bb9():
  %23: i32 = add %6, %3
  br bb1(%23, %21)
bb10():
  ret %7
}
";

/// Flag memories: no events, an `f` event, a `g` event, both, and events everywhere.
fn event_cases() -> Vec<(i32, Vec<u32>)> {
    let mut mems: Vec<Vec<u32>> = vec![vec![0; 16]];
    for k in [0usize, 3, 9, 12] {
        let mut m = vec![0; 16];
        m[k] = 5;
        mems.push(m);
    }
    mems.push((1..=16).collect());
    let mut both = vec![0; 16];
    both[2] = 1;
    both[10] = 2;
    mems.push(both);
    mems.into_iter()
        .flat_map(|m| [0, 1, 8, 20].map(|n| (n, m.clone())))
        .collect()
}

/// The event regions and the branch implied by an event flag are cold; the rest is not.
// TRLC-LINKS: REQ-TC-301, REQ-TC-302
#[test]
fn cold_blocks_follow_event_flags() {
    let m = sir::parse_module(EVENTS).unwrap();
    let cold = sir::freq::cold_blocks(&m.funcs[0]);
    let got: Vec<usize> = (0..cold.len()).filter(|b| cold[*b]).collect();
    assert_eq!(got, vec![3, 5, 8]);
}

/// Without hints nothing is cold.
// TRLC-LINKS: REQ-TC-301
#[test]
fn no_hints_no_cold_blocks() {
    let src = EVENTS.replace("cbr.p50", "cbr");
    let m = sir::parse_module(&src).unwrap();
    assert!(!sir::freq::cold_blocks(&m.funcs[0]).contains(&true));
}

/// A hinted `cbr` on a constant condition (what folding leaves of a guard that always or
/// never fires) is an event flag without operands: its target is cold, nothing panics.
// TRLC-LINKS: REQ-TC-301
#[test]
fn constant_condition_is_a_cold_flag() {
    for k in ["0", "1"] {
        let cmp = "%15: i1 = cmp.ne %11, %2";
        assert!(EVENTS.contains(cmp));
        let src = EVENTS.replace(cmp, &format!("%15: i1 = const {k}"));
        let m = sir::parse_module(&src).unwrap();
        sir::verify_module(&m).unwrap();
        let cold = sir::freq::cold_blocks(&m.funcs[0]);
        assert!(cold[3], "{cold:?}");
        assert!(!cold[2] && !cold[4], "{cold:?}");
    }
}

/// The three guards become one test of `f | g`; the result equals the original's whatever
/// the flags.
// TRLC-LINKS: REQ-TC-303
#[test]
fn guard_run_is_versioned() {
    let m = check(EVENTS, sir::evchain::merge_event_guards, &event_cases());
    let f = &m.funcs[0];
    let ors = f.blocks[2]
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Or)
        .count();
    assert_eq!(ors, 1, "{}", m);
    assert!(matches!(f.blocks[2].term, Term::CondBr(..)), "{}", m);
}

/// Two guards are not worth a copy.
// TRLC-LINKS: REQ-TC-303
#[test]
fn short_run_stays() {
    let src = EVENTS.replace("cbr.p50 %22, bb8(), bb9()", "br bb9()");
    let mut m = sir::parse_module(&src).unwrap();
    sir::opt::remove_unreachable(&mut m.funcs[0]);
    assert!(!sir::evchain::merge_event_guards(&mut m.funcs[0]), "{}", m);
}

/// Independent hot flag computation in `bb4` hoists across `bb2`'s event guard, and a
/// hot-derived flag (`%22`, computed from the held parameter and a disjoint spine load) is
/// speculated into the single combined guard test.
const HOIST_AND_DERIVE: &str = "global @a: dm 16
func @f(ptr.dm noalias 16, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 7
  %5: i32 = const 8
  %6: i32 = const 4
  br bb1(%2, %2, %2)
bb1(%7: i32, %8: i32, %9: i32):
  %10: i1 = cmp.lt %7, %1
  cbr %10, bb2(), bb12()
bb2():
  %11: i32 = and %7, %4
  %12: ptr.dm = ptradd %0, %11
  %13: i32 = load %12
  %14: i1 = cmp.ne %13, %2
  cbr.p50 %14, bb3(), bb4(%9)
bb3():
  %15: i32 = add %9, %3
  br bb4(%15)
bb4(%16: i32):
  %17: i32 = add %11, %5
  %18: ptr.dm = ptradd %0, %17
  %19: i32 = load %18
  %20: i1 = cmp.ne %19, %2
  cbr.p50 %20, bb5(), bb6(%16)
bb5():
  %21: i32 = add %16, %6
  br bb6(%21)
bb6(%22: i32):
  %23: i32 = and %22, %3
  %24: i1 = cmp.ne %23, %2
  cbr.p50 %24, bb7(), bb8()
bb7():
  %25: i32 = add %8, %22
  br bb9(%25)
bb8():
  br bb9(%8)
bb9(%26: i32):
  %27: i1 = cmp.ne %13, %2
  cbr.p50 %27, bb10(), bb11()
bb10():
  %28: i32 = add %26, %19
  br bb11()
bb11():
  %29: i32 = add %7, %3
  br bb1(%29, %26, %22)
bb12():
  %30: i32 = add %8, %9
  ret %30
}
";

/// Hoisting an independent later guard's flag across an earlier guard plus speculating a
/// hot-path derived flag collapses all four guards into one test while preserving bit-exact
/// semantics across all event patterns.
// TRLC-LINKS: REQ-TC-303, REQ-TC-612
#[test]
fn hoists_independent_flag_and_derives_hot_flag() {
    let m = check(
        HOIST_AND_DERIVE,
        sir::evchain::merge_event_guards,
        &event_cases(),
    );
    let f = &m.funcs[0];
    let ors = f.blocks[2]
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Or)
        .count();
    assert_eq!(ors, 2, "{}", m);
    assert!(f.blocks[2].prob.is_some(), "{}", m);
}
