// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The reserve fact and the survey of who writes an instance (sir::clock::resident,
//! docs/design/clocking.md 4.16, REQ-TC-869).

use sir::clock::{survey, survey_of, Writes};

/// A Faust-like module: `init` writes words 0 and 1, `ui` passes out the address of word 2
/// (a control), `get` reads word 3, `set` writes word 4 through a stack slot (as a front
/// end's unoptimised code keeps the pointer), `leak` passes the instance to a function
/// without the fact, `compute` stores word 5. Every function states `reserve %0 8 4`.
const MODULE: &str = "extern func @_host(ptr.dm)
func @init(ptr.dm noalias 12) export init reserve %0 8 4 {
bb0(%0: ptr.dm):
  %1: f32 = const 0
  store %0, %1
  %2: i32 = const 1
  %3: ptr.dm = ptradd %0, %2
  store %3, %1
  ret
}
func @ui(ptr.dm) export reserve %0 8 4 {
bb0(%0: ptr.dm):
  %1: i32 = const 2
  %2: ptr.dm = ptradd %0, %1
  call @_host(%2)
  ret
}
func @get(ptr.dm noalias 12) -> f32 export reserve %0 8 4 {
bb0(%0: ptr.dm):
  %1: i32 = const 3
  %2: ptr.dm = ptradd %0, %1
  %3: f32 = load %2
  ret %3
}
func @set(ptr.dm noalias 12, f32) export reserve %0 8 4 {
bb0(%0: ptr.dm, %1: f32):
  %2: ptr.dm = stack 1
  store %2, %0
  %3: ptr.dm = load %2
  %4: i32 = const 4
  %5: ptr.dm = ptradd %3, %4
  store %5, %1
  ret
}
func @compute(ptr.dm noalias 12) export reserve %0 8 4 {
bb0(%0: ptr.dm):
  %1: i32 = const 5
  %2: ptr.dm = ptradd %0, %1
  %3: f32 = const 1
  store %2, %3
  call @init(%0)
  ret
}
";

// TRLC-LINKS: REQ-TC-869
/// The fact reads and prints as `reserve %k OFF WORDS`.
#[test]
fn the_reserve_fact_round_trips() {
    let m = sir::parse_module(MODULE).unwrap();
    let f = m.func("compute").unwrap();
    let want = sir::Reserve {
        param: 0,
        off: 8,
        words: 4,
        pm: None,
    };
    assert_eq!(f.attrs.reserve, Some(want));
    let text = m.to_string();
    assert!(text.contains("export reserve %0 8 4 {"), "{text}");
    assert_eq!(sir::parse_module(&text).unwrap(), m);
    assert!(
        sir::parse_module("func @f(ptr.dm) reserve @g 0 1 {\nbb0(%0: ptr.dm):\n  ret\n}\n")
            .is_err()
    );
}

// TRLC-LINKS: REQ-TC-869
/// The survey: an `init` function's stores are not counted (its returns mark the kernels
/// dirty), the address of a control is a word passed out, a store through a stack slot is
/// seen, and a call of a module function that states the fact passes nothing out.
#[test]
fn the_survey_counts_who_writes_what() {
    let m = sir::parse_module(MODULE).unwrap();
    let s = survey_of(&m);
    assert_eq!(s.reserve, Some((8, 4)));
    let words = |w: &[i64]| Writes {
        words: w.iter().copied().collect(),
        all: false,
    };
    assert_eq!(s.escaped, words(&[]));
    let by_fn = ["ui", "get", "set", "compute"].map(|f| s.by_fn[f].clone());
    let want = [words(&[2]), words(&[]), words(&[4]), words(&[5])];
    assert_eq!(by_fn, want);
    assert!(!s.by_fn.contains_key("init"));
}

// TRLC-LINKS: REQ-TC-869
/// A copy of a function with the fact inside its caller would change the instance without the
/// words of the function's kernel: with a reserve none is inlined.
#[test]
fn functions_with_a_reserve_stay_whole() {
    let mut m = sir::parse_module(MODULE).unwrap();
    survey(&mut m);
    assert!(m.funcs.iter().all(|f| f.attrs.noinline), "{m}");
}

// TRLC-LINKS: REQ-TC-869
/// The instance passed to a function without the fact may be written anywhere, and
/// reserve facts that differ give no reserve.
#[test]
fn what_the_survey_cannot_follow() {
    let leak = MODULE.replace("call @_host(%2)", "call @_host(%0)");
    let s = survey_of(&sir::parse_module(&leak).unwrap());
    assert!(s.by_fn["ui"].all);
    let other = MODULE.replacen("reserve %0 8 4", "reserve %0 8 3", 1);
    assert_eq!(survey_of(&sir::parse_module(&other).unwrap()).reserve, None);
}

// TRLC-LINKS: REQ-TC-930
/// The part in program memory: `reserve %k OFF WORDS pm AT WORDS` reads and prints, the
/// survey keeps it while no function with the fact writes word `AT` (an `init` function's
/// store counts), and drops it when one does, when the facts differ, or when `AT` is a word
/// of the reserve.
#[test]
fn the_part_in_program_memory() {
    let pm = MODULE.replace("reserve %0 8 4", "reserve %0 8 4 pm 6 32");
    let m = sir::parse_module(&pm).unwrap();
    let r = m.func("compute").unwrap().attrs.reserve.unwrap();
    assert_eq!(r.pm, Some(sir::PmReserve { at: 6, words: 32 }));
    let text = m.to_string();
    assert!(text.contains("export reserve %0 8 4 pm 6 32 {"), "{text}");
    assert_eq!(sir::parse_module(&text).unwrap(), m);
    assert_eq!(survey_of(&m).pm, Some((6, 32)));
    // `compute` stores word 5, `init` words 0 and 1, `set` word 4, `ui` passes out 2.
    for at in [5, 0, 4, 2] {
        let w = pm.replace("pm 6 32", &format!("pm {at} 32"));
        assert_eq!(survey_of(&sir::parse_module(&w).unwrap()).pm, None, "{at}");
    }
    let inside = pm.replace("pm 6 32", "pm 9 32");
    assert_eq!(survey_of(&sir::parse_module(&inside).unwrap()).pm, None);
    let other = pm.replacen("pm 6 32", "pm 6 16", 1);
    assert_eq!(survey_of(&sir::parse_module(&other).unwrap()).reserve, None);
}
