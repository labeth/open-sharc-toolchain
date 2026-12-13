// SPDX-License-Identifier: GPL-3.0-or-later
//! Seeded broken `lanes` facts against the interpreter's lane check (crate::lanecheck,
//! bughunt3): flows from one lane into another that the check must catch.

use sir::interp::Trap;
use sir::{parse_module, verify_module, Interp};

/// Two lanes of two words (words 0..2 and 2..4 of `@st`). `@put` stores a constant through
/// a pointer it loads from `@cell`; `BODY` is the code under test in `@step` (`%1` lane 0's
/// first word, `%7` lane 1's second word's address).
const SRC: &str = "\
global @st: dm 4
global @cell: dm 1
func @put() {
bb0():
  %0: ptr.dm = addr @cell
  %1: ptr.dm = load %0
  %2: f32 = const 0
  store %1, %2
  ret
}
func @step(ptr.dm noalias 4) lanes %0 2 [0 2] {
bb0(%0: ptr.dm):
  %1: f32 = load %0
  %6: i32 = const 3
  %7: ptr.dm = ptradd %0, %6
  %10: ptr.dm = addr @cell
  store %10, %7
  %13: f32 = const 0
  %14: i1 = cmp.ge %1, %13
  cbr %14, bb1(), bb2()
bb1():
  BODY
  br bb2()
bb2():
  ret
}
func @main() -> i32 export {
bb0():
  %0: ptr.dm = addr @st
  %1: f32 = const 1
  store %0, %1
  call @step(%0)
  %2: i32 = const 0
  ret %2
}
";

// TRLC-LINKS: REQ-TC-383
fn run(body: &str) -> Result<(), String> {
    let src = SRC.replace("BODY", body);
    let m = parse_module(&src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    verify_module(&m).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    let mut it = Interp::new(&m);
    it.enable_fact_checks();
    match it.call("main", &[]) {
        Err(Trap::Fact(e)) => Err(e),
        r => {
            r.unwrap();
            Ok(())
        }
    }
}

// TRLC-LINKS: REQ-TC-383
#[test]
fn a_store_into_lane_1_under_a_branch_on_lane_0_is_caught() {
    let e = run("%15: f32 = const 1\n  store %7, %15").unwrap_err();
    assert!(e.contains("lanes"), "{}", e);
}

// TRLC-LINKS: REQ-TC-383
#[test]
fn a_callee_storing_into_lane_1_under_a_branch_on_lane_0_is_caught() {
    // The callee takes no tainted argument: only the caller's branch carries lane 0.
    let e = run("call @put()").unwrap_err();
    assert!(e.contains("lanes"), "{}", e);
}
