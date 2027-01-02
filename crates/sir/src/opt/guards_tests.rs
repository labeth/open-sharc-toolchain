// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Constant edges into a guard (`bypass_constant_guard`): they skip the guard only when its
//! branch tests the compare of the block parameter (docs/architecture.md, the cleanup passes).

use super::bypass_constant_guard;
use crate::interp::{Interp, Val};
use crate::ir::{Block, Module};

/// Two constant edges into `bb3`, which branches on `COND` (its own compare or an outer flag).
const GUARD: &str = "func @f(i32, i1, i1) -> i32 export {
bb0(%0: i32, %1: i1, %2: i1):
  %3: i32 = const 0
  %4: i32 = const 7
  cbr %1, bb1(), bb2()
bb1():
  br bb3(%3)
bb2():
  br bb3(%4)
bb3(%5: i32):
  %6: i1 = cmp.ne %5, %3
  cbr COND, bb4(), bb5()
bb4():
  ret %4
bb5():
  ret %0
}
";

// TRLC-LINKS: REQ-TC-204
/// The guard branching on `cond` after the pass, and the results of `f` before and after it.
fn bypassed(cond: &str) -> (Module, Vec<Option<Val>>, Vec<Option<Val>>) {
    let mut m = crate::parse_module(&GUARD.replace("COND", cond)).unwrap();
    let before = results(&m);
    bypass_constant_guard(&mut m.funcs[0], Block(3));
    let after = results(&m);
    (m, before, after)
}

// TRLC-LINKS: REQ-TC-204
fn results(m: &Module) -> Vec<Option<Val>> {
    [(0, 0), (0, 1), (1, 0), (1, 1)]
        .iter()
        .map(|&(a, b)| {
            let args = [Val::W(41), Val::W(a), Val::W(b)];
            Interp::new(m).call("f", &args).unwrap()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-204
#[test]
fn a_constant_edge_skips_the_guard_it_decides() {
    let (m, before, after) = bypassed("%6");
    assert_eq!(before, after);
    assert!(!m.to_string().contains("cmp.ne"), "{m}");
}

// TRLC-LINKS: REQ-TC-204
#[test]
fn a_dead_compare_does_not_decide_a_branch_on_another_flag() {
    let (_, before, after) = bypassed("%2");
    assert_eq!(before, after);
}
