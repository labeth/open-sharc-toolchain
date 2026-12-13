// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Guard marks through `sir::opt::merge_blocks`: a guard's first test entered by a plain
//! branch from the entry merges into the entry, and the merged block stays a test block, so
//! the fallback is still entered only from tests (`sir::guard::fallback_kind`) and sharc-cc
//! writes its `.wcet.guards` record.

use sir::guard::GuardKind;

/// A ring guard whose first test follows the entry's set-up (`-fcircbuf` ring versioning
/// before the jam's `merge_blocks`).
const SRC: &str = "func @f(u32, u32) -> u32 export {
bb0(%0: u32, %1: u32):
  %2: u32 = const 1
  br bb1()
bb1() guard 1 ring test:
  %3: i1 = cmp.gt %0, %2
  cbr %3, bb2(), bb3()
bb2() guard 1 ring test:
  %4: i1 = cmp.lt %1, %0
  cbr %4, bb4(), bb3()
bb3() guard 1 ring fallback:
  ret %2
bb4():
  ret %0
}
";

/// The fallback block of `f` and its guard kind, if only tests enter it.
fn fallback(f: &sir::Function) -> Vec<(usize, GuardKind)> {
    (0..f.blocks.len())
        .filter_map(|b| sir::guard::fallback_kind(f, b).map(|k| (b, k)))
        .collect()
}

// TRLC-LINKS: REQ-TC-160, REQ-TC-053
#[test]
fn merged_first_test_keeps_the_fallback_recognised() {
    let mut m = sir::parse_module(SRC).unwrap();
    let f = &mut m.funcs[0];
    assert_eq!(fallback(f).len(), 1);
    assert!(
        sir::opt::merge_blocks(f),
        "the entry and the first test merge"
    );
    assert!(f.blocks[0].wcet_guard.is_some(), "{}", f);
    let fb = fallback(f);
    assert_eq!(fb.len(), 1, "{}", f);
    assert_eq!(fb[0].1, GuardKind::Ring);
}
