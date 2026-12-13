// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Event guards in a loop (research asm-ref/trk/GAP2.md row G): the event regions laid out
//! after the common path (`isel` cold layout) and the run of guards versioned on one flag
//! test (sir `evchain`). The interpreter and mirsim agree on the result and on the memory the
//! events write, with no event, single events and events on every sample.

mod common;

use sir::interp::Val;

/// A sample loop with event flags `f = a[i & 7]`, `g = a[8 + (i & 7)]`: an event region on
/// `f`, a branch on `f * g` (with a store, so it stays a branch), an event region on `g`;
/// `@a` starts as `@INIT@`.
const EVENTS: &str = "global @a: dm 16 = [@INIT@]
func @f(i32) -> i32 export {
bb0(%1: i32):
  %0: ptr.dm = addr @a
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
  %30: i32 = mul %20, %20
  %31: i32 = xor %30, %17
  %32: i32 = mul %31, %14
  %33: i32 = add %32, %20
  store %0, %33
  br bb7(%33)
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

/// [`EVENTS`] with `@a` starting as `init`.
fn events(init: &[u32]) -> String {
    let words: Vec<String> = init.iter().map(|w| w.to_string()).collect();
    EVENTS.replace("@INIT@", &words.join(", "))
}

/// No events, events of one flag, of the other, of both, and on every sample.
// TRLC-LINKS: REQ-TC-301, REQ-TC-303
#[test]
fn event_guards_in_mirsim() {
    let mut mems: Vec<Vec<u32>> = vec![vec![0; 16]];
    for k in [1usize, 6, 9, 15] {
        let mut m = vec![0; 16];
        m[k] = 3;
        mems.push(m);
    }
    mems.push((1..=16).collect());
    for mem in &mems {
        let m = sir::parse_module(&events(mem)).unwrap();
        for n in [0, 1, 9, 24] {
            common::Diff(&m).check("f", &[Val::i32(n)], &[("a", 16)]);
        }
    }
}
