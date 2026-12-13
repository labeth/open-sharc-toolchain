// SPDX-License-Identifier: GPL-3.0-or-later
//! `lanes` facts (crate::lanecheck): text form with channels, verifier rules, and the
//! interpreter's run-time check that no lane's value reaches another lane of its group.

use sir::interp::Trap;
use sir::{parse_module, verify_module, Interp, Val};

/// Two lanes of two words each (words 0..2 and 2..4 of the state), a ring over lane 1's words,
/// a word outside the lanes (`@mix`) and a helper. `BODY` is the code under test; `%1` is
/// lane 0's first word, `%3` lane 1's first word, `%5`/`%7` their second words.
const TWO: &str = "\
global @st: dm 4
global @mix: dm 1
func @id(f32) -> f32 {
bb0(%0: f32):
  ret %0
}
func @step(ptr.dm noalias 4) ring %0 2 2 0 lanes %0 2 [0 2] in [0 1] out [1 0] {
bb0(%0: ptr.dm):
  %1: f32 = load %0
  %2: i32 = const 2
  %3: ptr.dm = ptradd %0, %2
  %4: i32 = const 1
  %5: ptr.dm = ptradd %0, %4
  %6: i32 = const 3
  %7: ptr.dm = ptradd %0, %6
  %8: f32 = load %3
  %9: ptr.dm = addr @mix
  BODY
}
func @main() -> i32 export {
bb0():
  %0: ptr.dm = addr @st
  call @step(%0)
  call @step(%0)
  %1: i32 = const 0
  ret %1
}
";

fn module(body: &str) -> sir::Module {
    let src = TWO.replace("BODY", body);
    let m = parse_module(&src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    verify_module(&m).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    m
}

fn run(body: &str) -> Result<Option<Val>, Trap> {
    let m = module(body);
    let mut it = Interp::new(&m);
    it.enable_fact_checks();
    it.call("main", &[])
}

fn broken(body: &str) {
    match run(body) {
        Err(Trap::Fact(e)) => assert!(e.contains("lanes"), "{}", e),
        r => panic!("not caught ({:?}):\n{}", r, body),
    }
}

// TRLC-LINKS: REQ-TC-153
#[test]
fn lanes_with_channels_survive_a_text_round_trip() {
    let m = module("ret");
    let text = m.to_string();
    assert!(
        text.contains("ring %0 2 2 0 lanes %0 2 [0 2] in [0 1] out [1 0] {"),
        "{}",
        text
    );
    assert_eq!(parse_module(&text).unwrap(), m);
    let l = &m.func("step").unwrap().attrs.lanes[0];
    assert_eq!((l.ins.clone(), l.outs.clone()), (vec![0, 1], vec![1, 0]));
    let bare = parse_module(
        &TWO.replace(" in [0 1] out [1 0]", "")
            .replace("BODY", "ret"),
    )
    .unwrap();
    assert!(bare.func("step").unwrap().attrs.lanes[0].ins.is_empty());
}

// TRLC-LINKS: REQ-TC-434
#[test]
fn verifier_rules_for_lanes() {
    let src = TWO.replace("BODY", "ret");
    let bad = [
        (src.replace("[0 2] in", "[0 1] in"), "overlaps"),
        (src.replace("in [0 1]", "in [0]"), "one channel per lane"),
        (
            src.replace("lanes %0 2 [0 2]", "lanes %0 2 [0 3]"),
            "outside",
        ),
    ];
    for (s, want) in bad {
        let m = parse_module(&s).unwrap();
        let e = verify_module(&m).unwrap_err().to_string();
        assert!(e.contains(want), "{:?} not in {:?}", want, e);
    }
}

// TRLC-LINKS: REQ-TC-436
#[test]
fn independent_lanes_pass_the_check() {
    // each lane from its own words, both into the shared word, a constant under a branch on
    // lane 0 that ends before lane 1 is written, and lane 0 through a helper
    let body = "\
%10: f32 = add %1, %1
  store %5, %10
  %11: f32 = add %8, %8
  store %7, %11
  %12: f32 = add %10, %11
  store %9, %12
  %13: f32 = const 0
  %14: i1 = cmp.ge %1, %13
  cbr %14, bb1(), bb2()
bb1():
  store %5, %13
  br bb2()
bb2():
  %15: f32 = call @id(%1)
  store %0, %15
  store %3, %13
  ret";
    assert_eq!(run(body), Ok(Some(Val::i32(0))));
}

// TRLC-LINKS: REQ-TC-436
#[test]
fn a_flow_between_lanes_breaks_the_check() {
    // directly
    broken("%10: f32 = add %1, %8\n  store %7, %10\n  ret");
    // through the address
    broken("%10: i32 = conv %1\n  %11: i32 = and %10, %4\n  %12: ptr.dm = ptradd %3, %11\n  store %12, %8\n  ret");
    // through a helper
    broken("%10: f32 = call @id(%1)\n  store %7, %10\n  ret");
    // through a word outside the lanes
    broken("store %9, %1\n  %10: f32 = load %9\n  store %7, %10\n  ret");
    // a branch on lane 0 deciding what lane 1 holds (no data flow)
    broken(
        "\
%13: f32 = const 0
  %14: i1 = cmp.lt %1, %13
  cbr %14, bb1(), bb2(%13)
bb1():
  %15: f32 = const 1
  br bb2(%15)
bb2(%16: f32):
  store %7, %16
  ret",
    );
    // a store inside such a branch (taken: lane 0 holds 0)
    broken(
        "\
%13: f32 = const 0
  %14: i1 = cmp.ge %1, %13
  cbr %14, bb1(), bb2()
bb1():
  store %7, %13
  br bb2()
bb2():
  ret",
    );
    // without the checks the same program runs
    let m = module("%10: f32 = add %1, %8\n  store %7, %10\n  ret");
    assert!(Interp::new(&m).call("main", &[]).is_ok());
}

/// [`TWO`] with the lanes interleaved: lane 0's words 0 and 2, lane 1's words 1 and 3.
fn interleaved(body: &str) -> String {
    TWO.replace(
        "ring %0 2 2 0 lanes %0 2 [0 2] in [0 1] out [1 0]",
        "lanes %0 2 [0 1] in [0 1] out [1 0] stride [2 2]",
    )
    .replace("BODY", body)
}

// TRLC-LINKS: REQ-TC-176
#[test]
fn interleaved_lanes_round_trip_verify_and_check() {
    let src = interleaved("ret");
    let m = parse_module(&src).unwrap();
    verify_module(&m).unwrap();
    assert_eq!(parse_module(&m.to_string()).unwrap(), m);
    assert_eq!(m.func("step").unwrap().attrs.lanes[0].strides, vec![2, 2]);
    // a stride-2 lane needs its pair at the next word
    let alone = src.replace(
        "[0 1] in [0 1] out [1 0] stride [2 2]",
        "[0 2] stride [2 2]",
    );
    let e = verify_module(&parse_module(&alone).unwrap()).unwrap_err();
    assert!(e.to_string().contains("pair"), "{e}");
    let check = |body: &str| {
        let m = parse_module(&interleaved(body)).unwrap();
        let mut it = Interp::new(&m);
        it.enable_fact_checks();
        it.call("main", &[])
    };
    // word 2 (%3) is lane 0's own second word now; word 1 (%5) is lane 1's
    assert!(check("store %3, %1\n  ret").is_ok());
    match check("store %5, %1\n  ret") {
        Err(Trap::Fact(e)) => assert!(e.contains("lanes"), "{}", e),
        r => panic!("not caught: {:?}", r),
    }
}
