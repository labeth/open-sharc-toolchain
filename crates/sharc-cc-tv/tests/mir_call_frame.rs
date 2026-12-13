// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The machine-IR check across a direct call (an application's rotary block `_rt_proc` after slot
//! filling, reduced): the callee's `RFRAME` gives I6 and I7 back their values at the call, so
//! a store to an outgoing-argument word `DM(1, I7)` after the call still lies in the
//! function's private frame and may trade places with a load through a pointer argument.
//! Moving it across the call, or past an access of the same word, stays a counterexample.

use sharc_cc::mir::{Addr, MFunc, Reg, Sys, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

/// `DM(1, I7) = R3`: an outgoing-argument word.
fn arg_store() -> MI {
    MI::St(Reg::R(3), false, Addr::Off(Reg::I(7), 1))
}

/// `R0 = PM(5, I8)`: a load through a pointer argument.
fn ptr_load() -> MI {
    MI::Ld(Reg::R(0), true, Addr::Off(Reg::I(8), 5))
}

/// A direct call with its linkage pushes in the delay slots (the frame pass's form).
fn call() -> Vec<MI> {
    let push = |r: Reg| MI::St(r, false, Addr::Post(Reg::I(7), Reg::M(7)));
    vec![
        MI::Call("_g".into()),
        push(Reg::R(2)),
        push(Reg::Sys(Sys::Pc)),
    ]
}

/// A function: frame allocation, `pre`, a call, `post`, return.
fn func(pre: Vec<MI>, post: Vec<MI>) -> MFunc {
    let mut insts = vec![MI::Modify(Reg::I(7), Reg::I(7), -8)];
    insts.extend(pre);
    insts.extend(call());
    insts.extend(post);
    insts.push(MI::Ret);
    MFunc {
        name: "_t".into(),
        insts,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-387
fn verdict(before: &MFunc, after: &MFunc) -> MirVerdict {
    check(before, after, 2)
}

// TRLC-LINKS: REQ-TC-387
#[test]
fn an_argument_store_after_a_call_passes_a_pointer_load() {
    let before = func(vec![], vec![ptr_load(), arg_store()]);
    let after = func(vec![], vec![arg_store(), ptr_load()]);
    let v = verdict(&before, &after);
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-387
#[test]
fn an_argument_store_moved_across_the_call_is_a_counterexample() {
    let before = func(vec![], vec![arg_store()]);
    let after = func(vec![arg_store()], vec![]);
    let v = verdict(&before, &after);
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-387
#[test]
fn an_argument_store_past_a_load_of_its_word_is_a_counterexample() {
    let same = MI::Ld(Reg::R(0), false, Addr::Off(Reg::I(7), 1));
    let before = func(vec![], vec![same.clone(), arg_store()]);
    let after = func(vec![], vec![arg_store(), same]);
    let v = verdict(&before, &after);
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}
