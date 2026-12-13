// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The machine-IR check of slot filling on a called function whose frame the prologue reaches
//! only through I7 (Faust tape_echo `_computetape_echo` at stage slotfill, reduced): after
//! `MODIFY(I7, -58)` the word `DM(8, I7)` lies in the function's own frame, so a store to it
//! may move past a load through the pointer argument. The check measures I7 words and the
//! frame's bound from one stack pointer, the one the function was entered with (REQ-TC-548).
//! Bounds counted from the stack pointer after the prologue, applied to offsets that were
//! sometimes counted from the entry, reported the tape_echo move as a COUNTEREXAMPLE (bound
//! 0) or proved a move of `DM(80, I7)` (I6 + 20, the caller's frame) past the pointer load
//! (bound 59). Moving the store past a load of its own word, or a store into the caller's
//! frame past the pointer load, stays a counterexample.

use sharc_cc::mir::{Addr, MFunc, Reg, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

/// `DM(o, I7) = R0`: a word `o` above the stack pointer.
fn sp_store(o: i32) -> MI {
    MI::St(Reg::R(0), false, Addr::Off(Reg::I(7), o))
}

/// `R8 = DM(20, I0)`: a load through the pointer argument (I0 = R4).
fn ptr_load() -> MI {
    MI::Ld(Reg::R(8), false, Addr::Off(Reg::I(0), 20))
}

/// A called function: a 58-word frame, the pointer argument in I0, `body`, the loaded value
/// stored back through the pointer, return.
fn func(body: Vec<MI>) -> MFunc {
    let mut insts = vec![
        MI::Modify(Reg::I(7), Reg::I(7), -58),
        MI::Mov(None, Reg::I(0), Reg::R(4)),
    ];
    insts.extend(body);
    insts.push(MI::St(Reg::R(8), false, Addr::Off(Reg::I(0), 21)));
    insts.push(MI::Ret);
    MFunc {
        name: "_t".into(),
        insts,
        ..Default::default()
    }
}

/// Two straight-line bodies as functions ([`func`]) checked against each other (two loop
/// unrollings).
fn moved(before: Vec<MI>, after: Vec<MI>) -> MirVerdict {
    check(&func(before), &func(after), 2)
}

// TRLC-LINKS: REQ-TC-548
#[test]
fn a_frame_store_through_i7_passes_a_pointer_load() {
    let v = moved(vec![sp_store(8), ptr_load()], vec![ptr_load(), sp_store(8)]);
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-548
#[test]
fn a_store_past_a_load_of_its_word_is_a_counterexample() {
    let same = MI::Ld(Reg::R(8), false, Addr::Off(Reg::I(7), 8));
    let v = moved(vec![sp_store(8), same.clone()], vec![same, sp_store(8)]);
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-548
#[test]
fn a_store_into_the_callers_frame_past_a_pointer_load_is_a_counterexample() {
    let v = moved(
        vec![sp_store(80), ptr_load()],
        vec![ptr_load(), sp_store(80)],
    );
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}
