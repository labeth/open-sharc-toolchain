// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The machine-IR check with index windows (sharc-cc `window`), reduced from the two run-2
//! counterexamples (faust_sir lanes_svf.sir at `mir:windows`, lanesimd AdditiveSynth.c at
//! `mir:slotfill`):
//!
//! * a PEy read-back `Rd = Ss` touches no DAG register, so a callee-saved register that only
//!   the transformed side uses as a window (and restores from the frame before returning)
//!   does not make the states differ there;
//! * a register that is a window of a pointer in one place and of the frame in another, and
//!   whose caller's value the prologue saves, keeps the frame private: a frame store may
//!   trade places with a load through a pointer argument.
//!
//! The seeded variants (no restore; the frame window copied into a data register; a frame
//! address copied in the prologue) stay counterexamples.

use sharc_cc::mir::{Addr, MFunc, Reg, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

use Reg::{I, R};

fn st(r: Reg, b: Reg, o: i32) -> MI {
    MI::St(r, false, Addr::Off(b, o))
}

fn ld(r: Reg, b: Reg, o: i32) -> MI {
    MI::Ld(r, false, Addr::Off(b, o))
}

fn func(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "_t".into(),
        insts,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-388
fn verdict(before: Vec<MI>, after: Vec<MI>) -> MirVerdict {
    check(&func(before), &func(after), 2)
}

/// Saves I0, (in `after` only) makes it a window, reads back a PEy register, restores I0.
fn read_back(window: bool, restore: bool) -> Vec<MI> {
    let mut v = vec![
        MI::Modify(I(7), I(7), -4),
        MI::Mov(None, R(2), I(0)),
        st(R(2), I(6), -2),
        MI::Mov(None, I(4), R(4)),
    ];
    if window {
        v.push(MI::Modify(I(0), I(4), 66));
    }
    v.push(MI::FromS(R(0), R(8)));
    v.push(ld(R(2), I(6), -2));
    if restore {
        v.push(MI::Mov(None, I(0), R(2)));
    }
    v.push(MI::Ret);
    v
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn a_window_live_across_a_read_back_is_proven() {
    let v = verdict(read_back(false, true), read_back(true, true));
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn a_window_not_restored_is_a_counterexample() {
    let v = verdict(read_back(false, true), read_back(true, false));
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}

/// I3 saved by the prologue, a window of the pointer argument, then (after a label) a window
/// of the frame; `extra` goes right after the frame window; the frame store and the pointer
/// load in the order `swap` gives; I3 restored.
fn reused(prologue: Vec<MI>, extra: Vec<MI>, swap: bool) -> Vec<MI> {
    let mut v = vec![
        MI::Modify(I(7), I(7), -8),
        MI::Mov(None, R(2), I(3)),
        st(R(2), I(6), -2),
        MI::Mov(None, I(4), R(4)),
    ];
    v.extend(prologue);
    v.push(MI::Label(1));
    v.push(MI::Modify(I(3), I(4), 64));
    v.push(ld(R(1), I(3), 0));
    v.push(MI::Modify(I(3), I(6), -5));
    v.extend(extra);
    let (x, y) = (st(R(5), I(3), 1), ld(R(0), I(4), 3));
    if swap {
        v.extend([y, x]);
    } else {
        v.extend([x, y]);
    }
    v.extend([ld(R(2), I(6), -2), MI::Mov(None, I(3), R(2)), MI::Ret]);
    v
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn a_frame_store_passes_a_pointer_load_with_a_reused_window() {
    let v = verdict(reused(vec![], vec![], false), reused(vec![], vec![], true));
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn a_frame_window_copied_to_a_data_register_is_a_counterexample() {
    let leak = vec![MI::Mov(None, R(9), I(3))];
    let v = verdict(
        reused(vec![], leak.clone(), false),
        reused(vec![], leak, true),
    );
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn a_frame_address_copied_in_the_prologue_is_a_counterexample() {
    let leak = vec![MI::Modify(I(3), I(6), -5), MI::Mov(None, R(9), I(3))];
    let v = verdict(
        reused(leak.clone(), vec![], false),
        reused(leak, vec![], true),
    );
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}

/// Caller-saved window in I4 across `RFRAME`: normal functions need not restore I4 at return
/// (docs/abi.md); interrupt handlers must preserve it.
fn caller_saved_window(after: bool, interrupt: bool) -> MFunc {
    let mut insts = if after {
        vec![MI::Modify(I(4), I(6), -22), ld(R(0), I(4), -10)]
    } else {
        vec![ld(R(0), I(6), -32)]
    };
    insts.extend([MI::JumpInd(Reg::M(14), I(12), true), MI::Nop, MI::Rframe]);
    MFunc {
        name: "_w".into(),
        insts,
        interrupt,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn caller_saved_window_at_return_is_proven() {
    let v = check(
        &caller_saved_window(false, false),
        &caller_saved_window(true, false),
        2,
    );
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-388
#[test]
fn interrupt_caller_saved_window_is_a_counterexample() {
    let v = check(
        &caller_saved_window(false, true),
        &caller_saved_window(true, true),
        2,
    );
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}
