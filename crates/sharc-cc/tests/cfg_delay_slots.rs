// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The control-flow graph of finished code (`sharc_cc::regalloc::cfg`): a delayed branch
//! keeps its two slots in its block, and the frame pass's return sequence ends a block, so a
//! loop laid out after a return (the second version of a versioned loop) is still a loop.

use sharc_cc::mir::{Addr, Cc, MFunc, Reg, MI};
use sharc_cc::regalloc::{cfg, natural_loops, terminator};

fn func(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "f".into(),
        insts,
        ..Default::default()
    }
}

fn inc(r: u8) -> MI {
    MI::Modify(Reg::I(r), Reg::I(r), 1)
}

// TRLC-LINKS: REQ-TC-335
/// `JUMP L (DB); s1; s2`: the slots belong to the jump's block, which goes to `L` only.
#[test]
fn delayed_jump_keeps_its_slots() {
    let mf = func(vec![
        MI::Label(1),
        inc(0),
        MI::Jump(None, 1, true),
        inc(1),
        inc(2),
        MI::Label(2),
        MI::Ret,
    ]);
    let g = cfg(&mf);
    assert_eq!(g.blocks, vec![(0, 5), (5, 7)]);
    assert_eq!(g.succs[0], vec![0]);
    assert_eq!(terminator(&mf.insts, g.blocks[0]), 2);
    assert_eq!(terminator(&mf.insts, g.blocks[1]), 6);
}

// TRLC-LINKS: REQ-TC-335
/// A conditional delayed jump continues both at its target and after its slots.
#[test]
fn conditional_delayed_jump_falls_through_after_its_slots() {
    let mf = func(vec![
        MI::Jump(Some(Cc::Lt), 9, true),
        inc(1),
        inc(2),
        inc(3),
        MI::Label(9),
        MI::Ret,
    ]);
    let g = cfg(&mf);
    assert_eq!(g.blocks, vec![(0, 3), (3, 4), (4, 6)]);
    assert_eq!(g.succs[0], vec![1, 2]);
}

// TRLC-LINKS: REQ-TC-335
/// `I12 = DM(-1, I6); JUMP (M14, I12) (DB); slot; RFRAME` returns: the loop laid out after
/// it is found (before, the return fell through into it and the loop reached the entry).
#[test]
fn loop_after_a_return_is_a_loop() {
    let mf = func(vec![
        MI::Jump(Some(Cc::Lt), 5, false),
        MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
        MI::JumpInd(Reg::M(14), Reg::I(12), true),
        inc(1),
        MI::Rframe,
        MI::Label(5),
        inc(0),
        MI::Jump(Some(Cc::Lt), 5, false),
        MI::Ret,
    ]);
    let g = cfg(&mf);
    assert!(g.succs[1].is_empty(), "the return block has no successor");
    let loops = natural_loops(&g);
    assert_eq!(loops.len(), 1);
    assert!(loops[0].1.iter().all(|b| g.blocks[*b].0 >= 5));
}

// TRLC-LINKS: REQ-TC-335
/// A DO loop after crate::peep::finish_loops (`DO L; a; L: b`, no `LoopEnd` left) is a
/// loop: the block from its end label closes it after `b`, so the code after it is not in
/// the loop. With the `LoopEnd` pseudo still in place the loop is the same.
#[test]
fn finished_do_loop_is_a_loop() {
    let body = |end: Vec<MI>| {
        [
            vec![MI::Do(Reg::R(0), 7), inc(0)],
            end,
            vec![inc(2), MI::Ret],
        ]
        .concat()
    };
    let finished = func(body(vec![MI::Label(7), inc(1)]));
    let g = cfg(&finished);
    assert_eq!(g.blocks, vec![(0, 1), (1, 2), (2, 4), (4, 6)]);
    assert_eq!(g.succs[2], vec![1, 3]);
    let loops = natural_loops(&g);
    assert_eq!(loops, vec![(1, [1, 2].into())]);
    let open = func(body(vec![inc(1), MI::LoopEnd(7)]));
    let g = cfg(&open);
    assert_eq!(natural_loops(&g), vec![(1, [1].into())]);
}
