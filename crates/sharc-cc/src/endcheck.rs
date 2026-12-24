// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Final check of the paths of a finished function: compilation fails if the function can run
//! on into nothing or can stop returning.
//!
//! - No path runs past the last instruction, and every branch goes to a label of the function.
//! - Where every block of the function's IR can go on to a return ([`all_return`], noted by
//!   instruction selection in [`MFunc::returns`]), every instruction can. A pass that leaves a
//!   path without its end, such as the `IDLE` and the jump to itself that stand for
//!   `unreachable`, or a loop without its exit, is found here whichever pass it was. A
//!   function that is written not to return (`for (;;);`, `__builtin_unreachable`) has such
//!   blocks in its IR and is held to the first rule only.
//!
//! The check follows branches, not values: a loop with an exit counts as one that ends.
//! Inline assembly may leave by itself, so a path through it is taken to end.

use crate::mir::{MFunc, Reg, MI};
use sir::{Function, Term};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-1616
/// The nodes of `next` (successor lists) that a path leads to from `from`.
fn reached(next: &[Vec<usize>], from: impl IntoIterator<Item = usize>) -> Vec<bool> {
    let mut seen = vec![false; next.len()];
    let mut work: Vec<usize> = from.into_iter().collect();
    while let Some(k) = work.pop() {
        if !std::mem::replace(&mut seen[k], true) {
            work.extend(&next[k]);
        }
    }
    seen
}

// TRLC-LINKS: REQ-TC-1616
/// A node that a path leads to from node 0 and that has no path to any of `ends`.
fn stuck(next: &[Vec<usize>], ends: Vec<usize>) -> Option<usize> {
    let mut back = vec![Vec::new(); next.len()];
    for (k, to) in next.iter().enumerate() {
        for t in to {
            back[*t].push(k);
        }
    }
    let ending = reached(&back, ends);
    reached(next, [0])
        .into_iter()
        .zip(ending)
        .position(|(here, ends)| here && !ends)
}

// TRLC-LINKS: REQ-TC-1616
/// Whether every block of `f` that can run can go on to a return. A block that a pass left open
/// ([`Term::Open`]) counts as one that returns: it is a mistake, not a wish of the source, so
/// the code that stands for it has to end as well.
pub(crate) fn all_return(f: &Function) -> bool {
    let next: Vec<Vec<usize>> = f
        .blocks
        .iter()
        .map(|b| {
            b.term
                .targets()
                .iter()
                .map(|t| t.block.0 as usize)
                .collect()
        })
        .collect();
    let returns = |b: &usize| matches!(f.blocks[*b].term, Term::Ret(_) | Term::Open);
    stuck(&next, (0..next.len()).filter(returns).collect()).is_none()
}

// TRLC-LINKS: REQ-TC-1616
/// Whether `m` leaves the function for good: a return, or assembly that may be one. Any other
/// indirect jump is a call (docs/abi.md) and comes back.
fn leaves(m: &MI) -> bool {
    matches!(
        m,
        MI::Ret
            | MI::Rti
            | MI::RestoreRet(_)
            | MI::JumpInd(Reg::M(14), Reg::I(12), _)
            | MI::Raw(_)
            | MI::Asm(_)
    )
}

// TRLC-LINKS: REQ-TC-1616
/// The instructions that may run after instruction `k` of `mf`; the index past the last one
/// stands for running on past the end. The delay slots of a jump that is always taken are left out.
fn successors(mf: &MFunc, labels: &BTreeMap<u32, usize>, k: usize) -> Result<Vec<usize>, String> {
    let to = |l: &u32| {
        let missing = || format!("{}: a branch to the missing label {l}", mf.name);
        labels.get(l).copied().ok_or_else(missing)
    };
    Ok(match &mf.insts[k] {
        MI::Jump(None, l, _) => vec![to(l)?],
        MI::Jump(Some(_), l, _) => vec![to(l)?, k + 1],
        m if leaves(m) => Vec::new(),
        _ => vec![k + 1],
    })
}

// TRLC-LINKS: REQ-TC-1616
/// Checks the paths of the finished function `mf` (module doc).
pub fn check(mf: &MFunc) -> Result<(), String> {
    let n = mf.insts.len();
    let label = |(k, m): (usize, &MI)| match m {
        MI::Label(l) => Some((*l, k)),
        _ => None,
    };
    let labels = mf.insts.iter().enumerate().filter_map(label).collect();
    let mut next: Vec<Vec<usize>> = (0..n)
        .map(|k| successors(mf, &labels, k))
        .collect::<Result<_, _>>()?;
    next.push(Vec::new());
    if reached(&next, [0])[n] {
        return Err(format!(
            "{}: a path runs past the last instruction",
            mf.name
        ));
    }
    if !mf.returns {
        return Ok(());
    }
    let ends = (0..n).filter(|k| leaves(&mf.insts[*k])).collect();
    match stuck(&next, ends) {
        Some(k) => Err(format!(
            "{}: a path that cannot return, at `{}`",
            mf.name,
            mf.insts[k].asm(&mf.name)
        )),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{AsmBlock, Cc};

    fn func(returns: bool, insts: Vec<MI>) -> Result<(), String> {
        check(&MFunc {
            name: "t".into(),
            returns,
            insts,
            ..Default::default()
        })
    }

    // TRLC-LINKS: REQ-TC-1616
    /// A jump to itself on one side of a branch, as `unreachable` is written.
    #[test]
    fn a_path_that_cannot_return() {
        let side = |last: MI| {
            vec![
                MI::Jump(Some(Cc::Eq), 1, false),
                MI::Ret,
                MI::Label(1),
                MI::Idle,
                last,
            ]
        };
        let stays = side(MI::Jump(None, 1, false));
        let e = func(true, stays.clone()).unwrap_err();
        assert!(e.contains("cannot return"), "{e}");
        func(false, stays).unwrap();
        func(true, side(MI::Ret)).unwrap();
    }

    // TRLC-LINKS: REQ-TC-1616
    /// The end of the code is reached by falling through, by a branch not taken and after a call.
    #[test]
    fn a_path_past_the_end() {
        let call = MI::JumpInd(Reg::M(13), Reg::I(12), true);
        for last in [MI::Nop, MI::Jump(Some(Cc::Eq), 1, false), call] {
            let e = func(false, vec![MI::Label(1), last.clone()]).unwrap_err();
            assert!(e.contains("past the last"), "{last:?}: {e}");
        }
        let back = MI::JumpInd(Reg::M(14), Reg::I(12), true);
        for last in [MI::Ret, MI::Rti, MI::RestoreRet(2), back] {
            func(true, vec![last, MI::Nop, MI::Nop]).unwrap();
        }
        func(
            false,
            vec![MI::Label(1), MI::Jump(None, 1, true), MI::Nop, MI::Nop],
        )
        .unwrap();
        let assembly = AsmBlock {
            template: "RTS;".into(),
            ops: Vec::new(),
            clobbers: Vec::new(),
        };
        for last in [MI::Raw("RTS;".into()), MI::Asm(Box::new(assembly))] {
            func(true, vec![last]).unwrap();
        }
    }

    // TRLC-LINKS: REQ-TC-1616
    #[test]
    fn a_missing_label() {
        let e = func(false, vec![MI::Jump(None, 7, false)]).unwrap_err();
        assert!(e.contains("missing label 7"), "{e}");
    }

    // TRLC-LINKS: REQ-TC-1616
    #[test]
    fn functions_that_are_written_not_to_return() {
        let returns = |body: &str| {
            let src = format!("void f(int n) {{ {body} }}");
            let tu = cfront::parse(&src, "e.c", &cfront::Options::default()).unwrap();
            all_return(&cfront::lower::lower_opts(&tu, false, false).unwrap().funcs[0])
        };
        assert!(returns("while (n) n--;"));
        assert!(!returns("for (;;) ;"));
        assert!(!returns("if (n) for (;;) ;"));
        assert!(!returns("if (n) __builtin_unreachable();"));
    }

    // TRLC-LINKS: REQ-TC-1612, REQ-TC-1616
    /// A block that a pass forgot is none of the source's: its function is held to both rules.
    #[test]
    fn an_open_block_is_not_a_wish_of_the_source() {
        let text = "func @f(i1) {\nbb0(%0: i1):\n  cbr %0, bb1(), bb2()\nbb1():\n  ret\nbb2():\n  unreachable\n}\n";
        let mut m = sir::text::parse_module(text).unwrap();
        assert!(!all_return(&m.funcs[0]));
        m.funcs[0].blocks[2].term = Term::Open;
        assert!(all_return(&m.funcs[0]));
    }
}
