// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Layout steps that only save code: shared call tails and null exits without their
//! assignment (`-Os`).

use super::{do_depth, Flow};
use crate::mir::{Cc, Comp, Imm, MFunc, Op1, Reg, MI};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-133
/// Share calls at the ends of switch arms with the same continuation. The
/// linkage stores come from frame::push_call. Share identical argument loads
/// too, but never transfer across a hardware-loop boundary.
pub(super) fn share_call_tails(mf: &mut MFunc) {
    let mut edits = BTreeMap::new();
    for (first, i) in equal_tails(&mf.insts) {
        let prefix = common_setup(&mf.insts[..first], &mf.insts[..i]);
        let entry = first - prefix;
        let label = match edits.get(&entry) {
            Some((_, MI::Label(l))) => *l,
            _ => mf.new_label(),
        };
        edits.insert(i - prefix, (4 + prefix, MI::Jump(None, label, false)));
        edits.insert(entry, (0, MI::Label(label)));
    }
    for (i, (len, mi)) in edits.into_iter().rev() {
        mf.insts.splice(i..i + len, [mi]);
    }
}

// TRLC-LINKS: REQ-TC-133
/// The calls outside hardware loops with the same callee, linkage and continuation: each
/// after the first of its kind, with that first one before it.
fn equal_tails(insts: &[MI]) -> Vec<(usize, usize)> {
    let depth = do_depth(insts);
    let mut groups: BTreeMap<_, Vec<usize>> = BTreeMap::new();
    for (i, tail) in insts.windows(4).enumerate().filter(|(i, _)| depth[*i] == 0) {
        if let [MI::Call(name), MI::St(..), MI::St(..), MI::Jump(None, dest, false)] = tail {
            groups.entry((name, *dest)).or_default().push(i);
        }
    }
    groups
        .into_values()
        .flat_map(|sites| {
            let first = sites[0];
            sites.into_iter().skip(1).map(move |i| (first, i))
        })
        .filter(|&(first, i)| insts[first..first + 4] == insts[i..i + 4])
        .collect()
}

// TRLC-LINKS: REQ-TC-133
/// How many argument loads `a` and `b` both end with.
fn common_setup(a: &[MI], b: &[MI]) -> usize {
    let argument = |m: &MI| matches!(m, MI::Li(..) | MI::Ld(..) | MI::Mov(None, ..));
    a.iter()
        .rev()
        .zip(b.iter().rev())
        .take_while(|(a, b)| a == b && argument(a))
        .count()
}

// TRLC-LINKS: REQ-TC-133
/// A failed pointer check already has the null result in the saved register.
/// Bypass its isolated zero assignment, preserving the PASS flags (PGR 4-37).
pub(super) fn thread_zero_exits(mf: &mut MFunc) {
    if mf.insts.iter().any(|m| matches!(m, MI::SimdOn(..))) {
        return;
    }
    let flow = Flow::of(&mf.insts);
    let mut remove = Vec::new();
    for i in 2..mf.insts.len() {
        if let Some((j, dest)) = zero_exit(mf, &flow, i) {
            mf.insts[i] = MI::Jump(Some(Cc::Eq), dest, false);
            remove.push(j);
        }
    }
    remove.sort_unstable();
    for j in remove.into_iter().rev() {
        mf.insts.drain(j..j + 3);
    }
}

// TRLC-LINKS: REQ-TC-133
/// The zero assignment that the null check ending at `i` alone jumps to, and where the code
/// goes on after it.
fn zero_exit(mf: &MFunc, flow: &Flow, i: usize) -> Option<(usize, u32)> {
    let [MI::Mov(None, saved @ Reg::R(_), Reg::R(_)), MI::Comp(None, Comp::Op1(Op1::Pass, _, x)), MI::Jump(Some(Cc::Eq), l, false)] =
        mf.insts[i - 2..=i]
    else {
        return None;
    };
    let j = *flow.pos.get(&l)?;
    let forward = j > i && (flow.depth[i], flow.depth[j]) == (0, 0);
    let exclusive = flow.refs[&l] == 1 && !crate::wcet::fallback_labels(mf).any(|id| id == l);
    if saved != x || !forward || !exclusive {
        return None;
    }
    match &mf.insts[j - 1..] {
        [MI::Jump(None, _, false), MI::Label(_), MI::Li(r, Imm::Num(0)), MI::Jump(None, dest, false), ..]
            if *r == saved =>
        {
            Some((j, *dest))
        }
        _ => None,
    }
}
