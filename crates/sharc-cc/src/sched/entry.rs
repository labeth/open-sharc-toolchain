// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! Facts about a loop's entry that make run-time alias tests unnecessary. Instruction
//! selection gives each access stream of a loop its own pointer register, so an in-place
//! loop (`p[k] = p[k] * g`) reads through one copy of `p` and writes through another, and the
//! pipeliner's window test ([`super::window_check`]) compares the two at run time. When both
//! registers are copies of one value in the straight-line code that alone reaches the loop,
//! their difference is 0 at compile time and the test's outcome is known: a pair whose every
//! offset difference the test would accept needs no test.

use super::{label_refs, AliasPair};
use crate::mir::{MFunc, Reg, MI};
use std::collections::BTreeMap;

/// What the backward walk from a loop knows about one register: the source of its last
/// copy before the loop and the position of that copy.
type Copy = Option<(Reg, usize)>;

// TRLC-LINKS: REQ-TC-427
/// Whether the code before position `d` can be walked back through instruction `k`: labels
/// only the jump right before them names, that jump (a fall-through), conditional jumps out,
/// and plain operations; not calls, loops or other entries.
fn passable(mf: &MFunc, refs: &BTreeMap<u32, usize>, k: usize) -> bool {
    match &mf.insts[k] {
        MI::Label(l) => {
            let n = refs.get(l).copied().unwrap_or(0);
            let prev = k.checked_sub(1).map(|j| &mf.insts[j]);
            n == 0 || (n == 1 && matches!(prev, Some(MI::Jump(None, x, false)) if x == l))
        }
        MI::Jump(None, l, false) => matches!(mf.insts.get(k + 1), Some(MI::Label(x)) if x == l),
        MI::Jump(None, ..) | MI::Call(..) | MI::CallInd(..) | MI::JumpInd(..) => false,
        MI::Do(..) | MI::LoopEnd(_) => false,
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-427, REQ-TC-054
/// The last write to either index on the unique path into the loop is `hi = lo + 1`.
pub(crate) fn adjacent_at_entry(mf: &MFunc, d: usize, (lo, hi): (Reg, Reg)) -> bool {
    use crate::mir::{Comp, Op1};
    let refs = label_refs(mf);
    for k in (0..d).rev() {
        if !passable(mf, &refs, k) {
            return false;
        }
        let defs = mf.insts[k].defs_uses().0;
        if defs.contains(&lo) || defs.contains(&hi) {
            return matches!(mf.insts[k], MI::Comp(None, Comp::Op1(Op1::Inc, h, l)) if h == hi && l == lo);
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-427
/// Records in `c` the copy at `k` if it is the first definition of `r` seen walking back;
/// false if that definition is not a copy.
fn note_copy(mf: &MFunc, (k, r): (usize, Reg), c: &mut Copy) -> bool {
    if c.is_some() || !mf.insts[k].defs_uses().0.contains(&r) {
        return true;
    }
    *c = copy_source(&mf.insts[k], r).map(|x| (x, k));
    c.is_some()
}

// TRLC-LINKS: REQ-TC-427
/// The copies `a = x` and `b = y` last before the loop at `d` in the code that alone reaches
/// it, if both are found before anything else defines `a` or `b`.
fn entry_copies(mf: &MFunc, d: usize, (a, b): (Reg, Reg)) -> Option<((Reg, usize), (Reg, usize))> {
    let refs = label_refs(mf);
    let (mut ca, mut cb): (Copy, Copy) = (None, None);
    for k in (0..d).rev() {
        let ok = passable(mf, &refs, k) && note_copy(mf, (k, a), &mut ca);
        if !(ok && note_copy(mf, (k, b), &mut cb)) {
            return None;
        }
        if let (Some(x), Some(y)) = (ca, cb) {
            return Some((x, y));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-427
/// The source of `mi` when it is the unconditional copy `r = x`.
fn copy_source(mi: &MI, r: Reg) -> Option<Reg> {
    match mi {
        MI::Mov(None, d, x) if *d == r => Some(*x),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-427
/// Whether registers `a` and `b` hold one value when the loop at `d` starts: both are copies
/// of one register `x` that nothing writes between the two copies (or one is a copy of the
/// other, which nothing writes after that copy).
pub(super) fn same_at_entry(mf: &MFunc, d: usize, (a, b): (Reg, Reg)) -> bool {
    let Some(((xa, ka), (xb, kb))) = entry_copies(mf, d, (a, b)) else {
        return false;
    };
    let unwritten = |r: Reg, from: usize, to: usize| {
        mf.insts[from + 1..to]
            .iter()
            .all(|mi| !mi.defs_uses().0.contains(&r))
    };
    if xa == xb {
        return unwritten(xa, ka.min(kb), ka.max(kb));
    }
    let a_copies_b = xa == b && unwritten(b, ka, d);
    a_copies_b || (xb == a && unwritten(a, kb, d))
}

// TRLC-LINKS: REQ-TC-427
/// Whether the window test of pair `p` ([`super::window_check`]) decides it and passes for equal
/// bases: every offset difference `c` is 0 or farther than a schedule of
/// `stages` stages reorders (with step 0: no `c` is 0).
pub(super) fn window_passes(p: &AliasPair, stages: i32) -> bool {
    if !p.by_window() {
        return false;
    }
    let reach = (stages as i64 - 1) * p.s1.abs() + p.width - 1;
    p.cs.iter().all(|c| match p.s1 {
        0 => *c != 0,
        _ => *c == 0 || c.abs() > reach,
    })
}

// TRLC-LINKS: REQ-TC-427
/// Whether pair `p` of the loop at `d` needs no run-time test: its bases hold one value at
/// the entry and the window test would pass.
pub(super) fn apart_by_entry(mf: &MFunc, (d, stages): (usize, i32), p: &AliasPair) -> bool {
    window_passes(p, stages) && same_at_entry(mf, d, (p.b1, p.b2))
}
