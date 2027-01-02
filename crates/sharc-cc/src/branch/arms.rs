// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Arms and loop tests placed so that the ordinary path falls through: unlikely arms and
//! countdowns out of line, the zero-trip test repeated at the latch.

use super::{back_jumps, do_depth, label_positions, label_ref_counts, leaves, move_arm};
use crate::mir::{Addr, Cc, Comp, MFunc, Op1, Reg, MI};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-133
/// A short arm reached only if both comparisons hold (e.g. saturation)
/// should not force a taken branch on every ordinary sample. Move it
/// after rotation: its jump back to the join is not a loop latch.
pub(super) fn move_unlikely_arms(mf: &mut MFunc) {
    if leaves(&mf.insts).is_none() {
        return;
    }
    let depth = do_depth(&mf.insts);
    for k in (1..mf.insts.len()).rev() {
        if depth[k] != 0 {
            continue;
        }
        if let Some((cc, len)) = unlikely_arm(&mf.insts[k - 1..]) {
            move_arm(mf, (k, cc, k + 1 + len));
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// For a compare and a jump over an arm to move out of line: the jump's condition and the
/// length of the arm.
fn unlikely_arm(code: &[MI]) -> Option<(Cc, usize)> {
    match code {
        [MI::Comp(Some(guard), Comp::FComp(..)), MI::Jump(Some(cc), next, false), MI::Ld(..) | MI::Li(..), MI::Jump(None, _, false), MI::Label(l), ..]
            if next == l && guard.invert() == *cc =>
        {
            Some((*cc, 2))
        }
        // Prefer the first interval of a piecewise curve over the
        // nested range checks when both other arms jump to the join.
        [MI::Comp(None, Comp::FComp(x, _)), MI::Jump(Some(Cc::Le), arm, false), body @ ..] if matches!(body, [MI::Ld(..), MI::Comp(None, Comp::FComp(y, _)), MI::Jump(Some(Cc::Lt), _, false), ..] if x == y) =>
        {
            let n = body.iter().take(32).position(|m| *m == MI::Label(*arm))?;
            let body = &body[..n];
            let mode_or_loop = |m: &MI| matches!(m, MI::Do(..) | MI::SimdOn(..) | MI::SimdOff(..));
            let jumps_back = matches!(body.last(), Some(MI::Jump(None, _, false)));
            (jumps_back && !body.iter().any(mode_or_loop)).then_some((Cc::Le, n))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// Keep the zero-trip check, but repeat its unsigned compare at the latch
/// so the last iteration falls through instead of taking two jumps.
pub(super) fn test_at_latch(mf: &mut MFunc) {
    let pos = label_positions(&mf.insts);
    for (h, end) in back_jumps(&mf.insts, &pos).into_iter().rev() {
        let Some(cmp) = head_test(&mf.insts, h, end) else {
            continue;
        };
        let body = mf.new_label();
        let early = modifier_dies(&mf.insts[h + 3], &mf.insts[end + 2..]);
        mf.insts
            .splice(end..=end, [cmp, MI::Jump(Some(Cc::Lt), body, false)]);
        if early {
            mf.insts.insert(end, mf.insts[h + 3].clone());
            mf.insts[h + 1..=h + 3].rotate_right(1);
        }
        mf.insts.insert(h + 3 + usize::from(early), MI::Label(body));
    }
}

// TRLC-LINKS: REQ-TC-133
/// The compare at the head `h` of a straight-line loop that the jump at `end` closes and that
/// is left at the head for the code right after that jump.
fn head_test(insts: &[MI], h: usize, end: usize) -> Option<MI> {
    let [MI::Label(head), cmp @ MI::Comp(None, Comp::CompU(..)), MI::Jump(Some(Cc::Ge), exit, false), ..] =
        &insts[h..end]
    else {
        return None;
    };
    let closes =
        insts[end] == MI::Jump(None, *head, false) && insts.get(end + 1) == Some(&MI::Label(*exit));
    let splits = |i: &MI| {
        i.is_branch()
            || matches!(
                i,
                MI::Label(_) | MI::Do(..) | MI::LoopEnd(_) | MI::SimdOn(..)
            )
    };
    let straight = end > h + 3 && !insts[h + 3..end].iter().any(splits);
    (closes && straight).then(|| cmp.clone())
}

// TRLC-LINKS: REQ-TC-133
/// Issue the modifier alongside the compare (PGR 4-111). Both
/// zero-trip and final exits must overwrite it before its next use.
fn modifier_dies(first: &MI, after: &[MI]) -> bool {
    let MI::Mov(None, m @ Reg::M(_), Reg::R(_)) = first else {
        return false;
    };
    after
        .iter()
        .take_while(|i| matches!(i, MI::Comp(None, _) | MI::Mov(None, _, _)))
        .take_while(|i| !i.defs_uses().1.contains(m))
        .any(|i| matches!(i, MI::Mov(None, d, _) if d == m))
}

/// The place for cold code in each open hardware loop: behind the last plain jump.
#[derive(Default)]
struct Gaps {
    gap: Option<usize>,
    outer: Vec<Option<usize>>,
    simd: bool,
}

impl Gaps {
    // TRLC-LINKS: REQ-TC-133
    /// Passes `mi`, which `next` follows; whether it is a conditional jump with a gap before
    /// it in the same loop.
    fn step(&mut self, mi: &MI, next: usize) -> bool {
        match mi {
            MI::Do(..) => self.outer.push(self.gap.take()),
            MI::LoopEnd(_) => self.gap = self.outer.pop().flatten(),
            MI::SimdOn(..) | MI::SimdOff(_) => self.simd = matches!(mi, MI::SimdOn(..)),
            MI::Jump(cc, _, false) if !self.simd => match cc {
                Some(_) => return self.gap.is_some(),
                None if !self.outer.is_empty() => self.gap = Some(next),
                None => {}
            },
            _ => {}
        }
        false
    }
}

/// A reload/countdown diamond of [`DIAMOND`] instructions.
struct Countdown {
    /// The condition of the jump to the reload, and the label of the countdown arm.
    reload: Cc,
    inner: u32,
    join: u32,
    count: Reg,
    /// `PASS count`, the default move, the guarded load and the guarded decrement.
    steps: [MI; 4],
    /// The reload replaces the previous count without using it.
    replaces_count: bool,
}

/// The instructions of the diamond [`countdown_at`] matches.
const DIAMOND: usize = 10;

// TRLC-LINKS: REQ-TC-133
/// The diamond at the start of `code`.
fn countdown_at(code: &[MI], refs: &BTreeMap<u32, usize>) -> Option<Countdown> {
    let (test, arms) = code.split_at_checked(3)?;
    let [MI::Jump(Some(cc), fast, false), test @ MI::Comp(None, Comp::Op1(Op1::Pass, _, count)), MI::Jump(Some(Cc::Gt), more, false)] =
        test
    else {
        return None;
    };
    let [MI::Ld(dst @ Reg::R(_), pm, addr @ Addr::Off(Reg::I(_), -32..=31)), MI::Jump(None, exit, false), MI::Label(inner), arms @ ..] =
        arms
    else {
        return None;
    };
    let [MI::Comp(None, dec @ Comp::Op1(Op1::Dec, d, s)), mov @ MI::Mov(None, out, src @ Reg::R(_)), MI::Jump(None, end, false), reload @ ..] =
        arms
    else {
        return None;
    };
    let [MI::Label(arm), first @ MI::Ld(..), second @ MI::Ld(..), MI::Label(join), ..] = reload
    else {
        return None;
    };
    let arms_meet = [fast, more, end, exit] == [arm, inner, join, join]
        && [arm, inner].iter().all(|l| refs.get(l) == Some(&1));
    let counts_down = [dst, d, s] == [out, count, count] && ![src, out].contains(&count);
    (arms_meet && counts_down).then(|| Countdown {
        reload: *cc,
        inner: *inner,
        join: *join,
        count: *count,
        steps: [
            test.clone(),
            mov.clone(),
            MI::LdIf(Cc::Le, *dst, *pm, addr.clone()),
            MI::Comp(Some(Cc::Gt), dec.clone()),
        ],
        replaces_count: matches!(first, MI::Ld(Reg::R(_), _, Addr::Off(..)))
            && matches!(second, MI::Ld(r, _, Addr::Off(..)) if r == count),
    })
}

// TRLC-LINKS: REQ-TC-133
/// The nonvolatile read of `count` in `code` that can sink past independent reads to the end.
fn sinking_load(code: &[MI], count: Reg) -> Option<usize> {
    for (i, mi) in code.iter().enumerate().rev() {
        match mi {
            MI::Ld(r @ Reg::R(_), _, Addr::Off(Reg::I(_), _)) if *r == count => return Some(i),
            MI::Ld(Reg::R(_), _, Addr::Off(..))
            | MI::LdIf(_, Reg::R(_), _, Addr::Off(..))
            | MI::Comp(None, Comp::FComp(..) | Comp::Comp(..))
            | MI::Mov(_, Reg::R(_), Reg::R(_)) => (),
            _ => return None,
        }
        let (defs, uses) = mi.defs_uses();
        if defs.contains(&count) || uses.contains(&count) {
            return None;
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-133
/// In a reload/countdown diamond, keep the two reloads on the direct path.
/// Put the other arm after an existing jump inside the same hardware loop.
/// A predicated load and decrement there replace the second branch. Neither
/// the default move nor the load changes the PASS flags (PGR 4-37, 9-22).
pub(super) fn fold_countdown(mf: &mut MFunc) {
    let refs = label_ref_counts(&mf.insts);
    let mut gaps = Gaps::default();
    let mut k = 0;
    while k < mf.insts.len() {
        let start = k;
        k += 1;
        if !gaps.step(&mf.insts[start], k) {
            continue;
        }
        let Some(c) = countdown_at(&mf.insts[start..], &refs) else {
            continue;
        };
        if let Some(at) = gaps.gap.take() {
            move_countdown(mf, c, (at, start));
            k = start + 7;
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// Moves the countdown arm of the diamond at `start` to `at`, with the load of the previous
/// count if only that arm needs it.
fn move_countdown(mf: &mut MFunc, c: Countdown, (at, start): (usize, usize)) {
    let old = c
        .replaces_count
        .then(|| sinking_load(&mf.insts[at..start], c.count))
        .flatten();
    let mut cold = vec![MI::Label(c.inner)];
    let branch = MI::Jump(Some(c.reload.invert()), c.inner, false);
    mf.insts.splice(start..start + DIAMOND, [branch]);
    cold.extend(old.map(|i| mf.insts.remove(at + i)));
    cold.extend(c.steps);
    cold.push(MI::Jump(None, c.join, false));
    mf.insts.splice(at..at, cold);
}
