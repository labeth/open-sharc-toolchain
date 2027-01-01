// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The rows to pair: a counted loop whose body does its work only where the row's tag has
//! the expected value.
use super::*;

pub(super) struct Rows {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) count: u16,
    pub(super) tags: Reg,
    pub(super) expected: Reg,
    pub(super) active: Vec<MI>,
}

/// The body of such a loop from its tag test on: the work starts at 5, the other arm at
/// `split` and the latch at `join`.
struct Row<'a> {
    code: &'a [MI],
    tag: Reg,
    tags: Reg,
    expected: Reg,
    split: usize,
    join: usize,
}

// TRLC-LINKS: REQ-TC-054
/// The rows of the loop at `start`, if they can be paired.
pub(super) fn rows(mf: &MFunc, start: usize) -> Option<Rows> {
    let (n, count, end) = counted(mf, start)?;
    let body = &mf.insts[start + 1..end];
    let labels: BTreeSet<_> = body
        .iter()
        .filter_map(|m| match m {
            MI::Label(l) => Some(*l),
            _ => None,
        })
        .collect();
    let mut outside = mf.insts[..start].iter().chain(&mf.insts[end..]);
    if outside.any(|m| matches!(m, MI::Jump(_, l, _) if labels.contains(l))) {
        return None;
    }
    let row = Row::of(mf, body)?;
    let cursors = row.cursors()?;
    let independent = row.cold_skips() && row.keeps_state(mf, (start, end), &cursors);
    if !independent || !row.keeps_tags(mf, body, (&labels, n)) {
        return None;
    }
    Some(Rows {
        start,
        end,
        count,
        tags: row.tags,
        expected: row.expected,
        active: row.active()?,
    })
}

// TRLC-LINKS: REQ-TC-054
/// The count register, the even count and the end of the hardware loop at `start`.
fn counted(mf: &MFunc, start: usize) -> Option<(Reg, u16, usize)> {
    let code = &mf.insts;
    let MI::Do(n, end_label) = code[start] else {
        return None;
    };
    let MI::Li(r, Imm::Num(count @ 16..=65535)) = code[start.checked_sub(1)?] else {
        return None;
    };
    if n != r || count % 2 != 0 || mf.no_pipeline.contains(&end_label) {
        return None;
    }
    let len = code[start..]
        .iter()
        .position(|m| *m == MI::LoopEnd(end_label))?;
    Some((n, count as u16, start + len))
}

// TRLC-LINKS: REQ-TC-054
/// `body` after the jumps to the next instruction it starts with.
fn skip_jumps(mut body: &[MI]) -> Option<&[MI]> {
    while let [MI::Label(_), MI::Jump(None, t, false), MI::Label(l), ..] = body {
        if t != l {
            return None;
        }
        body = &body[2..];
    }
    Some(body)
}

impl<'a> Row<'a> {
    // TRLC-LINKS: REQ-TC-054
    fn of(mf: &MFunc, body: &'a [MI]) -> Option<Row<'a>> {
        let code = skip_jumps(body)?;
        let [MI::Label(_), MI::Ld(tag, false, Addr::Off(tags, 0)), MI::Comp(None, Comp::CompU(a, expected)), MI::Jump(Some(Cc::Ne), cold, false), MI::Jump(None, hot, false), MI::Label(l), ..] =
            code
        else {
            return None;
        };
        let array = crate::ptr_roots::root(mf, *tags)?;
        if (tag, hot) != (a, l) || tag == expected || !mf.data_syms.contains_key(&array) {
            return None;
        }
        let split = code.iter().position(|m| m == &MI::Label(*cold))?;
        let MI::Jump(None, latch, false) = *code.get(split.checked_sub(1)?)? else {
            return None;
        };
        let join = code.iter().position(|m| m == &MI::Label(latch))?;
        (split > 5 && join > split).then_some(Row {
            code,
            tag: *tag,
            tags: *tags,
            expected: *expected,
            split,
            join,
        })
    }

    // TRLC-LINKS: REQ-TC-054
    /// The registers the latch steps, each once; the tag pointer, by one, among them.
    fn cursors(&self) -> Option<BTreeSet<Reg>> {
        let steps = &self.code[self.join + 1..];
        let only_steps = steps
            .iter()
            .all(|m| matches!(m, MI::Modify(d, s, _) if d == s));
        let cursors: BTreeSet<_> = steps.iter().flat_map(|m| m.defs_uses().0).collect();
        let tags_step = steps.contains(&MI::Modify(self.tags, self.tags, 1));
        (only_steps && tags_step && cursors.len() == steps.len()).then_some(cursors)
    }

    // TRLC-LINKS: REQ-TC-054
    /// The cold arm must be a forward skip. In particular, a loop with two
    /// different reductions selected by the tag is not a single hot trace.
    fn cold_skips(&self) -> bool {
        let ahead = |k: usize| &self.code[self.split + k + 1..=self.join];
        let cold = &self.code[self.split..self.join];
        cold.iter().enumerate().all(|(k, m)| match m {
            MI::Label(_) | MI::Comp(None, Comp::CompU(..)) => true,
            // An unsigned bypass test against zero uses PASS instead of COMPU.
            // The liveness check also covers its result register.
            MI::Comp(None, Comp::Op1(Op1::Pass, Reg::V(_), _)) => true,
            MI::Ld(_, _, Addr::Off(p, 0)) => *p == self.tags,
            MI::Jump(_, t, false) => ahead(k).contains(&MI::Label(*t)),
            _ => false,
        })
    }

    // TRLC-LINKS: REQ-TC-054
    /// Only cursor increments cross iterations or escape the loop.
    fn keeps_state(
        &self,
        mf: &MFunc,
        (start, end): (usize, usize),
        cursors: &BTreeSet<Reg>,
    ) -> bool {
        let live = crate::slp_tv::live_after(mf, start);
        let after = crate::slp_tv::live_after(mf, end);
        let carried = |r: Reg| [cursors, &live, &after].iter().any(|s| s.contains(&r));
        !self.code[..self.join]
            .iter()
            .flat_map(|m| m.defs_uses().0)
            .any(carried)
    }

    // TRLC-LINKS: REQ-TC-054
    /// Each tag is read before any branch on that row. No write may alias
    /// a future tag, and no path may change the count `n` or comparison value.
    fn keeps_tags(&self, mf: &MFunc, body: &[MI], (labels, n): (&BTreeSet<u32>, Reg)) -> bool {
        let known = |m: &MI| match m {
            MI::St(_, _, Addr::Off(p, _)) => crate::ptr_roots::apart(mf, *p, self.tags),
            MI::Jump(_, t, false) => labels.contains(t),
            _ => matches!(
                m,
                MI::Li(..)
                    | MI::Ld(..)
                    | MI::Mov(..)
                    | MI::Comp(..)
                    | MI::Do(..)
                    | MI::LoopEnd(..)
                    | MI::Label(_)
                    | MI::Nop
                    | MI::Loc(..)
                    | MI::Modify(..)
                    | MI::Bit("CLR" | "SET", crate::mir::Sys::Mode1, 0x10000)
            ),
        };
        let fixed = [self.expected, n];
        body.iter()
            .all(|m| known(m) && !m.defs_uses().0.iter().any(|d| fixed.contains(d)))
    }

    // TRLC-LINKS: REQ-TC-054
    /// The work of a row with the expected tag and the latch: it holds a loop and does not
    /// read the tag again.
    fn active(&self) -> Option<Vec<MI>> {
        let active: Vec<_> = self.code[5..self.split]
            .iter()
            .chain(&self.code[self.join..])
            .cloned()
            .collect();
        let loops = active.iter().any(|m| matches!(m, MI::Do(..)));
        let reads_tag = active.iter().any(|m| m.defs_uses().1.contains(&self.tag));
        (loops && !reads_tag).then_some(active)
    }
}
