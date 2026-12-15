// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Chain pointers in the straight-line passes of a multi-stage loop (docs/design/ksyn.md
//! section 2, `emit`, REQ-TC-841): the prologue, the epilogue and the entries without the
//! loop run only some stages of each pass, so a chain skips the accesses of the others and
//! its post-modify walk breaks. The emitter tracks where every chain points (a word address
//! in the frame of the pass numbers: the entry's first iteration, or after the loop the
//! count) and, before an instruction that reads a chain (an access of its own, an access
//! riding on it by offset, or a guard whose routine gets the pointers), moves it with one
//! `MODIFY` to where the steady body would point it there. A chain whose accesses run in
//! body order through the passes (every one-stage kernel) needs no move.

use crate::addr::Place;
use crate::desc::RegionKind;
use crate::emit::Em;
use crate::ir::Kind;

impl Em<'_> {
    // TRLC-LINKS: REQ-TC-841
    /// Where chain `c` points before body position `q` of pass `b` when every pass runs
    /// whole: its next access (from `q` on, else the first of pass `b + 1`).
    pub(crate) fn view(&self, c: usize, b: i64, q: i32) -> i64 {
        let ch = &self.a.chains[c];
        let next = ch.parts.iter().copied().find(|&p| self.q_of(p) >= q);
        let (p, pass) = next.map_or((ch.parts[0], b + 1), |p| (p, b));
        (pass - self.sigma(p)) * ch.adv + self.a.word[p]
    }

    // TRLC-LINKS: REQ-TC-841
    /// Track the chains from the entry: each at its start.
    pub(crate) fn track_entry(&mut self) {
        self.ptr = Some(self.a.chains.iter().map(|c| c.start).collect());
    }

    // TRLC-LINKS: REQ-TC-841
    /// Track the chains from body position 0 of pass `b` of a whole loop.
    pub(crate) fn track_at(&mut self, b: i64) {
        let at = (0..self.a.chains.len())
            .map(|c| {
                if self.moving(c) {
                    self.view(c, b, 0)
                } else {
                    0
                }
            })
            .collect();
        self.ptr = Some(at);
    }

    // TRLC-LINKS: REQ-TC-841
    /// Whether chain `c` has accesses (a gather's chain never moves).
    fn moving(&self, c: usize) -> bool {
        !self.a.chains[c].parts.is_empty()
    }

    // TRLC-LINKS: REQ-TC-841
    /// Before the instruction at body position `q` of pass `b` that runs `parts`: the
    /// chains it reads where the steady body points them (a guard's instruction: every
    /// chain, where it points at the call after the instruction).
    pub(crate) fn sync(&mut self, b: i64, q: i32, parts: &[usize]) {
        if self.ptr.is_none() {
            return;
        }
        let guard = parts
            .iter()
            .any(|&p| self.cx.g.ops[self.s.parts[p].op].kind == Kind::Guard);
        for c in 0..self.a.chains.len() {
            if !self.moving(c) {
                continue;
            }
            let ireg = self.a.chains[c].ireg;
            let own = parts.iter().any(|p| self.a.chains[c].parts.contains(p));
            let ride = parts
                .iter()
                .any(|&p| self.a.off[p].is_some_and(|(i, _)| i == ireg));
            let at = match (own || ride, guard) {
                (true, _) => self.view(c, b, q),
                (false, true) => self.view(c, b, q + 1),
                (false, false) => continue,
            };
            self.move_chain(c, at);
        }
    }

    // TRLC-LINKS: REQ-TC-841
    /// After the instruction at body position `q` of pass `b` that ran `parts`: the chains
    /// it post-modified point at their next access.
    pub(crate) fn advance(&mut self, b: i64, q: i32, parts: &[usize]) {
        let moved: Vec<usize> = (0..self.a.chains.len())
            .filter(|&c| parts.iter().any(|p| self.a.chains[c].parts.contains(p)))
            .collect();
        for c in moved {
            let at = self.view(c, b, q + 1);
            if let Some(cur) = self.ptr.as_mut() {
                cur[c] = at;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-841
    /// Every chain where the steady body points it at body position 0 of pass `b` (the
    /// loop's first pass), then stop tracking.
    pub(crate) fn settle(&mut self, b: i64) {
        for c in 0..self.a.chains.len() {
            if self.moving(c) {
                let at = self.view(c, b, 0);
                self.move_chain(c, at);
            }
        }
        self.ptr = None;
    }

    // TRLC-LINKS: REQ-TC-841
    /// After the last pass of `m` iterations (the frame's iteration 0 counted): each ring
    /// chain at its start for iteration `m` (where the exit's phase reads it), then stop
    /// tracking.
    pub(crate) fn park(&mut self, m: i64) {
        for c in 0..self.a.chains.len() {
            let ch = &self.a.chains[c];
            let ring = matches!(ch.place, Place::Block(b)
                if matches!(self.cx.d.regions[self.l.blocks[b].region].kind, RegionKind::Ring { .. }));
            if self.moving(c) && ring {
                let at = ch.start + m * ch.adv;
                self.move_chain(c, at);
            }
        }
        self.ptr = None;
    }

    // TRLC-LINKS: REQ-TC-940
    /// After the last pass of `m` iterations of a budgeted segment: move every moving chain
    /// to its start for iteration `m` (so a forced fire finds chains at `c.start` just as
    /// `dispatch` does, and ring chains are ready for `exit_state`), then stop tracking.
    pub(crate) fn park_all(&mut self, m: i64) {
        for c in 0..self.a.chains.len() {
            if self.moving(c) {
                let ch = &self.a.chains[c];
                let at = ch.start + m * ch.adv;
                self.move_chain(c, at);
            }
        }
        self.ptr = None;
    }

    // TRLC-LINKS: REQ-TC-841
    /// Move chain `c` to word address `at` (one `MODIFY`, the shortest way round a
    /// block).
    fn move_chain(&mut self, c: usize, at: i64) {
        let Some(cur) = self.ptr.as_ref().map(|v| v[c]) else {
            return;
        };
        let ch = &self.a.chains[c];
        let d = match ch.len {
            Some(n) if n > 0 => {
                let lo = (at - cur).rem_euclid(n);
                if 2 * lo > n {
                    lo - n
                } else {
                    lo
                }
            }
            _ => at - cur,
        };
        if d != 0 {
            let ireg = ch.ireg;
            self.push(format!("MODIFY(I{ireg}, {d})"));
        }
        if let Some(v) = self.ptr.as_mut() {
            v[c] = at;
        }
    }
}
