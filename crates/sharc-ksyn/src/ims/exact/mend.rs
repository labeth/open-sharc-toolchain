// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Mending the best exact times (REQ-TC-905): when a solve of the whole model with its
//! register bounds spends its share of the effort, the best times solved so far (every
//! edge kept, the fewest bounds broken) are mended in neighbourhoods. Each solve fixes, by
//! assumptions, the nodes the broken bounds do not involve at their best times and frees
//! the others, within a small slice of the effort; the same model and solver serve every
//! solve, so the clauses learned stay. Better times become the best; a refuted
//! neighbourhood frees the fixed nodes its refutation used. The slices are conflicts, so
//! the result never depends on the machine.

use std::collections::BTreeSet;

use super::{Model, Opt, FILE, ROUNDS};
use crate::ims::Ims;
use sir_smt::sat::{Sat, Solver};

/// The share of the run's effort one neighbourhood solve may spend (one in this many).
const SLICES: u64 = 256;
/// The broken bounds one neighbourhood mends.
const BAND: usize = 4;

/// What one neighbourhood solve gave.
enum Mended {
    /// The times hold every bound (`true`) or break a loop-carried edge (`false`).
    Done(bool),
    /// Better times became the best: a new neighbourhood.
    Better,
    /// The model was refined (a refused placement, more bounds); the same neighbourhood.
    Refined,
}

/// The neighbourhood being mended: which band of the broken bounds, the nodes it frees,
/// the bands tried in a row without better times, and the conflicts one solve may spend.
struct Hood {
    band: usize,
    free: BTreeSet<usize>,
    misses: usize,
    slice: u64,
}

impl Hood {
    // TRLC-LINKS: REQ-TC-905
    /// On to the next band.
    fn next(&mut self) {
        self.band += 1;
        self.misses += 1;
        self.free.clear();
    }

    // TRLC-LINKS: REQ-TC-905
    /// Better times: the band starts again from them.
    fn better(&mut self) {
        self.free.clear();
        self.misses = 0;
    }

    // TRLC-LINKS: REQ-TC-905
    /// A refuted neighbourhood: the fixed options `fixed` whose assumptions the refutation
    /// used free their nodes; none: on to the next band.
    fn refuted(&mut self, fixed: &[Opt], sat: &Solver) {
        let used: Vec<usize> = (fixed.iter())
            .filter(|x| sat.failed(x.var))
            .map(|x| x.node)
            .collect();
        match used.is_empty() {
            true => self.next(),
            false => self.free.extend(used),
        }
    }
}

impl Ims<'_, '_> {
    // TRLC-LINKS: REQ-TC-903, REQ-TC-905
    /// Mend the best times in neighbourhoods within the effort `left`: the times once
    /// every bound holds, else the best times when the effort is spent
    /// ([`Ims::fall_back`]).
    pub(super) fn mend(&mut self, m: &mut Model, left: &mut u64) -> bool {
        let mut hood = Hood {
            band: 0,
            free: BTreeSet::new(),
            misses: 0,
            slice: (self.rows.p.exact / SLICES).max(1),
        };
        for _ in 0..ROUNDS {
            let Some(base) = self.mend_base(m, *left) else {
                break;
            };
            let (got, fixed) = self.hood_solve(m, (&base, &mut hood), left);
            if let Some(ok) = self.judge_hood(m, got, (&fixed, &mut hood)) {
                return ok;
            }
        }
        self.fall_back(m)
    }

    // TRLC-LINKS: REQ-TC-905
    /// The best times, put in the table, while effort is left.
    fn mend_base(&mut self, m: &Model, left: u64) -> Option<Vec<Opt>> {
        let base = m.best.as_ref().map(|b| b.1.clone()).filter(|_| left > 0)?;
        self.replay(&base).ok()?;
        Some(base)
    }

    // TRLC-LINKS: REQ-TC-905
    /// What a neighbourhood solve's answer `got` (with the options `fixed`) does: the run's
    /// result when it ends it, else the next neighbourhood.
    fn judge_hood(
        &mut self,
        m: &mut Model,
        got: Sat,
        (fixed, hood): (&[Opt], &mut Hood),
    ) -> Option<bool> {
        match got {
            Sat::Model(v) => match self.mended(m, &v) {
                Mended::Done(ok) => return Some(ok),
                Mended::Better => hood.better(),
                Mended::Refined => {}
            },
            Sat::Unsat => hood.refuted(fixed, &m.sat),
            Sat::Unknown => hood.next(),
            Sat::Capped => return Some(self.cap_hit()),
        }
        None
    }

    // TRLC-LINKS: REQ-TC-905, REQ-TC-909
    /// One neighbourhood solve around the best times `base` (in the table): a band of
    /// [`BAND`] of the bounds they break; those bounds and every bound they keep hold, the
    /// others are let go; the nodes of the values live in the band's rows are free, the
    /// others fixed at their options in `base`. After every band missed in a row each solve
    /// may spend four times more. The answer and the fixed options.
    fn hood_solve(
        &self,
        m: &mut Model,
        (base, hood): (&[Opt], &mut Hood),
        left: &mut u64,
    ) -> (Sat, Vec<Opt>) {
        let over = self.over_keys(m);
        let bands = over.len().div_ceil(BAND).max(1);
        if hood.misses > bands {
            hood.slice = hood.slice.saturating_mul(4);
            hood.misses = 0;
        }
        let start = hood.band % bands * BAND;
        let keys = &over[start..(start + BAND).min(over.len())];
        hood.free.extend(self.crowding(m, keys));
        let mut fixed: Vec<Opt> = (base.iter())
            .filter(|x| !hood.free.contains(&x.node))
            .copied()
            .collect();
        let nodes: Vec<usize> = base.iter().map(|x| x.node).collect();
        fixed.extend(self.skips_held(m, (&nodes, &hood.free)));
        let held = (m.bounded.iter())
            .filter(|(k, _)| keys.contains(k) || !over.contains(k))
            .map(|(_, &a)| a);
        let assume: Vec<i32> = fixed.iter().map(|x| x.var).chain(held).collect();
        let got = m.solve(left, (&assume, hood.slice), self.rows.p.cap());
        (got, fixed)
    }

    // TRLC-LINKS: REQ-TC-898
    /// A solve stopped by the wall-clock safety cap: the run fails, the note says so.
    pub(super) fn cap_hit(&mut self) -> bool {
        self.capped = true;
        self.note = format!(
            "exact: a SAT solve hit the wall-clock safety cap ({} ms)",
            self.rows.p.cap()
        );
        false
    }

    // TRLC-LINKS: REQ-TC-903, REQ-TC-905
    /// The times of a neighbourhood solve's model `v`, replayed and judged as a round
    /// judges them.
    fn mended(&mut self, m: &mut Model, v: &[bool]) -> Mended {
        let chosen: Vec<Opt> = (m.opts.iter())
            .copied()
            .filter(|x| v.get(x.var as usize) == Some(&true))
            .collect();
        if let Err(nogood) = self.replay(&chosen) {
            m.cnf.clauses.push(nogood);
            return Mended::Refined;
        }
        let broken = self.over_keys(m).len();
        if broken == 0 {
            self.note = "a loop-carried edge is broken".into();
            return Mended::Done(self.edges_hold());
        }
        let before = m.best.as_ref().map(|b| b.0);
        self.keep_best(m, (broken, &chosen));
        let new = self.crowded(m);
        self.live_rows(m, &new);
        match m.best.as_ref().map(|b| b.0) != before {
            true => Mended::Better,
            false => Mended::Refined,
        }
    }

    // TRLC-LINKS: REQ-TC-905, REQ-TC-909
    /// The nodes the bounds `keys` involve in the placed times: the writer and the readers
    /// of each value of the bound's group (or of any, for the file) live in its row.
    fn crowding(&self, m: &Model, keys: &[(u16, usize)]) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for l in &m.lives {
            let held = self.held(l);
            let hit = |&(g, q): &(u16, usize)| (g == FILE || g == l.group) && held.contains(&q);
            if keys.iter().any(hit) {
                out.insert(l.node);
                out.extend(l.reads.iter().map(|r| r.0));
                out.extend(l.cond.iter().flat_map(|c| [c.0, c.2]));
            }
        }
        out
    }
}
