// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exact times carried across a repair (REQ-TC-906): a run of the constructive core that
//! follows a repair starts from the times of the run before it instead of from nothing. The
//! statements both descriptions share (a repair only adds statements: a second load, a
//! spill's store and reload, a value made again) are aligned; the first solve of the new
//! model fixes, by assumptions, every shared node at its carried time, bus and access form,
//! and frees the nodes a refutation used (or, when a solve spends its slice, the neighbours
//! of the free nodes) until the solve answers. When that gives times, they are the run's best
//! times (REQ-TC-903), the register bounds the run before held are held with the bounds they
//! break, and the run mends them (REQ-TC-905) within an eighth of its effort, so
//! the effort spent before the repair is not spent again and a repair costs a fraction of a
//! run. Without times from the carry the run has its whole effort, as without a carry.

use std::collections::BTreeMap;

use super::{Model, Opt};
use crate::desc::Stmt;
use crate::ims::Ims;
use crate::rows::At;
use sir_smt::sat::Sat;

/// A run seeded by carried times gets one in this many of its effort.
const WARM: u64 = 8;
/// The share of the run's effort one seeding solve may spend (one in this many).
const SLICE: u64 = 64;
/// Seeding solves (each frees the nodes its refutation used) before the run starts cold.
const TRIES: usize = 16;

/// The exact times of one run of the core, for the run after its repair: the description's
/// statements, where each node was, and the register bounds the model held.
#[derive(Clone, Debug, Default)]
pub struct Carry {
    stmts: Vec<Stmt>,
    times: Vec<Option<At>>,
    bounded: Vec<(u16, usize)>,
    /// The values of the offered second loads the times left out (REQ-TC-909).
    skipped: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-906
/// Whether statement `b` of a rewritten description is statement `a` of the description it
/// was rewritten from: values and objects keep their indices across a rewrite, so the
/// same kind with the same results (a load, a compute, a gather) or the same object (a
/// store, a scatter; a store's value may be renamed to a reload) is the same statement.
fn same(a: &Stmt, b: &Stmt) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && identity(a) == identity(b)
}

// TRLC-LINKS: REQ-TC-906
/// What names statement `s` across a rewrite: its results and object (a load, a gather),
/// its results (a compute, with its operation's name), its object and lane (a store), its
/// object (a scatter); nothing for a guard (there is one).
fn identity(s: &Stmt) -> (Vec<usize>, String) {
    match s {
        Stmt::Load { dst, obj, .. } | Stmt::Gather { dst, obj, .. } => {
            (vec![*dst, *obj], String::new())
        }
        Stmt::Op { opc, dsts, .. } => (dsts.clone(), format!("{opc:?}")),
        Stmt::Store { obj, lane, .. } => (vec![*obj], format!("{lane:?}")),
        Stmt::Scatter { obj, .. } => (vec![*obj], String::new()),
        Stmt::Guard { .. } => (Vec::new(), String::new()),
    }
}

// TRLC-LINKS: REQ-TC-906
/// For each statement of `new`, the statement of `old` it is, in order (a rewrite only
/// inserts statements; one that matches nothing is new).
pub(crate) fn align(old: &[Stmt], new: &[Stmt]) -> Vec<Option<usize>> {
    let mut i = 0;
    let mut at = |s: &Stmt| {
        let hit = old.get(i).is_some_and(|o| same(o, s));
        i += usize::from(hit);
        hit.then(|| i - 1)
    };
    new.iter().map(&mut at).collect()
}

impl Carry {
    // TRLC-LINKS: REQ-TC-1200
    /// Times given for statements `stmts` (one entry per statement, a seed of the II
    /// descent): no register bounds and no second loads left out.
    pub(crate) fn seeded(stmts: Vec<Stmt>, times: Vec<Option<At>>) -> Carry {
        Carry {
            stmts,
            times,
            bounded: Vec::new(),
            skipped: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-906, REQ-TC-909
    /// Where each op of the run was (a cache record's [`crate::rows::Params::times`]), in the
    /// description the run's choices realize (the second loads it left out dropped).
    pub fn times(&self) -> Vec<Option<At>> {
        drop_skipped(&self.stmts, &self.times, &self.skipped)
    }

    // TRLC-LINKS: REQ-TC-909
    /// The values of the offered second loads the run's times left out.
    pub fn skipped(&self) -> &[usize] {
        &self.skipped
    }

    // TRLC-LINKS: REQ-TC-906, REQ-TC-913
    /// Align carried placements onto a rewritten statement list `stmts`, keeping shared ops
    /// at their carried `(t, bus, form)` and leaving newly inserted reloads/spills unplaced.
    pub(crate) fn aligned(&self, stmts: &[Stmt]) -> Vec<Option<At>> {
        let prev = self.times();
        align(&self.stmts, stmts)
            .into_iter()
            .map(|idx| idx.and_then(|j| prev.get(j).copied().flatten()))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-909
/// The entries of `times` (per statement of `stmts`) without those of the second loads of
/// the values `skipped`.
fn drop_skipped(stmts: &[Stmt], times: &[Option<At>], skipped: &[usize]) -> Vec<Option<At>> {
    let kept = |s: &Stmt| !matches!(s, Stmt::Load { dst, .. } if skipped.contains(dst));
    (stmts.iter().zip(times))
        .filter(|x| kept(x.0))
        .map(|x| *x.1)
        .collect()
}

impl Ims<'_, '_> {
    // TRLC-LINKS: REQ-TC-906
    /// Place every op where `times` says (a cache record's replay): `false` when the table
    /// refuses one.
    pub fn place(&mut self, times: &[Option<At>]) -> bool {
        let at = |(o, x): (usize, &Option<At>)| {
            let (t, bus, form) = (*x)?;
            let node = self.rows.is_node(o);
            node.then_some(Opt {
                node: o,
                t,
                bus,
                var: 1,
                form,
            })
        };
        let chosen: Vec<Opt> = times.iter().enumerate().filter_map(at).collect();
        chosen.len() == (0..times.len()).filter(|&o| self.rows.is_node(o)).count()
            && self.replay(&chosen).is_ok()
    }

    // TRLC-LINKS: REQ-TC-906, REQ-TC-909
    /// The times of this run's exact model, for the run after a repair; `None` when the
    /// exact phase did not run.
    pub fn carry(&self) -> Option<Carry> {
        let m = self.exact.as_ref()?;
        let r = &self.rows;
        let node = |o: usize| r.is_node(o).then(|| r.placed(o)).flatten();
        Some(Carry {
            stmts: r.cx.d.stmts.clone(),
            times: (0..r.cx.g.ops.len()).map(node).collect(),
            bounded: m.bounded.keys().copied().collect(),
            skipped: self.skipped(),
        })
    }

    // TRLC-LINKS: REQ-TC-911
    /// The placed times of this run without an exact model (used by `KSYN_SWING` so cache
    /// records store `Params::times` and replay through `core::placed`).
    pub fn carry_placed(&self) -> Carry {
        let r = &self.rows;
        let node = |o: usize| r.is_node(o).then(|| r.placed(o)).flatten();
        Carry {
            stmts: r.cx.d.stmts.clone(),
            times: (0..r.cx.g.ops.len()).map(node).collect(),
            bounded: Vec::new(),
            skipped: Vec::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-909
    /// Where each op is placed in the description the choices realize (the second loads the
    /// times left out dropped).
    pub fn realized_times(&self) -> Vec<Option<At>> {
        let r = &self.rows;
        let node = |o: usize| r.is_node(o).then(|| r.placed(o)).flatten();
        let times: Vec<Option<At>> = (0..r.cx.g.ops.len()).map(node).collect();
        drop_skipped(&r.cx.d.stmts, &times, &self.skipped())
    }

    // TRLC-LINKS: REQ-TC-909
    /// [`Ims::place`] with every edge holding; `Err` names the op the table refuses or the
    /// edge broken.
    pub fn place_held(&mut self, times: &[Option<At>]) -> Result<(), String> {
        if !self.place(times) {
            let at = |o: usize| times.get(o).copied().flatten().map(|x| x.0);
            let refused =
                (0..times.len()).find(|&o| self.rows.is_node(o) && self.rows.t[o].is_none());
            return Err(match refused {
                Some(o) => format!(
                    "op {o} ({:?}) refused at {:?}",
                    self.rows.cx.g.ops[o].kind,
                    at(o)
                ),
                None => "the table refuses the times".into(),
            });
        }
        let (t, ii) = (&self.rows.t, self.rows.ii);
        let broken = self.edges.iter().find(|e| match (t[e.from], t[e.to]) {
            (Some(a), Some(b)) => b + (e.dist as i32) * ii < a + e.lat,
            _ => false,
        });
        match broken {
            Some(e) => Err(format!(
                "edge {e:?} broken at {:?} -> {:?}",
                t[e.from], t[e.to]
            )),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-906
    /// [`Ims::exact`] from the times `warm` carries: when they seed the model's best times,
    /// the run spends at most one [`WARM`]th of its effort (`left`).
    pub fn exact_from(&mut self, left: &mut u64, warm: &Carry) -> bool {
        if self.exact.is_none() {
            let Some(mut m) = self.model() else {
                self.note = "exact: a node has no row in its window".into();
                return false;
            };
            if self.seed(&mut m, left, warm) {
                *left = (*left).min((self.rows.p.exact / WARM).max(1));
            }
            self.exact = Some(m);
            if self.capped {
                return false;
            }
        }
        self.exact(left)
    }

    // TRLC-LINKS: REQ-TC-906
    /// Seed model `m` with the carried times: solves that fix the shared nodes where `warm`
    /// had them, freeing the nodes each refutation used and widening the free region when a
    /// solve spends its slice; `true` when times came out (the model's best times).
    fn seed(&mut self, m: &mut Model, left: &mut u64, warm: &Carry) -> bool {
        let mut fixed = self.hints(m, warm);
        for _ in 0..TRIES {
            if let Some(ok) = self.seed_once(m, left, (warm, &mut fixed)) {
                return ok;
            }
        }
        false
    }

    // TRLC-LINKS: REQ-TC-906
    /// One seeding solve with the options `fixed` assumed, within a slice of the effort:
    /// `Some` when the seeding ends (times came out, or nothing is left to free), `None`
    /// to solve again (a refused placement's clause added, or fewer nodes fixed).
    fn seed_once(
        &mut self,
        m: &mut Model,
        left: &mut u64,
        (warm, fixed): (&Carry, &mut Vec<Opt>),
    ) -> Option<bool> {
        let assume: Vec<i32> = fixed.iter().map(|x| x.var).collect();
        let slice = (self.rows.p.exact / SLICE).max(1);
        let before = fixed.len();
        match m.solve(left, (&assume, slice), self.rows.p.cap()) {
            Sat::Model(v) => return self.seeded(m, &v, warm),
            Sat::Unsat => fixed.retain(|x| !m.sat.failed(x.var)),
            Sat::Unknown => self.widen(fixed),
            Sat::Capped => return Some(self.cap_hit()),
        }
        (fixed.len() == before).then_some(false)
    }

    // TRLC-LINKS: REQ-TC-906
    /// A seeding solve that spent its slice: free the fixed nodes an edge joins to a free
    /// node (the free region grows by one ring of neighbours).
    fn widen(&self, fixed: &mut Vec<Opt>) {
        let held: std::collections::BTreeSet<usize> = fixed.iter().map(|x| x.node).collect();
        let free = |o: usize| self.rows.is_node(o) && !held.contains(&o);
        let near = |o: usize| {
            let ends = |&e: &usize| [self.edges[e].from, self.edges[e].to];
            let mut all = self.ins[o].iter().chain(&self.outs[o]).flat_map(ends);
            all.any(free)
        };
        fixed.retain(|x| !near(x.node));
    }

    // TRLC-LINKS: REQ-TC-906
    /// The times of a seeding solve's model `v`: replayed and kept as the best times, with
    /// the bounds they break and the bounds the run before held (only once there are best
    /// times: a whole solve assumes every bound); `None` when the table refused a placement
    /// (its clause is added: solve again).
    fn seeded(&mut self, m: &mut Model, v: &[bool], warm: &Carry) -> Option<bool> {
        let chosen: Vec<Opt> = (m.opts.iter())
            .copied()
            .filter(|x| v.get(x.var as usize) == Some(&true))
            .collect();
        if let Err(nogood) = self.replay(&chosen) {
            m.cnf.clauses.push(nogood);
            return None;
        }
        let over = self.over_keys(m).len();
        self.keep_best(m, (over, &chosen));
        if m.best.is_none() {
            return Some(false);
        }
        let ii = self.rows.ii;
        let mut new = self.crowded(m);
        let carried: Vec<(u16, usize)> = (warm.bounded.iter())
            .filter(|k| (k.1 as i32) < ii && !new.contains(k) && !m.bounded.contains_key(k))
            .copied()
            .collect();
        new.extend(carried);
        self.live_rows(m, &new);
        Some(true)
    }

    // TRLC-LINKS: REQ-TC-906, REQ-TC-909
    /// The options of model `m` at the carried places of the nodes the two descriptions
    /// share.
    fn hints(&self, m: &Model, warm: &Carry) -> Vec<Opt> {
        let by: BTreeMap<(usize, At), Opt> = (m.opts.iter())
            .map(|x| ((x.node, (x.t, x.bus, x.form)), *x))
            .collect();
        let map = align(&warm.stmts, &self.rows.cx.d.stmts);
        let carried = |(o, old): (usize, &Option<usize>)| {
            let at = (*warm.times.get((*old)?)?)?;
            by.get(&(o, at)).copied()
        };
        let nodes = map
            .iter()
            .enumerate()
            .filter(|(o, _)| self.rows.is_node(*o));
        let mut out: Vec<Opt> = nodes.filter_map(carried).collect();
        // an offered second load the run before left out stays out
        let was_out = |o: &usize| {
            let old = map.get(*o).copied().flatten();
            old.is_some_and(|i| warm.times.get(i).is_some_and(Option::is_none))
        };
        let placed: Vec<usize> = (0..map.len()).filter(|o| !was_out(o)).collect();
        let free = (0..map.len()).filter(|o| map[*o].is_none()).collect();
        out.extend(self.skips_held(m, (&placed, &free)));
        out
    }
}
