// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The register repairs as choices of the exact times (REQ-TC-909): a second load offered by
//! a repair is a node that may stay out of the table (its skip variable). The solver picks the
//! second loads with the times, so an offer only widens the model: every solution of the model
//! before it is still one (each offer skipped).
//!
//! A skipped second load has a time and no option: its edges are let go, its value has no
//! life, and its readers read the first load instead (the edges of the second load copied to
//! the first, its reads counted in the first's life).

use super::{edge_if, Life, Lit, Model, Opt};
use crate::ims::Ims;
use crate::ir::Edge;
use crate::mrt::Bus;

impl Ims<'_, '_> {
    // TRLC-LINKS: REQ-TC-909
    /// With the choices on: a skip variable per offered second load's node, and the lives
    /// they change.
    pub(super) fn choices(&self, m: &mut Model) {
        let r = &self.rows;
        if !r.p.choose {
            return;
        }
        let g = &r.cx.g;
        let offered =
            (r.p.optional.iter()).filter(|p| g.prod[p.0].is_some() && g.prod[p.1].is_some());
        for &(new, first) in offered {
            self.offered_load(m, (new, first));
        }
    }

    // TRLC-LINKS: REQ-TC-909
    /// The skip variable of the second load of value `new` (loaded first as `first`): the
    /// new value's life holds only when the load is taken, the first's serves its reads when
    /// it is skipped.
    fn offered_load(&self, m: &mut Model, (new, first): (usize, usize)) {
        let r = &self.rows;
        let Some(pn) = r.cx.g.prod[new] else {
            return;
        };
        let n = r.node_of(pn).0;
        let s = m.cnf.var();
        m.skip.insert(n, s);
        let reads = life_of(&m.lives, new).map_or_else(Vec::new, |k| {
            m.lives[k].opt = Some(s);
            m.lives[k].reads.clone()
        });
        if let Some(k) = life_of(&m.lives, first) {
            let cond = reads.iter().map(|&(u, c)| (u, c, n, s));
            m.lives[k].cond.extend(cond);
        }
    }

    // TRLC-LINKS: REQ-TC-909
    /// The clauses of the choices: an option of an offered second load holds only when it
    /// is taken; when it is skipped its edges hold for the first load, and a multiply and an
    /// ALU op that may pack reading the second load's value may not when they read the first
    /// load's.
    pub(super) fn choice_clauses(&self, m: &mut Model) {
        if m.skip.is_empty() {
            return;
        }
        let taken: Vec<[i32; 2]> = (m.opts.iter())
            .filter_map(|x| Some([-x.var, -*m.skip.get(&x.node)?]))
            .collect();
        m.cnf.clauses.extend(taken.into_iter().map(Vec::from));
        for (n, s) in m.skip.clone() {
            self.skipped_edges(m, (n, s));
        }
        self.skipped_pairs(m);
    }

    // TRLC-LINKS: REQ-TC-909
    /// A multiply and an ALU op that may share a row and pack, but not when a skipped second
    /// load's value is read as its first load's: not both there when that load is skipped.
    fn skipped_pairs(&self, m: &mut Model) {
        let r = &self.rows;
        let g = &r.cx.g;
        let offers: Vec<(usize, usize, i32)> = (r.p.optional.iter())
            .filter_map(|&(new, first)| {
                let n = r.node_of(g.prod[new]?).0;
                Some((new, first, *m.skip.get(&n)?))
            })
            .collect();
        let rows = self.row_table(m);
        let pairs = rows.iter().flat_map(|row| {
            let muls = row[0].iter();
            muls.flat_map(|x| row[1].iter().filter(|y| y.1 != x.1).map(move |y| (*x, *y)))
        });
        let mut out: Vec<Vec<i32>> = Vec::new();
        for ((x, a), (y, b)) in pairs.filter(|p| self.pairs(p.0 .1, p.1 .1)) {
            let broken = offers.iter().filter(|&&(new, first, _)| {
                let read = |v: usize| if v == new { first } else { v };
                !self.pairs_as((a, b), &read)
            });
            out.extend(broken.map(|o| vec![-x, -y, -o.2]));
        }
        m.cnf.clauses.extend(out);
    }

    // TRLC-LINKS: REQ-TC-909
    /// The edges of offered second load `n` (skip variable `s`) for the first load, when it
    /// is skipped: its readers read the first load.
    fn skipped_edges(&self, m: &mut Model, (n, s): (usize, i32)) {
        let r = &self.rows;
        let g = &r.cx.g;
        let Some(&(_, first)) =
            (r.p.optional.iter()).find(|p| g.prod[p.0].is_some_and(|o| r.node_of(o).0 == n))
        else {
            return;
        };
        let Some(pf) = g.prod[first].map(|o| r.node_of(o).0) else {
            return;
        };
        let moved = |e: &Edge| -> Option<Edge> {
            let e = match (e.from == n, e.to == n) {
                (true, false) => Edge { from: pf, ..*e },
                (false, true) => Edge { to: pf, ..*e },
                _ => return None,
            };
            (e.from != e.to).then_some(e)
        };
        let copies: Vec<Edge> = self.edges.iter().filter_map(moved).collect();
        for e in copies {
            let other = if e.from == pf { e.to } else { e.from };
            let unless = [
                Lit::Var(-s),
                m.skip.get(&other).map_or(Lit::False, |&o| Lit::Var(o)),
            ];
            edge_if(m, (&e, r.ii), &unless);
        }
    }

    // TRLC-LINKS: REQ-TC-909
    /// The offered second loads that `nodes` (the nodes fixed at an option) leave out and
    /// `free` does not free, as options to assume: their skip variables.
    pub(super) fn skips_held(
        &self,
        m: &Model,
        (nodes, free): (&[usize], &std::collections::BTreeSet<usize>),
    ) -> Vec<Opt> {
        let held = |(n, _): &(&usize, &i32)| !nodes.contains(n) && !free.contains(n);
        (m.skip.iter())
            .filter(held)
            .map(|(&node, &var)| Opt {
                node,
                t: 0,
                bus: Bus::Dm,
                var,
                form: None,
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-909
    /// The values of the offered second loads the placed times leave out.
    pub fn skipped(&self) -> Vec<usize> {
        let r = &self.rows;
        let g = &r.cx.g;
        let out = |p: &&(usize, usize)| g.prod[p.0].is_some_and(|o| r.t[r.node_of(o).0].is_none());
        r.p.optional.iter().filter(out).map(|p| p.0).collect()
    }
}

// TRLC-LINKS: REQ-TC-909
/// The index of the life of value `v` in `lives`.
fn life_of(lives: &[Life], v: usize) -> Option<usize> {
    lives.iter().position(|l| l.val == v)
}
