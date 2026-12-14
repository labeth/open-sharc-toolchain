// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Chain-step counting in the exact times (REQ-TC-908, [`crate::laid`]): per DAG, the
//! index registers the addressing will build from the chosen times and forms stay within
//! the DAG's registers for chains. A place the engine lays out takes one register for the
//! chain over its main objects when any of their accesses is on the bus, one at the word of
//! each hot object an access of which shares its instruction (or cannot ride by offset),
//! and its windows when an access of a hot object rides by offset; a broadcast load takes
//! the broadcast index register, which one place per DAG may have and which points at one
//! word at most. Places at producer-given offsets count as the pairs limit counts them
//! (REQ-TC-899, REQ-TC-901), plus a register for each access whose kind has no form.

use std::collections::BTreeMap;

use super::{Lit, Model, Opt};
use crate::ims::Ims;
use crate::ir::Kind;
use crate::laid::{laid as laid_region, obj_of, Laid};
use crate::mrt::Bus;
use crate::rows::Access;

/// The variables of one DAG's count.
#[derive(Default)]
struct Dag {
    /// Per laid region: the main chain's variable and the options that imply it.
    main: BTreeMap<usize, (i32, Vec<i32>)>,
    /// Per (object, word in it): a register at that word.
    word: BTreeMap<(usize, i64), i32>,
    /// Per laid region: its windows over the hot words.
    win: BTreeMap<usize, i32>,
    /// Per region: it has broadcast loads on the bus.
    bplace: BTreeMap<usize, i32>,
    /// Per object of a laid region: a broadcast load of it shares its instruction.
    bword: BTreeMap<usize, i32>,
    /// Per access op without a form at producer-given offsets: a register of its own.
    formless: BTreeMap<usize, i32>,
    /// Bare accesses of laid regions: (option, region).
    bare: Vec<(i32, usize)>,
}

impl Ims<'_, '_> {
    // TRLC-LINKS: REQ-TC-908
    /// With chain-step counting ([`crate::rows::Params::chains`]): on each DAG at most its
    /// registers for chains (less one per gathered region) by the construction of
    /// [`crate::laid`].
    pub(super) fn chain_clauses(&self, m: &mut Model) {
        if !self.rows.p.chains {
            return;
        }
        let laid = Laid::new(self.rows.cx);
        for bus in [Bus::Dm, Bus::Pm] {
            self.dag_clauses(m, &laid, bus);
        }
    }

    // TRLC-LINKS: REQ-TC-908
    /// The count of `bus`'s DAG.
    fn dag_clauses(&self, m: &mut Model, laid: &Laid, bus: Bus) {
        let cx = self.rows.cx;
        let mut dag = Dag::default();
        let opts: Vec<Opt> = (m.opts.iter())
            .filter(|x| x.bus == bus && obj_of(cx, x.node).is_some())
            .copied()
            .collect();
        for x in &opts {
            self.count_option(m, laid, (x, &mut dag));
        }
        let mut counted = self.offset_counted(m, Some(bus));
        counted.extend(dag.formless.values());
        counted.extend(dag.word.values());
        for (v, from) in dag.main.values() {
            // the chain exists only when an access of a main object is on the bus, so a
            // bare access may count on it
            let clause: Vec<Lit> = std::iter::once(Lit::Var(-v))
                .chain(from.iter().map(|&x| Lit::Var(x)))
                .collect();
            m.cnf.add(&clause);
            counted.push(*v);
        }
        for &(x, r) in &dag.bare {
            let mut clause = vec![Lit::Var(-x), Lit::Var(dag_var(m, &mut dag.win, r))];
            clause.extend(dag.main.get(&r).map(|v| Lit::Var(v.0)));
            m.cnf.add(&clause);
        }
        for (&r, &v) in &dag.win {
            counted.extend(std::iter::repeat_n(v, laid.windows(r).max(1)));
        }
        let bplaces: Vec<i32> = dag.bplace.values().copied().collect();
        m.cnf.at_most(&bplaces, 1);
        let bwords: Vec<i32> = dag.bword.values().copied().collect();
        m.cnf.at_most(&bwords, 1);
        let pool = crate::addr::chain_pool(bus).saturating_sub(self.gathered(bus));
        m.cnf.at_most(&counted, pool);
    }

    // TRLC-LINKS: REQ-TC-908
    /// The registers option `x` (an access on the DAG's bus) needs, into `dag`.
    fn count_option(&self, m: &mut Model, laid: &Laid, (x, dag): (&Opt, &mut Dag)) {
        let cx = self.rows.cx;
        let Some(obj) = obj_of(cx, x.node) else {
            return;
        };
        let r = cx.d.objs[obj].region;
        let kind = &cx.g.ops[x.node].kind;
        let bcast = matches!(
            kind,
            Kind::Load {
                bcast: true,
                via: false,
                ..
            }
        );
        let laid_here = laid_region(cx, r);
        if bcast {
            implied(m, x, (&mut dag.bplace, r));
            if laid_here && x.form == Some(Access::Shared) {
                implied(m, x, (&mut dag.bword, obj));
            }
        } else if !laid_here {
            if x.form.is_none() {
                implied(m, x, (&mut dag.formless, x.node));
            }
        } else if laid.main[obj] {
            let e = dag
                .main
                .entry(r)
                .or_insert_with(|| (m.cnf.var(), Vec::new()));
            e.1.push(x.var);
            m.cnf.add(&[Lit::Var(-x.var), Lit::Var(e.0)]);
        } else {
            hot_option(m, x, (dag, (obj, r), lane_word(kind)));
        }
    }

    // TRLC-LINKS: REQ-TC-908
    /// The index registers the gathers on `bus` hold (one per gathered region).
    fn gathered(&self, bus: Bus) -> usize {
        let cx = self.rows.cx;
        let mut regions: Vec<usize> = (0..cx.g.ops.len())
            .filter(|&o| self.rows.buses(o).contains(&bus))
            .filter_map(|o| match cx.g.ops[o].kind {
                Kind::Gather { obj, .. } => Some(cx.d.objs[obj].region),
                _ => None,
            })
            .collect();
        regions.sort_unstable();
        regions.dedup();
        regions.len()
    }
}

// TRLC-LINKS: REQ-TC-908
/// The registers option `x` of an access of hot object `obj` of region `r` (at word `at` of
/// it) needs:
/// a window when it rides beside compute, the place's main chain or a window when it rides
/// alone, else a register at its word.
fn hot_option(m: &mut Model, x: &Opt, (dag, (obj, r), at): (&mut Dag, (usize, usize), i64)) {
    match x.form {
        Some(Access::Near) => implied(m, x, (&mut dag.win, r)),
        Some(Access::Bare) => dag.bare.push((x.var, r)),
        _ => implied(m, x, (&mut dag.word, (obj, at))),
    }
}

// TRLC-LINKS: REQ-TC-908
/// Option `x` implies the variable of `key` in `map`.
fn implied<K: Ord>(m: &mut Model, x: &Opt, (map, key): (&mut BTreeMap<K, i32>, K)) {
    let v = dag_var(m, map, key);
    m.cnf.add(&[Lit::Var(-x.var), Lit::Var(v)]);
}

// TRLC-LINKS: REQ-TC-908
/// The variable of `key` in `map`, made on first use.
fn dag_var<K: Ord>(m: &mut Model, map: &mut BTreeMap<K, i32>, key: K) -> i32 {
    *map.entry(key).or_insert_with(|| m.cnf.var())
}

// TRLC-LINKS: REQ-TC-908
/// The word of its object an access of kind `k` addresses: a lane store's lane, else 0.
fn lane_word(k: &Kind) -> i64 {
    match k {
        Kind::Store { lane: Some(l), .. } => i64::from(*l),
        _ => 0,
    }
}
