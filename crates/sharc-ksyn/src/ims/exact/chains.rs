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
        let hot: Vec<usize> = self.rows.p.hot.iter().copied().collect();
        let laid = Laid::with_levels(self.rows.cx, (&hot, self.rows.p.levels));
        for bus in [Bus::Dm, Bus::Pm] {
            self.dag_clauses(m, &laid, bus);
        }
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-910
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
        let (plain, bcast) = self.level_clauses(m, laid, bus);
        counted.extend(plain);
        m.cnf.at_most(&bcast, 1);
        let bplaces: Vec<i32> = dag.bplace.values().copied().collect();
        m.cnf.at_most(&bplaces, 1);
        let bwords: Vec<i32> = dag.bword.values().copied().collect();
        m.cnf.at_most(&bwords, 1);
        let pool = crate::addr::chain_pool(bus).saturating_sub(self.gathered(bus));
        m.cnf.at_most(&counted, pool);
    }

    // TRLC-LINKS: REQ-TC-908, REQ-TC-910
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
        }
        if laid.level[obj] {
            // on its level run, counted by the run's descents (REQ-TC-910)
        } else if bcast {
            bcast_option(m, (laid, x, dag), (obj, r, laid_here));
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

    // TRLC-LINKS: REQ-TC-910
    /// The registers of the level runs on `bus`'s DAG: of the plain runs (for the DAG's
    /// chain registers) and of the broadcast ones (for its broadcast index register).
    fn level_clauses(&self, m: &mut Model, laid: &Laid, bus: Bus) -> (Vec<i32>, Vec<i32>) {
        let (mut plain, mut bcast) = (Vec::new(), Vec::new());
        let here = laid
            .runs
            .iter()
            .filter(|u| self.rows.region_bus[u.region] == Some(bus));
        for run in here {
            let lits = self.run_count(m, &run.ops);
            match run.bcast {
                true => bcast.extend(lits),
                false => plain.extend(lits),
            }
        }
        (plain, bcast)
    }

    // TRLC-LINKS: REQ-TC-910
    /// The registers of the run over the accesses `ops` (in block order): one per descent
    /// round the loop (an access in an earlier row than the one before it in block order, the
    /// last back to the first), and one more when there are two or more (a run that is not one
    /// chain splits into chains at its descents and at its ends); one for a run of one.
    fn run_count(&self, m: &mut Model, ops: &[usize]) -> Vec<i32> {
        let n = ops.len();
        if n == 1 {
            let one = m.cnf.var();
            m.cnf.clauses.push(vec![one]);
            return vec![one];
        }
        let rows: Vec<Vec<i32>> = ops.iter().map(|&o| self.row_vars(m, o)).collect();
        let mut d: Vec<i32> = Vec::new();
        for j in 0..n {
            let (a, b) = (&rows[j], &rows[(j + 1) % n]);
            let dj = m.cnf.var();
            let clauses = (a.iter().zip(b)).map(|(&ra, &rb)| vec![-rb, ra, dj]);
            m.cnf.clauses.extend(clauses.collect::<Vec<_>>());
            d.push(dj);
        }
        let more = m.cnf.var();
        let pairs = (0..n).flat_map(|i| (i + 1..n).map(move |j| (i, j)));
        let clauses: Vec<Vec<i32>> = pairs.map(|(i, j)| vec![-d[i], -d[j], more]).collect();
        m.cnf.clauses.extend(clauses);
        d.push(more);
        d
    }

    // TRLC-LINKS: REQ-TC-910
    /// Variables "node `o` is in row `q` modulo II or an earlier one", for each row: they
    /// rise once, and each option of the node holds them from its row on.
    fn row_vars(&self, m: &mut Model, o: usize) -> Vec<i32> {
        let ii = self.rows.ii as usize;
        let rho: Vec<i32> = (0..ii).map(|_| m.cnf.var()).collect();
        m.cnf.clauses.push(vec![rho[ii - 1]]);
        let ladder = rho.windows(2).map(|w| vec![-w[0], w[1]]);
        m.cnf.clauses.extend(ladder.collect::<Vec<_>>());
        let at: Vec<(i32, usize)> = (m.opts.iter())
            .filter(|x| x.node == o)
            .map(|x| (x.var, x.t.rem_euclid(ii as i32) as usize))
            .collect();
        for (x, r) in at {
            m.cnf.clauses.push(vec![-x, rho[r]]);
            if r > 0 {
                m.cnf.clauses.push(vec![-x, -rho[r - 1]]);
            }
        }
        rho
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

// TRLC-LINKS: REQ-TC-908, REQ-TC-910
/// The registers broadcast load option `x` of object `obj` (region `r`, laid out or not)
/// needs beyond its place's broadcast register: when the register walks a level run of the
/// region the load rides it by offset, so it goes alone; else a shared access of a laid-out
/// region holds the register at its word.
fn bcast_option(
    m: &mut Model,
    (laid, x, dag): (&Laid, &Opt, &mut Dag),
    (obj, r, laid_here): (usize, usize, bool),
) {
    let walked = laid.runs.iter().any(|u| u.bcast && u.region == r);
    if walked && x.form.is_some_and(|f| f != Access::Bare) {
        m.cnf.clauses.push(vec![-x.var]);
    } else if !walked && laid_here && x.form == Some(Access::Shared) {
        implied(m, x, (&mut dag.bword, obj));
    }
}
