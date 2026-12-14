// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! An exact times phase (docs/design/ksyn.md 5.5, REQ-TC-895, REQ-TC-896): the modulo
//! schedule of the nodes at one II as a SAT problem, solved by the workspace's SAT solver
//! (CaDiCaL, incremental, through `sir-smt`). Each node's start is order-encoded over its static
//! window cut to a deadline; every edge is a clause per time; the claims of each node's
//! template at each time hold the rows modulo II with the conflict rules of
//! [`crate::rows`]; PM accesses keep each fetch conflict set within its ways; the stall
//! rules are clauses. The solver's times are replayed through the table, which stays the
//! judge: a placement it refuses becomes a clause and the solver runs again. Register
//! pressure is bounded lazily: where the replayed times hold more values than registers
//! (in the file or in a role group), that row gets a bound and the solver runs again.

use std::collections::{BTreeMap, BTreeSet};

use super::Ims;
use crate::desc::Opc;
use crate::ir::{fixed_operand, Kind, Unit};
use crate::mrt::Bus;
use crate::rows::{Access, Claim, Rows};
use sharc_isa::machine::Hazard;
use sir_smt::sat::{Effort, Sat, Solver};

mod chains;
mod choose;
mod mend;
mod warm;

pub(crate) use warm::align;
pub use warm::Carry;

/// Rounds of solve and replay before the model gives up.
const ROUNDS: usize = 200;
/// Rows on either side of a refused placement whose nodes join its clause.
const NEAR: i32 = 4;
/// Once times broke register bounds, a solve of the whole model takes at most one in this
/// many of the conflicts left (the rest mends the best times, REQ-TC-905).
const WHOLE: u64 = 8;
/// All registers (a bound on the whole file rather than a role group).
const FILE: u16 = u16::MAX;

/// A literal: a constant or a variable (negative: negated).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Lit {
    True,
    False,
    Var(i32),
}

impl Lit {
    // TRLC-LINKS: REQ-TC-895
    fn not(self) -> Lit {
        match self {
            Lit::True => Lit::False,
            Lit::False => Lit::True,
            Lit::Var(v) => Lit::Var(-v),
        }
    }
}

/// A CNF under construction.
#[derive(Default)]
struct Cnf {
    nv: i32,
    clauses: Vec<Vec<i32>>,
}

impl Cnf {
    // TRLC-LINKS: REQ-TC-895
    fn var(&mut self) -> i32 {
        self.nv += 1;
        self.nv
    }

    // TRLC-LINKS: REQ-TC-895
    /// Add a clause; a true literal drops it, false literals drop out.
    fn add(&mut self, lits: &[Lit]) {
        if lits.contains(&Lit::True) {
            return;
        }
        let vars = lits.iter().filter_map(|&l| match l {
            Lit::Var(v) => Some(v),
            _ => None,
        });
        self.clauses.push(vars.collect());
    }

    // TRLC-LINKS: REQ-TC-895
    /// At most `k` of `lits`.
    fn at_most(&mut self, lits: &[i32], k: usize) {
        self.at_most_if(lits, k, &[]);
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-905
    /// At most `k` of `lits` where the literals `unless` are all false (each clause that
    /// limits the count holds them too; a solve assumes them false to hold the bound).
    fn at_most_if(&mut self, lits: &[i32], k: usize, unless: &[i32]) {
        match (lits.len(), k) {
            (n, _) if n <= k => {}
            (_, 0) => {
                let units = lits.iter().map(|&l| [&[-l][..], unless].concat());
                self.clauses.extend(units);
            }
            (n, 1) if n <= 6 => self.pairwise(lits, unless),
            _ => self.counter(lits, (k, unless)),
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// At most one of `lits`, pair by pair (each clause with `unless`).
    fn pairwise(&mut self, lits: &[i32], unless: &[i32]) {
        for (a, &x) in lits.iter().enumerate() {
            let pairs = lits[a + 1..]
                .iter()
                .map(|&y| [&[-x, -y][..], unless].concat());
            self.clauses.extend(pairs);
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// At most `k` of `lits` by a sequential counter (Sinz 2005): `s[j]` after literal `i`
    /// holds when at least `j + 1` of the literals up to `i` are true; the clauses that
    /// forbid a count past `k` hold `unless`.
    fn counter(&mut self, lits: &[i32], (k, unless): (usize, &[i32])) {
        let mut prev: Vec<i32> = (0..k).map(|_| self.var()).collect();
        self.clauses.push(vec![-lits[0], prev[0]]);
        for &l in &lits[1..] {
            let cur: Vec<i32> = (0..k).map(|_| self.var()).collect();
            self.clauses.push(vec![-l, cur[0]]);
            for (a, b) in prev.iter().zip(&cur) {
                self.clauses.push(vec![-a, *b]);
            }
            for (a, b) in prev.iter().zip(&cur[1..]) {
                self.clauses.push(vec![-l, -a, *b]);
            }
            self.clauses
                .push([&[-l, -prev[k - 1]][..], unless].concat());
            prev = cur;
        }
    }
}

/// One way to place a node: its time, its bus (an access) and its variable.
#[derive(Clone, Copy, Debug)]
struct Opt {
    node: usize,
    t: i32,
    bus: Bus,
    var: i32,
    /// The form of an access whose form [`Params::pairs`](crate::rows::Params::pairs)
    /// limits (`Rows::may_pair`) in this option.
    form: Option<Access>,
}

/// The claim kinds the model keeps apart in a row; the first [`SINGLE`] are held by one
/// node at most.
const KINDS: [Claim; 11] = [
    Claim::Mul,
    Claim::Alu,
    Claim::Mv,
    Claim::Bus(Bus::Dm),
    Claim::Bus(Bus::Pm),
    Claim::Call,
    Claim::Cond,
    Claim::Gather,
    Claim::Solo,
    Claim::NoAlu,
    Claim::NoComp,
];
const SINGLE: usize = 8;
/// The words one still index register reaches by a type-4 offset (`-32..=31`).
const WINDOW: i64 = 64;
const PM: usize = 4;

// TRLC-LINKS: REQ-TC-895
/// The index of a claim in [`KINDS`].
fn kind(c: Claim) -> usize {
    KINDS.iter().position(|&k| k == c).unwrap_or(0)
}

/// Pairs of different kinds that never share a row (the rules of `Rows::free`).
const CLASH: [(usize, usize); 20] = [
    (0, 10),
    (0, 5),
    (0, 6),
    (1, 9),
    (1, 10),
    (1, 5),
    (1, 6),
    (3, 8),
    (3, 2),
    (3, 5),
    (3, 6),
    (4, 8),
    (4, 2),
    (4, 5),
    (4, 6),
    (5, 2),
    (5, 6),
    (2, 6),
    (6, 9),
    (6, 10),
];

/// The options holding each kind in one row modulo II: (variable, node).
type Row = [Vec<(i32, usize)>; KINDS.len()];

/// A value's life: the registers it prefers (a role group, or [`FILE`]), its producer node
/// and the offset of the write, its reads (node and the offset of the read).
struct Life {
    val: usize,
    group: u16,
    node: usize,
    off: i32,
    reads: Vec<(usize, i32)>,
    /// The skip variable of its producer when that is an offered second load (REQ-TC-909):
    /// a skipped load's value has no life.
    opt: Option<i32>,
    /// Reads of an offered second load's value that this life serves when that load is
    /// skipped: (node, offset of the read, the load's node, its skip variable).
    cond: Vec<(usize, i32, usize, i32)>,
}

/// The model of one II.
pub(super) struct Model {
    cnf: Cnf,
    /// The incremental solver and the clauses of `cnf` it holds.
    sat: Solver,
    sent: usize,
    opts: Vec<Opt>,
    /// Order variables per node: `y[o][t - lo[o]]` is "node `o` starts at `t` or before".
    y: Vec<Vec<i32>>,
    /// Each node's window: the static one within the deadline.
    lo: Vec<i32>,
    hi: Vec<i32>,
    lives: Vec<Life>,
    /// The register bounds held so far, (role group or [`FILE`], row modulo II), each with
    /// the variable whose falsity it holds under (every whole solve assumes them all).
    bounded: BTreeMap<(u16, usize), i32>,
    /// The live variable of each (life, time).
    live: BTreeMap<(usize, i32), i32>,
    pinned: u16,
    /// Registers of the file the bounds leave free (circular lives do not always colour
    /// at the file's size).
    head: usize,
    /// The best times solved so far that keep every edge but break register bounds: how
    /// many bounds they break and the chosen options (REQ-TC-903).
    best: Option<(usize, Vec<Opt>)>,
    /// The best times were given as the fallback and no solve found others since.
    served: bool,
    /// The choices of REQ-TC-909: per offered second load's node its skip variable; and the
    /// registers each role group's bound keeps free.
    skip: BTreeMap<usize, i32>,
    ghead: usize,
}

impl Model {
    // TRLC-LINKS: REQ-TC-895, REQ-TC-898
    /// Solve with the clauses added since the last solve under the assumptions `assume`
    /// within `most` of the `left` conflicts (`left` less what the solve spent) and the
    /// safety cap `cap_ms`.
    fn solve(&mut self, left: &mut u64, (assume, most): (&[i32], u64), cap_ms: u64) -> Sat {
        for c in &self.cnf.clauses[self.sent..] {
            self.sat.add_clause(c);
        }
        self.sent = self.cnf.clauses.len();
        let effort = Effort {
            conflicts: most.min(*left),
            cap_ms,
        };
        let got = self.sat.solve(assume, effort);
        *left = left.saturating_sub(self.sat.spent());
        got
    }

    // TRLC-LINKS: REQ-TC-895
    /// Node `o` starts at `t` or before.
    fn by(&self, o: usize, t: i32) -> Lit {
        if t < self.lo[o] {
            Lit::False
        } else if t >= self.hi[o] {
            Lit::True
        } else {
            Lit::Var(self.y[o][(t - self.lo[o]) as usize])
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// Node `o` does not start at `t` (two clause literals).
    fn not_at(&self, o: usize, t: i32) -> [Lit; 2] {
        [self.by(o, t).not(), self.by(o, t - 1)]
    }

    // TRLC-LINKS: REQ-TC-896, REQ-TC-909
    /// The registers a bound on `group` counts on: the group's less the pins; the file's
    /// less the pins and one (circular lives at the file's size do not always colour).
    fn cap(&self, group: u16) -> usize {
        let free = (group & !self.pinned).count_ones() as usize;
        if group == FILE {
            free.saturating_sub(self.head)
        } else {
            free.saturating_sub(self.ghead)
        }
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-909
    /// The times life `k` may be live at: from just after the earliest write to the latest
    /// read, at most one II.
    fn span(&self, k: usize, ii: i32) -> std::ops::RangeInclusive<i32> {
        let l = &self.lives[k];
        let first = self.lo[l.node] + l.off + 1;
        let cond = l.cond.iter().map(|&(u, c, _, _)| (u, c));
        let ends = l
            .reads
            .iter()
            .copied()
            .chain(cond)
            .map(|(u, c)| self.hi[u] + c);
        let last = ends
            .max()
            .unwrap_or(first)
            .min(self.hi[l.node] + l.off + ii);
        first..=last
    }

    // TRLC-LINKS: REQ-TC-896, REQ-TC-909
    /// The variable that holds when life `k` is live at `tau` (made with its clauses on
    /// first use): written before `tau` and some read at `tau` or later.
    fn live_var(&mut self, k: usize, tau: i32) -> i32 {
        if let Some(&v) = self.live.get(&(k, tau)) {
            return v;
        }
        let l = self.cnf.var();
        self.live.insert((k, tau), l);
        let born = self.by(self.lives[k].node, tau - self.lives[k].off - 1);
        let skipped = self.lives[k].opt.map_or(Lit::False, Lit::Var);
        for i in 0..self.lives[k].reads.len() {
            let (u, c) = self.lives[k].reads[i];
            let clause = [born.not(), self.by(u, tau - c - 1), skipped, Lit::Var(l)];
            self.cnf.add(&clause);
        }
        for i in 0..self.lives[k].cond.len() {
            let (u, c, _, s) = self.lives[k].cond[i];
            let clause = [
                born.not(),
                self.by(u, tau - c - 1),
                Lit::Var(-s),
                Lit::Var(l),
            ];
            self.cnf.add(&clause);
        }
        l
    }
}

/// What one round of solve and replay gave.
enum Round {
    /// The times stand (`true`) or there are none (`false`, the note says why).
    Done(bool),
    /// The model was refined; solve again.
    Again,
}

impl<'c, 'a> Ims<'c, 'a> {
    // TRLC-LINKS: REQ-TC-895, REQ-TC-898
    /// The times by the exact model within `left` SAT conflicts (what the solves spend is
    /// taken off): every node placed with every edge kept, or `false` (the note says why:
    /// the effort is spent, or no schedule at this II within the windows). The effort, not
    /// the time taken, decides the result; when the wall-clock safety cap stops a solve,
    /// [`Ims::capped`] is set and the note says so.
    pub fn exact(&mut self, left: &mut u64) -> bool {
        let Some(mut m) = self.exact.take().or_else(|| self.model()) else {
            self.note = "exact: a node has no row in its window".into();
            return false;
        };
        let ok = self.rounds(&mut m, left);
        self.exact = Some(m);
        ok
    }

    // TRLC-LINKS: REQ-TC-896
    /// The registers missed with the last exact times for want of room in the file: keep
    /// one more register free in every file bound and solve again from where the model is.
    pub fn tighten(&mut self) {
        if let Some(m) = self.exact.as_mut() {
            m.head += 1;
            m.bounded.retain(|k, _| k.0 != FILE);
            // the best times stay the start of the mending, any times solved replace them
            if let Some(b) = m.best.as_mut() {
                b.0 = usize::MAX;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// Solve and refine until the times stand, there are none, or the effort is spent.
    fn rounds(&mut self, m: &mut Model, left: &mut u64) -> bool {
        for round in 0..ROUNDS {
            if *left == 0 {
                self.note = format!("exact: the effort is spent after {round} rounds");
                return self.fall_back(m);
            }
            if let Round::Done(ok) = self.round(m, left) {
                return ok;
            }
        }
        self.note = format!("exact: no times after {ROUNDS} rounds");
        false
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-896, REQ-TC-905
    /// One round: solve, replay, and refine the model by the refused placement or the
    /// crowded rows. Once some times broke register bounds, a solve takes at most a
    /// [`WHOLE`]th of the effort left: the rest mends the best times ([`Ims::mend`]) when it
    /// is spent, or when the register bounds refute the times (REQ-TC-907: the bounds are
    /// sufficient for registers, not necessary for times, so the best times go on to the
    /// registers' repairs rather than "no schedule at this II").
    fn round(&mut self, m: &mut Model, left: &mut u64) -> Round {
        let most = if m.best.is_some() {
            *left / WHOLE
        } else {
            *left
        };
        let all: Vec<i32> = m.bounded.values().copied().collect();
        let got = m.solve(left, (&all, most), self.rows.p.cap());
        let model = match got {
            Sat::Model(v) => v,
            Sat::Unsat => return Round::Done(self.refuted(m, left, &all)),
            Sat::Unknown => {
                self.note = "exact: the SAT solver spent its effort".into();
                return Round::Done(self.mend(m, left));
            }
            Sat::Capped => return Round::Done(self.cap_hit()),
        };
        let chosen: Vec<Opt> = m
            .opts
            .iter()
            .copied()
            .filter(|x| model.get(x.var as usize) == Some(&true))
            .collect();
        if let Err(nogood) = self.replay(&chosen) {
            m.cnf.clauses.push(nogood);
            return Round::Again;
        }
        let over = self.crowded(m);
        if !over.is_empty() {
            self.keep_best(m, (over.len(), &chosen));
            self.live_rows(m, &over);
            return Round::Again;
        }
        self.note = "a loop-carried edge is broken".into();
        Round::Done(self.edges_hold())
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-907
    /// A whole solve under the register bounds `bounds` answered unsatisfiable: when the
    /// refutation used a bound, times exist and none hold every bound, so the best times are
    /// mended and go on to the registers' repairs (spill, load again); else there are no
    /// times at this II within the windows.
    fn refuted(&mut self, m: &mut Model, left: &mut u64, bounds: &[i32]) -> bool {
        if bounds.iter().any(|&a| m.sat.failed(a)) {
            self.note = "exact: no times within the register bounds".into();
            return self.mend(m, left);
        }
        self.note = "exact: no schedule at this II within the windows".into();
        false
    }

    // TRLC-LINKS: REQ-TC-903
    /// Keep the replayed times `chosen`, which break `over` register bounds, as the best
    /// so far when they keep every edge and break fewer bounds than the best.
    fn keep_best(&self, m: &mut Model, (over, chosen): (usize, &[Opt])) {
        let better = m.best.as_ref().is_none_or(|b| over < b.0);
        if better && self.edges_hold() {
            m.best = Some((over, chosen.to_vec()));
            m.served = false;
        }
    }

    // TRLC-LINKS: REQ-TC-903
    /// When the effort is spent: the best times solved so far (every edge kept, the fewest
    /// register bounds broken) stand in the table, for the registers' repairs
    /// ([`crate::core`]); `false` when no solve gave such times or no solve found others
    /// since they were last given. The note says so.
    fn fall_back(&mut self, m: &mut Model) -> bool {
        let Some(chosen) = m.best.as_ref().map(|b| b.1.clone()).filter(|_| !m.served) else {
            return false;
        };
        m.served = true;
        if self.replay(&chosen).is_err() || !self.edges_hold() {
            return false;
        }
        let over = self.over_keys(m).len();
        self.note = format!("exact: the effort is spent; times with {over} register bounds broken");
        true
    }

    // TRLC-LINKS: REQ-TC-895
    /// Put the chosen options into the table in time order; `Err`: the clause that forbids
    /// the refused option together with the placed nodes near it.
    fn replay(&mut self, chosen: &[Opt]) -> Result<(), Vec<i32>> {
        for o in 0..self.rows.cx.g.ops.len() {
            self.rows.take(o);
        }
        self.loads.clear();
        let mut order = chosen.to_vec();
        order.sort_by_key(|x| (x.t, x.node));
        let refused = order.iter().position(|x| {
            if let Some(f) = x.form {
                self.rows.set_form(x.node, f);
            }
            !self.rows.put_on(x.node, x.t, x.bus)
        });
        match refused {
            Some(k) => Err(self.nogood(&order[..k], &order[k])),
            None => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// The clause against option `x` with the placed options within [`NEAR`] rows of it
    /// (modulo II) or sharing a value with it.
    fn nogood(&self, placed: &[Opt], x: &Opt) -> Vec<i32> {
        let ii = self.rows.ii;
        let near = |y: &&Opt| {
            let d = (y.t - x.t).rem_euclid(ii);
            d <= NEAR || ii - d <= NEAR || self.related(x.node, y.node)
        };
        let mut clause: Vec<i32> = placed.iter().filter(near).map(|y| -y.var).collect();
        clause.push(-x.var);
        clause
    }

    // TRLC-LINKS: REQ-TC-895
    /// Whether nodes `a` and `b` share a value (a stall rule may join them).
    fn related(&self, a: usize, b: usize) -> bool {
        let g = &self.rows.cx.g;
        let reads = |r: usize, w: usize| {
            let writer = |v: &usize| g.prod[*v].is_some_and(|p| self.rows.node_of(p).0 == w);
            g.ops[r].srcs.iter().any(writer)
        };
        reads(a, b) || reads(b, a)
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-909
    /// The CNF of this II: options, order variables, edges, rows, PM sets and stall rules;
    /// `None` when a node has no option.
    fn model(&self) -> Option<Model> {
        let r = &self.rows;
        let n = r.cx.g.ops.len();
        let (lo, hi) = self.deadline()?;
        let mut m = Model {
            cnf: Cnf::default(),
            sat: Solver::new(),
            sent: 0,
            opts: Vec::new(),
            y: vec![Vec::new(); n],
            lo,
            hi,
            lives: self.lives(),
            bounded: BTreeMap::new(),
            live: BTreeMap::new(),
            pinned: r.cx.pinned,
            head: 1 + usize::from(r.p.fhead),
            best: None,
            served: false,
            skip: BTreeMap::new(),
            ghead: usize::from(r.p.ghead),
        };
        let empty = Rows::new(r.cx, r.p, r.ii);
        for o in (0..n).filter(|&o| r.is_node(o)) {
            m.y[o] = (m.lo[o]..m.hi[o]).map(|_| m.cnf.var()).collect();
            if !self.options(&empty, &mut m, o) {
                return None;
            }
        }
        self.choices(&mut m);
        self.order_clauses(&mut m);
        self.edge_clauses(&mut m);
        self.row_clauses(&mut m);
        self.fixed_clauses(&mut m);
        self.fresh_clauses(&mut m);
        self.pair_clauses(&mut m);
        self.chain_clauses(&mut m);
        self.choice_clauses(&mut m);
        Some(m)
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-899
    /// The options of node `o`: each time of its window and bus where it fits an `empty`
    /// table; `false` when there is none. An access whose form [`Rows::may_pair`] limits
    /// has an option per form at each.
    fn options(&self, empty: &Rows, m: &mut Model, o: usize) -> bool {
        let before = m.opts.len();
        let ways: &[Option<Access>] = if empty.may_pair(o) {
            &[Some(Access::Shared), Some(Access::Near), Some(Access::Bare)]
        } else {
            &[None]
        };
        let fits = |t: i32, bus: Bus, form: Option<Access>| match form {
            Some(f) => empty.plan_as(o, (t, bus), f).is_some(),
            None => empty.plan_on(o, t, bus).is_some(),
        };
        let times = m.lo[o]..=m.hi[o];
        let slots = times.flat_map(|t| self.bus_choices(o, t).into_iter().map(move |bus| (t, bus)));
        for (t, bus) in slots {
            for &form in ways.iter().filter(|&&form| fits(t, bus, form)) {
                let var = m.cnf.var();
                m.opts.push(Opt {
                    node: o,
                    t,
                    bus,
                    var,
                    form,
                });
            }
        }
        m.opts.len() > before
    }

    // TRLC-LINKS: REQ-TC-890, REQ-TC-895, REQ-TC-899, REQ-TC-901
    /// At most [`crate::rows::Params::pairs`] index registers for the accesses of places at
    /// producer-given offsets that take a form needing one (the others go bare and ride any
    /// chain of their place at any offset): one per shared access, one per near access of
    /// a place that moves, and one per window of 64 words (offsets `-32..=31` from one still
    /// index register) holding a near access of a place that does not move
    /// ([`crate::rows::Rows::still_word`]); the addressing covers those words with as many
    /// windows (`crate::addr`).
    fn pair_clauses(&self, m: &mut Model) {
        let Some(k) = self.rows.p.pairs else {
            return;
        };
        let counted = self.offset_counted(m, None);
        m.cnf.at_most(&counted, k as usize);
    }

    // TRLC-LINKS: REQ-TC-899, REQ-TC-901, REQ-TC-908
    /// The variables that count the index registers of the accesses of places at
    /// producer-given offsets ([`Ims::pair_clauses`]; on `bus` when given, broadcast loads
    /// aside: they take the broadcast index register).
    fn offset_counted(&self, m: &mut Model, bus: Option<Bus>) -> Vec<i32> {
        let windows = self.near_windows(m, bus);
        let mut counted: Vec<i32> = windows.values().flatten().map(|x| x.1).collect();
        let opts = m.opts.clone();
        let on = |x: &&Opt| {
            let general = !matches!(
                self.rows.cx.g.ops[x.node].kind,
                Kind::Load { bcast: true, .. }
            );
            bus.is_none_or(|b| x.bus == b && general)
        };
        let counts = |x: &&Opt| x.form.is_some_and(Access::counted) && self.rows.offset(x.node);
        for x in opts.iter().filter(counts).filter(on) {
            match self.still(x) {
                Some((key, w)) if x.form == Some(Access::Near) => {
                    let cover = windows[&key]
                        .iter()
                        .filter(|&&(s, _)| (s..s + WINDOW).contains(&w))
                        .map(|&(_, v)| Lit::Var(v));
                    let clause: Vec<Lit> = [Lit::Var(-x.var)].into_iter().chain(cover).collect();
                    m.cnf.add(&clause);
                }
                _ => counted.push(x.var),
            }
        }
        counted
    }

    // TRLC-LINKS: REQ-TC-901
    /// The region, bus and word of option `x`'s access when its place does not move.
    fn still(&self, x: &Opt) -> Option<((usize, Bus), i64)> {
        let w = self.rows.still_word(x.node)?;
        let r = crate::rows::region_of(self.rows.cx, x.node)?;
        Some(((r, x.bus), w))
    }

    // TRLC-LINKS: REQ-TC-901
    /// The windows of the near accesses of places that do not move: per region and bus,
    /// each word such an access may take starts one, with a fresh variable, in word order.
    fn near_windows(
        &self,
        m: &mut Model,
        bus: Option<Bus>,
    ) -> BTreeMap<(usize, Bus), Vec<(i64, i32)>> {
        let mut words: BTreeMap<(usize, Bus), BTreeSet<i64>> = BTreeMap::new();
        let near = (m.opts.iter())
            .filter(|x| x.form == Some(Access::Near) && bus.is_none_or(|b| x.bus == b));
        for (key, w) in near.filter_map(|x| self.still(x)) {
            words.entry(key).or_default().insert(w);
        }
        words
            .into_iter()
            .map(|(key, ws)| (key, ws.into_iter().map(|w| (w, m.cnf.var())).collect()))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-895
    /// The windows within a deadline: every node done by the latest earliest start plus
    /// one II, the latest starts relaxed back over the edges; `None` when a window closes.
    fn deadline(&self) -> Option<(Vec<i32>, Vec<i32>)> {
        let n = self.est.len();
        let nodes = || (0..n).filter(|&o| self.rows.is_node(o));
        let end = nodes().map(|o| self.est[o]).max()? + self.rows.ii;
        let (mut lo, mut hi) = (self.est.clone(), self.lst.clone());
        nodes().for_each(|o| hi[o] = hi[o].min(end));
        self.relax(&mut lo, &mut hi)?;
        nodes().all(|o| lo[o] <= hi[o]).then_some((lo, hi))
    }

    // TRLC-LINKS: REQ-TC-895
    /// The buses node `o` may take at `t`: one for a node without an access.
    fn bus_choices(&self, o: usize, t: i32) -> Vec<Bus> {
        let r = &self.rows;
        let claims = r.template(o, t, Bus::Dm);
        if claims.iter().any(|c| matches!(c.1, Claim::Bus(_))) {
            r.buses(o)
        } else {
            vec![Bus::Dm]
        }
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-909
    /// Each node starts once: the order variables rise once, an option holds exactly at its
    /// time, a time taken has one of its options (or the node is a skipped second load).
    fn order_clauses(&self, m: &mut Model) {
        let mut at: BTreeMap<(usize, i32), Vec<i32>> = BTreeMap::new();
        for x in &m.opts {
            at.entry((x.node, x.t)).or_default().push(x.var);
        }
        for o in (0..m.y.len()).filter(|&o| self.rows.is_node(o)) {
            let skip = m.skip.get(&o).copied();
            for t in m.lo[o]..=m.hi[o] {
                let xs = at.get(&(o, t)).map_or(&[][..], |v| &v[..]);
                start_clauses(m, (o, t, skip), xs);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-909
    /// Every edge: the head starts no earlier than the tail plus the edge's weight, unless
    /// an end is an offered second load that is skipped.
    fn edge_clauses(&self, m: &mut Model) {
        for e in self.edges.iter().filter(|e| e.from != e.to) {
            let unless =
                [e.from, e.to].map(|o| m.skip.get(&o).map_or(Lit::False, |&s| Lit::Var(s)));
            edge_if(m, (e, self.rows.ii), &unless);
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// The options holding each claim kind in each row modulo II.
    fn row_table(&self, m: &Model) -> Vec<Row> {
        let ii = self.rows.ii;
        let mut rows: Vec<Row> = (0..ii)
            .map(|_| std::array::from_fn(|_| Vec::new()))
            .collect();
        for x in &m.opts {
            let claims = match x.form {
                Some(f) => self.rows.template_as(x.node, (x.t, x.bus), f),
                None => self.rows.template(x.node, x.t, x.bus),
            };
            for (u, c) in claims {
                rows[u.rem_euclid(ii) as usize][kind(c)].push((x.var, x.node));
            }
        }
        rows
    }

    // TRLC-LINKS: REQ-TC-895
    /// The rows modulo II: at most one claim of a single kind, no two clashing kinds from
    /// different nodes, packed multiplies and ALU ops only as the pairing rules allow, PM
    /// accesses within each fetch conflict set's ways.
    fn row_clauses(&self, m: &mut Model) {
        let rows = self.row_table(m);
        for row in &rows {
            for list in &row[..SINGLE] {
                let vars: Vec<i32> = list.iter().map(|x| x.0).collect();
                m.cnf.at_most(&vars, 1);
            }
            for &(a, b) in &CLASH {
                m.cnf.clauses.extend(apart(&row[a], &row[b], |_, _| true));
            }
            let unpaired = |mul: usize, alu: usize| !self.pairs(mul, alu);
            m.cnf.clauses.extend(apart(&row[0], &row[1], unpaired));
        }
        self.pm_clauses(m, &rows);
    }

    // TRLC-LINKS: REQ-TC-895
    /// Whether multiply node `mul` and ALU node `alu` may share an instruction.
    fn pairs(&self, mul: usize, alu: usize) -> bool {
        self.pairs_as((mul, alu), &|v| v)
    }

    // TRLC-LINKS: REQ-TC-895, REQ-TC-909
    /// [`Ims::pairs`] with each operand value `v` read as `read(v)`.
    pub(super) fn pairs_as(
        &self,
        (mul, alu): (usize, usize),
        read: &dyn Fn(usize) -> usize,
    ) -> bool {
        let r = &self.rows;
        let op = r.flag.filter(|f| f.1 == alu).map_or(alu, |f| f.0);
        r.cx.unit(alu) != Unit::Sel && r.pair_ok_as((mul, op), read)
    }

    // TRLC-LINKS: REQ-TC-895
    /// PM accesses within each fetch conflict set's ways.
    fn pm_clauses(&self, m: &mut Model, rows: &[Row]) {
        let r = &self.rows;
        let mut sets: BTreeMap<usize, Vec<i32>> = BTreeMap::new();
        for (q, row) in rows.iter().enumerate() {
            let set = crate::mrt::pm_set_at(r.cx.m.pm(), r.ii, q as i32);
            sets.entry(set)
                .or_default()
                .extend(row[PM].iter().map(|x| x.0));
        }
        let ways = r.cx.m.pm().ways as usize;
        sets.values().for_each(|vars| m.cnf.at_most(vars, ways));
    }

    // TRLC-LINKS: REQ-TC-895
    /// No fixed-point compute within the clear distance after a float multiply.
    fn fixed_clauses(&self, m: &mut Model) {
        let r = &self.rows;
        let (g, ii) = (&r.cx.g, r.ii);
        let mut muls: Vec<Vec<(i32, usize)>> = vec![Vec::new(); ii as usize];
        let mut fixed: Vec<(i32, usize, i32)> = Vec::new();
        for x in &m.opts {
            let Some((c, tc)) = r.compute_of(x.node, x.t) else {
                continue;
            };
            let k = &g.ops[c].kind;
            if *k == Kind::Compute(Opc::FMul) {
                muls[tc.rem_euclid(ii) as usize].push((x.var, x.node));
            }
            if fixed_operand(k) {
                fixed.push((x.var, x.node, tc));
            }
        }
        let fd = r.cx.m.clear_dist(Hazard::FmulToFixed);
        for (v, o, tc) in fixed {
            let before = (1..fd).flat_map(|d| &muls[(tc - d).rem_euclid(ii) as usize]);
            let pairs = before.filter(|w| w.1 != o).map(|w| vec![-v, -w.0]);
            m.cnf.clauses.extend(pairs.collect::<Vec<_>>());
        }
    }

    // TRLC-LINKS: REQ-TC-895
    /// A float multiply reads two results of one instruction only at the clear distance.
    fn fresh_clauses(&self, m: &mut Model) {
        let r = &self.rows;
        let g = &r.cx.g;
        let cd = r.cx.m.clear_dist(Hazard::MulOperandsFresh);
        for c in (0..g.ops.len()).filter(|&c| g.ops[c].kind == Kind::Compute(Opc::FMul)) {
            let computed = |v: &usize| g.prod[*v].filter(|&p| !r.is_load(p));
            let srcs: Vec<(usize, i32)> = g.ops[c]
                .srcs
                .iter()
                .filter_map(computed)
                .map(|p| r.node_of(p))
                .collect();
            let [(a, oa), (b, ob)] = srcs[..] else {
                continue;
            };
            let (mn, om) = r.node_of(c);
            for ta in m.lo[a]..=m.hi[a] {
                let w = ta + oa;
                let mut cl: Vec<Lit> = m.not_at(a, ta).to_vec();
                cl.extend(m.not_at(b, w - ob));
                cl.push(m.by(mn, w + cd - 1 - om));
                m.cnf.add(&cl);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-896
    /// The lives of the values computed or loaded in the loop.
    fn lives(&self) -> Vec<Life> {
        let r = &self.rows;
        let g = &r.cx.g;
        let read = |&(u, pos): &(usize, usize)| {
            let (un, uo) = r.node_of(u);
            (un, uo - super::early(r, u, pos))
        };
        let life = |v: usize| {
            let (node, off) = r.node_of(g.prod[v]?);
            let group = self.group_of(v);
            let reads = g.uses[v].iter().map(read).collect();
            Some(Life {
                val: v,
                group,
                node,
                off,
                reads,
                opt: None,
                cond: Vec::new(),
            })
        };
        (0..g.prod.len()).filter_map(life).collect()
    }

    // TRLC-LINKS: REQ-TC-896
    /// The registers value `v` is held in when its readers pack: its preferred role group,
    /// else the role group every reader with a multifunction role reads it in (each
    /// reader oriented as a packed instruction reads it), else the file.
    fn group_of(&self, v: usize) -> u16 {
        let r = &self.rows;
        if r.cx.pref[v] != 0 {
            return r.cx.pref[v];
        }
        let role = |&(u, pos): &(usize, usize)| {
            let roles = r.cx.roles[u].as_ref()?;
            let swap = r.orient(u)? && roles.len() == 2;
            let k = if swap { 1 - pos } else { pos };
            Some(r.cx.m.group(*roles.get(k)?))
        };
        let groups: Vec<u16> = r.cx.g.uses[v].iter().filter_map(role).collect();
        let all = groups.iter().fold(FILE, |a, g| a & g);
        if groups.is_empty() || all == 0 {
            FILE
        } else {
            all
        }
    }

    // TRLC-LINKS: REQ-TC-896
    /// The bounds the placed times break and the model does not hold yet.
    fn crowded(&self, m: &Model) -> Vec<(u16, usize)> {
        let mut over = self.over_keys(m);
        over.retain(|key| !m.bounded.contains_key(key));
        over
    }

    // TRLC-LINKS: REQ-TC-896, REQ-TC-909
    /// The bounds the placed times break: rows (modulo II) where more values are live than
    /// registers, in the file or in the role group the values prefer, as `color` counts
    /// lives (a value written at `w` and last read at `e` holds the rows `w+1..=e`).
    fn over_keys(&self, m: &Model) -> Vec<(u16, usize)> {
        let mut count: BTreeMap<(u16, usize), usize> = BTreeMap::new();
        let keys = m.lives.iter().flat_map(|l| {
            let rows = self.held(l).into_iter();
            rows.flat_map(move |q| {
                let group = (l.group != FILE).then_some((l.group, q));
                std::iter::once((FILE, q)).chain(group)
            })
        });
        keys.for_each(|k| *count.entry(k).or_default() += 1);
        let over = |(key, n): &(&(u16, usize), &usize)| **n > m.cap(key.0);
        count.iter().filter(over).map(|x| *x.0).collect()
    }

    // TRLC-LINKS: REQ-TC-896, REQ-TC-909
    /// The rows (modulo II) life `l` holds in the placed times (none for the value of an
    /// offered second load that is skipped; the reads it would serve count for the first).
    fn held(&self, l: &Life) -> Vec<usize> {
        let (t, ii) = (&self.rows.t, self.rows.ii);
        let at = match (t[l.node], l.opt) {
            (Some(at), _) => at,
            (None, Some(_)) => return Vec::new(),
            (None, None) => 0,
        };
        let w = at + l.off;
        let cond = (l.cond.iter())
            .filter(|x| t[x.2].is_none())
            .map(|&(u, c, _, _)| (u, c));
        let reads = (l.reads.iter().copied().chain(cond)).map(|(u, c)| t[u].unwrap_or(0) + c);
        let e = reads.max().unwrap_or(w).min(w + ii);
        (w + 1..=e).map(|tau| tau.rem_euclid(ii) as usize).collect()
    }

    // TRLC-LINKS: REQ-TC-896
    /// Hold the bounds `keys` (role group or file, row modulo II): at most the bound's
    /// registers among the lives that may be live at that row.
    fn live_rows(&self, m: &mut Model, keys: &[(u16, usize)]) {
        for &(group, q) in keys {
            let lits = self.live_lits(m, (group, q));
            let cap = m.cap(group);
            let off = m.cnf.var();
            m.cnf.at_most_if(&lits, cap, &[off]);
            m.bounded.insert((group, q), -off);
        }
    }

    // TRLC-LINKS: REQ-TC-896, REQ-TC-909
    /// The live variables of the lives of `group` (or all) at the times of row `q`.
    fn live_lits(&self, m: &mut Model, (group, q): (u16, usize)) -> Vec<i32> {
        let ii = self.rows.ii;
        let of = |k: &usize| group == FILE || m.lives[*k].group == group;
        let at_q = |k: usize| {
            let times = m
                .span(k, ii)
                .filter(move |t| t.rem_euclid(ii) as usize == q);
            times.map(move |t| (k, t))
        };
        let times: Vec<(usize, i32)> = (0..m.lives.len()).filter(of).flat_map(at_q).collect();
        times.into_iter().map(|(k, t)| m.live_var(k, t)).collect()
    }
}

// TRLC-LINKS: REQ-TC-895
/// The clauses that keep the options of `a` and of `b` out of one row, for the pairs of
/// different nodes `clash` names.
fn apart(
    a: &[(i32, usize)],
    b: &[(i32, usize)],
    clash: impl Fn(usize, usize) -> bool,
) -> Vec<Vec<i32>> {
    let pairs = a.iter().flat_map(|x| b.iter().map(move |y| (x, y)));
    pairs
        .filter(|(x, y)| x.1 != y.1 && clash(x.1, y.1))
        .map(|(x, y)| vec![-x.0, -y.0])
        .collect()
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-909
/// Node `o` starts at `t` exactly when one of its options `xs` there holds: the order
/// variables rise at most once, an option holds only at its time, at most one holds. An
/// offered second load (`skip`, its skip variable) that is skipped has a time and no option.
fn start_clauses(m: &mut Model, (o, t, skip): (usize, i32, Option<i32>), xs: &[i32]) {
    let (now, prev) = (m.by(o, t), m.by(o, t - 1));
    m.cnf.add(&[prev.not(), now]);
    for &x in xs {
        m.cnf.add(&[Lit::Var(-x), now]);
        m.cnf.add(&[Lit::Var(-x), prev.not()]);
    }
    let mut c = vec![now.not(), prev];
    c.extend(xs.iter().map(|&x| Lit::Var(x)));
    c.extend(skip.map(Lit::Var));
    m.cnf.add(&c);
    m.cnf.at_most(xs, 1);
}

// TRLC-LINKS: REQ-TC-895, REQ-TC-909
/// Edge `e` at `ii` as one clause per time of its head, each with the literals `unless`
/// (the edge holds unless one of them does).
fn edge_if(m: &mut Model, (e, ii): (&crate::ir::Edge, i32), unless: &[Lit]) {
    let w = e.lat - e.dist as i32 * ii;
    for t in m.lo[e.to]..=m.hi[e.to] {
        let mut c = vec![m.by(e.to, t).not(), m.by(e.from, t - w)];
        c.extend_from_slice(unless);
        m.cnf.add(&c);
    }
}
