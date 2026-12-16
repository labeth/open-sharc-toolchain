// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The guard and the hot-path values of a clocked loop (docs/design/clocking.md sections
//! 2.2, 2.3 and 3; rule X2 of the round-2 design).
//!
//! An assumption ("this held word does not change", "this counter steps", "this select
//! condition is false") is made only when every conjunction of its exact condition has a
//! *row*: a sub-conjunction with all its mode literals and one positive float compare.
//! Dropping literals only weakens, so "every row is false" implies every assumption made.
//! A conjunction without a mode literal or without a compare has no row, and its
//! assumption is not made (the word stays tick, the select stays).
//!
//! The hot value of a node is the node with the assumptions applied: a held word's next
//! value is the word, a counter's is its step, a refuted select is its other arm. The
//! compares of the rows are themselves hot values: an assumption about a node only has
//! conditions built from that node's operands, so by induction over the node order every
//! assumption holds whenever every row, evaluated on hot values, is false.

use super::dnf::{Atom, Conj, Dnf};
use super::expr::{Dag, Id, Key, Node};
use super::rates::{Rate, Rates};
use super::table::{Coef, KTest};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};

/// One test of a guard row, on hot values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Test {
    /// The mode word (its node) is non-zero (`true`) or zero.
    Mode(Id, bool),
    /// The compare node is true.
    Cmp(Id),
}

/// What the emitter needs: the equations with the hot nodes added, the guard, and the
/// hot value of everything an iteration without an event writes.
pub(crate) struct Plan {
    pub dag: Dag,
    /// The guard: true when the tests of one row all hold, or a difference test of
    /// `tests` is not above zero.
    pub rows: Vec<Vec<Test>>,
    /// Proved difference tests (the mode-table form of rows, [`super::table`]).
    pub tests: Vec<KTest>,
    /// How many of `tests`, at their end, are the flip tests of the frozen values (the
    /// level tests, [`super::table::flip`]; clocking.md 4.33).
    pub levels: usize,
    /// The value of every test as a node ([`super::table::test_nodes`]).
    pub test_vals: Vec<Id>,
    /// Carried words that are no coefficient of a test (frozen values, [`super::freeze`]),
    /// with their types. Word nodes number these first, then the tests' coefficients.
    pub words: Vec<(Coef, Type)>,
    /// Private words the hot path stores, with their hot values.
    pub stores: BTreeMap<Key, Id>,
    /// Hot values of the back edge's arguments.
    pub carried: Vec<Id>,
    /// Hot (address, value) of the other stores, in order.
    pub outs: Vec<(Id, Id)>,
    /// Words fixed after the loop from their home word.
    pub shadows: Vec<(Key, Key)>,
    /// Words (held, counters) whose assumption was made.
    pub assumed: usize,
    /// Values that change at edges only are carried words ([`super::hoist`]).
    pub hoisted: bool,
    /// Counter deadlines ([`super::deadline`]): `(hot next of counter k, Word node K_k)`
    /// where `K_k = (c_k + 1) + J*` and the guard fires when `K_k - next_k <= 0`.
    /// Empty when deadlines are off, lazy budgets took over, or no counter compare qualifies.
    pub deadline: Vec<(Id, Id)>,
    /// Carried integer segment budget `Word(J*)` when `SIR_CLOCK_LAZY=1` moves counter
    /// deadlines out of the hot body ([`super::lazy`]).
    pub budget: Option<Id>,
    /// Stepping `i32` counters removed from `stores` and committed as `c += elapsed` at
    /// fires and call exit ([`super::lazy`]).
    pub lazy_counters: Vec<Key>,
    /// Frozen latches `(key, Word node)` removed from `stores` and committed from their
    /// carried edge word when `elapsed > 0` ([`super::lazy`]).
    pub lazy_latches: Vec<(Key, Id)>,
}

pub(super) struct Planner<'a, 'b> {
    pub(super) rates: &'b mut Rates<'a>,
    pub(super) dag: Dag,
    /// Exact rows (literals of the original equations).
    rows: BTreeSet<Conj>,
    /// Nodes replaced under an assumption (a held word's next value by the word).
    pub(super) subst: BTreeMap<Id, Id>,
    memo: BTreeMap<Id, Id>,
    /// Values of the loop header (they change from iteration to iteration).
    pub(super) header: &'b BTreeSet<Value>,
    /// The frozen values ([`super::freeze`]).
    pub(super) fz: super::freeze::Frozen,
    /// Once the hot path is planned: the words it stores ([`super::hoist`]).
    pub(super) stored: Option<BTreeSet<Key>>,
}

impl Plan {
    // TRLC-LINKS: REQ-TC-867
    /// Every carried word in the order of the word nodes, with its type.
    pub(crate) fn coefs(&self) -> impl Iterator<Item = (&Coef, Type)> {
        let own = self.words.iter().map(|(c, ty)| (c, *ty));
        let tests = self.tests.iter().flat_map(|t| &t.coefs);
        own.chain(tests.map(|c| (c, Type::F32)))
    }

    // TRLC-LINKS: REQ-TC-937
    /// Whether this plan uses lazy counters, lazy latches, or a carried segment budget.
    pub(crate) fn has_lazy(&self) -> bool {
        self.budget.is_some() || !self.lazy_counters.is_empty() || !self.lazy_latches.is_empty()
    }

    // TRLC-LINKS: REQ-TC-937
    /// Whether word `k` changes on the hot path (directly stored or lazily committed).
    pub(crate) fn is_hot_stored(&self, k: &Key) -> bool {
        self.stores.contains_key(k)
            || self.lazy_counters.contains(k)
            || self.lazy_latches.iter().any(|(x, _)| x == k)
    }
}

/// The tests, the rows that stay, the exact row of each row, any in-loop counter deadlines,
/// and any carried segment budget ([`Planner::guard`]).
type Guarded = (
    (Vec<KTest>, usize),
    Vec<Vec<Test>>,
    BTreeMap<BTreeSet<Test>, Conj>,
    Vec<(Id, Id)>,
    Option<Id>,
);

/// Most rounds of [`plan`] that turn levels into frozen values.
const ROUNDS: usize = 6;

// TRLC-LINKS: REQ-TC-792, REQ-TC-793, REQ-TC-867
/// The plan for the loop of `rates`; `None` when no assumption could be made. With
/// forced rows and `SIR_CLOCK_FREEZE=1`, the conditions whose rows were forced (levels) are
/// planned again as frozen values ([`super::freeze`]) until no row is forced; when that
/// fails the plan with the forced rows stands.
pub(crate) fn plan(rates: &mut Rates, header: &BTreeSet<Value>) -> Option<Plan> {
    let (first, mut found) = plan_with(rates, header, &BTreeSet::new())?;
    if !super::freeze::freezing() || found.is_empty() {
        return Some(first);
    }
    let mut levels = BTreeSet::new();
    for _ in 0..ROUNDS {
        levels.append(&mut found);
        let Some((p, more)) = plan_with(rates, header, &levels) else {
            break;
        };
        if more.is_empty() {
            return Some(p);
        }
        found = more;
    }
    Some(first)
}

// TRLC-LINKS: REQ-TC-792, REQ-TC-793, REQ-TC-867
/// Initializes a [`Planner`] for one planning round with frozen `levels`.
fn new_planner<'a, 'b>(
    rates: &'b mut Rates<'a>,
    header: &'b BTreeSet<Value>,
    levels: &BTreeSet<Conj>,
) -> Planner<'a, 'b> {
    let dag = rates.lf.dag.clone();
    Planner {
        rates,
        dag,
        rows: BTreeSet::new(),
        subst: BTreeMap::new(),
        memo: BTreeMap::new(),
        header,
        fz: super::freeze::Frozen::new(levels),
        stored: None,
    }
}

/// Hot roots inspected by [`extract_lazy`].
type LazyHot<'a> = (
    &'a [Id],
    &'a [(Id, Id)],
    &'a [Id],
    &'a [Vec<Test>],
    &'a [(Id, Id)],
);

// TRLC-LINKS: REQ-TC-937
/// Extracts lazy counters and latches from `stores` when `SIR_CLOCK_LAZY=1`.
fn extract_lazy(
    p: &Planner,
    stores: &mut BTreeMap<Key, Id>,
    (carried, outs, test_vals, rows, deadline): LazyHot<'_>,
) -> (Vec<Key>, Vec<(Key, Id)>) {
    if !super::lazy::enabled() {
        return (Vec::new(), Vec::new());
    }
    let mut all_tests = test_vals.to_vec();
    all_tests.extend(rows.iter().flatten().map(|t| match *t {
        Test::Mode(n, _) | Test::Cmp(n) => n,
    }));
    super::lazy::extract(
        (&p.dag, stores),
        (carried, outs, &all_tests, deadline),
        &p.fz.latches,
    )
}

// TRLC-LINKS: REQ-TC-792, REQ-TC-793, REQ-TC-867, REQ-TC-933, REQ-TC-935, REQ-TC-937
/// One round of [`plan`]: the rows of `levels` are not assumed false. The plan, and the
/// rows it forces; `None` when no assumption could be made or a level could not be
/// frozen.
fn plan_with(
    rates: &mut Rates,
    header: &BTreeSet<Value>,
    levels: &BTreeSet<Conj>,
) -> Option<(Plan, BTreeSet<Conj>)> {
    let mut p = new_planner(rates, header, levels);
    let assumed = p.assume_words();
    if assumed == 0 {
        return None;
    }
    let lf = p.rates.lf;
    let (mut stores, shadows) = p.words();
    let carried: Vec<Id> = lf.carried.iter().map(|n| p.hot(*n)).collect();
    let mut outs: Vec<(Id, Id)> = lf
        .outs
        .iter()
        .map(|o| (p.hot(o.addr), p.hot(o.val)))
        .collect();
    let ((tests, levels), rows, of, deadline, budget) = p.guard(&stores)?;
    p.hoist(&mut stores, &mut outs);
    let words = p.fz.words(&p.dag);
    let test_vals = super::table::test_nodes(&mut p.dag, &tests, words.len() as u32);
    let (lazy_counters, lazy_latches) = extract_lazy(
        &p,
        &mut stores,
        (&carried, &outs, &test_vals, &rows, &deadline),
    );
    let forced = forced_rows(&tests, &of);
    let plan = Plan {
        dag: p.dag,
        rows,
        tests,
        levels,
        test_vals,
        words,
        stores,
        carried,
        outs,
        shadows,
        assumed,
        hoisted: super::hoist::hoisting(),
        deadline,
        budget,
        lazy_counters,
        lazy_latches,
    };
    Some((plan, forced))
}

// TRLC-LINKS: REQ-TC-867
/// The exact rows (`of`: by their tests) that the forces of `tests` stand for, with the
/// rows those imply.
fn forced_rows(tests: &[KTest], of: &BTreeMap<BTreeSet<Test>, Conj>) -> BTreeSet<Conj> {
    let mut out = BTreeSet::new();
    for (cond, cmps) in tests
        .iter()
        .filter(|t| t.diffs.is_empty())
        .flat_map(|t| &t.rows)
    {
        for conj in cond {
            let modes = conj.iter().map(|(n, pos)| Test::Mode(*n, *pos));
            let row: BTreeSet<Test> = modes.chain(cmps.iter().map(|c| Test::Cmp(*c))).collect();
            let implied = of.iter().filter(|(r, _)| row.is_subset(r));
            out.extend(implied.map(|(_, c)| c.clone()));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-867
/// `SIR_CLOCK_TRACE`: why a round of [`plan`] froze nothing, on standard error.
fn note(why: &str) {
    if std::env::var_os("SIR_CLOCK_TRACE").is_some() {
        eprintln!("clock: frozen values: {why}");
    }
}

thread_local! {
    /// Whether the plans made on this thread force the rows of an active mode; unset: as
    /// the environment says.
    static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-860
/// Whether rows of an active mode are forced instead of tested ([`super::table`]):
/// what [`with_force`] set, else the setting `SIR_CLOCK_FORCE`.
pub(super) fn forcing() -> bool {
    let env = || super::settings::on("SIR_CLOCK_FORCE");
    FORCE.with(|c| c.get()).unwrap_or_else(env)
}

// TRLC-LINKS: REQ-TC-860
/// Runs `f` with the plans of this thread forcing the rows of an active mode (`on`) or
/// not, whatever the environment says.
pub(crate) fn with_force<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let prev = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(prev));
    r
}

// TRLC-LINKS: REQ-TC-796
/// The rows in mode-table form where that is proved (`SIR_CLOCK_TABLE=0` keeps every row):
/// the difference tests and the rows that stay. A mode word the hot path stores keeps its
/// rows; a threshold is computed from constants, values from before the loop (not in
/// `carried`, the header's) and words the body never stores (not in `written`), without
/// reading other memory (a stream the loop writes may overlap it). `later`: the compares and
/// mode words of `rows` one iteration later ([`Planner::later`]; empty unless rows are forced).
/// `flips`: the proved flip tests of the frozen values, joined with the others.
fn table_form(
    dag: &Dag,
    (rows, later, flips): (Vec<Vec<Test>>, &BTreeMap<Id, Id>, Vec<KTest>),
    (stores, carried, written): (&BTreeMap<Key, Id>, &BTreeSet<Value>, &BTreeSet<Key>),
) -> (Vec<KTest>, Vec<Vec<Test>>) {
    if !super::settings::not_off("SIR_CLOCK_TABLE") {
        return (Vec::new(), rows);
    }
    let stable = |n: Id| matches!(dag.node(n), Node::Prev(k) if !stores.contains_key(k));
    let fixed = |n: Id| {
        dag.cone(&[n]).into_iter().all(|x| match dag.node(x) {
            Node::Leaf(v) => !carried.contains(v),
            Node::Prev(k) => !written.contains(k),
            Node::Word(_) => false,
            Node::Op(i, _) => !matches!(i.op, Opcode::Div | Opcode::Rem | Opcode::Load),
        })
    };
    let stored = |n: Id| match dag.node(n) {
        Node::Prev(k) => stores.get(k).copied(),
        _ => None,
    };
    let prune = super::settings::on("SIR_CLOCK_PRUNE");
    let facts = super::table::Facts {
        stable: &stable,
        fixed: &fixed,
        force: forcing(),
        later,
        flips,
        stored: prune.then_some(&stored as &dyn Fn(Id) -> Option<Id>),
    };
    super::table::build(dag, &rows, &facts)
}

// TRLC-LINKS: REQ-TC-792
/// Whether a row keeps every positive float compare of its conjunction that reads no
/// counter (`SIR_CLOCK_ROWS=1` keeps one: a cheaper guard that fires more often).
fn all_compares() -> bool {
    !super::settings::on("SIR_CLOCK_ROWS")
}

impl Planner<'_, '_> {
    // TRLC-LINKS: REQ-TC-796, REQ-TC-867, REQ-TC-935, REQ-TC-937
    /// The guard of the planned hot values (`stores`: the words the hot path stores): the
    /// difference tests with the flip tests of the frozen values, the rows that stay, the
    /// exact row of every row and any counter deadlines. `None` when a level could not be
    /// frozen.
    fn guard(&mut self, stores: &BTreeMap<Key, Id>) -> Option<Guarded> {
        let (rows, of) = self.tests();
        let Some((flips, deadline, budget)) = self.flips(stores) else {
            note("a level is not frozen (its integer, a guess or the proof of a flip test)");
            return None;
        };
        let (lf, header) = (self.rates.lf, self.header);
        let written = lf.next.keys().cloned().collect();
        let later = match forcing() {
            true => self.later(&rows, header),
            false => BTreeMap::new(),
        };
        let asked = flips.len();
        let facts = (stores, header, &written);
        let (tests, rows) = table_form(&self.dag, (rows, &later, flips), facts);
        if asked > 0 && tests.len() < asked {
            // The join of the tests is not proved: nothing may be frozen.
            note("the join of the tests with the flip tests is not proved");
            return None;
        }
        // The flip tests are joined last ([`super::table::build`]).
        Some(((tests, asked), rows, of, deadline, budget))
    }

    // TRLC-LINKS: REQ-TC-867, REQ-TC-934
    /// The hot value of the select or conversion `i` on `args` when an assumption about it
    /// was not made since `denied` because its row is a level: the frozen value. A level
    /// that cannot be frozen fails the round.
    fn level(&mut self, n: Id, denied: usize, (i, args): (&Inst, &[Id])) -> Option<Id> {
        if self.fz.denied == denied {
            return None;
        }
        let h = self.frozen(n, i, args);
        self.fz.failed |= h.is_none();
        h
    }

    // TRLC-LINKS: REQ-TC-864
    /// Every compare and mode word of `rows` one iteration later, where that is known
    /// ([`Dag::later`]): the words by the exact values the iteration leaves (an iteration
    /// whose row holds is an exact one), values from before the loop as they are.
    fn later(&mut self, rows: &[Vec<Test>], header: &BTreeSet<Value>) -> BTreeMap<Id, Id> {
        let lf = self.rates.lf;
        let fixed = |v: Value| !header.contains(&v);
        let node = |t: &Test| match t {
            Test::Cmp(n) | Test::Mode(n, _) => *n,
        };
        let nodes: BTreeSet<Id> = rows.iter().flatten().map(node).collect();
        let at = |n: Id| Some((n, self.dag.later(n, &lf.next, &fixed)?));
        nodes.into_iter().filter_map(at).collect()
    }

    // TRLC-LINKS: REQ-TC-793
    /// The words the hot path stores with their hot values (a word whose hot value is
    /// itself is not stored), and the shadow words with their homes.
    fn words(&mut self) -> (BTreeMap<Key, Id>, Vec<(Key, Key)>) {
        let lf = self.rates.lf;
        let (mut stores, mut shadows) = (BTreeMap::new(), Vec::new());
        for (k, rate) in self.rates.word.clone() {
            if let Rate::Shadow(home) = rate {
                shadows.push((k, home));
                continue;
            }
            let hot = self.hot(lf.next[&k]);
            if self.rates.prev(&k) != Some(hot) {
                stores.insert(k, hot);
            }
        }
        (stores, shadows)
    }

    // TRLC-LINKS: REQ-TC-792
    /// Makes the assumptions of the held words and counters that have rows; their number.
    fn assume_words(&mut self) -> usize {
        let lf = self.rates.lf;
        let mut n = 0;
        for (k, rate) in self.rates.word.clone() {
            let (cond, to) = match rate {
                Rate::Held(c) => (c, self.rates.prev(&k)),
                Rate::Counter { reset, step } => (reset, Some(step)),
                _ => continue,
            };
            let Some(to) = to else { continue };
            let denied = self.fz.denied;
            if self.refute(&cond) {
                self.subst.insert(lf.next[&k], to);
                n += 1;
            } else if self.fz.denied > denied
                && self.dag.args_of(lf.next[&k], Opcode::Select).is_none()
            {
                // A level whose word is no select: nothing to freeze.
                self.fz.failed = true;
            }
        }
        n
    }

    // TRLC-LINKS: REQ-TC-792
    /// Whether `cond` may be assumed false: every conjunction has a row (then the rows are
    /// part of the guard), and none of them is a level.
    fn refute(&mut self, cond: &Dnf) -> bool {
        let rows: Option<Vec<Conj>> = cond.0.iter().map(|c| self.row(c)).collect();
        match rows {
            Some(rows) if rows.iter().any(|r| self.fz.levels.contains(r)) => {
                // A level: it holds for many iterations in a row, so it is not assumed
                // false; the caller freezes the value instead.
                self.fz.denied += 1;
                false
            }
            Some(rows) => {
                self.rows.extend(rows);
                true
            }
            None => false,
        }
    }

    // TRLC-LINKS: REQ-TC-792
    /// The row of conjunction `c`: its mode literals and one positive compare, if it has
    /// both.
    fn row(&self, c: &Conj) -> Option<Conj> {
        let mut row: Conj = c
            .iter()
            .filter(|(a, _)| matches!(a, Atom::Mode(_)))
            .copied()
            .collect();
        let cmps = c.iter().filter_map(|l| match l {
            (Atom::Cmp(n), true) => Some(*n),
            _ => None,
        });
        let mut cmps: Vec<Id> = cmps.collect();
        cmps.sort_by_key(|n| (self.reads_converted(*n), *n));
        let keep = if all_compares() {
            cmps.iter().filter(|n| !self.reads_converted(**n)).count()
        } else {
            1
        };
        if row.is_empty() || cmps.is_empty() {
            return None;
        }
        row.extend(cmps.iter().take(keep.max(1)).map(|n| (Atom::Cmp(*n), true)));
        Some(row)
    }

    // TRLC-LINKS: REQ-TC-792
    /// Whether node `n` is computed from an integer converted to float (a counter read:
    /// such a compare is a poor guard test).
    fn reads_converted(&self, n: Id) -> bool {
        let dag = &self.rates.lf.dag;
        dag.cone(&[n]).into_iter().any(|x| {
            dag.args_of(x, Opcode::Conv)
                .is_some_and(|a| dag.ty(x) == Type::F32 && dag.ty(a[0]) != Type::F32)
        })
    }

    // TRLC-LINKS: REQ-TC-793
    /// The hot value of node `n`.
    pub(super) fn hot(&mut self, n: Id) -> Id {
        if let Some(h) = self.memo.get(&n) {
            return *h;
        }
        let h = match self.subst.get(&n) {
            Some(to) => *to,
            None => self.hot_node(n),
        };
        self.memo.insert(n, h);
        h
    }

    // TRLC-LINKS: REQ-TC-793
    /// [`Planner::hot`] of a node no assumption replaces: a select with a refuted
    /// condition is its other arm, a converted integer that is refuted is zero, any other
    /// operation is itself on hot operands.
    fn hot_node(&mut self, n: Id) -> Id {
        let Node::Op(i, args) = self.dag.node(n).clone() else {
            return n;
        };
        let denied = self.fz.denied;
        if i.op == Opcode::Select {
            if let Some(arm) = self.folded(&args) {
                return self.hot(arm);
            }
        }
        if let Some(z) = self.zero_converted(&i, &args) {
            return z;
        }
        if let Some(h) = self.level(n, denied, (&i, &args)) {
            return h;
        }
        let hot: Vec<Id> = args.iter().map(|a| self.hot(*a)).collect();
        if hot == args {
            n
        } else {
            self.dag.op(&i, hot)
        }
    }

    // TRLC-LINKS: REQ-TC-793
    /// The conversion `i` of a zero when it converts an integer that is zero on the hot
    /// path to float.
    fn zero_converted(&mut self, i: &Inst, args: &[Id]) -> Option<Id> {
        let int_to_float = i.op == Opcode::Conv && i.ty == Some(Type::F32);
        let from = self.dag.ty(*args.first()?);
        if !int_to_float || from == Type::F32 || !self.zero(args[0]) {
            return None;
        }
        let z = self.dag.konst(from, 0);
        Some(self.dag.op(i, vec![z]))
    }

    // TRLC-LINKS: REQ-TC-793
    /// The arm a select with operands `args` takes when its condition, or the condition's
    /// negation, is refuted.
    pub(super) fn folded(&mut self, args: &[Id]) -> Option<Id> {
        let c = self.rates.nz(args[0]);
        if self.zero(args[0]) {
            return Some(args[2]);
        }
        let not = c.not()?;
        (not.is_never() || (!not.is_always() && self.refute(&not))).then_some(args[1])
    }

    // TRLC-LINKS: REQ-TC-793
    /// Whether integer node `n` is zero on the hot path (proved, or assumed with rows).
    pub(super) fn zero(&mut self, n: Id) -> bool {
        let c = self.rates.nz(n);
        c.is_never() || (!c.is_always() && self.refute(&c))
    }

    // TRLC-LINKS: REQ-TC-792
    /// The rows as tests on hot values (the hot value of a compare may need more rows:
    /// repeated until none is new), and the exact row of each.
    fn tests(&mut self) -> (Vec<Vec<Test>>, BTreeMap<BTreeSet<Test>, Conj>) {
        let mut of = BTreeMap::new();
        let mut seen: BTreeSet<Conj> = BTreeSet::new();
        if crate::opt::inject::on("clock_drop_row") {
            seen.extend(self.rows.first().cloned());
        }
        let mut out: BTreeSet<Vec<Test>> = BTreeSet::new();
        while let Some(row) = self.rows.difference(&seen).next().cloned() {
            let tests = row.iter().filter_map(|l| match l {
                (Atom::Mode(n), pos) => Some(Test::Mode(*n, *pos)),
                (Atom::Cmp(n), _) => Some(Test::Cmp(self.hot(*n))),
                (Atom::Opaque(_), _) => None,
            });
            let tests: Vec<Test> = tests.collect();
            of.insert(tests.iter().copied().collect(), row.clone());
            out.insert(tests);
            seen.insert(row);
        }
        (out.into_iter().collect(), of)
    }
}
