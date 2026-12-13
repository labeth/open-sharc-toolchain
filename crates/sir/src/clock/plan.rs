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
use super::table::KTest;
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
    /// The value of every test as a node ([`super::table::test_nodes`]).
    pub test_vals: Vec<Id>,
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
}

struct Planner<'a, 'b> {
    rates: &'b mut Rates<'a>,
    dag: Dag,
    /// Exact rows (literals of the original equations).
    rows: BTreeSet<Conj>,
    /// Nodes replaced under an assumption (a held word's next value by the word).
    subst: BTreeMap<Id, Id>,
    memo: BTreeMap<Id, Id>,
}

// TRLC-LINKS: REQ-TC-792, REQ-TC-793
/// The plan for the loop of `rates`; `None` when no assumption could be made.
pub(crate) fn plan(rates: &mut Rates, header: &BTreeSet<Value>) -> Option<Plan> {
    let dag = rates.lf.dag.clone();
    let mut p = Planner {
        rates,
        dag,
        rows: BTreeSet::new(),
        subst: BTreeMap::new(),
        memo: BTreeMap::new(),
    };
    let assumed = p.assume_words();
    if assumed == 0 {
        return None;
    }
    let lf = p.rates.lf;
    let (stores, shadows) = p.words();
    let carried = lf.carried.iter().map(|n| p.hot(*n)).collect();
    let outs = lf
        .outs
        .iter()
        .map(|o| (p.hot(o.addr), p.hot(o.val)))
        .collect();
    let rows = p.tests();
    let written = lf.next.keys().cloned().collect();
    let later = if forcing() {
        p.later(&rows, header)
    } else {
        BTreeMap::new()
    };
    let (tests, rows) = table_form(&p.dag, (rows, &later), (&stores, header, &written));
    let test_vals = super::table::test_nodes(&mut p.dag, &tests);
    Some(Plan {
        dag: p.dag,
        rows,
        tests,
        test_vals,
        stores,
        carried,
        outs,
        shadows,
        assumed,
    })
}

thread_local! {
    /// Whether the plans made on this thread force the rows of an active mode; unset: as
    /// the environment says.
    static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-860
/// Whether rows of an active mode are forced instead of tested ([`super::table`]):
/// what [`with_force`] set, else `SIR_CLOCK_FORCE=1`.
fn forcing() -> bool {
    let env = || std::env::var("SIR_CLOCK_FORCE").is_ok_and(|v| v == "1");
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
fn table_form(
    dag: &Dag,
    (rows, later): (Vec<Vec<Test>>, &BTreeMap<Id, Id>),
    (stores, carried, written): (&BTreeMap<Key, Id>, &BTreeSet<Value>, &BTreeSet<Key>),
) -> (Vec<KTest>, Vec<Vec<Test>>) {
    if std::env::var("SIR_CLOCK_TABLE").is_ok_and(|v| v == "0") {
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
    let facts = super::table::Facts {
        stable: &stable,
        fixed: &fixed,
        force: forcing(),
        later,
    };
    super::table::build(dag, &rows, &facts)
}

// TRLC-LINKS: REQ-TC-792
/// Whether a row keeps every positive float compare of its conjunction that reads no
/// counter (`SIR_CLOCK_ROWS=1` keeps one: a cheaper guard that fires more often).
fn all_compares() -> bool {
    !std::env::var("SIR_CLOCK_ROWS").is_ok_and(|v| v == "1")
}

impl Planner<'_, '_> {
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
            if self.refute(&cond) {
                self.subst.insert(lf.next[&k], to);
                n += 1;
            }
        }
        n
    }

    // TRLC-LINKS: REQ-TC-792
    /// Whether `cond` may be assumed false: every conjunction has a row (then the rows are
    /// part of the guard).
    fn refute(&mut self, cond: &Dnf) -> bool {
        let rows: Option<Vec<Conj>> = cond.0.iter().map(|c| self.row(c)).collect();
        match rows {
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
    fn hot(&mut self, n: Id) -> Id {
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
        if i.op == Opcode::Select {
            if let Some(arm) = self.folded(&args) {
                return self.hot(arm);
            }
        }
        if let Some(z) = self.zero_converted(&i, &args) {
            return z;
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
    fn folded(&mut self, args: &[Id]) -> Option<Id> {
        let c = self.rates.nz(args[0]);
        if self.zero(args[0]) {
            return Some(args[2]);
        }
        let not = c.not()?;
        (not.is_never() || (!not.is_always() && self.refute(&not))).then_some(args[1])
    }

    // TRLC-LINKS: REQ-TC-793
    /// Whether integer node `n` is zero on the hot path (proved, or assumed with rows).
    fn zero(&mut self, n: Id) -> bool {
        let c = self.rates.nz(n);
        c.is_never() || (!c.is_always() && self.refute(&c))
    }

    // TRLC-LINKS: REQ-TC-792
    /// The rows as tests on hot values (the hot value of a compare may need more rows:
    /// repeated until none is new).
    fn tests(&mut self) -> Vec<Vec<Test>> {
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
            out.insert(tests.collect());
            seen.insert(row);
        }
        out.into_iter().collect()
    }
}
