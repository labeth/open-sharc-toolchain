// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The guard of a two-lane kernel (docs/design/clocking.md section 4.4, REQ-TC-830).
//!
//! In the clocked loop the guard is `not (min(d1, .., dn) > 0)` on the difference tests
//! ([`super::table`]). A lane kernel holds the tests of a lane pair in one register, one
//! test per lane, and branches on the flags of one instruction. Its guard is the *fold*:
//!
//! ```text
//!   mx = min of lane x's differences        my = min of lane y's differences   (float MIN)
//!   g  = signed integer minimum of the words mx and my
//!   fire when g <= 0 as an integer
//! ```
//!
//! The last step is an integer operation on purpose. The flags of a float MIN do not say
//! "not above zero": a NaN result clears both the zero and the negative flag, and a NaN
//! difference is reachable (a zero coefficient times an infinite value). A float MIN gives
//! no denormal and gives NaN as all ones, so as integers its results are positive exactly
//! when they are floats above zero; the integer minimum of the two lanes is positive
//! exactly when both are. A lane with one difference still takes the MIN of it with itself.
//!
//! Nothing here is trusted: [`obligation`] states "the fold is quiet and one difference is
//! not above zero" as a function, and a fold is used only when the registered prover
//! ([`super::table::set_prover`]) discharges it.

use super::lanes::Lanes;
use super::plan::Plan;
use super::table::{self, Ob, Sink};
use crate::ir::*;

/// The tests (indices of [`Plan::tests`]) each lane folds, in fold order. A test of a
/// unit without a partner is in both lanes: a single unit computes the same in both.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Fold {
    pub x: Vec<usize>,
    pub y: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-830
/// The tests whose value is an operation of unit `u`.
fn tests_of(plan: &Plan, lanes: &Lanes, u: usize) -> Vec<usize> {
    let ops = &lanes.units[u].ops;
    let ts = plan.test_vals.iter().enumerate();
    ts.filter(|(_, n)| ops.contains(n)).map(|t| t.0).collect()
}

// TRLC-LINKS: REQ-TC-830
/// The tests of the pair of units `(x, y)`, lane by lane: tests that are the same node
/// of the class in both units.
fn tests_of_pair(plan: &Plan, lanes: &Lanes, pair: (usize, usize)) -> Vec<(usize, usize)> {
    let test_of = |n: u32| plan.test_vals.iter().position(|t| *t == n);
    let both = |(_, a, b): (u32, u32, u32)| Some((test_of(a)?, test_of(b)?));
    lanes
        .lane_nodes(pair)
        .into_iter()
        .filter_map(both)
        .collect()
}

impl Fold {
    // TRLC-LINKS: REQ-TC-830
    /// Whether the fold names tests below `n` only, every one of them, and both lanes
    /// have a test.
    fn covers(&self, n: usize) -> bool {
        let lanes = [&self.x, &self.y];
        let named = lanes
            .iter()
            .all(|l| !l.is_empty() && l.iter().all(|k| *k < n));
        named && (0..n).all(|k| lanes.iter().any(|l| l.contains(&k)))
    }
}

// TRLC-LINKS: REQ-TC-830
/// The fold of the tests of `plan` under the lane pairs of `lanes`; `None` without tests.
pub(crate) fn fold(plan: &Plan, lanes: &Lanes) -> Option<Fold> {
    let mut f = Fold::default();
    for (x, y) in &lanes.pairs {
        let (tx, ty): (Vec<usize>, Vec<usize>) = match y {
            Some(y) => tests_of_pair(plan, lanes, (*x, *y)).into_iter().unzip(),
            None => (tests_of(plan, lanes, *x), tests_of(plan, lanes, *x)),
        };
        f.x.extend(tx);
        f.y.extend(ty);
    }
    // A test that is a coefficient word (a force) is no operation of a unit: the word is
    // in both lanes.
    let word = |n: &u32| matches!(plan.dag.node(*n), super::expr::Node::Word(_));
    let words = plan.test_vals.iter().enumerate().filter(|t| word(t.1));
    for (k, _) in words {
        f.x.push(k);
        f.y.push(k);
    }
    f.covers(plan.test_vals.len()).then_some(f)
}

// TRLC-LINKS: REQ-TC-830
/// The float minimum of the differences `ds` picked by `lane` (not empty); one difference
/// is the minimum of itself with itself, so the value is always a MIN result.
fn lane_min(ob: &mut Ob, ds: &[Value], lane: &[usize]) -> Value {
    let min =
        |ob: &mut Ob, a: Value, b: Value| ob.push((Opcode::Min, Type::F32), Imm::None, vec![a, b]);
    let first = ds[lane[0]];
    if lane.len() == 1 {
        return min(ob, first, first);
    }
    lane[1..].iter().fold(first, |m, k| min(ob, m, ds[*k]))
}

// TRLC-LINKS: REQ-TC-830
/// Whether the fold `f` of the differences `ds` is quiet: the integer minimum of the two
/// lane minima, taken as words, is above zero.
fn fold_quiet(ob: &mut Ob, ds: &[Value], f: &Fold) -> Value {
    let mx = lane_min(ob, ds, &f.x);
    let my = lane_min(ob, ds, &f.y);
    let wx = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![mx]);
    let wy = ob.push((Opcode::Bitcast, Type::I32), Imm::None, vec![my]);
    let g = ob.push((Opcode::Min, Type::I32), Imm::None, vec![wx, wy]);
    let zero = ob.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    ob.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Gt), vec![g, zero])
}

// TRLC-LINKS: REQ-TC-830
/// Whether every difference of `ds` (not empty) is above zero.
fn each_quiet(ob: &mut Ob, ds: &[Value]) -> Value {
    let mut each = table::quiet(ob, &ds[..1]);
    for d in &ds[1..] {
        let q = table::quiet(ob, &[*d]);
        each = ob.push((Opcode::And, Type::I1), Imm::None, vec![each, q]);
    }
    each
}

// TRLC-LINKS: REQ-TC-830
/// The obligation of fold `f` over `n` tests: for any differences, "the fold is quiet (the
/// integer minimum of the two lane minima is above zero) and one difference is not above
/// zero". `None` when the fold leaves a test out or names one that does not exist.
pub fn obligation(f: &Fold, n: usize) -> Option<Function> {
    if !f.covers(n) {
        return None;
    }
    let dag = super::expr::Dag::default();
    let mut ob = Ob::new(&dag);
    let ds: Vec<Value> = (0..n).map(|_| ob.param(Type::F32)).collect();
    let quiet = fold_quiet(&mut ob, &ds, f);
    let each = each_quiet(&mut ob, &ds);
    let some = ob.push((Opcode::Not, Type::I1), Imm::None, vec![each]);
    let bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![quiet, some]);
    Some(ob.finish(bad))
}

// TRLC-LINKS: REQ-TC-935
/// The obligation of folding an integer deadline difference `(dx, dy)` into the two lane
/// words `(wx, wy)` before the lane join: for any `i32` words,
/// `imin(imin(wx, dx), imin(wy, dy)) > 0` implies `imin(wx, wy) > 0 && dx > 0 && dy > 0`.
pub fn deadline_obligation() -> Function {
    let dag = super::expr::Dag::default();
    let mut ob = Ob::new(&dag);
    let (wx, wy, dx, dy) = (
        ob.param(Type::I32),
        ob.param(Type::I32),
        ob.param(Type::I32),
        ob.param(Type::I32),
    );
    let ux = ob.push((Opcode::Min, Type::I32), Imm::None, vec![wx, dx]);
    let uy = ob.push((Opcode::Min, Type::I32), Imm::None, vec![wy, dy]);
    let g = ob.push((Opcode::Min, Type::I32), Imm::None, vec![ux, uy]);
    let base = ob.push((Opcode::Min, Type::I32), Imm::None, vec![wx, wy]);
    let zero = ob.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let gt = |ob: &mut Ob, v: Value| {
        ob.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Gt), vec![v, zero])
    };
    let (quiet, bq, xq, yq) = (
        gt(&mut ob, g),
        gt(&mut ob, base),
        gt(&mut ob, dx),
        gt(&mut ob, dy),
    );
    let xy = ob.push((Opcode::And, Type::I1), Imm::None, vec![xq, yq]);
    let all = ob.push((Opcode::And, Type::I1), Imm::None, vec![bq, xy]);
    let some = ob.push((Opcode::Not, Type::I1), Imm::None, vec![all]);
    let bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![quiet, some]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-935
/// The obligation of a guard with only an integer deadline `(dx, dy)` and no float
/// difference tests: `imin(dx, dy) > 0` implies `dx > 0 && dy > 0`.
pub fn deadline_only_obligation() -> Function {
    let dag = super::expr::Dag::default();
    let mut ob = Ob::new(&dag);
    let (dx, dy) = (ob.param(Type::I32), ob.param(Type::I32));
    let g = ob.push((Opcode::Min, Type::I32), Imm::None, vec![dx, dy]);
    let zero = ob.push((Opcode::Const, Type::I32), Imm::Int(0), vec![]);
    let gt = |ob: &mut Ob, v: Value| {
        ob.push((Opcode::Cmp, Type::I1), Imm::Cond(Cond::Gt), vec![v, zero])
    };
    let (quiet, xq, yq) = (gt(&mut ob, g), gt(&mut ob, dx), gt(&mut ob, dy));
    let all = ob.push((Opcode::And, Type::I1), Imm::None, vec![xq, yq]);
    let some = ob.push((Opcode::Not, Type::I1), Imm::None, vec![all]);
    let bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![quiet, some]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-830, REQ-TC-935, REQ-TC-937
/// The fold of `plan` under `lanes` when its obligation (and the integer deadline fold
/// step when `plan.deadline` is non-empty) is discharged.
pub(crate) fn proved(plan: &Plan, lanes: &Lanes) -> Option<Fold> {
    if plan.test_vals.is_empty() {
        let ok = (!plan.deadline.is_empty() && table::proved(&deadline_only_obligation()))
            || plan.budget.is_some();
        return ok.then(Fold::default);
    }
    let f = fold(plan, lanes)?;
    let ob = obligation(&f, plan.test_vals.len())?;
    let ok =
        table::proved(&ob) && (plan.deadline.is_empty() || table::proved(&deadline_obligation()));
    ok.then_some(f)
}
