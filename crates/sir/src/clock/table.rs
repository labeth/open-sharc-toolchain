// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The mode-table form of the guard (docs/design/clocking.md section 2.4; rule X3 of the
//! round-2 design).
//!
//! A guard row is "these mode words have these values, and this float compare holds". Here
//! the rows of one compare become one *difference test*: a float value `d` that is not
//! above zero whenever a row holds. The mode words do not appear in the loop: they select
//! *coefficient words* (a scale of a side, a threshold, an offset), carried around the
//! loop, computed before it and again after every cold iteration (only there can a mode
//! word change). Two compares on the same two variables whose rows are active under
//! complementary mode values share one test. The guard is `not (min of all d > 0)`.
//!
//! Nothing here is trusted: for every row an *obligation* function is built from the same
//! code that emits the test ("the row holds and the test is above zero"), and the test is
//! used only when the registered prover shows that the obligation never returns 1
//! (REQ-TC-796). Without a prover, or without a proof, the rows stay as they are.

use super::expr::{Dag, Id, Node};
use super::plan::Test;
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};

/// A conjunction of mode literals (word node, whether it is non-zero); empty is true.
pub(crate) type ModeConj = BTreeSet<(Id, bool)>;
/// A disjunction of [`ModeConj`]; empty is false.
pub(crate) type ModeDnf = BTreeSet<ModeConj>;

const ONE: u32 = 0x3F80_0000;
const SIGN: u32 = 0x8000_0000;
const INF: u32 = 0x7F80_0000;
/// Most mode words of two compares that are checked for complementary conditions.
const MODES_MAX: usize = 8;
const F32: Type = Type::F32;

/// A proves-or-not answer for an obligation function.
pub type Prover = fn(&Function) -> bool;

static PROVER: OnceLock<Prover> = OnceLock::new();
static ASKER: OnceLock<Prover> = OnceLock::new();
static PROVED: Mutex<BTreeMap<String, bool>> = Mutex::new(BTreeMap::new());

// TRLC-LINKS: REQ-TC-796
/// Registers the prover of guard obligations (once per process; later calls are ignored).
pub fn set_prover(p: Prover) {
    let _ = PROVER.set(p);
}

// TRLC-LINKS: REQ-TC-868
/// Registers the prover of *questions* (once per process): claims the pass asks to choose
/// between two forms that are each sound on their own, such as "this row is an edge". A
/// no is an answer, so that prover reports nothing for it. Without one the prover of
/// [`set_prover`] is asked.
pub fn set_asker(p: Prover) {
    let _ = ASKER.set(p);
}

// TRLC-LINKS: REQ-TC-868
/// Whether question `f` is answered with yes: asked once per distinct function text.
fn asked(f: &Function) -> bool {
    let Some(p) = ASKER.get().or(PROVER.get()) else {
        return false;
    };
    let key = format!("?{f}");
    let mut memo = PROVED.lock().unwrap_or_else(|e| e.into_inner());
    *memo.entry(key).or_insert_with(|| p(f))
}

// TRLC-LINKS: REQ-TC-796
/// Whether obligation `f` is discharged: asked once per distinct function text.
pub(crate) fn proved(f: &Function) -> bool {
    let Some(p) = PROVER.get() else { return false };
    let key = f.to_string();
    let mut memo = PROVED.lock().unwrap_or_else(|e| e.into_inner());
    *memo.entry(key).or_insert_with(|| p(f))
}

/// The value of a coefficient word in one of its cases.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Src {
    /// Float bits.
    Bits(u32),
    /// A constant or a value defined outside the loop.
    Node(Id),
}

/// A coefficient word: the value of the first case whose condition holds, else `off`.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Coef {
    pub cases: Vec<(ModeDnf, Src)>,
    pub off: u32,
}

/// One side of a difference.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Side {
    /// Coefficient word (index in the test) times a variable node.
    Scaled(usize, Id),
    /// A variable node.
    Var(Id),
    /// A coefficient word.
    Word(usize),
}

/// A difference `p - q (+ offset)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Diff {
    pub p: Side,
    pub q: Side,
    /// The coefficient word added to the difference.
    pub offset: Option<usize>,
}

/// A difference test: the greatest of its differences (a row with several compares holds
/// only if each of them does), and the rows it stands for. Without a difference it is a
/// *force*: its value is its coefficient word ([`forced`]).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct KTest {
    pub coefs: Vec<Coef>,
    pub diffs: Vec<Diff>,
    /// (mode condition, compare nodes) of every row.
    pub rows: Vec<(ModeDnf, Vec<Id>)>,
}

/// What the planner knows about nodes.
pub(crate) struct Facts<'a> {
    /// The node is a mode word the hot path does not store.
    pub stable: &'a dyn Fn(Id) -> bool,
    /// The node is a value defined before the loop.
    pub fixed: &'a dyn Fn(Id) -> bool,
    /// Rows of an active mode are not tested but forced ([`forced`]).
    pub force: bool,
    /// A compare one iteration later, in terms of this iteration, where that is known.
    pub later: &'a BTreeMap<Id, Id>,
    /// Proved flip tests ([`flip`]): joined with the others.
    pub flips: Vec<KTest>,
    /// With `SIR_CLOCK_PRUNE=1` ([`prune`]): of a node that reads a word as the iteration
    /// finds it, the hot value the hot path stores into that word every iteration.
    pub stored: Option<&'a dyn Fn(Id) -> Option<Id>>,
}

/// Where the instructions of a test or a coefficient go.
pub(crate) trait Sink {
    /// What stands for a value: an instruction result, or a node of the equations.
    type V: Copy;
    /// Appends an instruction and returns its result.
    fn push(&mut self, head: (Opcode, Type), imm: Imm, args: Vec<Self::V>) -> Self::V;
    /// The value of node `n` here.
    fn node(&mut self, n: Id) -> Self::V;
    /// The type of node `n`.
    fn node_ty(&self, n: Id) -> Type;
}

// TRLC-LINKS: REQ-TC-796
fn bits<S: Sink>(s: &mut S, ty: Type, b: u32) -> S::V {
    s.push((Opcode::Const, ty), Imm::Int(b as i64), vec![])
}

// TRLC-LINKS: REQ-TC-796
/// `a op b` on `i1` values; a missing side is the other one.
fn join<S: Sink>(s: &mut S, op: Opcode, (a, b): (Option<S::V>, S::V)) -> S::V {
    match a {
        Some(a) => s.push((op, Type::I1), Imm::None, vec![a, b]),
        None => b,
    }
}

// TRLC-LINKS: REQ-TC-796
/// The `i1` value of mode condition `d`.
pub(crate) fn mode_cond<S: Sink>(s: &mut S, d: &ModeDnf) -> S::V {
    let mut any = None;
    for conj in d {
        let all = mode_conj(s, conj);
        any = Some(join(s, Opcode::Or, (any, all)));
    }
    any.unwrap_or_else(|| bits(s, Type::I1, 0))
}

// TRLC-LINKS: REQ-TC-796
/// The `i1` value of a conjunction of mode literals.
fn mode_conj<S: Sink>(s: &mut S, conj: &ModeConj) -> S::V {
    let mut all = None;
    for (n, pos) in conj {
        let ty = s.node_ty(*n);
        let zero = bits(s, ty, 0);
        let c = if *pos { Cond::Ne } else { Cond::Eq };
        let w = s.node(*n);
        let lit = s.push((Opcode::Cmp, Type::I1), Imm::Cond(c), vec![w, zero]);
        all = Some(join(s, Opcode::And, (all, lit)));
    }
    all.unwrap_or_else(|| bits(s, Type::I1, 1))
}

// TRLC-LINKS: REQ-TC-867
/// The node that word `c` is whatever the mode words are (a frozen value), if it is one.
fn always(c: &Coef) -> Option<Id> {
    match &c.cases[..] {
        [(cond, Src::Node(n))] if cond.iter().any(|conj| conj.is_empty()) => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-796
/// The value of coefficient word `c` for the mode words as they are here.
pub(crate) fn coef_value<S: Sink>(s: &mut S, c: &Coef) -> S::V {
    if let Some(n) = always(c) {
        return s.node(n);
    }
    let mut v = bits(s, F32, c.off);
    for (cond, src) in c.cases.iter().rev() {
        let on = mode_cond(s, cond);
        let x = match src {
            Src::Bits(b) => bits(s, F32, *b),
            Src::Node(n) => s.node(*n),
        };
        v = s.push((Opcode::Select, F32), Imm::None, vec![on, x, v]);
    }
    v
}

// TRLC-LINKS: REQ-TC-796
fn side_value<S: Sink>(s: &mut S, side: Side, cv: &[S::V]) -> S::V {
    match side {
        Side::Var(n) => s.node(n),
        Side::Word(k) => cv[k],
        Side::Scaled(k, n) => {
            let x = s.node(n);
            s.push((Opcode::Mul, F32), Imm::None, vec![cv[k], x])
        }
    }
}

// TRLC-LINKS: REQ-TC-796
/// The value of test `t` on its coefficient values `cv`.
pub(crate) fn test_value<S: Sink>(s: &mut S, t: &KTest, cv: &[S::V]) -> S::V {
    let mut most = None;
    for d in &t.diffs {
        let p = side_value(s, d.p, cv);
        let q = side_value(s, d.q, cv);
        let v = s.push((Opcode::Sub, F32), Imm::None, vec![p, q]);
        let v = match d.offset {
            Some(k) => s.push((Opcode::Add, F32), Imm::None, vec![v, cv[k]]),
            None => v,
        };
        most = Some(match most {
            Some(m) => s.push((Opcode::Max, F32), Imm::None, vec![m, v]),
            None => v,
        });
    }
    most.unwrap_or_else(|| cv[0])
}

// TRLC-LINKS: REQ-TC-796
/// Whether the least of the differences `ds` (not empty) is above zero: no test fires.
pub(crate) fn quiet<S: Sink>(s: &mut S, ds: &[S::V]) -> S::V {
    let mut least = ds[0];
    for d in &ds[1..] {
        least = s.push((Opcode::Min, F32), Imm::None, vec![least, *d]);
    }
    let zero = bits(s, F32, 0);
    s.push(
        (Opcode::Cmp, Type::I1),
        Imm::Cond(Cond::Gt),
        vec![least, zero],
    )
}

/// Builds values as nodes of the equations.
pub(super) struct Eqs<'a>(pub &'a mut Dag);

impl Sink for Eqs<'_> {
    type V = Id;

    // TRLC-LINKS: REQ-TC-798
    fn push(&mut self, head: (Opcode, Type), imm: Imm, args: Vec<Id>) -> Id {
        self.0.plain(head, imm, args)
    }

    // TRLC-LINKS: REQ-TC-798
    fn node(&mut self, n: Id) -> Id {
        n
    }

    // TRLC-LINKS: REQ-TC-798
    fn node_ty(&self, n: Id) -> Type {
        self.0.ty(n)
    }
}

// TRLC-LINKS: REQ-TC-798
/// The value of every test of `tests` as a node of `dag`: the operations of
/// [`test_value`] on the tests' variables and on the carried coefficient words
/// ([`Node::Word`], numbered over all tests in order from `first`). As nodes the tests are operations
/// of the hot values like any other, so the lane classes cover them.
pub(crate) fn test_nodes(dag: &mut Dag, tests: &[KTest], first: u32) -> Vec<Id> {
    let mut at = first;
    let mut out = Vec::new();
    for t in tests {
        let cv: Vec<Id> = (0..t.coefs.len() as u32)
            .map(|k| dag.word(at + k, F32))
            .collect();
        at += t.coefs.len() as u32;
        out.push(test_value(&mut Eqs(dag), t, &cv));
    }
    out
}

/// Builds an obligation function: variables and outside values are parameters.
pub(crate) struct Ob<'a> {
    dag: &'a Dag,
    f: Function,
    val: BTreeMap<Id, Value>,
}

impl Sink for Ob<'_> {
    type V = Value;

    // TRLC-LINKS: REQ-TC-796
    fn push(&mut self, (op, ty): (Opcode, Type), imm: Imm, args: Vec<Value>) -> Value {
        let r = self.f.new_value(ty);
        self.f.blocks[0].insts.push(Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        });
        r
    }

    // TRLC-LINKS: REQ-TC-796
    fn node(&mut self, n: Id) -> Value {
        if let Some(v) = self.val.get(&n) {
            return *v;
        }
        let v = match self.dag.node(n).clone() {
            Node::Op(i, args) => {
                let args = args.iter().map(|a| self.node(*a)).collect();
                let r = self.f.new_value(self.dag.ty(n));
                self.f.blocks[0].insts.push(Inst {
                    result: Some(r),
                    args,
                    ..i
                });
                r
            }
            _ => self.free(n),
        };
        self.val.insert(n, v);
        v
    }

    // TRLC-LINKS: REQ-TC-796
    fn node_ty(&self, n: Id) -> Type {
        self.dag.ty(n)
    }
}

impl<'a> Ob<'a> {
    // TRLC-LINKS: REQ-TC-796
    pub(crate) fn new(dag: &'a Dag) -> Ob<'a> {
        let sig = Sig {
            params: Vec::new(),
            ret: Some(Type::I1),
            variadic: false,
        };
        Ob {
            dag,
            f: Function::new("@obligation", sig),
            val: BTreeMap::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-796
    /// Node `n` as a parameter: any value of its type.
    pub(crate) fn free(&mut self, n: Id) -> Value {
        let ty = self.dag.ty(n);
        let v = self.param(ty);
        self.val.insert(n, v);
        v
    }

    // TRLC-LINKS: REQ-TC-796
    pub(crate) fn param(&mut self, ty: Type) -> Value {
        self.f.sig.params.push(ty);
        self.f.add_param(Block(0), ty)
    }

    // TRLC-LINKS: REQ-TC-796
    pub(crate) fn finish(mut self, r: Value) -> Function {
        self.f.blocks[0].term = Term::Ret(Some(r));
        self.f
    }
}

// TRLC-LINKS: REQ-TC-796
/// The variable nodes of test `t`.
pub(crate) fn vars(t: &KTest) -> Vec<Id> {
    let of = |s: Side| match s {
        Side::Scaled(_, n) | Side::Var(n) => Some(n),
        Side::Word(_) => None,
    };
    let sides = t.diffs.iter().flat_map(|d| [d.p, d.q]);
    sides.filter_map(of).collect()
}

// TRLC-LINKS: REQ-TC-796
/// The obligation of row (`cond`, `cmps`) of test `t`: for any mode words, variables and
/// outside values, "the row holds and the test is above zero".
pub(crate) fn row_obligation(dag: &Dag, t: &KTest, (cond, cmps): (&ModeDnf, &[Id])) -> Function {
    let mut ob = Ob::new(dag);
    for v in vars(t) {
        if !ob.val.contains_key(&v) {
            ob.free(v);
        }
    }
    let cv: Vec<Value> = t.coefs.iter().map(|c| coef_value(&mut ob, c)).collect();
    let d = test_value(&mut ob, t, &cv);
    let mut bad = quiet(&mut ob, &[d]);
    let on = mode_cond(&mut ob, cond);
    bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, on]);
    for cmp in cmps {
        let holds = ob.node(*cmp);
        bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, holds]);
    }
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-796
/// The obligation of joining `n` differences by their minimum: "the least is above zero
/// and one of them is not".
pub(crate) fn join_obligation(dag: &Dag, n: usize) -> Function {
    let mut ob = Ob::new(dag);
    let ds: Vec<Value> = (0..n).map(|_| ob.param(F32)).collect();
    let all = quiet(&mut ob, &ds);
    let mut each = None;
    for d in &ds {
        let q = quiet(&mut ob, &[*d]);
        each = Some(join(&mut ob, Opcode::And, (each, q)));
    }
    let each = each.expect("clock: a join of at least one test");
    let some = ob.push((Opcode::Not, Type::I1), Imm::None, vec![each]);
    let bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![all, some]);
    ob.finish(bad)
}

/// One side of a compare, as a term of a difference.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Operand {
    /// A constant or a value defined outside the loop.
    Inv(Id),
    /// Float constant (bits) times a node, and the operand node itself.
    Var { k: u32, var: Id, node: Id },
}

/// A compare, oriented: it holds only if `x < y`, `x <= y` or `x == y`.
#[derive(Clone, Copy, Debug)]
struct Cand {
    cmp: Id,
    x: Operand,
    y: Operand,
}

/// The rows with one set of compares: they hold when `cond` does and every compare.
#[derive(Clone, Debug)]
struct Group {
    cond: ModeDnf,
    cands: Vec<Cand>,
}

// TRLC-LINKS: REQ-TC-796
/// The float bits of a constant node.
fn const_bits(dag: &Dag, n: Id) -> Option<u32> {
    (dag.ty(n) == F32).then(|| dag.const_of(n).map(|b| b as u32))?
}

// TRLC-LINKS: REQ-TC-796
/// Operand `n` of a compare as a term (`fixed`: the node is a value from before the loop).
fn term(dag: &Dag, n: Id, fixed: &dyn Fn(Id) -> bool) -> Operand {
    if const_bits(dag, n).is_some() || fixed(n) {
        return Operand::Inv(n);
    }
    let scaled = dag.args_of(n, Opcode::Mul).and_then(|a| {
        let pick = |c: Id, v: Id| const_bits(dag, c).map(|k| (k, v));
        pick(a[0], a[1]).or_else(|| pick(a[1], a[0]))
    });
    let (k, var) = scaled.unwrap_or((ONE, n));
    Operand::Var { k, var, node: n }
}

// TRLC-LINKS: REQ-TC-796
/// Compare node `cmp` as a candidate, if it is an ordered float compare with a side that
/// varies.
fn candidate(dag: &Dag, cmp: Id, fixed: &dyn Fn(Id) -> bool) -> Option<Cand> {
    let (i, a) = dag.as_op(cmp)?;
    let Imm::Cond(c) = i.imm else { return None };
    if i.op != Opcode::Cmp || dag.ty(a[0]) != F32 {
        return None;
    }
    let (x, y) = match c {
        Cond::Lt | Cond::Le | Cond::Eq => (a[0], a[1]),
        Cond::Gt | Cond::Ge => (a[1], a[0]),
        Cond::Ne => return None,
    };
    let (x, y) = (term(dag, x, fixed), term(dag, y, fixed));
    let fixed = matches!((x, y), (Operand::Inv(_), Operand::Inv(_)));
    (!fixed).then_some(Cand { cmp, x, y })
}

/// Coefficient words under construction.
struct Words<'a> {
    cond: &'a ModeDnf,
    coefs: Vec<Coef>,
}

impl Words<'_> {
    // TRLC-LINKS: REQ-TC-796
    /// A word that is `value` while the condition holds, else `off`; its index.
    fn gated(&mut self, value: Src, off: u32) -> usize {
        self.coefs.push(Coef {
            cases: vec![(self.cond.clone(), value)],
            off,
        });
        self.coefs.len() - 1
    }

    // TRLC-LINKS: REQ-TC-796
    /// Candidate `c` as a difference of its own: a threshold word against the varying
    /// side, or two scaled sides. While the condition is off the difference is above zero
    /// (`open` false: the test is quiet) or not above zero (`open`: the other differences
    /// of the test decide).
    fn single(&mut self, c: &Cand, open: bool) -> Diff {
        let far = if open { SIGN } else { 0 };
        match (c.x, c.y) {
            (Operand::Inv(n), Operand::Var { node, .. }) => {
                let w = self.gated(Src::Node(n), INF ^ far);
                diff(Side::Word(w), Side::Var(node))
            }
            (Operand::Var { node, .. }, Operand::Inv(n)) => {
                let w = self.gated(Src::Node(n), INF ^ SIGN ^ far);
                diff(Side::Var(node), Side::Word(w))
            }
            (Operand::Var { k, var, .. }, Operand::Var { k: ky, var: vy, .. }) => {
                let a = self.gated(Src::Bits(k), 0);
                let b = self.gated(Src::Bits(ky), 0);
                let offset = (!open).then(|| self.gated(Src::Bits(0), ONE));
                Diff {
                    offset,
                    ..diff(Side::Scaled(a, var), Side::Scaled(b, vy))
                }
            }
            (Operand::Inv(_), Operand::Inv(_)) => {
                unreachable!("clock: a candidate has a varying side")
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-796
fn diff(p: Side, q: Side) -> Diff {
    Diff { p, q, offset: None }
}

// TRLC-LINKS: REQ-TC-796
/// Group `g` as a test of its own.
fn alone(g: &Group) -> KTest {
    let mut w = Words {
        cond: &g.cond,
        coefs: Vec::new(),
    };
    let diffs = (0..g.cands.len()).map(|k| w.single(&g.cands[k], k > 0));
    let diffs = diffs.collect();
    KTest {
        coefs: w.coefs,
        diffs,
        rows: vec![row_of(g)],
    }
}

// TRLC-LINKS: REQ-TC-796
/// The row of group `g`.
fn row_of(g: &Group) -> (ModeDnf, Vec<Id>) {
    (g.cond.clone(), g.cands.iter().map(|c| c.cmp).collect())
}

// TRLC-LINKS: REQ-TC-796
/// Candidate `c` as coefficients of variables: `x - y` with a zero constant side dropped.
/// `None` when it has another constant side or one variable on both sides.
fn linear(dag: &Dag, c: &Cand) -> Option<BTreeMap<Id, u32>> {
    let mut m = BTreeMap::new();
    for (t, flip) in [(c.x, 0), (c.y, SIGN)] {
        let fresh = match t {
            Operand::Var { k, var, .. } => m.insert(var, k ^ flip).is_none(),
            Operand::Inv(n) => const_bits(dag, n)? & !SIGN == 0,
        };
        if !fresh {
            return None;
        }
    }
    Some(m)
}

// TRLC-LINKS: REQ-TC-796
/// Whether exactly one of `a` and `b` holds for every value of their mode words.
fn complementary(a: &ModeDnf, b: &ModeDnf) -> bool {
    let words: BTreeSet<Id> = a.iter().chain(b).flatten().map(|(n, _)| *n).collect();
    let words: Vec<Id> = words.into_iter().collect();
    if words.is_empty() || words.len() > MODES_MAX {
        return false;
    }
    let holds = |d: &ModeDnf, bitsv: u32| {
        let lit = |(n, pos): &(Id, bool)| {
            let k = words.iter().position(|w| w == n).unwrap_or(0);
            (bitsv >> k & 1 == 1) == *pos
        };
        d.iter().any(|conj| conj.iter().all(lit))
    };
    (0..1u32 << words.len()).all(|v| holds(a, v) != holds(b, v))
}

// TRLC-LINKS: REQ-TC-796
/// Compare `ca` of a group on under `a` and compare `cb` of a group on under `b` as the
/// coefficient words of one difference `wa * M - wb * S`, if they are linear in the same
/// two variables.
fn shared(dag: &Dag, (a, ca): (&ModeDnf, &Cand), (b, cb): (&ModeDnf, &Cand)) -> Option<KTest> {
    let (la, lb) = (linear(dag, ca)?, linear(dag, cb)?);
    let all: BTreeSet<Id> = la.keys().chain(lb.keys()).copied().collect();
    let [m, s] = all.into_iter().collect::<Vec<Id>>()[..] else {
        return None;
    };
    // Fault injection: the subtrahend's coefficient with the wrong sign.
    let flip = if crate::opt::inject::on("clock_bad_coef") {
        0
    } else {
        SIGN
    };
    let word = |v: Id, flip: u32| {
        let case = |cond: &ModeDnf, l: &BTreeMap<Id, u32>| {
            let k = l.get(&v).map_or(0, |k| k ^ flip);
            (cond.clone(), Src::Bits(k))
        };
        Coef {
            cases: vec![case(a, &la), case(b, &lb)],
            off: 0,
        }
    };
    Some(KTest {
        coefs: vec![word(m, 0), word(s, flip)],
        diffs: vec![diff(Side::Scaled(0, m), Side::Scaled(1, s))],
        rows: Vec::new(),
    })
}

// TRLC-LINKS: REQ-TC-796
/// Groups `a` and `b` as one test, if their conditions are complementary and a compare of
/// each shares a difference: that difference, and each other compare as a difference that
/// is open while its group is off.
fn merged(dag: &Dag, a: &Group, b: &Group) -> Option<KTest> {
    if !complementary(&a.cond, &b.cond) {
        return None;
    }
    let pairs = (0..a.cands.len()).flat_map(|i| (0..b.cands.len()).map(move |j| (i, j)));
    let (i, j, mut t) = pairs.into_iter().find_map(|(i, j)| {
        let t = shared(dag, (&a.cond, &a.cands[i]), (&b.cond, &b.cands[j]))?;
        Some((i, j, t))
    })?;
    for (g, skip) in [(a, i), (b, j)] {
        let mut w = Words {
            cond: &g.cond,
            coefs: std::mem::take(&mut t.coefs),
        };
        let others = (0..g.cands.len()).filter(|k| *k != skip);
        let more: Vec<Diff> = others.map(|k| w.single(&g.cands[k], true)).collect();
        t.coefs = w.coefs;
        t.diffs.extend(more);
        t.rows.push(row_of(g));
    }
    Some(t)
}

// TRLC-LINKS: REQ-TC-796
/// Whether every row of test `t` has its obligation discharged.
fn sound(dag: &Dag, t: &KTest) -> bool {
    // A force does not read the compares: its obligation is "the mode condition of the
    // row holds and the word is above zero", which is the row's without them.
    let read = |cmps: &'_ Vec<Id>| cmps.len() * usize::from(!t.diffs.is_empty());
    let ok = |(cond, cmps): &(ModeDnf, Vec<Id>)| {
        proved(&row_obligation(dag, t, (cond, &cmps[..read(cmps)])))
    };
    t.rows.iter().all(ok)
}

// TRLC-LINKS: REQ-TC-796
/// The proved tests of the groups: pairs that merge first, the others alone; and the
/// groups without a proved test.
fn tests_of(dag: &Dag, groups: Vec<Group>) -> (Vec<KTest>, Vec<Group>) {
    let (mut tests, mut left) = (Vec::new(), Vec::new());
    let mut used = vec![false; groups.len()];
    for i in 0..groups.len() {
        if used[i] {
            continue;
        }
        let pair = (i + 1..groups.len()).filter(|j| !used[*j]).find_map(|j| {
            let t = merged(dag, &groups[i], &groups[j]).filter(|t| sound(dag, t))?;
            Some((j, t))
        });
        if let Some((j, t)) = pair {
            used[j] = true;
            tests.push(t);
            continue;
        }
        let t = alone(&groups[i]);
        if sound(dag, &t) {
            tests.push(t);
        } else {
            left.push(groups[i].clone());
        }
    }
    (tests, left)
}

/// A row as its mode literals and its compare nodes.
type Row = (ModeConj, BTreeSet<Id>);

// TRLC-LINKS: REQ-TC-796
/// Row `row` as mode literals and compare nodes, if it has a compare and every mode word
/// is `stable` (not stored by the hot path).
fn split(row: &[Test], stable: &dyn Fn(Id) -> bool) -> Option<Row> {
    let mut modes = ModeConj::new();
    let mut cmps = BTreeSet::new();
    for t in row {
        match t {
            Test::Mode(n, pos) if stable(*n) => modes.insert((*n, *pos)),
            Test::Cmp(n) => cmps.insert(*n),
            Test::Mode(..) => return None,
        };
    }
    (!cmps.is_empty()).then_some((modes, cmps))
}

// TRLC-LINKS: REQ-TC-796
/// `rows` without the rows another one implies (fewer literals of each kind).
fn absorbed(rows: BTreeSet<Row>) -> BTreeSet<Row> {
    let implies = |o: &Row, r: &Row| o != r && o.0.is_subset(&r.0) && o.1.is_subset(&r.1);
    let keep = |r: &&Row| !rows.iter().any(|o| implies(o, r));
    rows.iter().filter(keep).cloned().collect()
}

// TRLC-LINKS: REQ-TC-796
/// The rows of a mode condition on compares `cmps`, as the guard tests them.
fn rows_of<'a>(cond: &'a ModeDnf, cmps: &'a [Id]) -> impl Iterator<Item = Vec<Test>> + 'a {
    cond.iter().map(move |conj| {
        let modes = conj.iter().map(|(n, pos)| Test::Mode(*n, *pos));
        modes.chain(cmps.iter().map(|c| Test::Cmp(*c))).collect()
    })
}

// TRLC-LINKS: REQ-TC-860
/// Takes the rows of an active mode out of `by`: the conjunctions with a mode word that
/// is not zero. They become one *force* test, whose value is a coefficient word: minus one
/// while one of those conjunctions holds, else plus infinity. So the guard fires on every
/// iteration of such a mode, and the compares of its rows (level conditions, which hold
/// for many iterations in a row) are evaluated by the exact iteration only. The word is a
/// coefficient like the others: it changes only where a mode word does. `None` when no row
/// is of an active mode or the obligation "a row holds and the word is above zero" is not
/// discharged; `by` is then as it was.
fn forced(
    dag: &Dag,
    by: &mut BTreeMap<Vec<Id>, ModeDnf>,
    later: &BTreeMap<Id, Id>,
) -> Option<KTest> {
    let active = |conj: &ModeConj| conj.iter().any(|(_, on)| *on);
    let live = |cond: &ModeDnf| -> ModeDnf { cond.iter().filter(|c| active(c)).cloned().collect() };
    let is_edge = |(cmps, cond): (&Vec<Id>, &ModeDnf)| edge(dag, (&live(cond), cmps), later);
    let edges: BTreeSet<Vec<Id>> = by
        .iter()
        .filter(|r| is_edge(*r))
        .map(|r| r.0.clone())
        .collect();
    let levels = by.iter().filter(|(cmps, _)| !edges.contains(*cmps));
    let rows = levels.map(|(cmps, cond)| (live(cond), cmps.clone()));
    let rows: Vec<(ModeDnf, Vec<Id>)> = rows.filter(|r| !r.0.is_empty()).collect();
    let all: ModeDnf = rows.iter().flat_map(|r| &r.0).cloned().collect();
    let word = Coef {
        cases: vec![(all, Src::Bits(ONE | SIGN))],
        off: INF,
    };
    let t = KTest {
        coefs: vec![word],
        diffs: Vec::new(),
        rows,
    };
    if t.rows.is_empty() || !sound(dag, &t) {
        return None;
    }
    for (_, cond) in by.iter_mut().filter(|(cmps, _)| !edges.contains(*cmps)) {
        cond.retain(|c| !active(c));
    }
    by.retain(|_, cond| !cond.is_empty());
    Some(t)
}

// TRLC-LINKS: REQ-TC-864
/// The obligation that the rows (`cond`, `cmps`) are an *edge*: "a row holds, and one
/// iteration later a mode condition and every compare hold again", for any words, loaded
/// and outside values. Of the later iteration only what is known is in the claim (a mode
/// literal or a compare whose later value is not known is left out, which makes the claim
/// stronger). `None` when nothing of it is known.
pub(crate) fn edge_obligation(
    dag: &Dag,
    (cond, cmps): (&ModeDnf, &[Id]),
    later: &BTreeMap<Id, Id>,
) -> Option<Function> {
    let again: Vec<Id> = cmps.iter().filter_map(|c| later.get(c).copied()).collect();
    let lit = |(n, pos): &(Id, bool)| Some((*later.get(n)?, *pos));
    let conj = |c: &ModeConj| -> ModeConj { c.iter().filter_map(lit).collect() };
    let then: ModeDnf = cond.iter().map(conj).collect();
    if cond.is_empty() || (again.is_empty() && then.iter().any(|c| c.is_empty())) {
        return None;
    }
    let mut ob = Ob::new(dag);
    let modes = then.iter().flatten().map(|(n, _)| *n);
    let all: Vec<Id> = cmps.iter().copied().chain(again).chain(modes).collect();
    // What a load reads is any value: the same one wherever the same load is used.
    for n in dag.cone(&all) {
        if dag.args_of(n, Opcode::Load).is_some() {
            ob.free(n);
        }
    }
    let now = mode_cond(&mut ob, cond);
    let mut bad = mode_cond(&mut ob, &then);
    bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![now, bad]);
    for cmp in &all[..all.len() - then.iter().flatten().count()] {
        let holds = ob.node(*cmp);
        bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, holds]);
    }
    Some(ob.finish(bad))
}

// TRLC-LINKS: REQ-TC-864
/// Whether the rows (`cond`, `cmps`) cannot hold in two iterations in a row (proved). Such
/// a row fires its test once per event, so it stays a test; a row without the proof is a
/// level, which may hold for as long as its mode lasts.
fn edge(dag: &Dag, row: (&ModeDnf, &[Id]), later: &BTreeMap<Id, Id>) -> bool {
    edge_obligation(dag, row, later).is_some_and(|f| asked(&f))
}

/// A float compare of the hot path whose truth is *guessed* (docs/design/clocking.md
/// section 4.14): the values frozen at an edge were computed with `guess` for its truth,
/// so the guard has to fire when the truth differs, while the compare matters (`on`).
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Guessed {
    /// The compare, on hot values.
    pub cmp: Id,
    /// The guess: an `i1` node computed at an edge.
    pub guess: Id,
    /// The mode condition under which a frozen value depends on the compare.
    pub on: ModeDnf,
    /// The side that is greater when the compare holds, and the other one: the hot node
    /// and, for a side that only changes at an edge, the node it is there.
    pub p: (Id, Option<Id>),
    pub q: (Id, Option<Id>),
    /// Plus one while the guess is true, minus one while it is false (an edge node).
    pub sign: Id,
    /// The sign times the side that only changes at an edge (an edge node).
    pub level: Option<Id>,
}

// TRLC-LINKS: REQ-TC-867
/// The flip test of `a`: the difference `s * p - s * q` with the sign word `s`, which is
/// above zero only if `p > q` while the guess is true and only if `q > p` while it is
/// false; the product of a side that only changes at an edge is a word of its own. While
/// the compare does not matter the words make the difference plus one or plus infinity.
/// `None` when neither side varies (the guess is then the truth).
pub(crate) fn flip(a: &Guessed) -> Option<KTest> {
    let on = |src: Src, off: u32| Coef {
        cases: vec![(a.on.clone(), src)],
        off,
    };
    let sign = on(Src::Node(a.sign), 0);
    let level = a.level.map(Src::Node);
    let (more, d) = match (a.p.1, a.q.1, level) {
        (None, None, _) => (
            on(Src::Bits(0), ONE),
            Diff {
                offset: Some(1),
                ..diff(Side::Scaled(0, a.p.0), Side::Scaled(0, a.q.0))
            },
        ),
        (None, Some(_), Some(l)) => (
            on(l, INF ^ SIGN),
            diff(Side::Scaled(0, a.p.0), Side::Word(1)),
        ),
        (Some(_), None, Some(l)) => (on(l, INF), diff(Side::Word(1), Side::Scaled(0, a.q.0))),
        _ => return None,
    };
    Some(KTest {
        coefs: vec![sign, more],
        diffs: vec![d],
        rows: Vec::new(),
    })
}

// TRLC-LINKS: REQ-TC-867
/// The obligation of flip test `t` of `a`: for any sides, mode words and guess, "the
/// compare matters, its truth is not the guess, and the test is above zero".
pub(crate) fn flip_obligation(dag: &Dag, a: &Guessed, t: &KTest) -> Function {
    let mut ob = Ob::new(dag);
    for (hot, edge) in [a.p, a.q] {
        if dag.const_of(hot).is_some() {
            // A constant is itself (the sign word's one may be the same node).
            continue;
        }
        let v = ob.free(hot);
        // A side that only changes at an edge has there the value the hot path reads.
        ob.val.extend(edge.map(|e| (e, v)));
    }
    let g = ob.free(a.guess);
    let cv: Vec<Value> = t.coefs.iter().map(|c| coef_value(&mut ob, c)).collect();
    let d = test_value(&mut ob, t, &cv);
    let mut bad = quiet(&mut ob, &[d]);
    let on = mode_cond(&mut ob, &a.on);
    bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, on]);
    let truth = ob.node(a.cmp);
    let differs = ob.push((Opcode::Xor, Type::I1), Imm::None, vec![truth, g]);
    bad = ob.push((Opcode::And, Type::I1), Imm::None, vec![bad, differs]);
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-796, REQ-TC-860
/// The guard `rows` as proved difference tests and the rows that stay. No tests without a
/// prover, or when joining the tests by their minimum is not proved.
/// The flip tests of `facts` are joined with the others, and are in the result only if the
/// join is proved.
pub(crate) fn build(dag: &Dag, rows: &[Vec<Test>], facts: &Facts) -> (Vec<KTest>, Vec<Vec<Test>>) {
    let (mut by_cmps, mut rest) = by_compares(rows, facts);
    let force = facts
        .force
        .then(|| forced(dag, &mut by_cmps, facts.later))
        .flatten();
    let mut groups = Vec::new();
    for (cmps, cond) in by_cmps {
        let cands: Option<Vec<Cand>> = cmps
            .iter()
            .map(|c| candidate(dag, *c, facts.fixed))
            .collect();
        match cands {
            Some(cands) => groups.push(Group { cond, cands }),
            None => rest.extend(rows_of(&cond, &cmps)),
        }
    }
    let (mut tests, left) = tests_of(dag, groups);
    prune_all(dag, &mut tests, facts.stored);
    tests.extend(force);
    tests.extend(facts.flips.iter().cloned());
    let joined = tests.len() < 2 || proved(&join_obligation(dag, tests.len()));
    let undone = if joined {
        Vec::new()
    } else {
        std::mem::take(&mut tests)
    };
    let back = undone.iter().flat_map(|t| &t.rows).cloned();
    let back = back.chain(left.iter().map(row_of));
    for (cond, cmps) in back {
        rest.extend(rows_of(&cond, &cmps));
    }
    (tests, rest)
}

// TRLC-LINKS: REQ-TC-796
/// The mode condition of every set of compares of `rows`, and the rows with a mode word
/// that is not stable or without a compare.
fn by_compares(rows: &[Vec<Test>], facts: &Facts) -> (BTreeMap<Vec<Id>, ModeDnf>, Vec<Vec<Test>>) {
    let mut split_rows = BTreeSet::new();
    let mut rest = Vec::new();
    for row in rows {
        match split(row, facts.stable) {
            Some(r) => {
                split_rows.insert(r);
            }
            None => rest.push(row.clone()),
        }
    }
    let mut by: BTreeMap<Vec<Id>, ModeDnf> = BTreeMap::new();
    for (modes, cmps) in absorbed(split_rows) {
        by.entry(cmps.into_iter().collect())
            .or_default()
            .insert(modes);
    }
    (by, rest)
}

// TRLC-LINKS: REQ-TC-1040
/// The only variable of difference `d`, if it has one.
fn only_var(d: &Diff) -> Option<Id> {
    let of = |s: Side| match s {
        Side::Scaled(_, n) | Side::Var(n) => Some(n),
        Side::Word(_) => None,
    };
    match (of(d.p), of(d.q)) {
        (Some(a), None) | (None, Some(a)) => Some(a),
        (Some(a), Some(b)) if a == b => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-1040
/// Test `t` with only the differences `keep` (by index), and only the coefficient words
/// they use, renumbered in order.
fn with_diffs(t: &KTest, keep: &[usize]) -> KTest {
    let diffs: Vec<Diff> = keep.iter().map(|k| t.diffs[*k]).collect();
    let words = |d: &Diff| {
        let side = |s: Side| match s {
            Side::Scaled(w, _) | Side::Word(w) => Some(w),
            Side::Var(_) => None,
        };
        [side(d.p), side(d.q), d.offset]
    };
    let used: BTreeSet<usize> = diffs.iter().flat_map(words).flatten().collect();
    let at: BTreeMap<usize, usize> = used.iter().enumerate().map(|(i, w)| (*w, i)).collect();
    let side = |s: Side| match s {
        Side::Scaled(w, n) => Side::Scaled(at[&w], n),
        Side::Word(w) => Side::Word(at[&w]),
        Side::Var(n) => Side::Var(n),
    };
    let diffs = diffs.iter().map(|d| Diff {
        p: side(d.p),
        q: side(d.q),
        offset: d.offset.map(|w| at[&w]),
    });
    KTest {
        coefs: used.iter().map(|w| t.coefs[*w].clone()).collect(),
        diffs: diffs.collect(),
        rows: t.rows.clone(),
    }
}

// TRLC-LINKS: REQ-TC-1040
/// The obligation of dropping difference `j` of test `t`, whose only variable `old` reads
/// the word into which the hot path stores `v`: for any variables and mode words, "the
/// rest of the test is above zero for an iteration (`v` its value there), and difference
/// `j` is above zero in the next one (`old` is that `v`)". The coefficient words are the
/// same in both: only an edge changes them.
pub(crate) fn prune_obligation(dag: &Dag, (t, j): (&KTest, usize), (old, v): (Id, Id)) -> Function {
    let mut ob = Ob::new(dag);
    for x in vars(t) {
        if !ob.val.contains_key(&x) {
            ob.free(x);
        }
    }
    let cv: Vec<Value> = t.coefs.iter().map(|c| coef_value(&mut ob, c)).collect();
    let rest: Vec<Diff> = (0..t.diffs.len())
        .filter(|k| *k != j)
        .map(|k| t.diffs[k])
        .collect();
    let of = |diffs: Vec<Diff>| KTest {
        coefs: t.coefs.clone(),
        diffs,
        rows: Vec::new(),
    };
    let before = test_value(&mut ob, &of(rest), &cv);
    let quiet_before = quiet(&mut ob, &[before]);
    let carried = ob.val[&v];
    ob.val.insert(old, carried);
    let after = test_value(&mut ob, &of(vec![t.diffs[j]]), &cv);
    let quiet_after = quiet(&mut ob, &[after]);
    let bad = ob.push(
        (Opcode::And, Type::I1),
        Imm::None,
        vec![quiet_before, quiet_after],
    );
    ob.finish(bad)
}

// TRLC-LINKS: REQ-TC-1040
/// `SIR_CLOCK_PRUNE=1`: drops from test `t` each difference whose only variable reads a
/// word as the iteration finds it (`old`) when the hot path stores into that word a value
/// `v` the rest of the test reads, and [`prune_obligation`] is discharged. A guard row
/// with fewer compares is still a superset of the row (every row obligation is proved
/// again); by the obligation, after a hot iteration the dropped difference is not above
/// zero, so it could only have kept the guard quiet in the first hot iteration after an
/// edge: the pruned guard fires there at most where the full one did not.
fn prune(dag: &Dag, t: &mut KTest, stored: &dyn Fn(Id) -> Option<Id>) {
    let mut j = t.diffs.len();
    while j > 0 && t.diffs.len() > 1 {
        j -= 1;
        let Some(old) = only_var(&t.diffs[j]) else {
            continue;
        };
        let Some(v) = stored(old).filter(|v| !matches!(dag.node(*v), Node::Word(_))) else {
            continue;
        };
        let keep: Vec<usize> = (0..t.diffs.len()).filter(|k| *k != j).collect();
        let rest = with_diffs(t, &keep);
        let rest_vars = vars(&rest);
        if !rest_vars.contains(&v) || rest_vars.contains(&old) {
            continue;
        }
        if proved(&prune_obligation(dag, (&*t, j), (old, v))) && sound(dag, &rest) {
            *t = rest;
        }
    }
}

// TRLC-LINKS: REQ-TC-1040
/// [`prune`] on every test of `tests` when `stored` is given (`SIR_CLOCK_PRUNE=1`).
fn prune_all(dag: &Dag, tests: &mut [KTest], stored: Option<&dyn Fn(Id) -> Option<Id>>) {
    let Some(stored) = stored else { return };
    for t in tests {
        prune(dag, t, stored);
    }
}
