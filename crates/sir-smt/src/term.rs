// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Hash-consed SMT terms with constant folding.
//!
//! A [`Ctx`] owns every term; a [`T`] is an index into it. Building a term whose operands
//! are constants computes the constant, and a few local identities (`ite c a a`, `x = x`,
//! extracts of concatenations, reads of stores at known addresses) are applied on the way,
//! so straight-line code over constants never reaches the solver. Terms are printed as
//! SMT-LIB2 with one `define-fun` per shared node.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;

/// Sorts: Booleans, bit-vectors of 1..=128 bits, and word memories
/// `(Array (_ BitVec 32) (_ BitVec 32))`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sort {
    Bool,
    Bv(u32),
    Mem,
}

impl Sort {
    // TRLC-LINKS: REQ-TC-102
    pub fn smt(self) -> String {
        match self {
            Sort::Bool => "Bool".into(),
            Sort::Bv(w) => format!("(_ BitVec {})", w),
            Sort::Mem => "(Array (_ BitVec 32) (_ BitVec 32))".into(),
        }
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn width(self) -> u32 {
        match self {
            Sort::Bv(w) => w,
            _ => panic!("not a bit-vector sort: {:?}", self),
        }
    }
}

/// A term handle.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct T(pub u32);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    /// Bit-vector constant (Bool constants use 0 and 1).
    Const(u128),
    Var(String),
    Not,
    And,
    Or,
    Eq,
    Ite,
    Add,
    Sub,
    Mul,
    Neg,
    BNot,
    BAnd,
    BOr,
    BXor,
    Shl,
    Lshr,
    Ashr,
    Udiv,
    Urem,
    Ult,
    Ule,
    Slt,
    Sle,
    Extract(u32, u32),
    /// `concat hi lo`.
    Concat,
    Zext(u32),
    Sext(u32),
    Select,
    Store,
    /// A memory holding the operand word everywhere.
    MemConst,
    /// Application of a declared uninterpreted function.
    App(String),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Node {
    op: Op,
    args: Vec<T>,
    sort: Sort,
}

/// The term store.
#[derive(Default, Clone, Debug)]
pub struct Ctx {
    nodes: Vec<Node>,
    map: HashMap<Node, T>,
    /// Uninterpreted functions: name -> (argument sorts, result sort).
    funs: HashMap<String, (Vec<Sort>, Sort)>,
    fresh: u32,
    /// Declared ranges of 32-bit variables ([`Ctx::ranged_var`]), used by `distinct`.
    ranges: HashMap<T, (u32, u32)>,
    /// The facts `lo <= v <= hi` of the declared ranges, and of the excluded windows;
    /// every query asserts them.
    range_facts: Vec<T>,
    /// Declared exclusions ([`Ctx::exclude_window`]): a 32-bit variable, or every word read
    /// from a memory variable, lies outside `[base - words, base - 1]`.
    excl: HashMap<T, (T, u32)>,
    /// Reads of excluded memories whose fact is in `range_facts`.
    excl_reads: BTreeSet<T>,
}

// TRLC-LINKS: REQ-TC-103
pub fn mask(w: u32) -> u128 {
    if w >= 128 {
        u128::MAX
    } else {
        (1u128 << w) - 1
    }
}

// TRLC-LINKS: REQ-TC-103
/// The signed value of a `w`-bit pattern.
pub fn signed(v: u128, w: u32) -> i128 {
    if w >= 128 {
        v as i128
    } else if (v >> (w - 1)) & 1 == 1 {
        (v | !mask(w)) as i128
    } else {
        v as i128
    }
}

impl Ctx {
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn new() -> Ctx {
        Ctx::default()
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn sort(&self, t: T) -> Sort {
        self.nodes[t.0 as usize].sort
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn width(&self, t: T) -> u32 {
        self.sort(t).width()
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn op(&self, t: T) -> &Op {
        &self.nodes[t.0 as usize].op
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn args(&self, t: T) -> &[T] {
        &self.nodes[t.0 as usize].args
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    fn mk(&mut self, op: Op, args: Vec<T>, sort: Sort) -> T {
        let n = Node { op, args, sort };
        if let Some(t) = self.map.get(&n) {
            return *t;
        }
        let t = T(self.nodes.len() as u32);
        self.nodes.push(n.clone());
        self.map.insert(n, t);
        t
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// The constant value of a term, if it is one.
    pub fn konst(&self, t: T) -> Option<u128> {
        match self.op(t) {
            Op::Const(v) => Some(*v),
            _ => None,
        }
    }

    // --- leaves --------------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-103
    pub fn bv(&mut self, v: u128, w: u32) -> T {
        assert!((1..=128).contains(&w), "width {}", w);
        self.mk(Op::Const(v & mask(w)), vec![], Sort::Bv(w))
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn bool(&mut self, b: bool) -> T {
        self.mk(Op::Const(b as u128), vec![], Sort::Bool)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn tt(&mut self) -> T {
        self.bool(true)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ff(&mut self) -> T {
        self.bool(false)
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// A named free constant (the name must be a valid SMT-LIB symbol and unique per sort).
    pub fn var(&mut self, name: &str, s: Sort) -> T {
        self.mk(Op::Var(name.to_string()), vec![], s)
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// A named free 32-bit constant with the declared range `lo <= v <= hi` (unsigned).
    /// The range fact is in [`Ctx::range_facts`], which [`crate::solver::check`] asserts
    /// in every query, so the term simplifications may rely on it.
    pub fn ranged_var(&mut self, name: &str, lo: u32, hi: u32) -> T {
        assert!(lo <= hi, "empty range");
        let v = self.var(name, Sort::Bv(32));
        if !self.ranges.contains_key(&v) {
            let l = self.bv(lo as u128, 32);
            let h = self.bv(hi as u128, 32);
            let a = self.uge(v, l);
            let b = self.ule(v, h);
            let f = self.and2(a, b);
            self.range_facts.push(f);
            self.ranges.insert(v, (lo, hi));
        }
        v
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// Whether the 32-bit `x` lies in the window `[base - words, base - 1]` (modulo 2^32).
    pub fn in_window(&mut self, x: T, base: T, words: u32) -> T {
        let m1 = self.bv(u32::MAX as u128, 32);
        let top = self.add(base, m1);
        let d = self.sub(top, x);
        let w = self.bv(words as u128, 32);
        self.ult(d, w)
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// Declares that the 32-bit variable `x`, or every word read from the memory variable
    /// `x`, lies outside `[base - words, base - 1]`. The facts (for a memory: one per read
    /// the context builds) join [`Ctx::range_facts`], and `distinct` relies on them.
    pub fn exclude_window(&mut self, x: T, base: T, words: u32) {
        assert!(
            matches!(self.op(x), Op::Var(_)),
            "exclusions are declared on variables"
        );
        if self.excl.contains_key(&x) {
            return;
        }
        if self.sort(x) == Sort::Bv(32) {
            let inside = self.in_window(x, base, words);
            let f = self.not(inside);
            self.range_facts.push(f);
        } else {
            assert_eq!(self.sort(x), Sort::Mem);
        }
        self.excl.insert(x, (base, words));
    }
    // TRLC-LINKS: REQ-TC-103
    /// The window a 32-bit term is declared outside of: an excluded variable, or a read of
    /// an excluded memory.
    fn excl_of(&self, x: T) -> Option<(T, u32)> {
        match self.op(x) {
            Op::Var(_) if self.sort(x) == Sort::Bv(32) => self.excl.get(&x).copied(),
            Op::Select => self.excl.get(&self.args(x)[0]).copied(),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// `x` is declared outside a window that `y` (base plus constant offset) lies in.
    fn excluded_from(&self, x: T, y: T) -> bool {
        let Some((base, words)) = self.excl_of(x) else {
            return false;
        };
        match self.base_off(y) {
            (Some(b), off) if b == base => (1..=words).contains(&off.wrapping_neg()),
            _ => false,
        }
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// The range facts of the variables declared with [`Ctx::ranged_var`].
    pub fn range_facts(&self) -> &[T] {
        &self.range_facts
    }
    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// A fresh free constant with the given name prefix.
    pub fn fresh(&mut self, prefix: &str, s: Sort) -> T {
        self.fresh += 1;
        let n = format!("{}!{}", prefix, self.fresh);
        self.var(&n, s)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn mem_const(&mut self, word: T) -> T {
        assert_eq!(self.sort(word), Sort::Bv(32));
        self.mk(Op::MemConst, vec![word], Sort::Mem)
    }

    // TRLC-LINKS: REQ-TC-102, REQ-TC-103
    /// Applies an uninterpreted function, declaring it on first use. Names are sanitised to
    /// SMT-LIB symbols; the same name must always be used with the same signature.
    pub fn app(&mut self, name: &str, args: &[T], ret: Sort) -> T {
        let name: String = name
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || "_.-".contains(c) {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let sorts: Vec<Sort> = args.iter().map(|a| self.sort(*a)).collect();
        match self.funs.get(&name) {
            Some((s, r)) => assert!(
                *s == sorts && *r == ret,
                "uninterpreted function {} used with two signatures",
                name
            ),
            None => {
                self.funs.insert(name.clone(), (sorts, ret));
            }
        }
        self.mk(Op::App(name), args.to_vec(), ret)
    }

    // --- Booleans ------------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-103
    pub fn not(&mut self, a: T) -> T {
        if let Some(v) = self.konst(a) {
            return self.bool(v == 0);
        }
        if let Op::Not = self.op(a) {
            return self.args(a)[0];
        }
        self.mk(Op::Not, vec![a], Sort::Bool)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn and(&mut self, xs: &[T]) -> T {
        let mut v: Vec<T> = Vec::new();
        for &x in xs {
            match self.konst(x) {
                Some(0) => return self.ff(),
                Some(_) => {}
                None => self.flatten_into(&mut v, x, &Op::And),
            }
        }
        self.junction(Op::And, v, true)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn or(&mut self, xs: &[T]) -> T {
        let mut v: Vec<T> = Vec::new();
        for &x in xs {
            match self.konst(x) {
                Some(0) => {}
                Some(_) => return self.tt(),
                None => self.flatten_into(&mut v, x, &Op::Or),
            }
        }
        self.junction(Op::Or, v, false)
    }
    // TRLC-LINKS: REQ-TC-103
    /// Adds `x` to the operand list `v` of an `op` (`and`/`or`), or the operands of `x` when it
    /// is itself an `op`, each once.
    fn flatten_into(&self, v: &mut Vec<T>, x: T, op: &Op) {
        let parts: Vec<T> = if self.op(x) == op {
            self.args(x).to_vec()
        } else {
            vec![x]
        };
        for a in parts {
            if !v.contains(&a) {
                v.push(a);
            }
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// The `and`/`or` of the operand list `v`; `empty` is its value without operands.
    fn junction(&mut self, op: Op, v: Vec<T>, empty: bool) -> T {
        match v.len() {
            0 => self.bool(empty),
            1 => v[0],
            _ => self.mk(op, v, Sort::Bool),
        }
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn and2(&mut self, a: T, b: T) -> T {
        self.and(&[a, b])
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn or2(&mut self, a: T, b: T) -> T {
        self.or(&[a, b])
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn implies(&mut self, a: T, b: T) -> T {
        let na = self.not(a);
        self.or(&[na, b])
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn eq(&mut self, a: T, b: T) -> T {
        assert_eq!(self.sort(a), self.sort(b), "eq of different sorts");
        if a == b {
            return self.tt();
        }
        if let (Some(x), Some(y)) = (self.konst(a), self.konst(b)) {
            return self.bool(x == y);
        }
        // Addresses: the same base with constant offsets, or disjoint intervals.
        if self.sort(a) == Sort::Bv(32) {
            if let Some(d) = self.distinct(a, b) {
                return self.bool(!d);
            }
        }
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        self.mk(Op::Eq, vec![a, b], Sort::Bool)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ne(&mut self, a: T, b: T) -> T {
        let e = self.eq(a, b);
        self.not(e)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ite(&mut self, c: T, a: T, b: T) -> T {
        assert_eq!(self.sort(c), Sort::Bool);
        assert_eq!(self.sort(a), self.sort(b), "ite of different sorts");
        if let Some(r) = self.ite_fold(c, a, b) {
            return r;
        }
        let s = self.sort(a);
        self.mk(Op::Ite, vec![c, a, b], s)
    }
    // TRLC-LINKS: REQ-TC-103
    /// The simplifications of `ite c a b`, in order.
    fn ite_fold(&mut self, c: T, a: T, b: T) -> Option<T> {
        if a == b {
            return Some(a);
        }
        if let Some(v) = self.konst(c) {
            return Some(if v != 0 { a } else { b });
        }
        if let Op::Not = self.op(c) {
            let c = self.args(c)[0];
            return Some(self.ite(c, b, a));
        }
        let r = self.ite_bool(c, a, b);
        if r.is_some() {
            return r;
        }
        self.ite_nested(c, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    /// A Boolean `ite` with a constant branch as `and`/`or`.
    fn ite_bool(&mut self, c: T, a: T, b: T) -> Option<T> {
        if self.sort(a) != Sort::Bool {
            return None;
        }
        Some(match (self.konst(a), self.konst(b)) {
            (Some(1), _) => self.or(&[c, b]),
            (Some(0), _) => {
                let n = self.not(c);
                self.and(&[n, b])
            }
            (_, Some(1)) => {
                let n = self.not(c);
                self.or(&[n, a])
            }
            (_, Some(0)) => self.and(&[c, a]),
            _ => return None,
        })
    }
    // TRLC-LINKS: REQ-TC-103
    /// ite c (ite c x y) z = ite c x z, and the mirrored form.
    fn ite_nested(&mut self, c: T, a: T, b: T) -> Option<T> {
        if self.ite_cond(a) == Some(c) {
            let x = self.args(a)[1];
            return Some(self.ite(c, x, b));
        }
        if self.ite_cond(b) == Some(c) {
            let y = self.args(b)[2];
            return Some(self.ite(c, a, y));
        }
        None
    }
    // TRLC-LINKS: REQ-TC-103
    /// The condition of an `ite` term.
    fn ite_cond(&self, t: T) -> Option<T> {
        match self.op(t) {
            Op::Ite => Some(self.args(t)[0]),
            _ => None,
        }
    }

    // --- bit-vectors -----------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-103
    fn bin(&mut self, op: Op, a: T, b: T) -> T {
        let w = self.width(a);
        assert_eq!(w, self.width(b), "{:?} of different widths", op);
        if let (Some(x), Some(y)) = (self.konst(a), self.konst(b)) {
            let r = fold_bin(&op, Folded { x, y, w });
            return self.bv(r & mask(w), w);
        }
        let s = Sort::Bv(w);
        let (a, b) = self.bin_order(&op, a, b);
        if let Some(r) = self.bin_const_identity(&op, a, b) {
            return r;
        }
        if let Some(r) = self.bin_self_identity(&op, a, b) {
            return r;
        }
        self.mk(op, vec![a, b], s)
    }
    // TRLC-LINKS: REQ-TC-103
    /// Commutative operations get a canonical operand order: a constant last, else the
    /// older term first.
    fn bin_order(&self, op: &Op, a: T, b: T) -> (T, T) {
        let commutative = matches!(op, Op::Add | Op::Mul | Op::BAnd | Op::BOr | Op::BXor);
        let b_older = self.konst(b).is_none() && b < a;
        let swap = commutative && (self.konst(a).is_some() || b_older);
        if swap {
            (b, a)
        } else {
            (a, b)
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// Identities with a constant 0, 1 or all-ones right operand.
    fn bin_const_identity(&mut self, op: &Op, a: T, b: T) -> Option<T> {
        let w = self.width(a);
        match (op, self.konst(b)) {
            (Op::Add | Op::Sub | Op::BOr | Op::BXor | Op::Shl | Op::Lshr | Op::Ashr, Some(0)) => {
                Some(a)
            }
            (Op::Mul | Op::BAnd, Some(0)) => Some(self.bv(0, w)),
            (Op::Mul | Op::Udiv, Some(1)) => Some(a),
            (Op::BAnd, Some(v)) if v == mask(w) => Some(a),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// Identities of an operation with two equal operands.
    fn bin_self_identity(&mut self, op: &Op, a: T, b: T) -> Option<T> {
        if a != b {
            return None;
        }
        match op {
            Op::Sub | Op::BXor => Some(self.bv(0, self.width(a))),
            Op::BAnd | Op::BOr => Some(a),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn add(&mut self, a: T, b: T) -> T {
        // (x + c1) + c2 = x + (c1 + c2): one term per base and constant offset.
        let (a, b) = self.bin_order(&Op::Add, a, b);
        if let (Some(c2), Op::Add) = (self.konst(b), self.op(a)) {
            let (x, y) = (self.args(a)[0], self.args(a)[1]);
            if let Some(c1) = self.konst(y) {
                let w = self.width(a);
                let k = self.bv(c1.wrapping_add(c2) & mask(w), w);
                return self.bin(Op::Add, x, k);
            }
        }
        self.bin(Op::Add, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn sub(&mut self, a: T, b: T) -> T {
        match self.same_base_diff(a, b) {
            Some(d) => self.bv(d as u128, 32),
            None => self.bin(Op::Sub, a, b),
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// The difference of two offsets from one 32-bit base (pointer difference).
    fn same_base_diff(&self, a: T, b: T) -> Option<u32> {
        if self.sort(a) != Sort::Bv(32) {
            return None;
        }
        match (self.base_off(a), self.base_off(b)) {
            ((Some(x), oa), (Some(y), ob)) if x == y => Some(oa.wrapping_sub(ob)),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn mul(&mut self, a: T, b: T) -> T {
        self.bin(Op::Mul, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn band(&mut self, a: T, b: T) -> T {
        self.bin(Op::BAnd, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn bor(&mut self, a: T, b: T) -> T {
        self.bin(Op::BOr, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn bxor(&mut self, a: T, b: T) -> T {
        self.bin(Op::BXor, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn shl(&mut self, a: T, b: T) -> T {
        self.bin(Op::Shl, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn lshr(&mut self, a: T, b: T) -> T {
        self.bin(Op::Lshr, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ashr(&mut self, a: T, b: T) -> T {
        self.bin(Op::Ashr, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    /// SMT-LIB `bvudiv`: division by zero gives all ones.
    pub fn udiv(&mut self, a: T, b: T) -> T {
        self.bin(Op::Udiv, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    /// SMT-LIB `bvurem`: remainder by zero gives the dividend.
    pub fn urem(&mut self, a: T, b: T) -> T {
        self.bin(Op::Urem, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn neg(&mut self, a: T) -> T {
        let w = self.width(a);
        let z = self.bv(0, w);
        self.sub(z, a)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn bnot(&mut self, a: T) -> T {
        let w = self.width(a);
        let m = self.bv(mask(w), w);
        self.bxor(a, m)
    }
    // TRLC-LINKS: REQ-TC-103
    fn cmp(&mut self, op: Op, a: T, b: T) -> T {
        let w = self.width(a);
        assert_eq!(w, self.width(b), "{:?} of different widths", op);
        if let (Some(x), Some(y)) = (self.konst(a), self.konst(b)) {
            let (sx, sy) = (signed(x, w), signed(y, w));
            let r = match op {
                Op::Ult => x < y,
                Op::Ule => x <= y,
                Op::Slt => sx < sy,
                Op::Sle => sx <= sy,
                _ => unreachable!(),
            };
            return self.bool(r);
        }
        if a == b {
            return self.bool(matches!(op, Op::Ule | Op::Sle));
        }
        self.mk(op, vec![a, b], Sort::Bool)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ult(&mut self, a: T, b: T) -> T {
        self.cmp(Op::Ult, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ule(&mut self, a: T, b: T) -> T {
        self.cmp(Op::Ule, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn slt(&mut self, a: T, b: T) -> T {
        self.cmp(Op::Slt, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn sle(&mut self, a: T, b: T) -> T {
        self.cmp(Op::Sle, a, b)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn ugt(&mut self, a: T, b: T) -> T {
        self.ult(b, a)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn uge(&mut self, a: T, b: T) -> T {
        self.ule(b, a)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn sgt(&mut self, a: T, b: T) -> T {
        self.slt(b, a)
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn sge(&mut self, a: T, b: T) -> T {
        self.sle(b, a)
    }

    // TRLC-LINKS: REQ-TC-103
    /// Bits `hi..=lo`.
    pub fn extract(&mut self, hi: u32, lo: u32, a: T) -> T {
        let w = self.width(a);
        assert!(hi < w && lo <= hi, "extract {}..{} of {} bits", hi, lo, w);
        if lo == 0 && hi == w - 1 {
            return a;
        }
        let nw = hi - lo + 1;
        if let Some(v) = self.konst(a) {
            return self.bv(v >> lo, nw);
        }
        if let Some(r) = self.extract_fold(hi, lo, a) {
            return r;
        }
        self.mk(Op::Extract(hi, lo), vec![a], Sort::Bv(nw))
    }
    // TRLC-LINKS: REQ-TC-103
    /// Bits `hi..=lo` of a non-constant `a` through its operation, if that simplifies.
    fn extract_fold(&mut self, hi: u32, lo: u32, a: T) -> Option<T> {
        match self.op(a).clone() {
            Op::Concat => self.extract_concat(hi, lo, a),
            Op::Zext(_) | Op::Sext(_) => self.extract_ext(hi, lo, a),
            Op::Extract(_, l0) => {
                let x = self.args(a)[0];
                Some(self.extract(hi + l0, lo + l0, x))
            }
            Op::Ite => self.extract_ite(hi, lo, a),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// Bits of a concatenation that lie in one half.
    fn extract_concat(&mut self, hi: u32, lo: u32, a: T) -> Option<T> {
        let (h, l) = (self.args(a)[0], self.args(a)[1]);
        let lw = self.width(l);
        if hi < lw {
            return Some(self.extract(hi, lo, l));
        }
        if lo >= lw {
            return Some(self.extract(hi - lw, lo - lw, h));
        }
        None
    }
    // TRLC-LINKS: REQ-TC-103
    /// Bits of an extension that are operand bits, or zero-extension bits.
    fn extract_ext(&mut self, hi: u32, lo: u32, a: T) -> Option<T> {
        let x = self.args(a)[0];
        let xw = self.width(x);
        if hi < xw {
            return Some(self.extract(hi, lo, x));
        }
        if matches!(self.op(a), Op::Zext(_)) && lo >= xw {
            return Some(self.bv(0, hi - lo + 1));
        }
        None
    }
    // TRLC-LINKS: REQ-TC-103
    /// Pushing extracts into ites of constants keeps lane reads foldable.
    fn extract_ite(&mut self, hi: u32, lo: u32, a: T) -> Option<T> {
        let (c, x, y) = (self.args(a)[0], self.args(a)[1], self.args(a)[2]);
        if self.konst(x).is_none() && self.konst(y).is_none() {
            return None;
        }
        let ex = self.extract(hi, lo, x);
        let ey = self.extract(hi, lo, y);
        Some(self.ite(c, ex, ey))
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn concat(&mut self, hi: T, lo: T) -> T {
        let (wh, wl) = (self.width(hi), self.width(lo));
        assert!(wh + wl <= 128);
        if let (Some(h), Some(l)) = (self.konst(hi), self.konst(lo)) {
            return self.bv((h << wl) | l, wh + wl);
        }
        // concat (extract x hi..m) (extract x m-1..lo) = extract x hi..lo
        if let (Op::Extract(h1, l1), Op::Extract(h2, l2)) =
            (self.op(hi).clone(), self.op(lo).clone())
        {
            if self.args(hi)[0] == self.args(lo)[0] && l1 == h2 + 1 {
                let x = self.args(hi)[0];
                return self.extract(h1, l2, x);
            }
        }
        if self.konst(hi) == Some(0) {
            return self.zext(lo, wh);
        }
        self.mk(Op::Concat, vec![hi, lo], Sort::Bv(wh + wl))
    }
    // TRLC-LINKS: REQ-TC-103
    /// Zero-extends by `n` bits.
    pub fn zext(&mut self, a: T, n: u32) -> T {
        if n == 0 {
            return a;
        }
        let w = self.width(a);
        if let Some(v) = self.konst(a) {
            return self.bv(v, w + n);
        }
        if let Op::Zext(m) = self.op(a).clone() {
            let x = self.args(a)[0];
            return self.zext(x, m + n);
        }
        self.mk(Op::Zext(n), vec![a], Sort::Bv(w + n))
    }
    // TRLC-LINKS: REQ-TC-103
    /// Sign-extends by `n` bits.
    pub fn sext(&mut self, a: T, n: u32) -> T {
        if n == 0 {
            return a;
        }
        let w = self.width(a);
        if let Some(v) = self.konst(a) {
            return self.bv(signed(v, w) as u128, w + n);
        }
        self.mk(Op::Sext(n), vec![a], Sort::Bv(w + n))
    }
    // TRLC-LINKS: REQ-TC-103
    /// Zero- or sign-extends or truncates to `w` bits.
    pub fn resize(&mut self, a: T, w: u32, sign: bool) -> T {
        let aw = self.width(a);
        if w <= aw {
            self.extract(w - 1, 0, a)
        } else if sign {
            self.sext(a, w - aw)
        } else {
            self.zext(a, w - aw)
        }
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn bit(&mut self, a: T, k: u32) -> T {
        let b = self.extract(k, k, a);
        let one = self.bv(1, 1);
        self.eq(b, one)
    }
    // TRLC-LINKS: REQ-TC-103
    /// A Boolean as a `w`-bit 0/1.
    pub fn b2bv(&mut self, c: T, w: u32) -> T {
        let (one, zero) = (self.bv(1, w), self.bv(0, w));
        self.ite(c, one, zero)
    }

    // --- memories ----------------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-103
    pub fn select(&mut self, m: T, a: T) -> T {
        assert_eq!(self.sort(m), Sort::Mem);
        assert_eq!(self.sort(a), Sort::Bv(32));
        let mut cur = m;
        // Skip stores to addresses that provably differ (distinct constants, or the same
        // base plus distinct constant offsets).
        loop {
            match self.select_step(cur, a) {
                SelStep::Skip(inner) => cur = inner,
                SelStep::Value(v) => return v,
                SelStep::Stop => break,
            }
        }
        let cur = self.prune(cur, a);
        let r = self.mk(Op::Select, vec![cur, a], Sort::Bv(32));
        self.note_excluded_read(cur, r);
        r
    }
    // TRLC-LINKS: REQ-TC-103
    /// The store chain `m` without the stores (among its top 32) whose address provably
    /// differs from `a`: equal to `m` for a read of `a`. Two memories that differ only in
    /// words a read misses (a promoted word, a frame slot) then give one read term.
    fn prune(&mut self, m: T, a: T) -> T {
        let (mut cur, mut kept, mut removed) = (m, Vec::new(), false);
        for _ in 0..32 {
            if *self.op(cur) != Op::Store {
                break;
            }
            let (inner, sa, sv) = (self.args(cur)[0], self.args(cur)[1], self.args(cur)[2]);
            match self.distinct(sa, a) {
                Some(true) => removed = true,
                Some(false) => break,
                None => kept.push((sa, sv)),
            }
            cur = inner;
        }
        if !removed {
            return m;
        }
        for (sa, sv) in kept.into_iter().rev() {
            cur = self.store(cur, sa, sv);
        }
        cur
    }
    // TRLC-LINKS: REQ-TC-103
    /// A read `r` of a memory declared outside a window ([`Ctx::exclude_window`]): its value
    /// is outside the window too (asserted once per read).
    fn note_excluded_read(&mut self, cur: T, r: T) {
        let Some(&(base, words)) = self.excl.get(&cur) else {
            return;
        };
        if self.excl_reads.insert(r) {
            let inside = self.in_window(r, base, words);
            let f = self.not(inside);
            self.range_facts.push(f);
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// One step of reading address `a` of memory `cur`.
    fn select_step(&mut self, cur: T, a: T) -> SelStep {
        match self.op(cur).clone() {
            Op::Store => self.select_store(cur, a),
            Op::MemConst => SelStep::Value(self.args(cur)[0]),
            Op::Ite => {
                let (c, x, y) = (self.args(cur)[0], self.args(cur)[1], self.args(cur)[2]);
                let sx = self.select(x, a);
                let sy = self.select(y, a);
                SelStep::Value(self.ite(c, sx, sy))
            }
            _ => SelStep::Stop,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// Reading address `a` through the store `cur`.
    fn select_store(&self, cur: T, a: T) -> SelStep {
        let (inner, sa, sv) = (self.args(cur)[0], self.args(cur)[1], self.args(cur)[2]);
        if sa == a {
            return SelStep::Value(sv);
        }
        match self.distinct(sa, a) {
            Some(true) => SelStep::Skip(inner),
            Some(false) => SelStep::Value(sv),
            None => SelStep::Stop,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    pub fn store(&mut self, m: T, a: T, v: T) -> T {
        assert_eq!(self.sort(m), Sort::Mem);
        assert_eq!(self.sort(a), Sort::Bv(32));
        assert_eq!(self.sort(v), Sort::Bv(32));
        // Overwriting the last store to the same address replaces it.
        if let Op::Store = self.op(m) {
            if self.args(m)[1] == a {
                let inner = self.args(m)[0];
                return self.store(inner, a, v);
            }
        }
        self.mk(Op::Store, vec![m, a, v], Sort::Mem)
    }

    // TRLC-LINKS: REQ-TC-103
    /// Base and constant offset of a 32-bit address term (nested constant offsets added
    /// up, modulo 2^32 like the addition itself).
    fn base_off(&self, a: T) -> (Option<T>, u32) {
        if let Some(v) = self.konst(a) {
            return (None, v as u32);
        }
        let (mut x, mut off) = (a, 0u32);
        while let Op::Add = self.op(x) {
            let (b, y) = (self.args(x)[0], self.args(x)[1]);
            let Some(v) = self.konst(y) else {
                break;
            };
            off = off.wrapping_add(v as u32);
            x = b;
        }
        (Some(x), off)
    }
    // TRLC-LINKS: REQ-TC-103
    /// The address form `base + off + r` of a 32-bit term with `r` in `[0, span]` (all
    /// modulo 2^32; `base` `None`: an absolute address). A sum peels the operands whose value
    /// range is known ([`Ctx::range`]: constants, masked or reduced indices) into the offset
    /// and span, so `dsp + 5 + (iota & 4095)` is `{dsp, 5, 4095}`. The decomposition is
    /// exact: for every assignment the term equals `base + off + r` for some `r` in range.
    pub fn addr_form(&self, a: T) -> AddrForm {
        self.addr_form_at(a, 8)
    }
    // TRLC-LINKS: REQ-TC-103
    /// [`Ctx::addr_form`] with at most `depth` nested sums.
    fn addr_form_at(&self, a: T, depth: u32) -> AddrForm {
        if *self.op(a) == Op::Add && depth > 0 {
            let (x, y) = (self.args(a)[0], self.args(a)[1]);
            if let Some(f) = self
                .sum_form(x, y, depth)
                .or_else(|| self.sum_form(y, x, depth))
            {
                return f;
            }
        }
        match self.range(a) {
            Some((lo, hi)) if !self.ranges.contains_key(&a) => AddrForm {
                base: None,
                off: lo,
                span: hi - lo,
            },
            _ => AddrForm {
                base: Some(a),
                off: 0,
                span: 0,
            },
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// The form of `x + y` from the form of `x` and the value range of `y`, unless the
    /// spans add up beyond 2^32 - 1.
    fn sum_form(&self, x: T, y: T, depth: u32) -> Option<AddrForm> {
        let (lo, hi) = self.range(y)?;
        let fx = self.addr_form_at(x, depth - 1);
        Some(AddrForm {
            base: fx.base,
            off: fx.off.wrapping_add(lo),
            span: fx.span.checked_add(hi - lo)?,
        })
    }
    // TRLC-LINKS: REQ-TC-103
    /// The unsigned value range `[lo, hi]` of a 32-bit term, when its shape bounds it:
    /// constants, declared ranges, `x & m`, `x urem n`, `x >> s`, zero extensions,
    /// `ite`s of bounded terms, and bounded terms plus, times or shifted by constants
    /// (when no value wraps).
    pub fn range(&self, t: T) -> Option<(u32, u32)> {
        self.range_at(t, 8)
    }
    // TRLC-LINKS: REQ-TC-103
    /// [`Ctx::range`] looking at most `depth` operations deep.
    fn range_at(&self, t: T, depth: u32) -> Option<(u32, u32)> {
        if self.sort(t) != Sort::Bv(32) {
            return None;
        }
        if let Some(v) = self.konst(t) {
            return Some((v as u32, v as u32));
        }
        if let Some(r) = self.ranges.get(&t) {
            return Some(*r);
        }
        if depth == 0 {
            return None;
        }
        let k = self
            .args(t)
            .get(1)
            .and_then(|y| self.konst(*y))
            .map(|v| v as u32);
        self.leaf_range(t, k)
            .or_else(|| self.inner_range(t, (k, depth)))
    }
    // TRLC-LINKS: REQ-TC-103
    /// The range a shape gives whatever its operand: `x & m`, `x urem n`, `x >> s` (`k`:
    /// the constant right operand) and zero extensions.
    fn leaf_range(&self, t: T, k: Option<u32>) -> Option<(u32, u32)> {
        match (self.op(t), k) {
            (Op::BAnd, Some(m)) => Some((0, m)),
            (Op::Urem, Some(n)) if n > 0 => Some((0, n - 1)),
            (Op::Lshr, Some(s)) if s < 32 => Some((0, u32::MAX >> s)),
            (Op::Zext(n), _) => Some((0, (u32::MAX >> n))),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// The range of an `ite` of bounded terms, or of a bounded term plus, times or
    /// shifted by the constant `k` (without wrap), looking `depth` operations deep.
    fn inner_range(&self, t: T, kd: (Option<u32>, u32)) -> Option<(u32, u32)> {
        let ((k, depth), args) = (kd, self.args(t));
        match (self.op(t), k) {
            (Op::Ite, _) => {
                let d = depth.saturating_sub(4);
                let (a, b) = (self.range_at(args[1], d)?, self.range_at(args[2], d)?);
                Some((a.0.min(b.0), a.1.max(b.1)))
            }
            (Op::Add | Op::Mul | Op::Shl, Some(c)) => {
                let r = self.range_at(args[0], depth - 1)?;
                scale_range(self.op(t), r, c)
            }
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-103
    /// The unsigned interval `[lo, hi]` an address term certainly lies in: an absolute
    /// form, or a variable of declared range plus an offset and span (when the shifted
    /// interval does not wrap around).
    fn interval(&self, a: T) -> Option<(u32, u32)> {
        let f = self.addr_form(a);
        let (lo, hi) = match f.base {
            None => (0, 0),
            Some(b) => *self.ranges.get(&b)?,
        };
        // The arc of length (hi - lo) + span from lo + off, unless it wraps around.
        let l = lo.wrapping_add(f.off);
        let h = l.checked_add(hi - lo)?.checked_add(f.span)?;
        Some((l, h))
    }
    // TRLC-LINKS: REQ-TC-103
    /// `Some(true)` when two addresses certainly differ, `Some(false)` when equal (under
    /// the declared ranges, [`Ctx::range_facts`]): the same base with offset arcs that do
    /// not meet modulo 2^32 (or equal points), a declared exclusion, or disjoint intervals.
    pub fn distinct(&self, a: T, b: T) -> Option<bool> {
        let (fa, fb) = (self.addr_form(a), self.addr_form(b));
        if let Some(d) = fa.same_base_distinct(&fb) {
            return Some(d);
        }
        if self.excluded_from(a, b) || self.excluded_from(b, a) {
            return Some(true);
        }
        let ((la, ha), (lb, hb)) = (self.interval(a)?, self.interval(b)?);
        (ha < lb || hb < la).then_some(true)
    }

    // --- printing ----------------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-102
    fn leaf(&self, t: T) -> Option<String> {
        let n = &self.nodes[t.0 as usize];
        match (&n.op, n.sort) {
            (Op::Const(v), Sort::Bool) => Some(if *v != 0 { "true" } else { "false" }.into()),
            (Op::Const(v), Sort::Bv(w)) => Some(if w % 4 == 0 {
                format!("#x{:0width$x}", v, width = (w / 4) as usize)
            } else {
                format!("#b{:0width$b}", v, width = w as usize)
            }),
            (Op::Var(s), _) => Some(quote(s)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn name(&self, t: T) -> String {
        self.leaf(t).unwrap_or_else(|| format!("t{}", t.0))
    }

    // TRLC-LINKS: REQ-TC-102
    fn expr(&self, t: T) -> String {
        let n = &self.nodes[t.0 as usize];
        let a: Vec<String> = n.args.iter().map(|x| self.name(*x)).collect();
        let head = head(&n.op);
        if a.is_empty() {
            head
        } else {
            format!("({} {})", head, a.join(" "))
        }
    }

    // TRLC-LINKS: REQ-TC-102
    /// The SMT-LIB2 text that defines every term reachable from `roots` (declarations of
    /// free constants and functions, then one `define-fun` per inner node), and the names
    /// by which the roots can be referred to afterwards.
    pub fn emit(&self, roots: &[T]) -> (String, Vec<String>) {
        let seen = self.reachable(roots);
        let mut s = String::new();
        self.declare(&seen, &mut s);
        self.define(&seen, &mut s);
        (s, roots.iter().map(|r| self.name(*r)).collect())
    }
    // TRLC-LINKS: REQ-TC-102
    /// Every term reachable from `roots`, in index order.
    fn reachable(&self, roots: &[T]) -> BTreeSet<T> {
        let mut seen: BTreeSet<T> = BTreeSet::new();
        let mut stack: Vec<T> = roots.to_vec();
        while let Some(t) = stack.pop() {
            if seen.insert(t) {
                stack.extend(self.args(t).iter().copied());
            }
        }
        seen
    }
    // TRLC-LINKS: REQ-TC-102
    /// The declarations of the free constants, then of the functions, among `seen`.
    fn declare(&self, seen: &BTreeSet<T>, s: &mut String) {
        let mut funs: BTreeSet<String> = BTreeSet::new();
        for &t in seen {
            let n = &self.nodes[t.0 as usize];
            match &n.op {
                Op::Var(v) => {
                    let _ = writeln!(s, "(declare-const {} {})", quote(v), n.sort.smt());
                }
                Op::App(f) => {
                    funs.insert(f.clone());
                }
                _ => {}
            }
        }
        for f in &funs {
            let (args, r) = &self.funs[f];
            let a: Vec<String> = args.iter().map(|x| x.smt()).collect();
            let _ = writeln!(
                s,
                "(declare-fun {} ({}) {})",
                quote(f),
                a.join(" "),
                r.smt()
            );
        }
    }
    // TRLC-LINKS: REQ-TC-102
    /// One `define-fun` per inner node among `seen`. Indices are a topological order
    /// (operands are built before their users).
    fn define(&self, seen: &BTreeSet<T>, s: &mut String) {
        for &t in seen {
            if self.leaf(t).is_some() {
                continue;
            }
            let _ = writeln!(
                s,
                "(define-fun t{} () {} {})",
                t.0,
                self.sort(t).smt(),
                self.expr(t)
            );
        }
    }
}

/// The result of one step of [`Ctx::select`].
enum SelStep {
    /// Read the inner memory instead.
    Skip(T),
    /// The value read.
    Value(T),
    /// No further simplification.
    Stop,
}

/// An address `base + off + r` with `r` in `[0, span]`, modulo 2^32 ([`Ctx::addr_form`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AddrForm {
    /// `None`: an absolute address.
    pub base: Option<T>,
    pub off: u32,
    pub span: u32,
}

impl AddrForm {
    // TRLC-LINKS: REQ-TC-103
    /// Two forms of one base: `Some(true)` when their arcs are disjoint, `Some(false)` when
    /// both are the same point, else `None`.
    pub fn same_base_distinct(&self, b: &AddrForm) -> Option<bool> {
        if self.base != b.base {
            return None;
        }
        if self.span == 0 && b.span == 0 {
            return Some(self.off != b.off);
        }
        self.arcs_disjoint(b).then_some(true)
    }

    // TRLC-LINKS: REQ-TC-103
    /// Two forms of the same base whose arcs `[off, off + span]` (modulo 2^32) share no
    /// point: `a.off + r == b.off + s` needs `d = b.off - a.off` to be `r - s`, which lies
    /// in `[-b.span, a.span]` modulo 2^32.
    pub fn arcs_disjoint(&self, b: &AddrForm) -> bool {
        let d = b.off.wrapping_sub(self.off);
        d > self.span && d.wrapping_neg() > b.span
    }
}

// TRLC-LINKS: REQ-TC-103
/// The range of `x + c`, `x * c` or `x << c` for `x` in `r`, when no value wraps.
fn scale_range(op: &Op, r: (u32, u32), c: u32) -> Option<(u32, u32)> {
    let f = |v: u32| -> Option<u32> {
        match op {
            Op::Add => v.checked_add(c),
            Op::Mul => v.checked_mul(c),
            _ if c < 32 => v.checked_mul(1u32 << c),
            _ => None,
        }
    };
    Some((f(r.0)?, f(r.1)?))
}

/// Constant operands of a binary bit-vector operation of width `w`.
#[derive(Clone, Copy)]
struct Folded {
    x: u128,
    y: u128,
    w: u32,
}

// TRLC-LINKS: REQ-TC-103
/// Constant folding of a binary bit-vector operation (before masking).
fn fold_bin(op: &Op, k: Folded) -> u128 {
    let Folded { x, y, .. } = k;
    match op {
        Op::Add => x.wrapping_add(y),
        Op::Sub => x.wrapping_sub(y),
        Op::Mul => x.wrapping_mul(y),
        Op::BAnd => x & y,
        Op::BOr => x | y,
        Op::BXor => x ^ y,
        _ => fold_shift(op, k),
    }
}

// TRLC-LINKS: REQ-TC-103
/// Constant shifts: amounts of the width or more give 0 (logical) or the sign (arithmetic).
fn fold_shift(op: &Op, k: Folded) -> u128 {
    let Folded { x, y, w } = k;
    match op {
        Op::Shl if y >= w as u128 => 0,
        Op::Shl => x << y,
        Op::Lshr if y >= w as u128 => 0,
        Op::Lshr => x >> y,
        Op::Ashr => {
            let s = signed(x, w);
            let sh = y.min(w as u128 - 1).min(127) as u32;
            (s >> sh) as u128
        }
        _ => fold_div(op, k),
    }
}

// TRLC-LINKS: REQ-TC-103
/// Constant `bvudiv`/`bvurem` with the SMT-LIB results for a zero divisor.
fn fold_div(op: &Op, k: Folded) -> u128 {
    let Folded { x, y, w } = k;
    match (op, y) {
        (Op::Udiv, 0) => mask(w),
        (Op::Udiv, _) => x / y,
        (Op::Urem, 0) => x,
        (Op::Urem, _) => x % y,
        _ => unreachable!(),
    }
}

/// The SMT-LIB names of the operations without indices.
static PLAIN_HEADS: [(Op, &str); 24] = [
    (Op::Not, "not"),
    (Op::And, "and"),
    (Op::Or, "or"),
    (Op::Eq, "="),
    (Op::Ite, "ite"),
    (Op::Add, "bvadd"),
    (Op::Sub, "bvsub"),
    (Op::Mul, "bvmul"),
    (Op::Neg, "bvneg"),
    (Op::BNot, "bvnot"),
    (Op::BAnd, "bvand"),
    (Op::BOr, "bvor"),
    (Op::BXor, "bvxor"),
    (Op::Shl, "bvshl"),
    (Op::Lshr, "bvlshr"),
    (Op::Ashr, "bvashr"),
    (Op::Udiv, "bvudiv"),
    (Op::Urem, "bvurem"),
    (Op::Ult, "bvult"),
    (Op::Ule, "bvule"),
    (Op::Slt, "bvslt"),
    (Op::Sle, "bvsle"),
    (Op::Concat, "concat"),
    (Op::Select, "select"),
];

// TRLC-LINKS: REQ-TC-102
/// The SMT-LIB head of an application of `op`.
fn head(op: &Op) -> String {
    match op {
        Op::Extract(h, l) => format!("(_ extract {} {})", h, l),
        Op::Zext(k) => format!("(_ zero_extend {})", k),
        Op::Sext(k) => format!("(_ sign_extend {})", k),
        Op::Store => "store".into(),
        Op::MemConst => format!("(as const {})", Sort::Mem.smt()),
        Op::App(f) => quote(f),
        _ => plain_head(op).into(),
    }
}

// TRLC-LINKS: REQ-TC-102
/// The name of an operation without indices.
fn plain_head(op: &Op) -> &'static str {
    match PLAIN_HEADS.iter().find(|(o, _)| o == op) {
        Some((_, h)) => h,
        None => unreachable!("{:?} has no SMT-LIB head", op),
    }
}

// TRLC-LINKS: REQ-TC-102
fn quote(s: &str) -> String {
    if s.chars()
        .all(|c| c.is_ascii_alphanumeric() || "_.!-".contains(c))
        && !s.starts_with(|c: char| c.is_ascii_digit())
    {
        s.to_string()
    } else {
        format!("|{}|", s.replace('|', "_"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn folding() {
        let mut c = Ctx::new();
        let a = c.bv(0xFFFF_FFFF, 32);
        let b = c.bv(1, 32);
        let s = c.add(a, b);
        assert_eq!(c.konst(s), Some(0));
        let x = c.var("x", Sort::Bv(32));
        let y = c.add(x, s);
        assert_eq!(y, x);
        let v = c.concat(x, a);
        assert_eq!(c.extract(63, 32, v), x);
        assert_eq!(c.konst(c.clone().extract(31, 0, v)), Some(0xFFFF_FFFF));
        let m = c.var("m", Sort::Mem);
        let k = c.bv(5, 32);
        let m2 = c.store(m, x, k);
        assert_eq!(c.select(m2, x), k);
        let x1 = c.add(x, b);
        let r = c.select(m2, x1);
        assert_eq!(c.op(r), &Op::Select);
        assert_eq!(c.args(r)[0], m);
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn ranged_addresses() {
        let mut c = Ctx::new();
        let (lo, hi) = (0xE_5000u32, 0xE_8000u32);
        let fp = c.ranged_var("fp", lo, hi);
        assert_eq!(c.ranged_var("fp", lo, hi), fp);
        assert_eq!(c.range_facts().len(), 1);
        let off = |c: &mut Ctx, base: T, d: i64| {
            let k = c.bv((d as u32) as u128, 32);
            c.add(base, k)
        };
        let m = c.var("m", Sort::Mem);
        let k = c.bv(7, 32);
        let slot = off(&mut c, fp, -3);
        let w1 = off(&mut c, slot, 1); // fp - 2
        let m2 = c.store(m, w1, k);
        // A global below the stack region: the read skips the slot store.
        let g = c.bv(0xB_2000, 32);
        let r = c.select(m2, g);
        assert_eq!(c.args(r)[0], m);
        // Nested offsets of the same base.
        let w1b = off(&mut c, fp, -2);
        assert_eq!(c.select(m2, w1b), k);
        let other = off(&mut c, fp, -1);
        let r = c.select(m2, other);
        assert_eq!(c.args(r)[0], m);
        // An address the frame may hold is not skipped.
        let inside = c.bv(0xE_6000, 32);
        let r = c.select(m2, inside);
        assert_eq!(c.args(r)[0], m2);
        // Address compares and pointer differences fold.
        let ff = c.ff();
        let tt = c.tt();
        assert_eq!(c.eq(other, w1), ff);
        assert_eq!(c.eq(w1b, w1), tt);
        assert_eq!(c.eq(g, w1), ff);
        let e = c.eq(inside, w1);
        assert_eq!(c.op(e), &Op::Eq);
        let d = c.sub(other, slot);
        assert_eq!(c.konst(d), Some(2));
        let d = c.sub(fp, g);
        assert_eq!(c.op(d), &Op::Sub);
    }

    // TRLC-LINKS: REQ-TC-103
    /// The interval rule against every fp of the range: "distinct" means distinct.
    #[test]
    fn ranged_distinct_is_sound() {
        let mut c = Ctx::new();
        let (lo, hi) = (0xE_5000u32, 0xE_8000u32);
        let fp = c.ranged_var("fp", lo, hi);
        let consts = [
            0u32,
            0xB_2000,
            lo - 0x1001,
            lo - 3,
            lo,
            0xE_7FFD,
            hi,
            hi + 2,
            u32::MAX,
        ];
        for d in [-0x1000i64, -3, 0, 2] {
            let k = c.bv((d as u32) as u128, 32);
            let a = c.add(fp, k);
            for v in consts {
                let b = c.bv(v as u128, 32);
                let hit = (lo..=hi).any(|f| f.wrapping_add(d as u32) == v);
                assert!(
                    !(hit && c.distinct(a, b) == Some(true)),
                    "fp{:+} vs {:#x}",
                    d,
                    v
                );
            }
        }
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn excluded_windows() {
        let mut c = Ctx::new();
        let fp = c.ranged_var("fp", 0xE_5000, 0xE_8000);
        let p = c.var("p", Sort::Bv(32));
        let m = c.var("m", Sort::Mem);
        c.exclude_window(p, fp, 4);
        c.exclude_window(m, fp, 4);
        assert_eq!(c.range_facts().len(), 2);
        let neg = |c: &mut Ctx, k: u32| c.bv(k.wrapping_neg() as u128, 32);
        let k3 = neg(&mut c, 3);
        let slot = c.add(fp, k3);
        let k5 = neg(&mut c, 5);
        let below = c.add(fp, k5);
        let v = c.bv(9, 32);
        let mem = c.var("mem", Sort::Mem);
        let st = c.store(mem, slot, v);
        // An excluded argument does not point into the window: the read skips the store.
        let r = c.select(st, p);
        assert_eq!(c.args(r)[0], mem);
        // Below the window it may.
        let st2 = c.store(mem, below, v);
        let r = c.select(st2, p);
        assert_eq!(c.args(r)[0], st2);
        // A word read from an excluded memory, with its fact.
        let g = c.bv(0xB_2000, 32);
        let q = c.select(m, g);
        assert_eq!(c.range_facts().len(), 3);
        let r = c.select(st, q);
        assert_eq!(c.args(r)[0], mem);
        let _ = c.select(m, g);
        assert_eq!(c.range_facts().len(), 3);
        let inw = c.in_window(slot, fp, 4);
        assert_eq!(c.konst(inw), Some(1));
        let outw = c.in_window(below, fp, 4);
        assert_eq!(c.konst(outw), Some(0));
    }

    // TRLC-LINKS: REQ-TC-103
    #[test]
    fn signed_compare_folds() {
        let mut c = Ctx::new();
        let a = c.bv(0x8000_0000, 32);
        let b = c.bv(1, 32);
        let t = c.slt(a, b);
        assert_eq!(c.konst(t), Some(1));
        let t = c.ult(a, b);
        assert_eq!(c.konst(t), Some(0));
        let s = c.ashr(a, b);
        assert_eq!(c.konst(s), Some(0xC000_0000));
    }
}
