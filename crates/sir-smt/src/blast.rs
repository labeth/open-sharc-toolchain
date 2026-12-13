// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Bit-blasting of terms to CNF, so that only a SAT solver is trusted.
//!
//! Memories and uninterpreted functions are eliminated on the way (Ackermann's reduction):
//! a read of a base memory (a free memory or the result of an uninterpreted function) is a
//! fresh word, and two reads of the same base at equal addresses are constrained equal; two
//! applications of one function with equal arguments are constrained equal. Memory-typed
//! arguments count as equal only when they are the same term, which drops some constraints:
//! that can only add models (a possible spurious counterexample, which the caller replays
//! concretely), never remove one, so an `unsat` answer stays sound.
//!
//! Gates are hash-consed with constant propagation; Tseitin clauses define each gate.

use crate::term::{Ctx, Op, Sort, T};
use std::collections::HashMap;

/// A DIMACS literal; variable 1 is the constant true.
pub type Lit = i32;
const TRUE: Lit = 1;
const FALSE: Lit = -1;

#[derive(Default, Debug)]
pub struct Cnf {
    pub nvars: u32,
    pub clauses: Vec<Vec<Lit>>,
    gates: HashMap<(u8, Lit, Lit, Lit), Lit>,
}

impl Cnf {
    // TRLC-LINKS: REQ-TC-102
    pub fn new() -> Cnf {
        let mut c = Cnf {
            nvars: 1,
            ..Default::default()
        };
        c.clauses.push(vec![TRUE]);
        c
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn fresh(&mut self) -> Lit {
        self.nvars += 1;
        self.nvars as Lit
    }
    // TRLC-LINKS: REQ-TC-102
    /// The gate of `key`, defined by `clauses` of its literal when it is new.
    fn gate(
        &mut self,
        key: (u8, Lit, Lit, Lit),
        clauses: impl FnOnce(Lit) -> Vec<Vec<Lit>>,
    ) -> Lit {
        if let Some(g) = self.gates.get(&key) {
            return *g;
        }
        let g = self.fresh();
        self.clauses.extend(clauses(g));
        self.gates.insert(key, g);
        g
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn and(&mut self, a: Lit, b: Lit) -> Lit {
        if let Some(r) = and_fold(a, b) {
            return r;
        }
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        self.gate((0, a, b, 0), |g| {
            vec![vec![-g, a], vec![-g, b], vec![g, -a, -b]]
        })
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn or(&mut self, a: Lit, b: Lit) -> Lit {
        -self.and(-a, -b)
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        if let Some(r) = xor_fold(a, b) {
            return r;
        }
        // Canonical: positive operands, sign pushed to the result.
        let neg = (a < 0) != (b < 0);
        let (a, b) = (a.abs(), b.abs());
        let (a, b) = if a < b { (a, b) } else { (b, a) };
        let g = self.gate((1, a, b, 0), |g| {
            vec![
                vec![-g, a, b],
                vec![-g, -a, -b],
                vec![g, -a, b],
                vec![g, a, -b],
            ]
        });
        if neg {
            -g
        } else {
            g
        }
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn mux(&mut self, c: Lit, a: Lit, b: Lit) -> Lit {
        if c == TRUE || a == b {
            return a;
        }
        if c == FALSE {
            return b;
        }
        if let Some(r) = self.mux_then_fold(c, a, b) {
            return r;
        }
        if let Some(r) = self.mux_else_fold(c, a, b) {
            return r;
        }
        self.gate((2, c, a, b), |g| {
            vec![
                vec![-c, -a, g],
                vec![-c, a, -g],
                vec![c, -b, g],
                vec![c, b, -g],
            ]
        })
    }
    // TRLC-LINKS: REQ-TC-102
    /// `mux c a b` with a constant `a` (or `a` equal to `c` up to sign) as `or`/`and`.
    fn mux_then_fold(&mut self, c: Lit, a: Lit, b: Lit) -> Option<Lit> {
        if a == TRUE || c == a {
            return Some(self.or(c, b));
        }
        if a == FALSE || c == -a {
            return Some(self.and(-c, b));
        }
        None
    }
    // TRLC-LINKS: REQ-TC-102
    /// `mux c a b` with a constant `b` (or `b` equal to `c` up to sign) as `or`/`and`.
    fn mux_else_fold(&mut self, c: Lit, a: Lit, b: Lit) -> Option<Lit> {
        if b == TRUE || c == -b {
            return Some(self.or(-c, a));
        }
        if b == FALSE || c == b {
            return Some(self.and(c, a));
        }
        None
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn and_all(&mut self, xs: &[Lit]) -> Lit {
        let mut r = TRUE;
        for &x in xs {
            r = self.and(r, x);
        }
        r
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn or_all(&mut self, xs: &[Lit]) -> Lit {
        let mut r = FALSE;
        for &x in xs {
            r = self.or(r, x);
        }
        r
    }

    // --- words (little-endian bit vectors) ---------------------------------------------

    // TRLC-LINKS: REQ-TC-102
    fn add_c(&mut self, a: &[Lit], b: &[Lit], mut c: Lit) -> (Vec<Lit>, Lit) {
        let mut s = Vec::with_capacity(a.len());
        for (x, y) in a.iter().zip(b) {
            let t = self.xor(*x, *y);
            s.push(self.xor(t, c));
            let g1 = self.and(*x, *y);
            let g2 = self.and(t, c);
            c = self.or(g1, g2);
        }
        (s, c)
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn add(&mut self, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        self.add_c(a, b, FALSE).0
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn sub(&mut self, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let nb: Vec<Lit> = b.iter().map(|x| -x).collect();
        self.add_c(a, &nb, TRUE).0
    }
    // TRLC-LINKS: REQ-TC-102
    /// `a < b` unsigned.
    pub fn ult(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let nb: Vec<Lit> = b.iter().map(|x| -x).collect();
        let (_, carry) = self.add_c(a, &nb, TRUE);
        -carry
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn eqw(&mut self, a: &[Lit], b: &[Lit]) -> Lit {
        let mut r = TRUE;
        for (x, y) in a.iter().zip(b) {
            let d = self.xor(*x, *y);
            r = self.and(r, -d);
        }
        r
    }
    // TRLC-LINKS: REQ-TC-102
    pub fn mul(&mut self, a: &[Lit], b: &[Lit]) -> Vec<Lit> {
        let w = a.len();
        let mut acc = vec![FALSE; w];
        for (i, bi) in b.iter().enumerate() {
            if *bi == FALSE {
                continue;
            }
            let mut row = vec![FALSE; w];
            for j in 0..w - i {
                row[i + j] = self.and(a[j], *bi);
            }
            acc = self.add(&acc, &row);
        }
        acc
    }
    // TRLC-LINKS: REQ-TC-102
    /// Restoring division; `x / 0` is all ones and `x % 0` is `x` (SMT-LIB semantics).
    pub fn udivrem(&mut self, a: &[Lit], b: &[Lit]) -> (Vec<Lit>, Vec<Lit>) {
        let w = a.len();
        let mut r = vec![FALSE; w + 1];
        let mut q = vec![FALSE; w];
        let mut be = b.to_vec();
        be.push(FALSE);
        for i in (0..w).rev() {
            let mut sh = vec![a[i]];
            sh.extend_from_slice(&r[..w]);
            let ge = -self.ult(&sh, &be);
            let t = self.sub(&sh, &be);
            r = sh
                .iter()
                .zip(&t)
                .map(|(x, y)| self.mux(ge, *y, *x))
                .collect();
            q[i] = ge;
        }
        r.truncate(w);
        (q, r)
    }
    // TRLC-LINKS: REQ-TC-102
    /// Shift by a variable amount: `kind` 0 = left, 1 = logical right, 2 = arithmetic right.
    pub fn shift(&mut self, a: &[Lit], b: &[Lit], kind: u8) -> Vec<Lit> {
        let w = a.len();
        let fill = if kind == 2 { a[w - 1] } else { FALSE };
        let mut cur = a.to_vec();
        let mut big = FALSE;
        for (k, bk) in b.iter().enumerate() {
            let d = if k < 32 { 1usize << k } else { usize::MAX };
            if d >= w {
                big = self.or(big, *bk);
                continue;
            }
            let shifted = shift_const(&cur, d, (kind, fill));
            cur = cur
                .iter()
                .zip(&shifted)
                .map(|(x, y)| self.mux(*bk, *y, *x))
                .collect();
        }
        cur.iter().map(|x| self.mux(big, fill, *x)).collect()
    }
}

// TRLC-LINKS: REQ-TC-102
/// Constant folding of `a and b`.
fn and_fold(a: Lit, b: Lit) -> Option<Lit> {
    if a == FALSE || b == FALSE || a == -b {
        return Some(FALSE);
    }
    if a == TRUE {
        return Some(b);
    }
    if b == TRUE || a == b {
        return Some(a);
    }
    None
}

// TRLC-LINKS: REQ-TC-102
/// Constant folding of `a xor b`.
fn xor_fold(a: Lit, b: Lit) -> Option<Lit> {
    if a == FALSE {
        return Some(b);
    }
    if b == FALSE {
        return Some(a);
    }
    if a == TRUE {
        return Some(-b);
    }
    if b == TRUE {
        return Some(-a);
    }
    if a == b {
        return Some(FALSE);
    }
    if a == -b {
        return Some(TRUE);
    }
    None
}

// TRLC-LINKS: REQ-TC-102
/// `cur` shifted by the constant `d` (less than its width): left for `kind` 0, else right
/// with `fill` shifted in.
fn shift_const(cur: &[Lit], d: usize, kind_fill: (u8, Lit)) -> Vec<Lit> {
    let w = cur.len();
    let (kind, fill) = kind_fill;
    if kind == 0 {
        return (0..w)
            .map(|i| if i >= d { cur[i - d] } else { FALSE })
            .collect();
    }
    (0..w)
        .map(|i| if i + d < w { cur[i + d] } else { fill })
        .collect()
}

/// A read of a base memory: (base term, address bits, value bits).
type Read = (T, Vec<Lit>, Vec<Lit>);

#[derive(Debug)]
pub struct Blaster<'c> {
    ctx: &'c Ctx,
    pub cnf: Cnf,
    memo: HashMap<T, Vec<Lit>>,
    sel_memo: HashMap<(T, T), Vec<Lit>>,
    /// Base memory term -> its reads (free memories are keyed by the term itself, function
    /// results by the function name, with the application recorded for congruence).
    reads: HashMap<String, Vec<Read>>,
    apps: HashMap<String, Vec<(T, Vec<Lit>)>>,
    /// Congruence pairs already constrained (by list name and indexes).
    added: std::collections::HashSet<(String, usize, usize)>,
}

impl<'c> Blaster<'c> {
    // TRLC-LINKS: REQ-TC-102
    pub fn new(ctx: &'c Ctx) -> Blaster<'c> {
        Blaster {
            ctx,
            cnf: Cnf::new(),
            memo: HashMap::new(),
            sel_memo: HashMap::new(),
            reads: HashMap::new(),
            apps: HashMap::new(),
            added: Default::default(),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn fresh_word(&mut self, w: u32) -> Vec<Lit> {
        (0..w).map(|_| self.cnf.fresh()).collect()
    }

    // TRLC-LINKS: REQ-TC-102
    /// Premise that two applications of one function have equal arguments, or `None` if a
    /// memory argument differs syntactically (the pair is then left unconstrained).
    fn args_equal(&mut self, x: T, y: T) -> Option<Lit> {
        let (ax, ay) = (self.ctx.args(x).to_vec(), self.ctx.args(y).to_vec());
        let mut ps = Vec::new();
        for (p, q) in ax.iter().zip(&ay) {
            if p == q {
                continue;
            }
            match self.ctx.sort(*p) {
                Sort::Mem => ps.push(self.mem_eq(*p, *q, 0)?),
                Sort::Bool => {
                    let (a, b) = (self.bits(*p)[0], self.bits(*q)[0]);
                    let d = self.cnf.xor(a, b);
                    ps.push(-d);
                }
                Sort::Bv(_) => {
                    let (a, b) = (self.bits(*p), self.bits(*q));
                    ps.push(self.cnf.eqw(&a, &b));
                }
            }
        }
        Some(self.cnf.and_all(&ps))
    }

    // TRLC-LINKS: REQ-TC-102
    /// A sufficient condition for two memory terms to be equal: the same term, two results
    /// of one function with equal arguments, or stores/selections built the same way from
    /// equal parts. `None` when no such condition is known (the pair stays unconstrained).
    fn mem_eq(&mut self, x: T, y: T, depth: u32) -> Option<Lit> {
        if x == y {
            return Some(TRUE);
        }
        if depth > 64 {
            return None;
        }
        match (self.ctx.op(x).clone(), self.ctx.op(y).clone()) {
            (Op::App(f), Op::App(g)) if f == g => self.args_equal(x, y),
            (Op::Store, Op::Store) => {
                let (ax, ay) = (self.ctx.args(x).to_vec(), self.ctx.args(y).to_vec());
                let m = self.mem_eq(ax[0], ay[0], depth + 1)?;
                let (a1, a2) = (self.bits(ax[1]), self.bits(ay[1]));
                let (v1, v2) = (self.bits(ax[2]), self.bits(ay[2]));
                let ea = self.cnf.eqw(&a1, &a2);
                let ev = self.cnf.eqw(&v1, &v2);
                Some(self.cnf.and_all(&[m, ea, ev]))
            }
            (Op::Ite, Op::Ite) => {
                let (ax, ay) = (self.ctx.args(x).to_vec(), self.ctx.args(y).to_vec());
                let (c1, c2) = (self.bits(ax[0])[0], self.bits(ay[0])[0]);
                let dc = self.cnf.xor(c1, c2);
                let m1 = self.mem_eq(ax[1], ay[1], depth + 1)?;
                let m2 = self.mem_eq(ax[2], ay[2], depth + 1)?;
                Some(self.cnf.and_all(&[-dc, m1, m2]))
            }
            (Op::MemConst, Op::MemConst) => {
                let (a, b) = (self.ctx.args(x)[0], self.ctx.args(y)[0]);
                let (va, vb) = (self.bits(a), self.bits(b));
                Some(self.cnf.eqw(&va, &vb))
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn implies_equal(&mut self, prem: Lit, a: &[Lit], b: &[Lit]) {
        for (x, y) in a.iter().zip(b) {
            // prem -> (x == y)
            self.cnf.clauses.push(vec![-prem, -x, *y]);
            self.cnf.clauses.push(vec![-prem, *x, -y]);
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn base_read(&mut self, base: T, addr: &[Lit]) -> Vec<Lit> {
        let key = match self.ctx.op(base) {
            Op::App(f) => format!("app:{}", f),
            _ => format!("mem:{}", base.0),
        };
        // The function's own arguments are needed for congruence.
        for a in self.ctx.args(base).to_vec() {
            if self.ctx.sort(a) != Sort::Mem {
                self.bits(a);
            }
        }
        let v = self.fresh_word(32);
        self.reads
            .entry(key)
            .or_default()
            .push((base, addr.to_vec(), v.clone()));
        v
    }

    // TRLC-LINKS: REQ-TC-102
    /// The model values of the non-memory arguments of `t` (memory arguments are compared by
    /// `mem_eq` when the pair is constrained), then of `extra`.
    fn arg_key(&self, t: T, extra: &[Lit], model: &[bool]) -> Vec<u128> {
        let mut k: Vec<u128> = self
            .ctx
            .args(t)
            .iter()
            .filter(|a| self.ctx.sort(**a) != Sort::Mem)
            .map(|a| value(&self.memo[a], model))
            .collect();
        k.push(value(extra, model));
        k
    }

    // TRLC-LINKS: REQ-TC-102
    /// Lazy Ackermann constraints: for every pair of reads of one base, or applications of
    /// one function, whose arguments are equal under `model` but whose results differ, adds
    /// "equal arguments imply equal results". Returns the number of pairs added; zero means
    /// the model is consistent with congruence.
    pub fn refine(&mut self, model: &[bool]) -> usize {
        // Candidate pairs: same base (or function) and equal non-memory arguments in the
        // model, different results.
        let reads_todo = self.read_candidates(model);
        let apps_todo = self.app_candidates(model);
        let mut n = 0;
        for (name, i, j) in reads_todo {
            n += self.constrain_reads(name, i, j) as usize;
        }
        for (name, i, j) in apps_todo {
            n += self.constrain_apps(name, i, j) as usize;
        }
        n
    }

    // TRLC-LINKS: REQ-TC-102
    /// Pairs of reads of one base with equal addresses (and function arguments) under
    /// `model` but different values, not constrained yet.
    fn read_candidates(&self, model: &[bool]) -> Vec<(String, usize, usize)> {
        let mut todo = Vec::new();
        for (name, list) in &self.reads {
            let mut groups: HashMap<Vec<u128>, Vec<usize>> = HashMap::new();
            for (i, (b, ad, _)) in list.iter().enumerate() {
                groups
                    .entry(self.read_key(*b, ad, model))
                    .or_default()
                    .push(i);
            }
            let differ = |i: usize, j: usize| value(&list[i].2, model) != value(&list[j].2, model);
            for g in groups.values() {
                todo.extend(
                    differing_pairs(g, differ)
                        .into_iter()
                        .filter(|&(i, j)| !self.added.contains(&(name.clone(), i, j)))
                        .map(|(i, j)| (name.clone(), i, j)),
                );
            }
        }
        todo
    }

    // TRLC-LINKS: REQ-TC-102
    /// The grouping key of a read of `b` at address `ad`.
    fn read_key(&self, b: T, ad: &[Lit], model: &[bool]) -> Vec<u128> {
        if matches!(self.ctx.op(b), Op::App(_)) {
            self.arg_key(b, ad, model)
        } else {
            vec![value(ad, model)]
        }
    }

    // TRLC-LINKS: REQ-TC-102
    /// Pairs of applications of one function with equal arguments under `model` but
    /// different results, not constrained yet.
    fn app_candidates(&self, model: &[bool]) -> Vec<(String, usize, usize)> {
        let mut todo = Vec::new();
        for (name, list) in &self.apps {
            let mut groups: HashMap<Vec<u128>, Vec<usize>> = HashMap::new();
            for (i, (t, _)) in list.iter().enumerate() {
                groups
                    .entry(self.arg_key(*t, &[], model))
                    .or_default()
                    .push(i);
            }
            let differ = |i: usize, j: usize| value(&list[i].1, model) != value(&list[j].1, model);
            for g in groups.values() {
                todo.extend(
                    differing_pairs(g, differ)
                        .into_iter()
                        .filter(|&(i, j)| !self.added.contains(&(format!("fn:{}", name), i, j)))
                        .map(|(i, j)| (name.clone(), i, j)),
                );
            }
        }
        todo
    }

    // TRLC-LINKS: REQ-TC-102
    /// Adds "equal bases (or arguments) and addresses imply equal values" for reads `i`, `j`.
    fn constrain_reads(&mut self, name: String, i: usize, j: usize) -> bool {
        self.added.insert((name.clone(), i, j));
        let (b, ad, v) = self.reads[&name][i].clone();
        let (pb, pa, pv) = self.reads[&name][j].clone();
        let prem = if b == pb {
            Some(TRUE)
        } else {
            self.args_equal(pb, b)
        };
        let Some(p) = prem else {
            return false;
        };
        let ae = self.cnf.eqw(&ad, &pa);
        let p = self.cnf.and(p, ae);
        self.implies_equal(p, &v, &pv);
        true
    }

    // TRLC-LINKS: REQ-TC-102
    /// Adds "equal arguments imply equal results" for applications `i`, `j`.
    fn constrain_apps(&mut self, name: String, i: usize, j: usize) -> bool {
        self.added.insert((format!("fn:{}", name), i, j));
        let (t, r) = self.apps[&name][i].clone();
        let (pt, pr) = self.apps[&name][j].clone();
        let Some(p) = self.args_equal(pt, t) else {
            return false;
        };
        self.implies_equal(p, &r, &pr);
        true
    }

    // TRLC-LINKS: REQ-TC-102
    fn select(&mut self, m: T, a: T) -> Vec<Lit> {
        if let Some(v) = self.sel_memo.get(&(m, a)) {
            return v.clone();
        }
        let ab = self.bits(a);
        // Walk store chains iteratively; build the mux chain from the bottom up.
        let mut chain: Vec<(Lit, Vec<Lit>)> = Vec::new();
        let mut cur = m;
        let bottom = loop {
            if let Some(v) = self.sel_memo.get(&(cur, a)) {
                break v.clone();
            }
            match self.select_walk(cur, (a, &ab), &mut chain) {
                Walk::Next(inner) => cur = inner,
                Walk::Bottom(v) => break v,
            }
        };
        let mut r = bottom;
        for (e, v) in chain.into_iter().rev() {
            r = v
                .iter()
                .zip(&r)
                .map(|(x, y)| self.cnf.mux(e, *x, *y))
                .collect();
        }
        self.sel_memo.insert((m, a), r.clone());
        r
    }

    // TRLC-LINKS: REQ-TC-102
    /// One step of reading address `addr` (term and bits) of memory `cur`: a store adds its
    /// (address equal, value) pair to `chain` and continues below it.
    fn select_walk(&mut self, cur: T, addr: (T, &[Lit]), chain: &mut Vec<(Lit, Vec<Lit>)>) -> Walk {
        let (a, ab) = addr;
        let args = self.ctx.args(cur);
        match self.ctx.op(cur).clone() {
            Op::Store => {
                let (inner, sa, sv) = (args[0], args[1], args[2]);
                // A store the term layer proves elsewhere (e.g. a frame slot against a
                // global; the range facts are asserted with every query) needs no compare.
                if self.ctx.distinct(sa, a) == Some(true) {
                    return Walk::Next(inner);
                }
                let sab = self.bits(sa);
                let e = self.cnf.eqw(ab, &sab);
                let svb = self.bits(sv);
                chain.push((e, svb));
                Walk::Next(inner)
            }
            Op::Ite => Walk::Bottom(self.select_ite(cur, a)),
            Op::MemConst => Walk::Bottom(self.bits(args[0])),
            Op::Var(_) | Op::App(_) => {
                let r = self.base_read(cur, ab);
                self.sel_memo.insert((cur, a), r.clone());
                Walk::Bottom(r)
            }
            o => panic!("select from {:?}", o),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    /// Reading address `a` of the memory `ite` term `cur`.
    fn select_ite(&mut self, cur: T, a: T) -> Vec<Lit> {
        let args = self.ctx.args(cur);
        let (c, x, y) = (args[0], args[1], args[2]);
        let cb = self.bits(c)[0];
        let sx = self.select(x, a);
        let sy = self.select(y, a);
        let r: Vec<Lit> = sx
            .iter()
            .zip(&sy)
            .map(|(p, q)| self.cnf.mux(cb, *p, *q))
            .collect();
        self.sel_memo.insert((cur, a), r.clone());
        r
    }

    // TRLC-LINKS: REQ-TC-102
    /// The literals of a Boolean (one) or bit-vector (little-endian) term.
    pub fn bits(&mut self, t: T) -> Vec<Lit> {
        if let Some(v) = self.memo.get(&t) {
            return v.clone();
        }
        // Operands first, iteratively, to keep the recursion shallow on long chains.
        let mut stack = vec![t];
        while let Some(&x) = stack.last() {
            if self.memo.contains_key(&x) {
                stack.pop();
                continue;
            }
            let pending: Vec<T> = self
                .ctx
                .args(x)
                .iter()
                .copied()
                .filter(|a| self.ctx.sort(*a) != Sort::Mem && !self.memo.contains_key(a))
                .collect();
            if pending.is_empty() {
                stack.pop();
                let v = self.blast_node(x);
                self.memo.insert(x, v);
            } else {
                stack.extend(pending);
            }
        }
        self.memo[&t].clone()
    }

    // TRLC-LINKS: REQ-TC-102
    /// The literals of operand `k` of `t` (already blasted).
    fn arg(&self, t: T, k: usize) -> Vec<Lit> {
        self.memo[&self.ctx.args(t)[k]].clone()
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_node(&mut self, t: T) -> Vec<Lit> {
        match self.ctx.op(t) {
            Op::Const(_) | Op::Var(_) | Op::App(_) => self.blast_leaf(t),
            Op::Not | Op::And | Op::Or | Op::Eq | Op::Ite => self.blast_logic(t),
            Op::Add | Op::Sub | Op::Mul | Op::Neg => self.blast_arith(t),
            Op::BNot | Op::BAnd | Op::BOr | Op::BXor => self.blast_bitwise(t),
            Op::Shl | Op::Lshr | Op::Ashr | Op::Udiv | Op::Urem => self.blast_shift_div(t),
            Op::Ult | Op::Ule | Op::Slt | Op::Sle => self.blast_cmp(t),
            _ => self.blast_structural(t),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_leaf(&mut self, t: T) -> Vec<Lit> {
        let sort = self.ctx.sort(t);
        match self.ctx.op(t).clone() {
            Op::Const(v) => const_bits(v, sort),
            Op::App(f) => {
                let r = self.fresh_word(lit_width(sort));
                self.apps.entry(f).or_default().push((t, r.clone()));
                r
            }
            _ => self.fresh_word(lit_width(sort)),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_logic(&mut self, t: T) -> Vec<Lit> {
        let n = self.ctx.args(t).len();
        match self.ctx.op(t) {
            Op::Not => vec![-self.arg(t, 0)[0]],
            Op::And => {
                let xs: Vec<Lit> = (0..n).map(|k| self.arg(t, k)[0]).collect();
                vec![self.cnf.and_all(&xs)]
            }
            Op::Or => {
                let xs: Vec<Lit> = (0..n).map(|k| self.arg(t, k)[0]).collect();
                vec![self.cnf.or_all(&xs)]
            }
            Op::Eq => {
                let (x, y) = (self.arg(t, 0), self.arg(t, 1));
                vec![self.cnf.eqw(&x, &y)]
            }
            _ => self.blast_ite(t),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_ite(&mut self, t: T) -> Vec<Lit> {
        let cb = self.arg(t, 0)[0];
        if self.ctx.sort(self.ctx.args(t)[1]) == Sort::Mem {
            unreachable!("memory ite is only read through select")
        }
        let (x, y) = (self.arg(t, 1), self.arg(t, 2));
        x.iter()
            .zip(&y)
            .map(|(p, q)| self.cnf.mux(cb, *p, *q))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_arith(&mut self, t: T) -> Vec<Lit> {
        let x = self.arg(t, 0);
        match self.ctx.op(t) {
            Op::Add => self.cnf.add(&x, &self.arg(t, 1)),
            Op::Sub => self.cnf.sub(&x, &self.arg(t, 1)),
            Op::Mul => {
                let y = self.arg(t, 1);
                // The operand with more constant bits drives the rows.
                let kx = x.iter().filter(|l| l.abs() == 1).count();
                let ky = y.iter().filter(|l| l.abs() == 1).count();
                if kx > ky {
                    self.cnf.mul(&y, &x)
                } else {
                    self.cnf.mul(&x, &y)
                }
            }
            _ => {
                let z = vec![FALSE; x.len()];
                self.cnf.sub(&z, &x)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_bitwise(&mut self, t: T) -> Vec<Lit> {
        let x = self.arg(t, 0);
        let gate: fn(&mut Cnf, Lit, Lit) -> Lit = match self.ctx.op(t) {
            Op::BNot => return x.iter().map(|l| -l).collect(),
            Op::BAnd => Cnf::and,
            Op::BOr => Cnf::or,
            _ => Cnf::xor,
        };
        let y = self.arg(t, 1);
        x.iter()
            .zip(&y)
            .map(|(p, q)| gate(&mut self.cnf, *p, *q))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_shift_div(&mut self, t: T) -> Vec<Lit> {
        let (x, y) = (self.arg(t, 0), self.arg(t, 1));
        let kind = match self.ctx.op(t) {
            Op::Shl => 0,
            Op::Lshr => 1,
            Op::Ashr => 2,
            _ => return self.blast_div(t, (x, y)),
        };
        self.cnf.shift(&x, &y, kind)
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_div(&mut self, t: T, xy: (Vec<Lit>, Vec<Lit>)) -> Vec<Lit> {
        let (q, r) = self.cnf.udivrem(&xy.0, &xy.1);
        if matches!(self.ctx.op(t), Op::Udiv) {
            q
        } else {
            r
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_cmp(&mut self, t: T) -> Vec<Lit> {
        let (mut x, mut y) = (self.arg(t, 0), self.arg(t, 1));
        let signed = matches!(self.ctx.op(t), Op::Slt | Op::Sle);
        if signed {
            let n = x.len() - 1;
            x[n] = -x[n];
            y[n] = -y[n];
        }
        let strict = matches!(self.ctx.op(t), Op::Ult | Op::Slt);
        if strict {
            vec![self.cnf.ult(&x, &y)]
        } else {
            vec![-self.cnf.ult(&y, &x)]
        }
    }

    // TRLC-LINKS: REQ-TC-102
    fn blast_structural(&mut self, t: T) -> Vec<Lit> {
        match self.ctx.op(t).clone() {
            Op::Extract(hi, lo) => self.arg(t, 0)[lo as usize..=hi as usize].to_vec(),
            Op::Concat => {
                let mut v = self.arg(t, 1);
                v.extend(self.arg(t, 0));
                v
            }
            Op::Zext(n) => {
                let mut v = self.arg(t, 0);
                v.extend(std::iter::repeat_n(FALSE, n as usize));
                v
            }
            Op::Sext(n) => {
                let mut v = self.arg(t, 0);
                let s = *v.last().unwrap();
                v.extend(std::iter::repeat_n(s, n as usize));
                v
            }
            Op::Select => {
                let a = self.ctx.args(t);
                self.select(a[0], a[1])
            }
            _ => unreachable!("memory terms are only read"),
        }
    }

    // TRLC-LINKS: REQ-TC-102
    /// DIMACS text for the clauses plus unit clauses for `assume`.
    pub fn dimacs(&self, assume: &[Lit]) -> String {
        use std::fmt::Write;
        let mut s = String::with_capacity(self.cnf.clauses.len() * 12);
        let _ = writeln!(
            s,
            "p cnf {} {}",
            self.cnf.nvars,
            self.cnf.clauses.len() + assume.len()
        );
        for cl in &self.cnf.clauses {
            for l in cl {
                let _ = write!(s, "{} ", l);
            }
            s.push_str("0\n");
        }
        for l in assume {
            let _ = writeln!(s, "{} 0", l);
        }
        s
    }
}

/// The result of one step of [`Blaster::select`].
enum Walk {
    /// Continue below a store.
    Next(T),
    /// The value read at the bottom of the chain.
    Bottom(Vec<Lit>),
}

// TRLC-LINKS: REQ-TC-102
/// The pairs `(i, j)` of `g` (in order, `i` before `j`) for which `differ` holds.
fn differing_pairs(g: &[usize], differ: impl Fn(usize, usize) -> bool) -> Vec<(usize, usize)> {
    g.iter()
        .enumerate()
        .flat_map(|(x, &i)| g[x + 1..].iter().map(move |&j| (i, j)))
        .filter(|&(i, j)| differ(i, j))
        .collect()
}

// TRLC-LINKS: REQ-TC-102
/// The literal width of a Boolean or bit-vector sort.
fn lit_width(sort: Sort) -> u32 {
    match sort {
        Sort::Bool => 1,
        Sort::Bv(w) => w,
        Sort::Mem => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-102
/// The constant literals of the value `v`.
fn const_bits(v: u128, sort: Sort) -> Vec<Lit> {
    match sort {
        Sort::Bool => vec![if v != 0 { TRUE } else { FALSE }],
        Sort::Bv(w) => (0..w)
            .map(|i| if (v >> i) & 1 == 1 { TRUE } else { FALSE })
            .collect(),
        Sort::Mem => unreachable!(),
    }
}

// TRLC-LINKS: REQ-TC-102
/// Value of literal-encoded bits under a SAT assignment (`model[v]` = variable v true).
pub fn value(bits: &[Lit], model: &[bool]) -> u128 {
    let mut v = 0u128;
    for (i, l) in bits.iter().enumerate() {
        let b = model
            .get(l.unsigned_abs() as usize)
            .copied()
            .unwrap_or(false);
        if b == (*l > 0) {
            v |= 1 << i;
        }
    }
    v
}
