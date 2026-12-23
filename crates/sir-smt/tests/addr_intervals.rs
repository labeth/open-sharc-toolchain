// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Address intervals of the term layer (`Ctx::range`, `Ctx::addr_form`, `Ctx::distinct`):
//! "distinct" must mean "different for every assignment". Random terms of every recognised
//! shape are evaluated on random assignments, and every range rule is proved by both
//! solvers.

use repo_policy::needs::{have, SOLVERS};
use sir_smt::term::Op;
use sir_smt::{solver, Ctx, Sort, T};
use std::collections::HashMap;

/// A small deterministic generator (xorshift).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as u32
    }
    /// A value biased towards boundaries.
    fn word(&mut self) -> u32 {
        match self.next() % 6 {
            0 => 0,
            1 => u32::MAX - self.next() % 8,
            2 => self.next() % 16,
            3 => 0x8000_0000u32.wrapping_add(self.next() % 8).wrapping_sub(4),
            _ => self.next(),
        }
    }
}

/// The value of a term of the shapes built here.
fn eval(c: &Ctx, t: T, env: &HashMap<String, u32>) -> u32 {
    let a: Vec<u32> = c.args(t).iter().map(|x| eval(c, *x, env)).collect();
    match c.op(t) {
        Op::Const(v) => *v as u32,
        Op::Var(n) => env[n],
        Op::Ite => [a[2], a[1]][(a[0] != 0) as usize],
        Op::Zext(_) => a[0],
        Op::Extract(h, l) => (a[0] >> l) & (u32::MAX >> (31 - (h - l))),
        o => binary(o, a[0], a[1]),
    }
}

/// The binary operations of the shapes built here on 32-bit values (SMT-LIB semantics).
type Bin = fn(u32, u32) -> u32;
const BINARY: [(Op, Bin); 8] = [
    (Op::Add, u32::wrapping_add),
    (Op::Sub, u32::wrapping_sub),
    (Op::Mul, u32::wrapping_mul),
    (Op::BAnd, |x, y| x & y),
    (Op::Urem, |x, y| x.checked_rem(y).unwrap_or(x)),
    (Op::Lshr, |x, y| x.checked_shr(y).unwrap_or(0)),
    (Op::Shl, |x, y| x.checked_shl(y).unwrap_or(0)),
    (Op::Ult, |x, y| (x < y) as u32),
];

/// A binary operation of the shapes built here on 32-bit values.
fn binary(o: &Op, x: u32, y: u32) -> u32 {
    match BINARY.iter().find(|b| b.0 == *o) {
        Some(b) => (b.1)(x, y),
        None => panic!("no evaluation of {:?}", o),
    }
}

/// The declared range of the variable `fp` (a frame pointer).
const FP: (u32, u32) = (0xE_5000, 0xE_8000);

/// The variables every random term draws from.
const VARS: [&str; 3] = ["x", "y", "z"];

/// A term constructor of two operands.
type Build = fn(&mut Ctx, T, T) -> T;

/// A random 32-bit index term of the recognised shapes (or an unbounded one).
fn index(c: &mut Ctx, r: &mut Rng, depth: u32) -> T {
    let v = c.var(VARS[(r.next() % 3) as usize], Sort::Bv(32));
    if depth == 0 {
        return v;
    }
    let inner = index(c, r, depth - 1);
    let k = c.bv(r.word() as u128, 32);
    let small = c.bv((r.next() % 40) as u128, 32);
    // Masks and remainders by a random word, shifts and products by a small amount.
    let ops: [(Build, T); 6] = [
        (Ctx::band, k),
        (Ctx::urem, k),
        (Ctx::add, k),
        (Ctx::lshr, small),
        (Ctx::mul, small),
        (Ctx::shl, small),
    ];
    let pick = (r.next() % 9) as usize;
    if let Some((f, y)) = ops.get(pick) {
        return f(c, inner, *y);
    }
    match pick {
        6 => truncated(c, r, inner),
        7 => {
            let other = index(c, r, depth - 1);
            let cond = c.ult(v, k);
            c.ite(cond, inner, other)
        }
        _ => v,
    }
}

/// `x` truncated to a random width and zero-extended back to 32 bits.
fn truncated(c: &mut Ctx, r: &mut Rng, x: T) -> T {
    let n = (r.next() % 31) + 1;
    let e = c.extract(31 - n, 0, x);
    c.zext(e, n)
}

/// A random address: a base (a variable, or none) plus constants and indices.
fn address(c: &mut Ctx, r: &mut Rng) -> T {
    let mut a = match r.next() % 4 {
        0 => c.bv(r.word() as u128, 32),
        1 => c.ranged_var("fp", FP.0, FP.1),
        _ => c.var("base", Sort::Bv(32)),
    };
    for _ in 0..(r.next() % 3 + 1) {
        let part = if r.next().is_multiple_of(2) {
            c.bv(r.word() as u128, 32)
        } else {
            index(c, r, 2)
        };
        a = if r.next().is_multiple_of(2) {
            c.add(a, part)
        } else {
            c.add(part, a)
        };
    }
    a
}

fn assignment(r: &mut Rng) -> HashMap<String, u32> {
    let mut env: HashMap<String, u32> = VARS
        .iter()
        .chain(&["base"])
        .map(|n| (n.to_string(), r.word()))
        .collect();
    let fp = match r.next() % 3 {
        0 => FP.0,
        1 => FP.1,
        _ => FP.0 + r.next() % (FP.1 - FP.0),
    };
    env.insert("fp".into(), fp);
    env
}

// TRLC-LINKS: REQ-TC-103
/// Ranges and address forms hold for every evaluated assignment, and `distinct` never
/// separates two addresses that evaluate equal (nor equates two that differ).
#[test]
fn intervals_are_sound_on_random_terms() {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let mut separated = 0;
    for _ in 0..3000 {
        let mut c = Ctx::new();
        let a = address(&mut c, &mut r);
        let b = address(&mut c, &mut r);
        let d = c.distinct(a, b);
        separated += (d == Some(true)) as u32;
        for _ in 0..40 {
            let env = assignment(&mut r);
            pair_holds(&c, (a, b, d), &env);
        }
    }
    assert!(separated > 100, "only {} pairs separated", separated);
}

/// `distinct`'s answer `d` for `a`, `b` agrees with their values, and both forms hold.
fn pair_holds(c: &Ctx, abd: (T, T, Option<bool>), env: &HashMap<String, u32>) {
    let (a, b, d) = abd;
    let (va, vb) = (eval(c, a, env), eval(c, b, env));
    assert!(d != Some(true) || va != vb, "{:?} {:?} {:?}", d, va, env);
    assert!(d != Some(false) || va == vb);
    form_holds(c, a, env);
    form_holds(c, b, env);
}

/// The term's value lies in its range and in its address form's arc.
fn form_holds(c: &Ctx, t: T, env: &HashMap<String, u32>) {
    let v = eval(c, t, env);
    if let Some((lo, hi)) = c.range(t) {
        assert!(lo <= v && v <= hi, "range {:?} of {}", (lo, hi), v);
    }
    let f = c.addr_form(t);
    let base = f.base.map_or(0, |b| eval(c, b, env));
    let r = v.wrapping_sub(base).wrapping_sub(f.off);
    assert!(r <= f.span, "form {:?}: residue {}", f, r);
}

// TRLC-LINKS: REQ-TC-103
/// The Faust delay-line shape: a field read skips the store into the ring.
#[test]
fn field_reads_skip_ring_stores() {
    let mut c = Ctx::new();
    let dsp = c.var("dsp", Sort::Bv(32));
    let iota = c.var("iota", Sort::Bv(32));
    let m = c.var("m", Sort::Mem);
    let k = |c: &mut Ctx, v: u32| c.bv(v as u128, 32);
    let (five, mask) = (k(&mut c, 5), k(&mut c, 4095));
    let ring = c.add(dsp, five);
    let idx = c.band(iota, mask);
    let slot = c.add(ring, idx);
    let v = c.var("v", Sort::Bv(32));
    let st = c.store(m, slot, v);
    for field in [1u32, 4, 4101, 0] {
        let off = k(&mut c, field);
        let a = c.add(dsp, off);
        let rd = c.select(st, a);
        assert_eq!(
            c.args(rd)[0],
            m,
            "dsp+{} reads through the ring store",
            field
        );
    }
    // Inside the ring: not skipped.
    let inside = k(&mut c, 4100);
    let a = c.add(dsp, inside);
    let rd = c.select(st, a);
    assert_eq!(c.args(rd)[0], st);
    // A second ring index (delay read) is not separated from the store.
    let thousand = k(&mut c, 1000);
    let back = c.sub(iota, thousand);
    let idx2 = c.band(back, mask);
    let a2 = c.add(ring, idx2);
    assert_eq!(c.distinct(slot, a2), None);
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-102
/// Every range rule proved by both solvers: no value of the shape leaves its range.
#[test]
fn range_rules_proved_by_both_solvers() {
    if !have(solver::available(), SOLVERS) {
        return;
    }
    let mut c = Ctx::new();
    let x = c.var("x", Sort::Bv(32));
    let y = c.var("y", Sort::Bv(32));
    let k = |c: &mut Ctx, v: u32| c.bv(v as u128, 32);
    let (m, n, s, a, l) = (
        k(&mut c, 4095),
        k(&mut c, 1000),
        k(&mut c, 7),
        k(&mut c, 12),
        k(&mut c, 3),
    );
    let and = c.band(x, m);
    let rem = c.urem(x, n);
    let shr = c.lshr(x, s);
    let lo8 = c.extract(7, 0, x);
    let zx = c.zext(lo8, 24);
    let cond = c.ult(x, y);
    let ite = c.ite(cond, and, rem);
    let plus = c.add(and, a);
    let times = c.mul(and, l);
    let shl = c.shl(rem, l);
    for t in [and, rem, shr, zx, ite, plus, times, shl] {
        let (lo, hi) = c.range(t).expect("a range");
        let (lo, hi) = (k(&mut c, lo), k(&mut c, hi));
        let below = c.ult(t, lo);
        let above = c.ult(hi, t);
        let out = c.or2(below, above);
        let q = [out];
        let ans = solver::check(&c, solver::Query::new(&q, &[], 20_000));
        assert!(
            matches!(ans, solver::Answer::Unsat),
            "{:?}: {:?}",
            c.op(t),
            ans
        );
    }
}

// TRLC-LINKS: REQ-TC-103
/// A read below an undecided store ignores the stores it provably misses: two memories
/// that differ only in a promoted word give one read term (and the random check above
/// covers the address rule it relies on).
#[test]
fn reads_ignore_missed_stores_below_undecided_ones() {
    let mut c = Ctx::new();
    let dsp = c.var("dsp", Sort::Bv(32));
    let p = c.var("p", Sort::Bv(32));
    let m = c.var("m", Sort::Mem);
    let (one, v, w) = (
        c.bv(1, 32),
        c.var("v", Sort::Bv(32)),
        c.var("w", Sort::Bv(32)),
    );
    let home = c.add(dsp, one);
    let before = c.store(m, home, w);
    let before = c.store(before, p, v);
    let after = c.store(m, p, v);
    let seven = c.bv(7, 32);
    let field = c.add(dsp, seven);
    let rb = c.select(before, field);
    let ra = c.select(after, field);
    assert_eq!(rb, ra);
    // The home itself still reads the promoted value through the undecided store.
    let rh = c.select(before, home);
    assert_ne!(rh, w);
    assert_eq!(c.op(rh), &Op::Select);
}
