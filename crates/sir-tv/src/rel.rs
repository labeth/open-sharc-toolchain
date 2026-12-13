// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Candidate relations of the inductive proof ([`crate::induct`]) at a loop header, beyond
//! "a value before equals a value after":
//!
//! * [`Home`]: a memory word of the function before the pass that the function after it
//!   keeps in a register (scalar promotion, `mem2reg` of a slot). The relation is "the
//!   before side's memory is the after side's memory with every home word overwritten by
//!   its register" (Crellvm's register-memory invariant): the before side is seeded with
//!   the stores, and at every cut point reached each home must hold its register while
//!   every other word of the two memories must be equal.
//! * [`Fact`]: a predicate on the before side's state: the condition under which the
//!   function entry reaches the header (the run-time test of a versioned loop; a fact over
//!   the arguments and the initial memories, which never change), a pointer advancing
//!   with a counter (`p - p0 = (i - i0) * k`), and a value staying on one side of its
//!   entry value. `p0`, `i0` are the values of the first entry (terms over the arguments
//!   and initial memories, which a run keeps unchanged as ghost inputs).
//!
//! Candidates come from pass witnesses ([`sir::witness`]) or are guessed; none is trusted:
//! each is assumed at its header only together with the obligation that every segment
//! reaching the header re-establishes it, and a candidate that fails is dropped.

use crate::encode::CutState;
use sir::{Function, Opcode, Space, Type, Value};
use sir_smt::term::AddrForm as Form;
use sir_smt::{sem, Ctx, T};
use std::collections::{BTreeMap, BTreeSet};

/// The memory a home word lives in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemKind {
    Dm,
    Pm,
    /// The local memory of non-escaping slots.
    Loc,
}

/// A home word: the before side's memory at `addr` (a value of the before side) holds the
/// after side's value `reg` (a header parameter or a value defined before the loop) of
/// type `ty`. Without `reg` (only for local slots the after side no longer has) the word
/// is unconstrained and not compared. A `kept` home (a word the loop only reads, kept in a
/// value defined before the loop) stays in the after side's memory too: the memories are
/// equal there as well.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Home {
    pub addr: Value,
    pub reg: Option<Value>,
    pub ty: Type,
    pub mem: MemKind,
    pub kept: bool,
}

/// A predicate on the before side's state at a header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fact {
    /// The function entry reached the header.
    Guard,
    /// `p - p0 == (i - i0) * k` (32-bit).
    Affine { p: Value, i: Value, k: i64 },
    /// `v0 <= v` (`up`) or `v <= v0`, signed or unsigned.
    Bound { v: Value, signed: bool, up: bool },
}

/// A candidate invariant at a header.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rel {
    /// A before value equals an after value (both sides share one variable).
    Eq(Value, Value),
    Home(Home),
    Fact(Fact),
}

/// The before side's first entry into a header from the function entry: the condition and
/// the state.
#[derive(Clone, Copy, Debug)]
pub struct EntryAt<'e> {
    pub reach: T,
    pub env: &'e BTreeMap<Value, T>,
}

impl MemKind {
    // TRLC-LINKS: REQ-TC-107
    /// The memory of an address value of `f` (`local`: its non-escaping slots).
    pub fn of(f: &Function, addr: Value, local: &[Value]) -> Option<MemKind> {
        if local.contains(&addr) {
            return Some(MemKind::Loc);
        }
        match f.ty(addr) {
            Type::Ptr(Space::Dm) => Some(MemKind::Dm),
            Type::Ptr(Space::Pm) => Some(MemKind::Pm),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-107
    /// This memory of a cut state.
    pub fn get(self, st: &CutState) -> T {
        match self {
            MemKind::Dm => st.dm,
            MemKind::Pm => st.pm,
            MemKind::Loc => st.loc,
        }
    }

    // TRLC-LINKS: REQ-TC-107
    fn get_mut(self, st: &mut CutState) -> &mut T {
        match self {
            MemKind::Dm => &mut st.dm,
            MemKind::Pm => &mut st.pm,
            MemKind::Loc => &mut st.loc,
        }
    }
}

// TRLC-LINKS: REQ-TC-107
/// The word addresses of a home whose address term is `a`.
fn word_addrs(c: &mut Ctx, ty: Type, a: T) -> Vec<T> {
    (0..ty.words())
        .map(|k| {
            let kk = c.bv(k as u128, 32);
            c.add(a, kk)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-107
/// The (address, word) pairs of a home: its address in the before env `eb`, its register
/// in the after env `ea` (fresh words for a home without one).
fn home_words(
    c: &mut Ctx,
    h: &Home,
    envs: (&BTreeMap<Value, T>, &BTreeMap<Value, T>),
) -> Option<Vec<(T, T)>> {
    let a = *envs.0.get(&h.addr)?;
    let ws = match h.reg {
        Some(q) => sem::to_words(c, h.ty, *envs.1.get(&q)?),
        None => (0..h.ty.words())
            .map(|_| c.fresh(&format!("home{}", h.addr.0), sir_smt::Sort::Bv(32)))
            .collect(),
    };
    Some(word_addrs(c, h.ty, a).into_iter().zip(ws).collect())
}

// TRLC-LINKS: REQ-TC-107
/// Seeds the before state `stb` with the homes: each home word overwritten by its register
/// of the after state `sta`. Returns the homes it cannot seed (address or register not
/// defined at the header): assuming the memories equal there instead would not follow
/// from the relation, so they must be dropped.
pub fn seed_homes(c: &mut Ctx, homes: &[Home], sts: (&mut CutState, &CutState)) -> Vec<Home> {
    let (stb, sta) = sts;
    let mut missing = Vec::new();
    for h in homes {
        let Some(ws) = home_words(c, h, (&stb.env, &sta.env)) else {
            missing.push(*h);
            continue;
        };
        let m = h.mem.get_mut(stb);
        for (a, w) in ws {
            *m = c.store(*m, a, w);
        }
    }
    missing
}

// TRLC-LINKS: REQ-TC-107
/// "The home does not hold its register" in the exit states `xb`, `xa` (never for a home
/// without one).
pub fn home_broken(c: &mut Ctx, h: &Home, xs: (&CutState, &CutState)) -> T {
    let m = h.mem.get(xs.0);
    broken_in(c, h, (xs.0, xs.1, m))
}

// TRLC-LINKS: REQ-TC-107
/// "The after side's memory does not hold a `kept` home's register" in the states `xb`,
/// `xa` (false for other homes: their word is not in the after side's memory).
pub fn kept_broken(c: &mut Ctx, h: &Home, xs: (&CutState, &CutState)) -> T {
    if !h.kept {
        return c.ff();
    }
    let m = h.mem.get(xs.1);
    broken_in(c, h, (xs.0, xs.1, m))
}

// TRLC-LINKS: REQ-TC-107
/// "Memory `m` does not hold the home's register at its address" (address from `xb`,
/// register from `xa`).
fn broken_in(c: &mut Ctx, h: &Home, at: (&CutState, &CutState, T)) -> T {
    let (xb, xa, m) = at;
    if h.reg.is_none() {
        return c.ff();
    }
    let Some(ws) = home_words(c, h, (&xb.env, &xa.env)) else {
        return c.tt();
    };
    let d: Vec<T> = ws
        .iter()
        .map(|(a, w)| {
            let r = c.select(m, *a);
            c.ne(r, *w)
        })
        .collect();
    c.or(&d)
}

// TRLC-LINKS: REQ-TC-107
/// The word addresses of the homes in memory `kind` (with `kept` ones unless `kept` is
/// false: those the memories need not agree on), in the before env `eb`.
pub fn home_addrs(c: &mut Ctx, at: (&[Home], MemKind, bool), eb: &BTreeMap<Value, T>) -> Vec<T> {
    let (homes, kind, kept) = at;
    let mut v = Vec::new();
    for h in homes.iter().filter(|h| h.mem == kind && (kept || !h.kept)) {
        if let Some(a) = eb.get(&h.addr) {
            v.extend(word_addrs(c, h.ty, *a));
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-107
/// For an address `a` and home word addresses `words`: "`a` may hit one of the words the
/// term layer cannot tell it from" (inside their arc when they share a base, which the
/// claim then covers in one compare) and "`a` differs from each of them"; `None` when it
/// certainly misses all.
pub fn misses_homes(c: &mut Ctx, a: T, words: &[T]) -> Option<(T, T)> {
    let open: Vec<T> = words
        .iter()
        .copied()
        .filter(|h| {
            let e = c.eq(a, *h);
            c.konst(e).is_none()
        })
        .collect();
    if open.is_empty() {
        return None;
    }
    let nes: Vec<T> = open.iter().map(|h| c.ne(a, *h)).collect();
    let ne = c.and(&nes);
    let hit = match shared_arc(c, &open) {
        Some((base, lo, span)) => {
            let k = c.bv(lo as u128, 32);
            let start = c.add(base, k);
            let d = c.sub(a, start);
            let s = c.bv(span as u128, 32);
            c.ule(d, s)
        }
        None => c.not(ne),
    };
    Some((hit, ne))
}

// TRLC-LINKS: REQ-TC-107
/// The common base, lowest offset and span of addresses `base + constant`, if they all
/// have that form with one base and span less than 2^16 words.
fn shared_arc(c: &Ctx, ws: &[T]) -> Option<(T, u32, u32)> {
    let fs: Vec<Form> = ws.iter().map(|w| c.addr_form(*w)).collect();
    let base = fs[0].base?;
    if fs.iter().any(|f| f.base != Some(base) || f.span != 0) {
        return None;
    }
    let lo = fs.iter().map(|f| f.off).min()?;
    let span = fs.iter().map(|f| f.off.wrapping_sub(lo)).max()?;
    (span < 1 << 16).then_some((base, lo, span))
}

// TRLC-LINKS: REQ-TC-107
/// The term of a fact in the before env `env`, given the header's first entry; `None` when
/// a value is missing or not 32 bits wide.
pub fn fact_term(c: &mut Ctx, f: &Fact, at: (&BTreeMap<Value, T>, EntryAt)) -> Option<T> {
    let (env, ent) = at;
    let w32 = |c: &Ctx, t: T| (c.width(t) == 32).then_some(t);
    let now_then = |c: &Ctx, v: &Value| -> Option<(T, T)> {
        Some((w32(c, *env.get(v)?)?, w32(c, *ent.env.get(v)?)?))
    };
    match *f {
        Fact::Guard => Some(ent.reach),
        Fact::Affine { p, i, k } => {
            let ((p, p0), (i, i0)) = (now_then(c, &p)?, now_then(c, &i)?);
            let dp = c.sub(p, p0);
            let di = c.sub(i, i0);
            let kk = c.bv(k as u32 as u128, 32);
            let m = c.mul(di, kk);
            Some(c.eq(dp, m))
        }
        Fact::Bound { v, signed, up } => {
            let (x, x0) = now_then(c, &v)?;
            let (lo, hi) = if up { (x0, x) } else { (x, x0) };
            Some(if signed { c.sle(lo, hi) } else { c.ule(lo, hi) })
        }
    }
}

// TRLC-LINKS: REQ-TC-107
/// The facts to try at a header whose parameters advance by the constant `steps` per trip
/// (0: not constant): the entry guard, the bounds of every advancing parameter, and the
/// affine relation of every pair of advancing parameters whose steps divide.
pub fn guess_facts(steps: &[(Value, i64)]) -> Vec<Fact> {
    let moving: Vec<(Value, i64)> = steps.iter().copied().filter(|s| s.1 != 0).collect();
    let mut v = vec![Fact::Guard];
    v.extend(moving.iter().flat_map(|&(x, s)| bounds(x, s)));
    v.extend(moving.iter().flat_map(|&p| affines(p, &moving)));
    v
}

// TRLC-LINKS: REQ-TC-107
/// The signed and unsigned bounds of a value advancing by `s` per trip.
fn bounds(x: Value, s: i64) -> [Fact; 2] {
    [true, false].map(|signed| Fact::Bound {
        v: x,
        signed,
        up: s > 0,
    })
}

// TRLC-LINKS: REQ-TC-107
/// The affine relations of `p` (step `sp`) with every other advancing value whose step
/// divides `sp`.
fn affines((p, sp): (Value, i64), moving: &[(Value, i64)]) -> Vec<Fact> {
    moving
        .iter()
        .filter(|&&(i, si)| p != i && sp % si == 0)
        .map(|&(i, si)| Fact::Affine { p, i, k: sp / si })
        .collect()
}

/// A home candidate before its register is known: address, type, memory.
pub type HomeAddr = (Value, Type, MemKind);

// TRLC-LINKS: REQ-TC-107
/// Guessed home addresses of the before loop `body`: the addresses of its loads and stores
/// that are defined outside the loop (loop-invariant), and the local slots it accesses.
pub fn guess_home_addrs(f: &Function, body: &BTreeSet<u32>, local: &[Value]) -> Vec<HomeAddr> {
    let inside: BTreeSet<Value> = body
        .iter()
        .flat_map(|b| {
            let blk = &f.blocks[*b as usize];
            let res = blk.insts.iter().filter_map(|i| i.result);
            blk.params.iter().copied().chain(res).collect::<Vec<_>>()
        })
        .collect();
    let mut v: Vec<HomeAddr> = Vec::new();
    for i in body.iter().flat_map(|b| &f.blocks[*b as usize].insts) {
        let ty = match i.op {
            Opcode::Load if !i.flags.vol => i.ty,
            Opcode::Store if !i.flags.vol => Some(f.ty(i.args[1])),
            _ => None,
        };
        let (Some(ty), a) = (ty, i.args.first().copied().unwrap_or(Value(0))) else {
            continue;
        };
        let new = !inside.contains(&a) && !v.iter().any(|x| x.0 == a);
        if let (true, Some(m)) = (new, MemKind::of(f, a, local)) {
            v.push((a, ty, m));
        }
    }
    v
}

// TRLC-LINKS: REQ-TC-107
/// The type a slot is accessed with (its first load or store; `i32` if none).
pub fn slot_type(f: &Function, slot: Value) -> Type {
    let acc = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .find_map(|i| match i.op {
            Opcode::Load if i.args[0] == slot => i.ty,
            Opcode::Store if i.args[0] == slot => Some(f.ty(i.args[1])),
            _ => None,
        });
    acc.unwrap_or(Type::I32)
}

/// Candidate registers of homes: the values with their types, how many of them are header
/// parameters, the local slots the after side no longer has, and whether `kept` homes
/// may be proposed (only for addresses a witness names: a guessed word that both sides
/// keep in memory needs no home).
pub type Regs<'r> = (&'r [(Value, Type)], usize, &'r [Value], bool);

/// The before and after states of the first entry into a header.
pub type EntryPair<'s> = (&'s CutState, &'s CutState);

// TRLC-LINKS: REQ-TC-107
/// Pairs home addresses with after-side values by their value at the first entry: the
/// word(s) the before side's memory holds at the address equal the value's entry term.
/// `regs` are the candidate values in order of preference (the `np` header parameters no
/// `Eq` candidate covers, then the values defined before the loop: those homes are `kept`);
/// a value is used once. A local slot without a match becomes a home without a register
/// when the after side has no such slot (`gone`).
pub fn match_homes(c: &mut Ctx, addrs: &[HomeAddr], at: (EntryPair, Regs)) -> Vec<Home> {
    let ((xb, xa), regs) = at;
    let mut used: BTreeSet<Value> = BTreeSet::new();
    let mut out = Vec::new();
    for &(addr, ty, mem) in addrs {
        let Some(val) = entry_value(c, (addr, ty, mem), xb) else {
            continue;
        };
        let hit = regs.0.iter().position(|(q, t)| {
            let same = xa.env.get(q) == Some(&val);
            *t == ty && same && !used.contains(q)
        });
        used.extend(hit.map(|k| regs.0[k].0));
        out.extend(home_of((addr, ty, mem), hit, regs));
    }
    out
}

// TRLC-LINKS: REQ-TC-107
/// The value the before side's memory holds at a home address in state `xb`.
fn entry_value(c: &mut Ctx, h: HomeAddr, xb: &CutState) -> Option<T> {
    let (addr, ty, mem) = h;
    let a = *xb.env.get(&addr)?;
    let m = mem.get(xb);
    let ws: Vec<T> = word_addrs(c, ty, a)
        .into_iter()
        .map(|w| c.select(m, w))
        .collect();
    Some(sem::from_words(c, ty, &ws))
}

// TRLC-LINKS: REQ-TC-107
/// The home of an address whose entry value is register `hit` of `regs` (if any): none
/// without a register unless the slot was removed, and none `kept` unless allowed.
fn home_of(h: HomeAddr, hit: Option<usize>, regs: Regs) -> Option<Home> {
    let ((addr, ty, mem), (cands, np, gone, kept_ok)) = (h, regs);
    let removed = mem == MemKind::Loc && gone.contains(&addr);
    let kept = hit.is_some_and(|k| k >= np) && !removed;
    let reg = hit.map(|k| cands[k].0);
    let wanted = reg.is_some() || removed;
    (wanted && (kept_ok || !kept)).then_some(Home {
        addr,
        reg,
        ty,
        mem,
        kept,
    })
}
