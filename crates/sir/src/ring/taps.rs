// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-RING
//! Delay-line taps: masked indices without inner masks, and taps of mirrored lines read
//! without wrapping (ADR-TC-DELAYTAP-MIRROR).
//!
//! Faust indexes a delay line of `m + 1` words (`m = 2^j - 1`) as `buf[(p - ((t + k) & m)) & m]`:
//! a position `p`, a delay `t` (constant or modulated per sample) and a constant `k` (the
//! adjacent taps of an interpolation). Two rewrites, both exact:
//!
//! 1. **Masked indices** (any function): an index `E & m` is a sum of signed terms and a
//!    constant modulo `m + 1`, and an inner `x & m'` with `m' >= m` (both `2^j - 1`) is `x`
//!    modulo `m + 1`. So `E & m` becomes `(T + k) & m`, `T` the sum of the terms, built once
//!    per block for every index with the same terms: `(p - ((t + 1) & m)) & m` is
//!    `((p - t) - 1) & m`, and the four taps of a cubic interpolation share `p - t`. The
//!    rewrite is plain two's-complement arithmetic modulo a power of two (sir-tv proves it).
//!    It is made only where it drops an inner mask or shares `T`.
//! 2. **Mirrored lines**: a `ring %k OFF LEN GUARD` region with `GUARD > 0` promises that the
//!    `GUARD` words after the line equal its first `GUARD` words whenever either is read
//!    ([`crate::facts`]). Loads `buf[(T + k_i) & m]` of one block with the same `T` and
//!    `max k - min k <= GUARD` then read `a[k_i - k0]` from one anchor
//!    `a = buf + ((T + k0) & m)`, `k0 = min k`: the word `((T + k0) & m) + k_i - k0` lies in
//!    `[0, LEN + GUARD)` and is the tap's word or its mirror. Every tap of the group then
//!    is a constant offset from one pointer (a post-modify walk or `DM(k, I)` in the
//!    backend) instead of an index computation, a mask and an M-register write each. The
//!    producer (tools/faust-sir) keeps the mirror: each store into the line's first `GUARD`
//!    words is repeated into its guard word.
//!
//! Stores keep their canonical index (rewrite 1 only): the mirror is the producer's.

use crate::facts::fact_off;
use crate::ir::*;
use crate::opt::{AddrFacts, Assumed, Root};
use std::collections::BTreeMap;

/// Equivalent loads of each canonical load in a block: `(block, canon) -> [(at, val)]`.
type LoadVers = BTreeMap<(usize, Value), Vec<(usize, Value)>>;

/// Most terms and constants a masked index may be built from.
const MAX_NODES: usize = 24;

/// Where each value is defined: (block, instruction index).
type Defs = BTreeMap<Value, (usize, usize)>;

/// A masked index `E & m` as `(sum of terms + k) & m`: the terms with coefficient +1 or -1,
/// sorted, and the constant.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Form {
    terms: Vec<(Value, i64)>,
    k: i64,
}

/// A masked index of the function: the `and` instruction, its mask and type, its form, and
/// the sums, differences and inner masks of its block it is computed with (what the old
/// computation costs there).
struct Masked {
    b: usize,
    at: usize,
    v: Value,
    m: i64,
    ty: Type,
    form: Form,
    nodes: Vec<Value>,
}

/// The function under rewrite: its definitions, integer constants, address facts and aliases.
struct Cx<'a> {
    f: &'a Function,
    defs: Defs,
    consts: BTreeMap<Value, i64>,
    facts: AddrFacts,
    same_load: BTreeMap<Value, Value>,
    load_vers: LoadVers,
}

// TRLC-LINKS: REQ-TC-360
/// Whether `m` is `2^j - 1` (j >= 1).
fn low_mask(m: i64) -> bool {
    m >= 1 && m & (m + 1) == 0
}

// TRLC-LINKS: REQ-TC-360
/// `n` as the `i32`/`u32` word it is (sign-extended).
fn word(n: i64) -> i64 {
    n as i32 as i64
}

// TRLC-LINKS: REQ-TC-360
/// Every instruction of `f` with a result: (block, index, instruction, result).
fn results(f: &Function) -> impl Iterator<Item = (usize, usize, &Inst, Value)> {
    let blocks = f.blocks.iter().enumerate();
    let all = blocks.flat_map(|(b, blk)| blk.insts.iter().enumerate().map(move |(k, i)| (b, k, i)));
    all.filter_map(|(b, k, i)| Some((b, k, i, i.result?)))
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-360
    fn new(f: &'a Function) -> Cx<'a> {
        let defs: Defs = results(f).map(|(b, k, _, r)| (r, (b, k))).collect();
        let consts = results(f).filter_map(|(_, _, i, r)| match (i.op, &i.imm) {
            (Opcode::Const, Imm::Int(n)) => Some((r, word(*n))),
            _ => None,
        });
        let facts = AddrFacts::new(f);
        let (same_load, load_vers) = block_same_loads(f, &facts);
        Cx {
            f,
            defs,
            consts: consts.collect(),
            facts,
            same_load,
            load_vers,
        }
    }

    // TRLC-LINKS: REQ-TC-360
    fn inst(&self, v: Value) -> Option<&'a Inst> {
        let (b, k) = *self.defs.get(&v)?;
        Some(&self.f.blocks[b].insts[k])
    }

    // TRLC-LINKS: REQ-TC-360
    /// `v = and x, m` with a constant `m = 2^j - 1` and an integer type: (x, m).
    fn mask_of(&self, v: Value) -> Option<(Value, i64)> {
        let i = self.inst(v).filter(|i| i.op == Opcode::And)?;
        let [x, c] = i.args[..] else { return None };
        let m = *self.consts.get(&c)?;
        (low_mask(m) && matches!(self.f.ty(v), Type::I32 | Type::U32)).then_some((x, m))
    }

    // TRLC-LINKS: REQ-TC-360
    /// The form of `x` modulo `m + 1` (type `ty`), and the operations of block `b` it took
    /// apart.
    fn form(&self, x: Value, (m, ty, b): (i64, Type, usize)) -> Option<(Form, Vec<Value>)> {
        let mut w = Walk {
            work: vec![(x, 1)],
            ..Walk::default()
        };
        for _ in 0..MAX_NODES {
            let Some((v, sign)) = w.work.pop() else {
                return w.finish();
            };
            let st = self.step(v, m, ty);
            if st.is_some()
                && !matches!(st, Some(Step::Alias(_)))
                && self.defs.get(&v).is_some_and(|d| d.0 == b)
            {
                w.nodes.push(v);
            }
            match self.consts.get(&v) {
                Some(c) => w.k = w.k.wrapping_add(sign * c),
                None => w.take(st, (v, sign)),
            }
        }
        None
    }

    // TRLC-LINKS: REQ-TC-360
    /// What `v` (of type `ty`) is in a form modulo `m + 1`.
    fn step(&self, v: Value, m: i64, ty: Type) -> Option<Step> {
        if self.f.ty(v) != ty {
            return None;
        }
        if let Some(&canon) = self.same_load.get(&v) {
            return Some(Step::Alias(canon));
        }
        self.inst_step(self.inst(v)?, m)
    }

    // TRLC-LINKS: REQ-TC-360
    fn inst_step(&self, i: &Inst, m: i64) -> Option<Step> {
        if i.flags.sat {
            return None;
        }
        match (i.op, &i.args[..]) {
            (Opcode::Add, [a, b]) => Some(Step::Sum(*a, *b)),
            (Opcode::Sub, [a, b]) => Some(Step::Diff(*a, *b)),
            (Opcode::Neg, [a]) => Some(Step::Neg(*a)),
            (Opcode::And, [a, c]) if self.covers(*c, m) => Some(Step::Peel(*a)),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-360
    /// Whether `c` is a constant mask `2^k - 1` (or all ones) that keeps `x mod (m + 1)`.
    fn covers(&self, c: Value, m: i64) -> bool {
        self.consts
            .get(&c)
            .is_some_and(|&m2| m2 == -1 || (low_mask(m2) && m2 & m == m))
    }

    // TRLC-LINKS: REQ-TC-360
    /// Every masked index of the function with its form.
    fn masked(&self) -> Vec<Masked> {
        results(self.f)
            .filter_map(|(b, at, _, v)| self.masked_at((b, at), v))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-360
    /// The masked index `v` defined at `(b, at)`, if it is one with a form.
    fn masked_at(&self, (b, at): (usize, usize), v: Value) -> Option<Masked> {
        let (x, m) = self.mask_of(v)?;
        let ty = self.f.ty(v);
        let (form, nodes) = self.form(x, (m, ty, b))?;
        Some(Masked {
            b,
            at,
            v,
            m,
            ty,
            form,
            nodes,
        })
    }
}

/// A form being taken apart: the work list of signed values, the terms, the constant and the
/// operations taken apart.
#[derive(Default)]
struct Walk {
    work: Vec<(Value, i64)>,
    acc: BTreeMap<Value, i64>,
    k: i64,
    nodes: Vec<Value>,
}

impl Walk {
    // TRLC-LINKS: REQ-TC-360
    /// Value `v` with sign `sign` taken apart by step `st` (or kept as a term).
    fn take(&mut self, st: Option<Step>, (v, sign): (Value, i64)) {
        match st {
            Some(Step::Sum(a, c)) => self.work.extend([(a, sign), (c, sign)]),
            Some(Step::Diff(a, c)) => self.work.extend([(a, sign), (c, -sign)]),
            Some(Step::Neg(a)) => self.work.push((a, -sign)),
            Some(Step::Peel(a)) | Some(Step::Alias(a)) => self.work.push((a, sign)),
            None => *self.acc.entry(v).or_insert(0) += sign,
        }
    }

    // TRLC-LINKS: REQ-TC-360
    /// The form, when every term has coefficient +1 or -1.
    fn finish(self) -> Option<(Form, Vec<Value>)> {
        let terms: Vec<(Value, i64)> = self.acc.into_iter().filter(|t| t.1 != 0).collect();
        let unit = terms.iter().all(|t| t.1.abs() == 1);
        unit.then_some((
            Form {
                terms,
                k: word(self.k),
            },
            self.nodes,
        ))
    }
}

/// One step of a form.
enum Step {
    Sum(Value, Value),
    Diff(Value, Value),
    Neg(Value),
    /// An inner mask that covers the outer one.
    Peel(Value),
    /// A repeat load of the same unmodified word in the same block.
    Alias(Value),
}

/// Tracked active load map for [`block_same_loads`].
type SeenLoads = BTreeMap<(Root, i64, bool), (Value, Type, Value)>;

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
/// Maps each repeat non-volatile `i32`/`u32` load of an unmodified address in a block to
/// the first load of that address in the current store-free stretch, and records all load
/// positions per `(block, canonical load)` so emitted sums pick the nearest dominating load.
fn block_same_loads(f: &Function, facts: &AddrFacts) -> (BTreeMap<Value, Value>, LoadVers) {
    let (mut same, mut vers) = (BTreeMap::new(), LoadVers::new());
    for (b, blk) in f.blocks.iter().enumerate() {
        scan_block_loads((f, facts, b), &blk.insts, (&mut same, &mut vers));
    }
    (same, vers)
}

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
fn scan_block_loads(
    (f, facts, b): (&Function, &AddrFacts, usize),
    insts: &[Inst],
    (same, vers): (&mut BTreeMap<Value, Value>, &mut LoadVers),
) {
    let no_assume = Assumed::new();
    let mut seen: SeenLoads = BTreeMap::new();
    for (at, i) in insts.iter().enumerate() {
        step_block_load((f, facts, &no_assume, b, at), i, (&mut seen, same, vers));
    }
}

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
fn step_block_load(
    (f, facts, no_assume, b, at): (&Function, &AddrFacts, &Assumed, usize, usize),
    i: &Inst,
    (seen, same, vers): (&mut SeenLoads, &mut BTreeMap<Value, Value>, &mut LoadVers),
) {
    match (i.op, &i.args[..], i.result) {
        (Opcode::Load, [p], Some(r)) if !i.flags.vol => {
            record_int_load((f, facts, b, at), (*p, r), (seen, same, vers));
        }
        (Opcode::Store, [dst, val], _) if !i.flags.vol => {
            let sty = f.ty(*val);
            seen.retain(|_, (ap, lty, _)| facts.disjoint((no_assume, 0), (*ap, *lty), (*dst, sty)));
        }
        (Opcode::Call, _, _) if i.flags.nomem => {}
        (o, _, _) if o.has_side_effects() || i.flags.vol => seen.clear(),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
fn record_int_load(
    (f, facts, b, at): (&Function, &AddrFacts, usize, usize),
    (p, r): (Value, Value),
    (seen, same, vers): (&mut SeenLoads, &mut BTreeMap<Value, Value>, &mut LoadVers),
) {
    let ty = f.ty(r);
    if !matches!(ty, Type::I32 | Type::U32) {
        return;
    }
    let (root, off) = facts.key_of(p);
    let key = (root, off, ty == Type::U32);
    let canon = match seen.get(&key) {
        Some(&(_, _, c)) => {
            same.insert(r, c);
            c
        }
        None => {
            seen.insert(key, (p, ty, r));
            r
        }
    };
    vers.entry((b, canon)).or_default().push((at, r));
}

/// Instructions to insert before an instruction of a block, and values to substitute.
#[derive(Default)]
struct Edit {
    before: BTreeMap<(usize, usize), Vec<Inst>>,
    subst: BTreeMap<Value, Value>,
    /// Instructions replaced in place: (block, index) -> new instruction.
    replace: BTreeMap<(usize, usize), Inst>,
    /// Instructions sunk to a later anchor and removed from their original position.
    remove: std::collections::BTreeSet<(usize, usize)>,
}

// TRLC-LINKS: REQ-TC-360
fn mk(f: &mut Function, (ty, op, args): (Type, Opcode, Vec<Value>)) -> (Value, Inst) {
    let r = f.new_value(ty);
    let inst = Inst {
        result: Some(r),
        ty: Some(ty),
        op,
        flags: Flags::default(),
        imm: Imm::None,
        args,
    };
    (r, inst)
}

// TRLC-LINKS: REQ-TC-360
fn konst(f: &mut Function, ty: Type, n: i64) -> (Value, Inst) {
    let (v, mut i) = mk(f, (ty, Opcode::Const, vec![]));
    i.imm = Imm::Int(n);
    (v, i)
}

// TRLC-LINKS: REQ-TC-360
/// The sum of `terms` (type `ty`) and the instructions computing it.
fn sum(f: &mut Function, ty: Type, terms: &[(Value, i64)]) -> (Value, Vec<Inst>) {
    let mut out = Vec::new();
    let v = sum_into(f, (ty, terms), &mut out);
    (v, out)
}

// TRLC-LINKS: REQ-TC-360
fn sum_into(f: &mut Function, (ty, terms): (Type, &[(Value, i64)]), out: &mut Vec<Inst>) -> Value {
    let first = terms.iter().position(|t| t.1 > 0);
    let mut cur = match first {
        Some(p) => terms[p].0,
        None => {
            let (z, zi) = konst(f, ty, 0);
            out.push(zi);
            z
        }
    };
    for (k, (v, sign)) in terms.iter().enumerate() {
        if Some(k) == first {
            continue;
        }
        let op = if *sign > 0 { Opcode::Add } else { Opcode::Sub };
        let (n, ni) = mk(f, (ty, op, vec![cur, *v]));
        out.push(ni);
        cur = n;
    }
    cur
}

// TRLC-LINKS: REQ-TC-360
/// Instructions computing `(t + k) & m` (type `ty`); its value.
fn masked_index(
    f: &mut Function,
    (ty, t, k, m): (Type, Value, i64, i64),
    out: &mut Vec<Inst>,
) -> Value {
    let mut cur = t;
    if k != 0 {
        let k = if ty == Type::U32 { k as u32 as i64 } else { k };
        let (kv, ki) = konst(f, ty, k);
        let (n, ni) = mk(f, (ty, Opcode::Add, vec![t, kv]));
        out.extend([ki, ni]);
        cur = n;
    }
    let (mv, mi) = konst(f, ty, m);
    let (n, ni) = mk(f, (ty, Opcode::And, vec![cur, mv]));
    out.extend([mi, ni]);
    n
}

/// The key of a shared sum: block, type (`u32` or `i32`) and terms.
type SumKey = (usize, bool, Vec<(Value, i64)>);

// TRLC-LINKS: REQ-TC-360
fn skey(b: usize, ty: Type, terms: &[(Value, i64)]) -> SumKey {
    (b, ty == Type::U32, terms.to_vec())
}

/// Shared sums of terms, each built before the first instruction of its block that needs it
/// (`first`, filled before any is built: the terms of that instruction precede it, and every
/// user has the same terms).
#[derive(Default)]
struct Sums {
    first: BTreeMap<SumKey, usize>,
    at: BTreeMap<SumKey, Value>,
    load_vers: LoadVers,
}

impl Sums {
    // TRLC-LINKS: REQ-TC-360
    /// Notes that instruction `pos` of the key's block needs the sum.
    fn need(&mut self, key: SumKey, pos: usize) {
        let p = self.first.entry(key).or_insert(pos);
        *p = (*p).min(pos);
    }

    // TRLC-LINKS: REQ-TC-360
    /// Latest load in block `b` equivalent to `v` defined strictly before `pos`, else `v`.
    fn latest_load(&self, b: usize, pos: usize, v: Value) -> Value {
        self.load_vers
            .get(&(b, v))
            .and_then(|vs| vs.iter().rev().find(|(at, _)| *at < pos).map(|(_, lv)| *lv))
            .unwrap_or(v)
    }

    // TRLC-LINKS: REQ-TC-360
    /// The sum for `key` (noted by [`Sums::need`]), built on first use.
    fn get(&mut self, f: &mut Function, key: SumKey, e: &mut Edit) -> Value {
        if let Some(v) = self.at.get(&key) {
            return *v;
        }
        let pos = self.first[&key];
        let ty = if key.1 { Type::U32 } else { Type::I32 };
        let terms: Vec<(Value, i64)> = key
            .2
            .iter()
            .map(|&(v, s)| (self.latest_load(key.0, pos, v), s))
            .collect();
        let (v, out) = sum(f, ty, &terms);
        e.before.entry((key.0, pos)).or_default().extend(out);
        self.at.insert(key, v);
        v
    }
}

// TRLC-LINKS: REQ-TC-360
/// The masked indices rewrite 1 changes: per block, type and terms, those whose rewrite
/// costs fewer operations in the block than their old computation ([`old_cost`],
/// [`new_cost`]): dropped inner masks and shared sums pay, an index whose constant part was
/// hoisted out of the loop (`(p - inv) & m`) stays.
fn canonical(ms: &[Masked]) -> Vec<bool> {
    let mut by: BTreeMap<SumKey, Vec<&Masked>> = BTreeMap::new();
    for x in ms.iter().filter(|x| !x.form.terms.is_empty()) {
        by.entry(skey(x.b, x.ty, &x.form.terms))
            .or_default()
            .push(x);
    }
    let pays: BTreeMap<SumKey, bool> = by
        .into_iter()
        .map(|(key, xs)| (key, new_cost(&xs) < old_cost(&xs)))
        .collect();
    let keep = |x: &Masked| pays.get(&skey(x.b, x.ty, &x.form.terms)) == Some(&true);
    ms.iter().map(keep).collect()
}

// TRLC-LINKS: REQ-TC-360
/// Operations of the block the old computations of `xs` take: their masks and the distinct
/// sums, differences and inner masks.
fn old_cost(xs: &[&Masked]) -> usize {
    let nodes: std::collections::BTreeSet<Value> =
        xs.iter().flat_map(|x| x.nodes.iter().copied()).collect();
    nodes.len() + xs.len()
}

// TRLC-LINKS: REQ-TC-360
/// Operations of the block rewrite 1 takes for `xs` (one form's terms): the shared sum, then
/// per index the constant (a constant register unless it is +1 or -1) and the mask.
fn new_cost(xs: &[&Masked]) -> usize {
    let terms = &xs[0].form.terms;
    let sum = terms.len() - 1 + usize::from(terms.iter().all(|t| t.1 < 0));
    let each = |x: &&Masked| 1 + usize::from(x.form.k != 0) + usize::from(x.form.k.abs() > 1);
    sum + xs.iter().map(each).sum::<usize>()
}

// TRLC-LINKS: REQ-TC-360
/// Rewrite 1 of index `x`: `(T + k) & m` with the shared `T`.
fn rewrite_index(f: &mut Function, x: &Masked, bd: &mut Build) {
    let t = bd.sums.get(f, skey(x.b, x.ty, &x.form.terms), &mut bd.e);
    let mut out = Vec::new();
    let n = masked_index(f, (x.ty, t, x.form.k, x.m), &mut out);
    bd.e.before.entry((x.b, x.at)).or_default().extend(out);
    bd.e.subst.insert(x.v, n);
}

/// The shared sums and the edit under construction.
#[derive(Default)]
struct Build {
    sums: Sums,
    e: Edit,
}

/// A mirrored ring of the function: where its line starts and its length and guard.
struct Mirror {
    obj: ObjRef,
    off: i64,
    len: i64,
    guard: i64,
}

// TRLC-LINKS: REQ-TC-361
/// The rings with guard words of `f` (none when `SIR_NO_FACTS` names `ring`).
fn mirrors(f: &Function) -> Vec<Mirror> {
    if fact_off("ring") {
        return Vec::new();
    }
    let rings = f.attrs.regions.iter().filter_map(|r| match r.kind {
        RegionKind::Ring { len, guard } if guard > 0 => Some(Mirror {
            obj: r.obj.clone(),
            off: r.off as i64,
            len: len as i64,
            guard: guard as i64,
        }),
        _ => None,
    });
    rings.collect()
}

/// A load through `ptradd base, idx` with a masked index of a mirrored ring.
struct Tap {
    /// Block and index of the `ptradd`.
    b: usize,
    at: usize,
    base: Value,
    k: i64,
    /// The ring and the terms of the index.
    key: (usize, Vec<(Value, i64)>),
}

impl Cx<'_> {
    // TRLC-LINKS: REQ-TC-361
    /// The mirrored ring `base` starts at, if any: `base` is `ptradd` constants away from
    /// the ring object's root at the line's first word.
    fn ring_of(&self, base: Value, rs: &[Mirror]) -> Option<usize> {
        let (sym, root, off) = super::base_key(self.f, base);
        rs.iter().position(|r| {
            let obj = match (&r.obj, &sym) {
                (ObjRef::Global(g), Some(s)) => g == s,
                (ObjRef::Param(k), None) => self.f.blocks[0].params.get(*k as usize) == Some(&root),
                _ => false,
            };
            obj && off == r.off
        })
    }

    // TRLC-LINKS: REQ-TC-361
    /// Whether every use of `p` is the address of a load.
    fn load_only(&self, p: Value) -> bool {
        let insts = self.f.blocks.iter().flat_map(|b| b.insts.iter());
        let mut uses = insts.filter(|i| i.args.contains(&p));
        let terms = self.f.blocks.iter().any(|b| b.term.uses().contains(&p));
        !terms && uses.all(|i| i.op == Opcode::Load && i.args[..] == [p])
    }

    // TRLC-LINKS: REQ-TC-361
    /// The taps of mirrored rings: `ptradd base, idx` used only by loads, `idx` a masked
    /// index of the ring's length over `i32`.
    fn taps(&self, rs: &[Mirror], by_v: &BTreeMap<Value, &Masked>) -> Vec<Tap> {
        let ptradds = results(self.f).filter(|(_, _, i, _)| i.op == Opcode::PtrAdd);
        let taps = ptradds.filter_map(|(b, at, i, p)| self.tap_at((b, at), (i, p), (rs, by_v)));
        taps.collect()
    }

    // TRLC-LINKS: REQ-TC-361
    /// The `ptradd` `i` (result `p`) at `(b, at)` as a tap, if it is one.
    fn tap_at(
        &self,
        (b, at): (usize, usize),
        (i, p): (&Inst, Value),
        (rs, by_v): (&[Mirror], &BTreeMap<Value, &Masked>),
    ) -> Option<Tap> {
        let x = by_v.get(&i.args[1]).filter(|x| x.ty == Type::I32)?;
        let r = self
            .ring_of(i.args[0], rs)
            .filter(|r| rs[*r].len == x.m + 1)?;
        self.load_only(p).then(|| Tap {
            b,
            at,
            base: i.args[0],
            k: x.form.k,
            key: (r, x.form.terms.clone()),
        })
    }
}

/// Taps of one group: block, ring and terms.
type GroupKey = (usize, usize, Vec<(Value, i64)>);

// TRLC-LINKS: REQ-TC-361
/// Groups of taps of one block, ring and terms whose constants lie within the guard:
/// sorted by constant, a new group where the span would exceed it.
fn groups(taps: Vec<Tap>, rs: &[Mirror]) -> Vec<Vec<Tap>> {
    let mut by: BTreeMap<GroupKey, Vec<Tap>> = BTreeMap::new();
    for t in taps {
        by.entry((t.b, t.key.0, t.key.1.clone()))
            .or_default()
            .push(t);
    }
    let mut out = Vec::new();
    for ((_, r, _), ts) in by {
        split(ts, rs[r].guard, &mut out);
    }
    out.retain(|g| g.len() >= 2);
    out
}

// TRLC-LINKS: REQ-TC-361
/// `ts` sorted by constant, cut where the span from a group's first tap exceeds `guard`.
fn split(mut ts: Vec<Tap>, guard: i64, out: &mut Vec<Vec<Tap>>) {
    ts.sort_by_key(|t| (t.k, t.at));
    let mut cur: Vec<Tap> = Vec::new();
    for t in ts {
        if cur.first().is_some_and(|c| t.k - c.k > guard) {
            out.push(std::mem::take(&mut cur));
        }
        cur.push(t);
    }
    out.push(cur);
}

/// A tap group's sinkable earlier loads: `(tap_at, load_at)` for each tap with `at < last_at`.
type SinkGroup = Vec<(usize, usize)>;

// TRLC-LINKS: REQ-TC-361
/// Returns `(tap_at, load_at)` for every tap in `g` strictly before `last_at` when all such
/// taps are single-load non-volatile reads whose loaded values are unused through `last_at`
/// and whose ring is unmodified in `(load_at, last_at]`.
fn sinkable_taps(cx: &Cx, g: &[Tap], r: &Mirror) -> Option<(usize, SinkGroup)> {
    let last_at = g.iter().map(|t| t.at).max()?;
    let b = g[0].b;
    let blk = &cx.f.blocks[b];
    let mut sunk = Vec::new();
    for t in g.iter().filter(|t| t.at < last_at) {
        let p = blk.insts[t.at].result?;
        let ld_at = single_block_load(cx.f, (b, t.at, last_at), p)?;
        let lv = blk.insts[ld_at].result?;
        let used_early = blk.insts[ld_at + 1..=last_at]
            .iter()
            .any(|i| i.args.contains(&lv));
        if used_early || !ring_unmodified(cx, r, (b, ld_at + 1, last_at)) {
            return None;
        }
        sunk.push((t.at, ld_at));
    }
    (!sunk.is_empty()).then_some((last_at, sunk))
}

// TRLC-LINKS: REQ-TC-361
/// The unique non-volatile `Load` of `p` in block `b` within `(at, limit)`, if `p` has no
/// other uses anywhere in `f`.
fn single_block_load(f: &Function, range: (usize, usize, usize), p: Value) -> Option<usize> {
    let mut found = None;
    for (bi, blk) in f.blocks.iter().enumerate() {
        if blk.term.uses().contains(&p) {
            return None;
        }
        found = scan_single_load((bi, range, p), &blk.insts, found)?;
    }
    found
}

// TRLC-LINKS: REQ-TC-361
fn scan_single_load(
    (bi, (b, at, limit), p): (usize, (usize, usize, usize), Value),
    insts: &[Inst],
    mut found: Option<usize>,
) -> Option<Option<usize>> {
    for (k, i) in insts.iter().enumerate() {
        if !i.args.contains(&p) {
            continue;
        }
        let in_win = bi == b && (at + 1..limit).contains(&k);
        if !in_win || !is_plain_load_of(i, p) || found.is_some() {
            return None;
        }
        found = Some(k);
    }
    Some(found)
}

// TRLC-LINKS: REQ-TC-361
fn is_plain_load_of(i: &Inst, p: Value) -> bool {
    i.op == Opcode::Load && !i.flags.vol && i.args[..] == [p]
}

// TRLC-LINKS: REQ-TC-361
/// Whether no instruction in `f.blocks[b].insts[start..=end]` can write to mirrored ring `r`.
fn ring_unmodified(cx: &Cx, r: &Mirror, (b, start, end): (usize, usize, usize)) -> bool {
    let no_assume = Assumed::new();
    let r_root = mirror_root(cx.f, r);
    let r_range = (r.off, r.off + r.len + r.guard);
    let base = cx.f.blocks[b].insts[end].args[0];
    cx.f.blocks[b].insts[start..=end]
        .iter()
        .all(|i| inst_leaves_ring(cx, (&no_assume, &r_root, r_range, base), i))
}

// TRLC-LINKS: REQ-TC-361
fn mirror_root(f: &Function, r: &Mirror) -> Root {
    match &r.obj {
        ObjRef::Global(g) => Root::Sym(g.clone()),
        ObjRef::Param(k) => Root::Val(f.blocks[0].params[*k as usize]),
    }
}

// TRLC-LINKS: REQ-TC-361
fn inst_leaves_ring(
    cx: &Cx,
    (no_assume, r_root, r_range, base): (&Assumed, &Root, (i64, i64), Value),
    i: &Inst,
) -> bool {
    match (i.op, &i.args[..]) {
        (Opcode::Store, [dst, val]) if !i.flags.vol => {
            store_leaves_ring(cx, (no_assume, r_root, r_range, base), (*dst, *val))
        }
        (Opcode::Call, _) if i.flags.nomem => true,
        (o, _) if o.has_side_effects() || i.flags.vol => false,
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-361
fn store_leaves_ring(
    cx: &Cx,
    (no_assume, r_root, (r_lo, r_hi), base): (&Assumed, &Root, (i64, i64), Value),
    (dst, val): (Value, Value),
) -> bool {
    let sty = cx.f.ty(val);
    let w = sty.words() as i64;
    let (d_root, d_off) = cx.facts.key_of(dst);
    if d_root == *r_root {
        return d_off >= r_hi || d_off + w <= r_lo;
    }
    if let Some((s_root, lo, hi)) = cx.facts.span_of(dst) {
        if s_root == r_root {
            return *lo >= r_hi || *hi + w <= r_lo;
        }
    }
    cx.facts
        .disjoint((no_assume, 0), (base, Type::F32), (dst, sty))
}

/// Anchor placement geometry for [`emit_sunk_taps`] and [`emit_plain_taps`].
struct AnchorTarget<'a> {
    g: &'a [Tap],
    b: usize,
    pos: usize,
    k0: i64,
    pa: Value,
}

/// Anchor `(block, pos, min_offset, mask)` tuple for [`anchor_index`].
type AnchorLoc = (usize, usize, i64, i64);

// TRLC-LINKS: REQ-TC-361
/// Rewrite 2: the taps of one group read at constant offsets from one anchor, built before
/// the group's anchor position (`last_at` when earlier taps sink cleanly, else `first.at`).
fn anchor(
    f: &mut Function,
    (g, m, sunk): (&[Tap], i64, Option<&(usize, SinkGroup)>),
    bd: &mut Build,
) {
    let first = g.iter().min_by_key(|t| t.at).unwrap();
    let k0 = g.iter().map(|t| t.k).min().unwrap();
    let b = first.b;
    let pos = sunk.map_or(first.at, |(la, _)| *la);
    let mut out = Vec::new();
    let a = anchor_index(
        (f, bd),
        ((b, pos, k0, m), (&g[0].key.1, sunk.is_some())),
        &mut out,
    );
    let pty = f.ty(f.blocks[b].insts[pos].result.unwrap());
    let (pa, pai) = mk(f, (pty, Opcode::PtrAdd, vec![first.base, a]));
    out.push(pai);
    let tgt = AnchorTarget { g, b, pos, k0, pa };
    match sunk {
        Some((_, pairs)) => emit_sunk_taps((f, &mut bd.e), &tgt, (pairs, out)),
        None => emit_plain_taps((f, &mut bd.e), &tgt, out),
    }
}

/// Anchor `(loc, (terms, sunk))` input for [`anchor_index`].
type AnchorSpec<'a> = (AnchorLoc, (&'a [(Value, i64)], bool));

// TRLC-LINKS: REQ-TC-361
fn anchor_index(
    (f, bd): (&mut Function, &mut Build),
    ((b, pos, k0, m), (terms, sunk)): AnchorSpec<'_>,
    out: &mut Vec<Inst>,
) -> Value {
    if terms.is_empty() {
        let (z, zi) = konst(f, Type::I32, 0);
        out.push(zi);
        return masked_index(f, (Type::I32, z, k0, m), out);
    }
    let t = if sunk {
        let resolved: Vec<(Value, i64)> = terms
            .iter()
            .map(|&(v, s)| (bd.sums.latest_load(b, pos, v), s))
            .collect();
        let (t, ts) = sum(f, Type::I32, &resolved);
        out.extend(ts);
        t
    } else {
        bd.sums.get(f, skey(b, Type::I32, terms), &mut bd.e)
    };
    masked_index(f, (Type::I32, t, k0, m), out)
}

// TRLC-LINKS: REQ-TC-361
fn emit_sunk_taps(
    (f, e): (&mut Function, &mut Edit),
    tgt: &AnchorTarget<'_>,
    (pairs, mut out): (&SinkGroup, Vec<Inst>),
) {
    let sink_map: BTreeMap<usize, usize> = pairs.iter().copied().collect();
    for t in tgt.g {
        let (dv, di) = konst(f, Type::I32, t.k - tgt.k0);
        let mut new_ptr = f.blocks[tgt.b].insts[t.at].clone();
        new_ptr.args = vec![tgt.pa, dv];
        match sink_map.get(&t.at) {
            Some(&ld_at) => {
                let ld = f.blocks[tgt.b].insts[ld_at].clone();
                out.extend([di, new_ptr, ld]);
                e.remove.extend([(tgt.b, t.at), (tgt.b, ld_at)]);
            }
            None => {
                out.push(di);
                e.replace.insert((tgt.b, t.at), new_ptr);
            }
        }
    }
    e.before.entry((tgt.b, tgt.pos)).or_default().extend(out);
}

// TRLC-LINKS: REQ-TC-361
fn emit_plain_taps((f, e): (&mut Function, &mut Edit), tgt: &AnchorTarget<'_>, out: Vec<Inst>) {
    e.before.entry((tgt.b, tgt.pos)).or_default().extend(out);
    for t in tgt.g {
        let (dv, di) = konst(f, Type::I32, t.k - tgt.k0);
        e.before.entry((t.b, t.at)).or_default().push(di);
        let mut new = f.blocks[t.b].insts[t.at].clone();
        new.args = vec![tgt.pa, dv];
        e.replace.insert((t.b, t.at), new);
    }
}

// TRLC-LINKS: REQ-TC-360
/// Applies the edit: insertions before their instructions, in-place replacements, then the
/// substitutions in every operand.
fn apply(f: &mut Function, e: Edit) {
    for (b, blk) in f.blocks.iter_mut().enumerate() {
        let old = std::mem::take(&mut blk.insts);
        blk.insts = old
            .into_iter()
            .enumerate()
            .flat_map(|(at, i)| edited(&e, (b, at), i))
            .collect();
    }
    crate::opt::apply_subst(f, &e.subst);
}

// TRLC-LINKS: REQ-TC-360
/// Instruction `i` at `(b, at)` after the edit: the insertions before it, then it or its
/// replacement.
fn edited(e: &Edit, (b, at): (usize, usize), i: Inst) -> Vec<Inst> {
    let mut out = e.before.get(&(b, at)).cloned().unwrap_or_default();
    if !e.remove.contains(&(b, at)) {
        out.push(e.replace.get(&(b, at)).cloned().unwrap_or(i));
    }
    out
}

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Delay-line taps: masked indices as `(T + k) & m` with shared `T`, and the taps of
/// mirrored rings at constant offsets from one anchor; true if anything changed. Leaves the
/// old index computations to `dce`.
pub fn delay_taps(f: &mut Function) -> bool {
    let Some(plan) = plan(f) else {
        return false;
    };
    let mut bd = Build::default();
    bd.sums.load_vers = plan.load_vers;
    for x in &plan.rewrites {
        bd.sums.need(skey(x.b, x.ty, &x.form.terms), x.at);
    }
    for (g, sunk) in plan.groups.iter().zip(&plan.sunk) {
        if !g[0].key.1.is_empty() && sunk.is_none() {
            let first = g.iter().min_by_key(|t| t.at).unwrap();
            bd.sums
                .need(skey(first.b, Type::I32, &first.key.1), first.at);
        }
    }
    for x in &plan.rewrites {
        rewrite_index(f, x, &mut bd);
    }
    for (g, sunk) in plan.groups.iter().zip(&plan.sunk) {
        anchor(
            f,
            (g, plan.rings[g[0].key.0].len - 1, sunk.as_ref()),
            &mut bd,
        );
    }
    apply(f, bd.e);
    true
}

/// What [`delay_taps`] rewrites in a function.
struct Plan {
    rewrites: Vec<Masked>,
    groups: Vec<Vec<Tap>>,
    sunk: Vec<Option<(usize, SinkGroup)>>,
    rings: Vec<Mirror>,
    load_vers: LoadVers,
}

// TRLC-LINKS: REQ-TC-360, REQ-TC-361
/// The masked indices and tap groups of `f` to rewrite, if any.
fn plan(f: &Function) -> Option<Plan> {
    let cx = Cx::new(f);
    let ms = cx.masked();
    let rings = mirrors(f);
    let by_v: BTreeMap<Value, &Masked> = ms.iter().map(|x| (x.v, x)).collect();
    let taps = cx.taps(&rings, &by_v);
    let groups = groups(taps, &rings);
    let sunk: Vec<Option<(usize, SinkGroup)>> = groups
        .iter()
        .map(|g| sinkable_taps(&cx, g, &rings[g[0].key.0]))
        .collect();
    let keep = canonical(&ms);
    let rewrites: Vec<Masked> = ms
        .into_iter()
        .zip(keep)
        .filter_map(|(x, k)| k.then_some(x))
        .collect();
    let load_vers = cx.load_vers;
    (!(rewrites.is_empty() && groups.is_empty())).then_some(Plan {
        rewrites,
        groups,
        sunk,
        rings,
        load_vers,
    })
}
