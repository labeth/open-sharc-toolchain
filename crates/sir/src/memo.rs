// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Memoisation of pure functions of held state. Faust holds a value until a trigger
//! (`x[0] = c ? new : x[1]`) and recomputes everything derived from it every sample; a
//! derived value `E` that only changes when a trigger fired gets a carried copy `m` and
//! becomes `E' = select ch, E, m`, so [`crate::sink`] can move `E`'s computation under `ch`.
//!
//! Change predicates (when may `E` differ from its value in the previous iteration):
//!
//! * a value defined before the loop: never;
//! * a header parameter `p` whose latch argument is `select c, new, p`: when `c` held in the
//!   previous iteration (`Prev(c)`, a new carried `i1` parameter: entry `true`, latch `c`);
//!   when the latch argument is `p` itself: never;
//! * that latch argument `select c, new, p`: when `c` holds now (`Cur(c)`);
//! * a pure scalar instruction: when any operand may change;
//! * anything else (loads, calls, other parameters): always.
//!
//! `ch` is the OR of at most [`MAX_ATOMS`] such conditions, plus `First` (a carried `i1`:
//! entry `true`, latch `false`) when it holds a `Cur` atom, so `m` is never read before
//! the first computation. With `ch` false, every operand equals its previous value, so `E`
//! does too and `m` holds exactly that value: the rewrite is exact.
//! The carried copy costs a conditional move per iteration (`IF cc Rd = Rx`, PGR 4-91).
//! Design: research compiler-ideas/selects/DESIGN.md section 4.2 part 1.

use crate::ir::*;
use crate::loopcopy::{self, Loop};
use crate::sink::{cost, large_loops, movable};
use std::collections::{BTreeMap, BTreeSet};

/// Largest number of trigger conditions in one change predicate.
pub const MAX_ATOMS: usize = 3;
/// Smallest computation (estimated cycles) worth a carried copy.
pub const MEMO_MIN: u32 = 8;

/// One condition of a change predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    Cur(Value),
    Prev(Value),
    First,
}

/// A change predicate: `None` = may change in any iteration.
type Ch = Option<BTreeSet<Atom>>;

/// The loop shape memoisation needs: one latch block, and the body block with the most
/// instructions (`main`), which dominates the latch: memoised values live there.
struct Shape {
    l: Loop,
    latch: usize,
    main: usize,
}

/// Memoises derived values of held state in large loops; returns whether anything changed.
// TRLC-LINKS: REQ-TC-178
pub fn memo_held(f: &mut Function) -> bool {
    if f.attrs.opt_size || std::env::var("SIR_MEMO").is_ok_and(|v| v == "0") {
        return false;
    }
    let mut any = false;
    for l in large_loops(f) {
        if std::env::var_os("SIR_SINK_TRACE").is_some() {
            eprintln!(
                "memo {} loop bb{} size {}",
                f.name,
                l.header,
                loopcopy::size(f, &l)
            );
        }
        if let Some(s) = shape(f, l) {
            any |= memo_loop(f, &s);
        }
    }
    any
}

/// The loop with a single latch block (other than the header).
// TRLC-LINKS: REQ-TC-178
fn shape(f: &Function, l: Loop) -> Option<Shape> {
    let h = Block(l.header as u32);
    let latches: Vec<usize> = l
        .body
        .iter()
        .copied()
        .filter(|b| f.blocks[*b].term.targets().iter().any(|t| t.block == h))
        .collect();
    let [latch] = latches.as_slice() else {
        return None;
    };
    let idom = crate::verify::idoms(f);
    let lb = Block(*latch as u32);
    let main = l
        .body
        .iter()
        .copied()
        .filter(|b| *b != l.header && crate::verify::dominates(&idom, Block(*b as u32), lb))
        .max_by_key(|b| f.blocks[*b].insts.len())?;
    Some(Shape {
        latch: *latch,
        main,
        l,
    })
}

/// The latch arguments of the loop's header.
// TRLC-LINKS: REQ-TC-178
fn latch_args(f: &Function, s: &Shape) -> Vec<Value> {
    let h = Block(s.l.header as u32);
    let t = f.blocks[s.latch].term.targets();
    t.into_iter().find(|t| t.block == h).unwrap().args.clone()
}

/// Change predicates of the values of the main block (and header parameters).
// TRLC-LINKS: REQ-TC-178
fn predicates(f: &Function, s: &Shape) -> BTreeMap<Value, Ch> {
    let mut ch: BTreeMap<Value, Ch> = BTreeMap::new();
    let defs = loopcopy::defined_in(f, &s.l.body);
    let la = latch_args(f, s);
    let hp = &f.blocks[s.l.header].params;
    let mut held_by: BTreeMap<Value, Value> = BTreeMap::new();
    for (k, p) in hp.iter().enumerate() {
        ch.insert(*p, param_ch(f, (la[k], *p), &mut held_by));
    }
    let get = |ch: &BTreeMap<Value, Ch>, v: Value| -> Ch {
        if defs.contains(&v) {
            ch.get(&v).cloned().unwrap_or(None)
        } else {
            Some(BTreeSet::new())
        }
    };
    for i in &f.blocks[s.main].insts {
        let Some(r) = i.result else { continue };
        let c = match held_by.get(&r) {
            Some(c) => Some([Atom::Cur(*c)].into_iter().collect()),
            None if movable(f, i) => union(i.args.iter().map(|a| get(&ch, *a))),
            None => None,
        };
        ch.insert(r, c);
    }
    ch
}

/// The change predicate of header parameter `p` with latch argument `l`; records held latch selects in
/// `held_by` (latch argument -> trigger).
// TRLC-LINKS: REQ-TC-178
fn param_ch(f: &Function, (l, p): (Value, Value), held_by: &mut BTreeMap<Value, Value>) -> Ch {
    if l == p {
        return Some(BTreeSet::new());
    }
    let def = f
        .blocks
        .iter()
        .flat_map(|b| b.insts.iter())
        .find(|i| i.result == Some(l))?;
    if def.op != Opcode::Select || def.args[2] != p || def.args[1] == p {
        return None;
    }
    held_by.insert(l, def.args[0]);
    Some([Atom::Prev(def.args[0])].into_iter().collect())
}

/// The OR of change predicates, `None` when any is or when it grows over [`MAX_ATOMS`].
// TRLC-LINKS: REQ-TC-178
fn union(it: impl Iterator<Item = Ch>) -> Ch {
    let mut out = BTreeSet::new();
    for c in it {
        out.extend(c?);
        if out.len() > MAX_ATOMS {
            return None;
        }
    }
    Some(out)
}

/// A value to memoise: index in the main block, atoms.
#[derive(Clone)]
struct Cand {
    at: usize,
    atoms: BTreeSet<Atom>,
}

/// Memoises the candidates of one loop.
// TRLC-LINKS: REQ-TC-178
fn memo_loop(f: &mut Function, s: &Shape) -> bool {
    let ch = predicates(f, s);
    let cands = candidates(f, s, &ch);
    if std::env::var_os("SIR_SINK_TRACE").is_some() {
        let bounded = ch
            .values()
            .filter(|c| c.as_ref().is_some_and(|a| !a.is_empty()))
            .count();
        eprintln!(
            "memo {} bb{}: bounded {} cands {}",
            f.name,
            s.main,
            bounded,
            cands.len()
        );
    }
    if cands.is_empty() {
        return false;
    }
    rewrite(f, s, cands);
    true
}

/// Values with a bounded change predicate that something always needs and whose own
/// computation costs at least [`MEMO_MIN`].
// TRLC-LINKS: REQ-TC-178
fn candidates(f: &Function, s: &Shape, ch: &BTreeMap<Value, Ch>) -> Vec<Cand> {
    let bd = &f.blocks[s.main];
    let users = users_in(bd);
    let always = |v: Value| -> bool {
        let us = users.get(&v).map(|v| v.as_slice()).unwrap_or(&[]);
        let out_use = term_uses(bd).contains(&v) || used_elsewhere(f, v, bd);
        out_use && !is_latch_select(f, s, v) || us.iter().any(|k| needs_always(bd, ch, *k))
    };
    let mut raw = Vec::new();
    for (k, i) in bd.insts.iter().enumerate() {
        let Some(r) = i.result else { continue };
        let Some(Some(atoms)) = ch.get(&r) else {
            continue;
        };
        let worth = !atoms.is_empty() && i.op != Opcode::Select && selectable(f.ty(r));
        if worth && always(r) {
            raw.push(Cand {
                at: k,
                atoms: atoms.clone(),
            });
        }
    }
    let pos: BTreeMap<Value, usize> = bd
        .insts
        .iter()
        .enumerate()
        .filter_map(|(k, i)| i.result.map(|r| (r, k)))
        .collect();
    let (grouped, late) = in_order(groups(raw.clone()), &pos);
    let alone = raw
        .into_iter()
        .filter(|c| late.contains(&c.at))
        .map(|c| vec![c]);
    let alone: Vec<Vec<Cand>> = alone.map(|g| groups(g).remove(0)).collect();
    grouped
        .into_iter()
        .chain(alone)
        .filter(|g| g[0].atoms.len() <= MAX_ATOMS + 1 && group_cost(f, bd, g) >= MEMO_MIN)
        .flatten()
        .collect()
}

/// Groups whose members all come after the definitions of the group's `Cur` triggers (the
/// change predicate must be computable before each member's select), and the indices of
/// the members that do not (they are memoised with their own predicate).
// TRLC-LINKS: REQ-TC-178
fn in_order(gs: Vec<Vec<Cand>>, pos: &BTreeMap<Value, usize>) -> (Vec<Vec<Cand>>, Vec<usize>) {
    let mut late = Vec::new();
    let mut out = Vec::new();
    for g in gs {
        let last_cur = g[0]
            .atoms
            .iter()
            .filter_map(|a| match a {
                Atom::Cur(c) => pos.get(c).copied(),
                _ => None,
            })
            .max();
        let (ok, bad): (Vec<Cand>, Vec<Cand>) = g
            .into_iter()
            .partition(|c| last_cur.is_none_or(|p| p < c.at));
        late.extend(bad.iter().map(|c| c.at));
        if !ok.is_empty() {
            out.push(ok);
        }
    }
    (out, late)
}

/// The trigger conditions of a change predicate.
// TRLC-LINKS: REQ-TC-178
fn triggers(atoms: &BTreeSet<Atom>) -> BTreeSet<Value> {
    atoms
        .iter()
        .filter_map(|a| match a {
            Atom::Cur(c) | Atom::Prev(c) => Some(*c),
            Atom::First => None,
        })
        .collect()
}

/// Candidates merged while they share a trigger; every member of a group gets the union
/// of the group's predicates (recomputing more often stays exact), with `First` when needed.
// TRLC-LINKS: REQ-TC-178
fn groups(raw: Vec<Cand>) -> Vec<Vec<Cand>> {
    let mut gs: Vec<(BTreeSet<Value>, BTreeSet<Atom>, Vec<usize>)> = Vec::new();
    for c in raw {
        let t = triggers(&c.atoms);
        let (mut hit, rest): (Vec<_>, Vec<_>) = gs.into_iter().partition(|g| !g.0.is_disjoint(&t));
        let mut g = (t, c.atoms, vec![c.at]);
        for h in hit.drain(..) {
            g.0.extend(h.0);
            g.1.extend(h.1);
            g.2.extend(h.2);
        }
        gs = rest;
        gs.push(g);
    }
    gs.into_iter()
        .map(|(_, atoms, ats)| {
            let atoms = with_first(&atoms);
            let mut ats = ats;
            ats.sort();
            ats.into_iter()
                .map(|at| Cand {
                    at,
                    atoms: atoms.clone(),
                })
                .collect()
        })
        .collect()
}

/// A type the backend selects and a constant can initialise.
// TRLC-LINKS: REQ-TC-178
fn selectable(t: Type) -> bool {
    matches!(
        t,
        Type::I1 | Type::I32 | Type::U32 | Type::Q31 | Type::UQ32 | Type::F32 | Type::F40
    )
}

/// `Cur` atoms need `First` (the carried copy is unset before the first iteration).
// TRLC-LINKS: REQ-TC-178
fn with_first(atoms: &BTreeSet<Atom>) -> BTreeSet<Atom> {
    let mut a = atoms.clone();
    if a.iter().any(|x| matches!(x, Atom::Cur(_))) {
        a.insert(Atom::First);
    }
    a
}

/// Uses within block `bd`: value -> instruction indices.
// TRLC-LINKS: REQ-TC-178
fn users_in(bd: &BlockData) -> BTreeMap<Value, Vec<usize>> {
    let mut m: BTreeMap<Value, Vec<usize>> = BTreeMap::new();
    for (k, i) in bd.insts.iter().enumerate() {
        for a in &i.args {
            m.entry(*a).or_default().push(k);
        }
    }
    m
}

/// Values the terminator of `bd` reads.
// TRLC-LINKS: REQ-TC-178
fn term_uses(bd: &BlockData) -> Vec<Value> {
    bd.term.uses()
}

/// `v` is the latch select of a held parameter (`select c, new, p`), which is already
/// carried.
// TRLC-LINKS: REQ-TC-178
fn is_latch_select(f: &Function, s: &Shape, v: Value) -> bool {
    let la = latch_args(f, s);
    let hp = &f.blocks[s.l.header].params;
    la.iter().zip(hp).any(|(a, p)| {
        *a == v
            && f.blocks[s.main]
                .insts
                .iter()
                .any(|i| i.result == Some(v) && i.op == Opcode::Select && i.args[2] == *p)
    })
}

/// Instruction `k` of `bd` is computed in every iteration (its change predicate is
/// unbounded, or it has effects).
// TRLC-LINKS: REQ-TC-178
fn needs_always(bd: &BlockData, ch: &BTreeMap<Value, Ch>, k: usize) -> bool {
    match bd.insts[k].result {
        Some(r) => !matches!(ch.get(&r), Some(Some(_))),
        None => true,
    }
}

/// Cost of the group's values and of the instructions only they use (in the same block).
// TRLC-LINKS: REQ-TC-178
fn group_cost(f: &Function, bd: &BlockData, g: &[Cand]) -> u32 {
    let cone = group_cone(f, bd, g);
    cone.iter().map(|j| cost(&bd.insts[*j])).sum()
}

/// The group's values and the instructions only they use (indices in the same block).
// TRLC-LINKS: REQ-TC-178
fn group_cone(f: &Function, bd: &BlockData, g: &[Cand]) -> BTreeSet<usize> {
    let users = users_in(bd);
    let tu = term_uses(bd);
    let mut cone: BTreeSet<usize> = g.iter().map(|c| c.at).collect();
    let top = g.iter().map(|c| c.at).max().unwrap_or(0);
    let members = cone.clone();
    for j in (0..top).rev().filter(|j| !members.contains(j)) {
        let i = &bd.insts[j];
        let Some(r) = i.result else { continue };
        let us = users.get(&r).map(|v| v.as_slice()).unwrap_or(&[]);
        let mine = !us.is_empty() && us.iter().all(|u| cone.contains(u)) && !tu.contains(&r);
        if mine && movable(f, i) && !used_elsewhere(f, r, bd) {
            cone.insert(j);
        }
    }
    cone
}

/// `r` has a use outside block `bd`.
// TRLC-LINKS: REQ-TC-178
fn used_elsewhere(f: &Function, r: Value, bd: &BlockData) -> bool {
    f.blocks
        .iter()
        .filter(|b| !std::ptr::eq(*b, bd))
        .any(|b| b.insts.iter().any(|i| i.args.contains(&r)) || b.term.uses().contains(&r))
}

/// Applies the memo rewrite for `cands` (indices into the main block, ascending).
// TRLC-LINKS: REQ-TC-178
fn rewrite(f: &mut Function, s: &Shape, cands: Vec<Cand>) {
    let mut carried = Carried::new(f, s);
    let own = group_of(f, s, &cands);
    let old = std::mem::take(&mut f.blocks[s.main].insts);
    let mut out: Vec<Inst> = Vec::new();
    let mut subst: BTreeMap<Value, (Value, BTreeSet<Atom>)> = BTreeMap::new();
    for (k, mut i) in old.into_iter().enumerate() {
        rename(&mut i, &visible(&subst, own.get(&k)));
        let r = i.result;
        out.push(i);
        if let Some(c) = cands.iter().find(|c| c.at == k) {
            let e2 = carried.memoise(f, (r.unwrap(), &c.atoms), &mut out);
            subst.insert(r.unwrap(), (e2, c.atoms.clone()));
        }
    }
    let all = visible(&subst, None);
    f.blocks[s.main].insts = out;
    rename_term(&mut f.blocks[s.main].term, &all);
    rename_other_blocks(f, s.main, &all);
    carried.finish(f, s, &all);
}

/// Renames by `all` in every block but `main`.
// TRLC-LINKS: REQ-TC-178
fn rename_other_blocks(f: &mut Function, main: usize, all: &BTreeMap<Value, Value>) {
    let others = f
        .blocks
        .iter_mut()
        .enumerate()
        .filter(|(bi, _)| *bi != main);
    others.for_each(|(_, b)| loopcopy::subst_in(b, all));
}

/// The renaming an instruction of group `mine` sees: inside its own group's recomputation a
/// member reads the fresh value (equal to the carried one whenever the predicate holds).
// TRLC-LINKS: REQ-TC-178
fn visible(
    subst: &BTreeMap<Value, (Value, BTreeSet<Atom>)>,
    mine: Option<&BTreeSet<Atom>>,
) -> BTreeMap<Value, Value> {
    subst
        .iter()
        .filter(|(_, (_, g))| mine != Some(g))
        .map(|(a, (b, _))| (*a, *b))
        .collect()
}

/// The group (its predicate) of every instruction of the main block that belongs to a
/// group's recomputation.
// TRLC-LINKS: REQ-TC-178
fn group_of(f: &Function, s: &Shape, cands: &[Cand]) -> BTreeMap<usize, BTreeSet<Atom>> {
    let bd = &f.blocks[s.main];
    let mut by: BTreeMap<BTreeSet<Atom>, Vec<Cand>> = BTreeMap::new();
    for c in cands {
        by.entry(c.atoms.clone()).or_default().push(c.clone());
    }
    let mut out = BTreeMap::new();
    for (atoms, g) in by {
        for k in group_cone(f, bd, &g) {
            out.insert(k, atoms.clone());
        }
    }
    out
}

/// Replaces the operands of `i` by `subst`.
// TRLC-LINKS: REQ-TC-178
fn rename(i: &mut Inst, subst: &BTreeMap<Value, Value>) {
    for a in &mut i.args {
        if let Some(n) = subst.get(a) {
            *a = *n;
        }
    }
}

/// Replaces the values a terminator reads by `subst`.
// TRLC-LINKS: REQ-TC-178
fn rename_term(t: &mut Term, subst: &BTreeMap<Value, Value>) {
    let mut b = BlockData {
        params: vec![],
        insts: vec![],
        term: t.clone(),
        loop_count: None,
        prob: None,
        wcet_guard: None,
        private: Vec::new(),
    };
    loopcopy::subst_in(&mut b, subst);
    *t = b.term;
}

/// A new instruction without flags or immediate.
// TRLC-LINKS: REQ-TC-178
fn inst((r, t): (Value, Type), op: Opcode, args: Vec<Value>) -> Inst {
    Inst {
        result: Some(r),
        ty: Some(t),
        op,
        flags: Flags::default(),
        imm: Imm::None,
        args,
    }
}

/// The new carried header parameters: (parameter, entry argument, latch argument).
struct Carried {
    new: Vec<(Value, Value, Value)>,
    chv: BTreeMap<BTreeSet<Atom>, Value>,
    pending: BTreeMap<Value, Value>,
    prev: BTreeMap<Value, Value>,
    first: Option<Value>,
    t: Value,
    pre: usize,
}

impl Carried {
    /// Constants `true` in the preheader for the entry arguments.
    // TRLC-LINKS: REQ-TC-178
    fn new(f: &mut Function, s: &Shape) -> Carried {
        let t = push_const(f, s.l.pre, (Type::I1, 1));
        Carried {
            new: vec![],
            chv: BTreeMap::new(),
            pending: BTreeMap::new(),
            prev: BTreeMap::new(),
            first: None,
            t,
            pre: s.l.pre,
        }
    }

    /// A carried copy of `r`'s type (entry: zero; its latch argument comes later).
    // TRLC-LINKS: REQ-TC-178
    fn param(&mut self, f: &mut Function, r: Value) -> Value {
        let t = f.ty(r);
        let z = push_const(f, self.pre, (t, 0));
        let m = f.new_value(t);
        self.new.push((m, z, m));
        m
    }

    /// `E' = select ch, E, m` after `r` (the predicate's `or` computed once per atom set);
    /// returns `E'`.
    // TRLC-LINKS: REQ-TC-178
    fn memoise(
        &mut self,
        f: &mut Function,
        (r, atoms): (Value, &BTreeSet<Atom>),
        out: &mut Vec<Inst>,
    ) -> Value {
        let cv = match self.chv.get(atoms) {
            Some(v) => *v,
            None => {
                let v = self.or_chain(f, atoms, out);
                self.chv.insert(atoms.clone(), v);
                v
            }
        };
        let m = self.param(f, r);
        let e2 = f.new_value(f.ty(r));
        out.push(inst((e2, f.ty(r)), Opcode::Select, vec![cv, r, m]));
        self.latch_arg(m, e2);
        e2
    }

    /// Sets the latch argument of carried copy `m`.
    // TRLC-LINKS: REQ-TC-178
    fn latch_arg(&mut self, m: Value, v: Value) {
        self.pending.insert(m, v);
    }

    /// The `i1` parameter for `Prev(c)` or `First`.
    // TRLC-LINKS: REQ-TC-178
    fn flag(&mut self, f: &mut Function, a: Atom) -> Value {
        match a {
            Atom::Cur(c) => c,
            Atom::Prev(c) => *self.prev.entry(c).or_insert_with(|| {
                let p = f.new_value(Type::I1);
                self.new.push((p, self.t, c));
                p
            }),
            Atom::First => *self.first.get_or_insert_with(|| {
                let p = f.new_value(Type::I1);
                let z = push_const(f, self.pre, (Type::I1, 0));
                self.new.push((p, self.t, z));
                p
            }),
        }
    }

    /// `or` of the atoms' flags, appended to `out`.
    // TRLC-LINKS: REQ-TC-178
    fn or_chain(&mut self, f: &mut Function, atoms: &BTreeSet<Atom>, out: &mut Vec<Inst>) -> Value {
        let mut it = atoms.iter();
        let mut acc = self.flag(f, *it.next().unwrap());
        for a in it {
            let x = self.flag(f, *a);
            let r = f.new_value(Type::I1);
            out.push(inst((r, Type::I1), Opcode::Or, vec![acc, x]));
            acc = r;
        }
        acc
    }

    /// Adds the parameters to the header and their arguments to the preheader's and the
    /// latch's branches (latch arguments renamed by `subst`).
    // TRLC-LINKS: REQ-TC-178
    fn finish(self, f: &mut Function, s: &Shape, subst: &BTreeMap<Value, Value>) {
        let h = Block(s.l.header as u32);
        for (p, e, l) in self.new {
            let l = *self.pending.get(&p).unwrap_or(&l);
            let l = *subst.get(&l).unwrap_or(&l);
            f.blocks[s.l.header].params.push(p);
            push_arg(f, (s.l.pre, h), e);
            push_arg(f, (s.latch, h), l);
        }
    }
}

/// Appends `v` to the arguments of block `b`'s branch to `h`.
// TRLC-LINKS: REQ-TC-178
fn push_arg(f: &mut Function, (b, h): (usize, Block), v: Value) {
    for t in f.blocks[b].term.targets_mut() {
        if t.block == h {
            t.args.push(v);
        }
    }
}

/// A new constant at the end of block `b`.
// TRLC-LINKS: REQ-TC-178
fn push_const(f: &mut Function, b: usize, (t, n): (Type, i64)) -> Value {
    let r = f.new_value(t);
    f.blocks[b].insts.push(Inst {
        result: Some(r),
        ty: Some(t),
        op: Opcode::Const,
        flags: Flags::default(),
        imm: Imm::Int(n),
        args: vec![],
    });
    r
}
