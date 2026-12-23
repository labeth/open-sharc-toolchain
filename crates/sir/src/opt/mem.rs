// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Address-key analysis, block-local load CSE (`load_cse`), stack-slot type unification, and
//! stack-to-SSA promotion (`mem2reg`, docs/architecture.md).

use super::util::{apply_subst, int_consts, plain_inst, subst};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// Root of an address for [`load_cse`]: a symbol or an SSA value, plus a word offset.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Root {
    Sym(String),
    Val(Value),
}

// TRLC-LINKS: REQ-TC-053
/// Root and constant word offset of every address built by `addr` and `ptradd` with
/// constant offsets (through any number of them), in block order.
pub(super) fn address_keys(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
) -> BTreeMap<Value, (Root, i64)> {
    let mut key: BTreeMap<Value, (Root, i64)> = BTreeMap::new();
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        let Some(r) = i.result else { continue };
        let k = match (i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(s, o)) => Some((Root::Sym(s.clone()), *o)),
            (Opcode::PtrAdd, _) => consts.get(&i.args[1]).map(|c| {
                let k = key.get(&i.args[0]).cloned();
                let (root, o) = k.unwrap_or((Root::Val(i.args[0]), 0));
                (root, o.wrapping_add(*c))
            }),
            (Opcode::Bitcast, Imm::Int(_)) => key.get(&i.args[0]).cloned(),
            _ => None,
        };
        if let Some(k) = k {
            key.insert(r, k);
        }
    }
    key
}

// TRLC-LINKS: REQ-TC-144
/// Word ranges of indexed pointers ([`crate::span::index_spans`]): `ptradd b, x` with `x`
/// in a known range (a mask `x & m`, a remainder, a clamp through selects, a scaled index)
/// reaches only those offsets of the root of `b`. Ring buffers in a struct
/// (`d->buf[(i - k) & m]`) then provably miss the struct's other fields. Off with
/// `-fno-index-spans` (unless `-fcircbuf`).
pub(super) fn masked_spans(
    f: &Function,
    consts: &BTreeMap<Value, i64>,
    key_of: &dyn Fn(Value) -> (Root, i64),
) -> BTreeMap<Value, (Root, i64, i64)> {
    if f.attrs.no_index_spans && !f.attrs.circbuf {
        return BTreeMap::new();
    }
    crate::span::index_spans(f, consts, key_of)
}

// TRLC-LINKS: REQ-TC-053
/// Whether the access of `wb` words at `b` misses the `wa` words at key `ka`, by `b`'s
/// indexed range ([`masked_spans`]); `None` when `b` is not masked from the same root.
pub(super) fn span_misses(
    spans: &BTreeMap<Value, (Root, i64, i64)>,
    (ka, wa): (&(Root, i64), i64),
    (b, wb): (Value, i64),
) -> Option<bool> {
    let (root, lo, hi) = spans.get(&b)?;
    (*root == ka.0).then(|| ka.1 + wa <= *lo || *hi + wb <= ka.1)
}

/// Known-word state tracked across one block during [`load_cse`].
struct CseBlock<'a> {
    f: &'a Function,
    key: &'a BTreeMap<Value, (Root, i64)>,
    map: &'a mut BTreeMap<Value, Value>,
    known: BTreeMap<(Root, i64), (Type, Value)>,
}

impl CseBlock<'_> {
    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Resolves `v` to its `(Root, offset)` key.
    fn key_of(&self, v: Value) -> (Root, i64) {
        self.key.get(&v).cloned().unwrap_or((Root::Val(v), 0))
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Handles a non-volatile pointer load: reuses a known value or records this load.
    fn on_load(&mut self, i: &Inst) {
        let k = self.key_of(subst(self.map, i.args[0]));
        let t = i.ty.unwrap();
        let res = i.result.unwrap();
        match self.known.get(&k) {
            Some((kt, v)) if *kt == t => {
                self.map.insert(res, *v);
            }
            _ => {
                self.known.insert(k, (t, res));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Handles a non-volatile pointer store: kills overlapping/other-root words and records it.
    fn on_store(&mut self, i: &Inst) {
        let k = self.key_of(subst(self.map, i.args[0]));
        let v = subst(self.map, i.args[1]);
        let t = self.f.values[v.0 as usize];
        let w = t.words() as i64;
        self.known.retain(|kk, (kt, _)| {
            kk.0 == k.0 && (kk.1 + kt.words() as i64 <= k.1 || k.1 + w <= kk.1)
        });
        self.known.insert(k, (t, v));
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Processes one instruction in block order.
    fn step(&mut self, i: &Inst) {
        let is_plain_ptr =
            || !i.flags.vol && matches!(self.f.values[i.args[0].0 as usize], Type::Ptr(_));
        match i.op {
            Opcode::Load if is_plain_ptr() => self.on_load(i),
            Opcode::Store if is_plain_ptr() => self.on_store(i),
            Opcode::Call if i.flags.nomem => {}
            Opcode::Load | Opcode::Store => self.known.clear(),
            o if o.has_side_effects() || i.flags.vol => self.known.clear(),
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// Redundant load elimination within a block: a load from an address that an earlier load
/// of the same type read, or an earlier store wrote, with no possibly-aliasing store, call or
/// volatile access in between, reuses that value. Addresses are compared as root plus
/// constant offset (`addr sym + k`, `ptradd p, const`): one root and different offsets never
/// alias; different roots may, so a store kills every known word of other roots.
pub fn load_cse(f: &mut Function) {
    let consts = int_consts(f);
    let key = address_keys(f, &consts);
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    for b in &f.blocks {
        let mut st = CseBlock {
            f,
            key: &key,
            map: &mut map,
            known: BTreeMap::new(),
        };
        for i in &b.insts {
            st.step(i);
        }
    }
    apply_subst(f, &map);
}

// TRLC-LINKS: REQ-TC-204
/// Entry-block stack slots mapped to their word count.
fn entry_stack_slots(f: &Function) -> BTreeMap<Value, u32> {
    f.blocks[0]
        .insts
        .iter()
        .filter_map(|i| match (i.op, i.result, &i.imm) {
            (Opcode::Stack, Some(r), Imm::Int(n)) => Some((r, *n as u32)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-204
/// Returns the access type if operand `k` of `i` is a non-volatile whole-slot load or store.
fn slot_access_ty(f: &Function, i: &Inst, k: usize) -> Option<Type> {
    if i.flags.vol || k != 0 {
        return None;
    }
    match i.op {
        Opcode::Load => i.ty,
        Opcode::Store => Some(f.ty(i.args[1])),
        _ => None,
    }
}

/// Tracking state for finding type-punned stack slots that can unify onto one bitcastable type.
struct UnifyScan {
    words: BTreeMap<Value, u32>,
    ty: BTreeMap<Value, Option<Type>>,
    mixed: BTreeSet<Value>,
}

impl UnifyScan {
    // TRLC-LINKS: REQ-TC-204
    /// Records one operand use of `a` with access type `t` against `words`.
    fn record(&mut self, a: Value, t: Option<Type>) {
        let Some(&w) = self.words.get(&a) else {
            return;
        };
        let e = self.ty.entry(a).or_insert(t);
        let (Some(t), Some(s)) = (t, *e) else {
            *e = None;
            return;
        };
        if t.words() != w {
            *e = None;
        } else if t != s && crate::verify::bitcast_ok(t, s) {
            self.mixed.insert(a);
        } else if t != s {
            *e = None;
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// Extracts slots that had mixed, compatible bitcastable accesses.
    fn targets(self) -> BTreeMap<Value, Type> {
        self.mixed
            .iter()
            .filter_map(|s| self.ty.get(s).copied().flatten().map(|t| (*s, t)))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-204
/// Type punning through a local (`union { float f; unsigned u; }`, `*(unsigned *)&x`): an
/// entry-block slot accessed only by whole-slot loads and stores of types that bitcast into
/// each other gets one access type (the first one's); the other accesses go through
/// `bitcast`, so [`mem2reg`] can promote the slot (a bitcast is free in registers).
fn unify_slot_types(f: &mut Function) {
    let mut scan = UnifyScan {
        words: entry_stack_slots(f),
        ty: BTreeMap::new(),
        mixed: BTreeSet::new(),
    };
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        for (k, &a) in i.args.iter().enumerate() {
            scan.record(a, slot_access_ty(f, i, k));
        }
    }
    let target = scan.targets();
    if target.is_empty() {
        return;
    }
    for bi in 0..f.blocks.len() {
        rewrite_unified_block(f, bi, &target);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Inserts bitcasts around mismatched-type loads/stores on unified stack slots in block `bi`.
fn rewrite_unified_block(f: &mut Function, bi: usize, target: &BTreeMap<Value, Type>) {
    let mut k = 0;
    while k < f.blocks[bi].insts.len() {
        let i = f.blocks[bi].insts[k].clone();
        let Some(pair) = try_unify_inst(f, &i, target) else {
            k += 1;
            continue;
        };
        f.blocks[bi].insts.splice(k..=k, pair);
        k += 2;
    }
}

// TRLC-LINKS: REQ-TC-204
/// Rewrites a single mismatched-type load or store into a `[load, bitcast]` or `[bitcast, store]`.
fn try_unify_inst(f: &mut Function, i: &Inst, target: &BTreeMap<Value, Type>) -> Option<[Inst; 2]> {
    let st = i.args.first().and_then(|a| target.get(a)).copied()?;
    if i.flags.vol {
        return None;
    }
    match i.op {
        Opcode::Load if i.ty != Some(st) => {
            let t = i.ty?;
            let raw = f.new_value(st);
            let mut ld = i.clone();
            ld.result = Some(raw);
            ld.ty = Some(st);
            let bc = plain_inst((i.result, Some(t)), Opcode::Bitcast, vec![raw]);
            Some([ld, bc])
        }
        Opcode::Store if f.ty(i.args[1]) != st => {
            let v = f.new_value(st);
            let bc = plain_inst((Some(v), Some(st)), Opcode::Bitcast, vec![i.args[1]]);
            let mut stv = i.clone();
            stv.args[1] = v;
            Some([bc, stv])
        }
        _ => None,
    }
}

/// Slot-eligibility state scanned across `f` for [`mem2reg`].
struct SlotScan {
    words: BTreeMap<Value, u32>,
    slot_ty: BTreeMap<Value, Option<Type>>,
    bad: BTreeSet<Value>,
}

impl SlotScan {
    // TRLC-LINKS: REQ-TC-204
    /// Records an instruction operand use of `a` with optional access type `t`.
    fn record_arg(&mut self, a: Value, t: Option<Type>) {
        let Some(e) = self.slot_ty.get_mut(&a) else {
            return;
        };
        let Some(t) = t else {
            self.bad.insert(a);
            return;
        };
        if e.is_some_and(|x| x != t) || t.words() != self.words[&a] {
            self.bad.insert(a);
        }
        *e = Some(t);
    }

    // TRLC-LINKS: REQ-TC-204
    /// Returns the sorted list of promotable `(slot, type)` pairs.
    fn promotable(self) -> Vec<(Value, Type)> {
        let mut v: Vec<(Value, Type)> = self
            .slot_ty
            .iter()
            .filter(|(s, t)| !self.bad.contains(s) && t.is_some())
            .map(|(s, t)| (*s, t.unwrap()))
            .collect();
        v.sort_by_key(|x| x.0);
        v
    }
}

// TRLC-LINKS: REQ-TC-204
/// Finds entry-block stack slots accessed only via non-volatile whole-slot loads and stores.
fn collect_promotable_slots(f: &Function) -> Vec<(Value, Type)> {
    let words = entry_stack_slots(f);
    if words.is_empty() {
        return Vec::new();
    }
    let slot_ty = words.keys().map(|&r| (r, None)).collect();
    let mut scan = SlotScan {
        words,
        slot_ty,
        bad: BTreeSet::new(),
    };
    for b in &f.blocks {
        scan_block_slots(f, b, &mut scan);
    }
    scan.promotable()
}

// TRLC-LINKS: REQ-TC-204
/// Scans one block's instructions and terminator uses for stack-slot eligibility.
fn scan_block_slots(f: &Function, b: &BlockData, scan: &mut SlotScan) {
    for i in &b.insts {
        for (k, &a) in i.args.iter().enumerate() {
            scan.record_arg(a, slot_access_ty(f, i, k));
        }
    }
    for u in b
        .term
        .uses()
        .into_iter()
        .filter(|u| scan.slot_ty.contains_key(u))
    {
        scan.bad.insert(u);
    }
}

// TRLC-LINKS: REQ-TC-204
/// Computes dominance frontiers for all reachable blocks in `f`.
fn dominance_frontiers(
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    reachable: &BTreeSet<u32>,
) -> Vec<BTreeSet<u32>> {
    let mut df = vec![BTreeSet::new(); idom.len()];
    for (b, bpreds) in preds.iter().enumerate() {
        if !reachable.contains(&(b as u32)) {
            continue;
        }
        let ps: Vec<Block> = bpreds
            .iter()
            .copied()
            .filter(|p| reachable.contains(&p.0))
            .collect();
        if ps.len() >= 2 {
            add_frontiers_for_join(&mut df, idom, (b, &ps));
        }
    }
    df
}

// TRLC-LINKS: REQ-TC-204
/// Walks up the dominator tree from each predecessor of join block `b`, adding `b` to `df`.
fn add_frontiers_for_join(
    df: &mut [BTreeSet<u32>],
    idom: &[Option<Block>],
    (b, ps): (usize, &[Block]),
) {
    for &p in ps {
        walk_frontier(df, idom, (b, p));
    }
}

// TRLC-LINKS: REQ-TC-204
/// Walks up the dominator chain from predecessor `p` to `idom[b]`, recording `b` in `df`.
fn walk_frontier(df: &mut [BTreeSet<u32>], idom: &[Option<Block>], (b, mut r): (usize, Block)) {
    while Some(r) != idom[b] {
        df[r.0 as usize].insert(b as u32);
        let Some(x) = idom[r.0 as usize] else {
            break;
        };
        r = x;
    }
}

/// Block-parameter placement data built during [`mem2reg`].
struct PhiPlacement {
    phis: BTreeMap<(u32, usize), Value>,
    phi_order: Vec<Vec<usize>>,
}

// TRLC-LINKS: REQ-TC-204
/// Places block parameters at iterated dominance frontiers for all promotable `slots`.
fn place_phis(f: &mut Function, slots: &[(Value, Type)], df: &[BTreeSet<u32>]) -> PhiPlacement {
    let mut out = PhiPlacement {
        phis: BTreeMap::new(),
        phi_order: vec![Vec::new(); f.blocks.len()],
    };
    for (si, &(s, t)) in slots.iter().enumerate() {
        place_slot_phis(f, (si, s, t), (df, &mut out));
    }
    out
}

// TRLC-LINKS: REQ-TC-204
/// Places iterated-dominance-frontier block parameters for one stack slot.
fn place_slot_phis(
    f: &mut Function,
    (si, s, t): (usize, Value, Type),
    (df, out): (&[BTreeSet<u32>], &mut PhiPlacement),
) {
    let mut work: Vec<u32> = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            b.insts
                .iter()
                .any(|i| i.op == Opcode::Store && i.args[0] == s)
        })
        .map(|(bi, _)| bi as u32)
        .collect();
    let mut has: BTreeSet<u32> = BTreeSet::new();
    let mut seen: BTreeSet<u32> = work.iter().copied().collect();
    while let Some(x) = work.pop() {
        let targets: Vec<u32> = df[x as usize]
            .iter()
            .copied()
            .filter(|&y| y != 0 && has.insert(y))
            .collect();
        for y in targets {
            let p = f.add_param(Block(y), t);
            out.phis.insert((y, si), p);
            out.phi_order[y as usize].push(si);
            work.extend(seen.insert(y).then_some(y));
        }
    }
}

// TRLC-LINKS: REQ-TC-204
/// Builds initial zero/undef constants at entry for each slot; returns `None` for non-scalar slots.
fn init_undef_consts(f: &mut Function, slots: &[(Value, Type)]) -> Option<(Vec<Value>, Vec<Inst>)> {
    let mut undef = Vec::new();
    let mut consts = Vec::new();
    for &(_, t) in slots {
        let v = f.new_value(t);
        let inst = match t {
            Type::Acc => plain_inst((Some(v), Some(t)), Opcode::AccZero, vec![]),
            Type::Circ(_) | Type::V2(_) => return None,
            _ => Inst {
                result: Some(v),
                ty: Some(t),
                op: Opcode::Const,
                flags: Flags::default(),
                imm: Imm::Int(0),
                args: vec![],
            },
        };
        consts.push(inst);
        undef.push(v);
    }
    Some((undef, consts))
}

// TRLC-LINKS: REQ-TC-204
/// Builds dominator-tree children lists for reachable blocks.
fn dom_children(idom: &[Option<Block>], reachable: &BTreeSet<u32>) -> Vec<Vec<u32>> {
    let mut children = vec![Vec::new(); idom.len()];
    for (b, d) in idom.iter().enumerate().skip(1) {
        if let Some(p) = d.filter(|_| reachable.contains(&(b as u32))) {
            children[p.0 as usize].push(b as u32);
        }
    }
    children
}

/// Shared context for dominator-tree renaming in [`mem2reg`].
struct RenameCtx<'a> {
    pos: &'a BTreeMap<Value, usize>,
    placed: &'a PhiPlacement,
    children: &'a [Vec<u32>],
}

// TRLC-LINKS: REQ-TC-204
/// Renames loads/stores of promoted slots over the dominator tree and returns value replacements.
fn rename_blocks(f: &mut Function, ctx: &RenameCtx, undef: &[Value]) -> BTreeMap<Value, Value> {
    let mut map = BTreeMap::new();
    let mut stack: Vec<(u32, Vec<Value>)> = vec![(0, undef.to_vec())];
    while let Some((b, mut cur)) = stack.pop() {
        rename_one_block(f, ctx, (b, &mut cur, &mut map));
        for &c in ctx.children[b as usize].iter().rev() {
            stack.push((c, cur.clone()));
        }
    }
    map
}

// TRLC-LINKS: REQ-TC-204
/// Rewrites instructions and successor branch arguments for one block during [`mem2reg`] renaming.
fn rename_one_block(
    f: &mut Function,
    ctx: &RenameCtx,
    (b, cur, map): (u32, &mut [Value], &mut BTreeMap<Value, Value>),
) {
    for &si in &ctx.placed.phi_order[b as usize] {
        cur[si] = ctx.placed.phis[&(b, si)];
    }
    let insts = std::mem::take(&mut f.blocks[b as usize].insts);
    let mut kept = Vec::with_capacity(insts.len());
    for i in insts {
        match i.op {
            Opcode::Load if ctx.pos.contains_key(&i.args[0]) => {
                map.insert(i.result.unwrap(), cur[ctx.pos[&i.args[0]]]);
            }
            Opcode::Store if ctx.pos.contains_key(&i.args[0]) => {
                cur[ctx.pos[&i.args[0]]] = i.args[1];
            }
            Opcode::Stack if i.result.is_some_and(|r| ctx.pos.contains_key(&r)) => {}
            _ => kept.push(i),
        }
    }
    f.blocks[b as usize].insts = kept;
    for t in f.blocks[b as usize].term.targets_mut() {
        t.args.extend(
            ctx.placed.phi_order[t.block.0 as usize]
                .iter()
                .map(|&si| cur[si]),
        );
    }
}

// TRLC-LINKS: REQ-TC-204
/// Supplies undefined arguments on branches from unreachable blocks and strips promoted slot uses.
fn patch_unreachable(
    f: &mut Function,
    (reachable, pos): (&BTreeSet<u32>, &BTreeMap<Value, usize>),
    (phi_order, undef): (&[Vec<usize>], &[Value]),
) {
    for (b, blk) in f.blocks.iter_mut().enumerate() {
        if reachable.contains(&(b as u32)) {
            continue;
        }
        for t in blk.term.targets_mut() {
            t.args
                .extend(phi_order[t.block.0 as usize].iter().map(|&si| undef[si]));
        }
        blk.insts
            .retain(|i| !i.args.iter().any(|a| pos.contains_key(a)));
    }
}

// TRLC-LINKS: REQ-TC-204
/// Promotes entry-block stack slots that are only loaded and stored (never escaping, one
/// type, non-volatile) to SSA values with block parameters (Cytron et al., "Efficiently
/// Computing Static Single Assignment Form", 1991).
pub fn mem2reg(f: &mut Function) {
    unify_slot_types(f);
    let slots = collect_promotable_slots(f);
    if slots.is_empty() {
        return;
    }
    let idom = idoms(f);
    let preds = f.preds();
    let reachable: BTreeSet<u32> = f.rpo().iter().map(|b| b.0).collect();
    let df = dominance_frontiers((&idom, &preds), &reachable);
    let placed = place_phis(f, &slots, &df);
    let Some((undef, mut entry)) = init_undef_consts(f, &slots) else {
        return;
    };
    let pos: BTreeMap<Value, usize> = slots.iter().enumerate().map(|(k, s)| (s.0, k)).collect();
    let children = dom_children(&idom, &reachable);
    let ctx = RenameCtx {
        pos: &pos,
        placed: &placed,
        children: &children,
    };
    let map = rename_blocks(f, &ctx, &undef);
    patch_unreachable(f, (&reachable, &pos), (&placed.phi_order, &undef));
    entry.append(&mut f.blocks[0].insts);
    f.blocks[0].insts = entry;
    apply_subst(f, &map);
}
