// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Address-key analysis, constant tables, words of local arrays, stack-slot type unification,
//! and stack-to-SSA promotion (`mem2reg`, docs/architecture.md). Redundant loads are in
//! [`cse`], loads and stores beside a guard in [`guarded`].

use super::util::{apply_subst, int_consts, plain_inst};
use crate::ir::*;
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

mod cse;
mod guarded;
pub use cse::load_cse;
pub(super) use guarded::{fold_store_reset, share_guarded_address, share_wrap_length};

/// Root of an address for [`load_cse`]: a symbol or an SSA value, plus a word offset.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Root {
    Sym(String),
    Val(Value),
}

// TRLC-LINKS: REQ-TC-053
/// Root and constant word offset of every address built by `addr` and `ptradd` with
/// constant offsets (through any number of them), in block order.
pub(crate) fn address_keys(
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

// TRLC-LINKS: REQ-TC-204
/// Inlined and unrolled filters expose constant offsets into local coefficient tables.
pub(super) fn fold_coefficients(
    f: &mut Function,
    tables: &BTreeMap<&str, &[InitWord]>,
    min_words: usize,
) -> bool {
    let keys = address_keys(f, &int_consts(f));
    let mut changed = false;
    for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        if i.op != Opcode::Load || i.ty != Some(Type::F32) || i.flags.vol {
            continue;
        }
        let Some((Root::Sym(name), offset)) = keys.get(&i.args[0]) else {
            continue;
        };
        let Some(InitWord::Word(bits)) = tables
            .get(name.as_str())
            .filter(|v| v.len() >= min_words)
            .and_then(|v| v.get(usize::try_from(*offset).ok()?))
        else {
            continue;
        };
        i.op = Opcode::Const;
        i.args.clear();
        i.imm = Imm::Int(i64::from(*bits));
        changed = true;
    }
    changed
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

/// A small local array with the values that hold addresses in it.
struct LocalArray<'a> {
    f: &'a Function,
    keys: &'a BTreeMap<Value, (Root, i64)>,
    slot: Value,
    words: u32,
    may: Vec<bool>,
}

/// An access of one instruction to a [`LocalArray`]: its type and the word, if it is known
/// and the access stays in it.
struct WordAccess {
    ty: Type,
    word: Option<i64>,
}

/// Loads replaced by the stored value, and instructions that are no longer needed (block,
/// position).
#[derive(Default)]
struct Forwarded {
    map: BTreeMap<Value, Value>,
    dead: BTreeSet<(usize, usize)>,
}

impl LocalArray<'_> {
    // TRLC-LINKS: REQ-TC-204, REQ-TC-214
    /// The access of `i`, if it reads or writes the array.
    fn access(&self, i: &Inst) -> Option<WordAccess> {
        let ty = slot_access_ty(self.f, i, 0)?;
        let addr = i.args[0];
        if !self.may[addr.0 as usize] {
            return None;
        }
        let word = match self.keys.get(&addr) {
            _ if addr == self.slot => Some(0),
            Some((Root::Val(s), off)) if *s == self.slot => Some(*off),
            _ => None,
        };
        let inside = |off: &i64| ty.words() == 1 && (0..i64::from(self.words)).contains(off);
        Some(WordAccess {
            ty,
            word: word.filter(inside),
        })
    }

    // TRLC-LINKS: REQ-TC-204, REQ-TC-214
    /// Forwards the stores of block `bi` within it. `stores`: word to the store's position and
    /// value.
    fn forward(&self, bi: usize, out: &mut Forwarded) {
        use Opcode::*;
        let mut stores = BTreeMap::new();
        for (j, i) in self.f.blocks[bi].insts.iter().enumerate() {
            if i.flags.vol || matches!(i.op, Call | CallInd | Intrin) {
                stores.clear();
                continue;
            }
            let Some(access) = self.access(i) else {
                continue;
            };
            let Some(word) = access.word else {
                stores.clear();
                continue;
            };
            if i.op == Store {
                let before = stores.insert(word, (j, i.args[1]));
                out.dead.extend(before.map(|(prev, _)| (bi, prev)));
                continue;
            }
            let stored = stores.get(&word).map(|&(_, v)| v);
            if let Some(v) = stored.filter(|v| self.f.ty(*v) == access.ty) {
                out.map.insert(i.result.unwrap(), v);
                out.dead.insert((bi, j));
            } else {
                stores.remove(&word);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-204, REQ-TC-214
/// A loop with a variable index keeps an array in memory even if another
/// block accesses only fixed words. Forward those stores within that block
/// and drop stores overwritten before anyone reads them. A dynamic access
/// through any derived pointer ends the proof for the entire array.
pub(super) fn forward_local_words(f: &mut Function) {
    let mut slots = entry_stack_slots(f);
    slots.retain(|_, n| (2..=16).contains(n));
    if slots.is_empty() {
        return;
    }
    let keys = address_keys(f, &int_consts(f));
    let mut out = Forwarded::default();
    for (slot, words) in slots {
        let Some(may) = crate::noalias::derived(f, slot) else {
            continue;
        };
        let array = LocalArray {
            f,
            keys: &keys,
            slot,
            words,
            may,
        };
        (0..f.blocks.len()).for_each(|bi| array.forward(bi, &mut out));
    }
    apply_subst(f, &out.map);
    for (bi, b) in f.blocks.iter_mut().enumerate() {
        let mut j = 0;
        b.insts.retain(|_| {
            j += 1;
            !out.dead.contains(&(bi, j - 1))
        });
    }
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
    mixed: BTreeMap<Value, Option<(Type, Block)>>,
    store: BTreeMap<Value, Block>,
}

/// One use of an address: the type of a whole-slot access, if it is one, whether it is a
/// load, and its block.
#[derive(Clone, Copy)]
struct SlotUse {
    ty: Option<Type>,
    load: bool,
    at: Block,
}

impl UnifyScan {
    // TRLC-LINKS: REQ-TC-204
    /// Keeps the store of slot `a` while it is the only one and comes before every load.
    fn note_store(&mut self, a: Value, at: Block) {
        if self.ty.contains_key(&a) {
            self.store.remove(&a);
        } else {
            self.store.insert(a, at);
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// Records the use `u` of address `a` against `words`.
    fn record(&mut self, a: Value, u: SlotUse, dom: &[Option<Block>]) {
        let Some(&w) = self.words.get(&a) else {
            return;
        };
        if !u.load {
            self.note_store(a, u.at);
        }
        let e = self.ty.entry(a).or_insert(u.ty);
        let (Some(t), Some(s)) = (u.ty, *e) else {
            *e = None;
            return;
        };
        let casts = t == s || crate::verify::bitcast_ok(t, s);
        if t.words() != w || !casts {
            *e = None;
        } else if t != s || self.mixed.contains_key(&a) {
            self.note_mixed(a, t, (u, dom));
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// Records an access of type `t` to a slot with accesses of more than one type. Do not
    /// extend a coefficient's live range across independent loops or move casts to multiple
    /// reaching stores.
    fn note_mixed(&mut self, a: Value, t: Type, (u, dom): (SlotUse, &[Option<Block>])) {
        let store = self.store.get(&a).copied();
        let Some(read) = self.mixed.get_mut(&a) else {
            let first = (u.load && store.is_some()).then_some((t, u.at));
            self.mixed.insert(a, first);
            return;
        };
        *read = read.filter(|&(ty, first)| {
            let shared = store.is_some_and(|s| share_cast(dom, s, (first, u.at)));
            u.load && t == ty && shared
        });
    }

    // TRLC-LINKS: REQ-TC-204
    /// Records the uses of block `at`.
    fn block(&mut self, f: &Function, at: Block, dom: &[Option<Block>]) {
        let mut converted = None;
        for i in &f.block(at).insts {
            for (k, &a) in i.args.iter().enumerate() {
                let u = SlotUse {
                    ty: slot_access_ty(f, i, k),
                    load: i.op == Opcode::Load,
                    at,
                };
                self.record(a, u, dom);
            }
            // Keep the bitcast at the read for a freshly converted float.
            // Casting at the store serializes a register copy behind RND.
            if i.op == Opcode::Store && Some(i.args[1]) == converted {
                self.store.remove(&i.args[0]);
            }
            converted = i
                .result
                .filter(|_| i.op == Opcode::Conv && i.ty == Some(Type::F32));
        }
    }

    // TRLC-LINKS: REQ-TC-204
    /// Extracts slots that had mixed, compatible bitcastable accesses.
    fn targets(self) -> BTreeMap<Value, Type> {
        self.mixed
            .iter()
            .filter_map(|(s, read)| self.ty[s].map(|t| (*s, read.map_or(t, |r| r.0))))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-204
/// Share within a dominated region or across different dominator subtrees
/// rooted at the copy. Keep casts local to successive sibling loops.
fn share_cast(dom: &[Option<Block>], store: Block, (mut first, other): (Block, Block)) -> bool {
    if crate::verify::dominates(dom, first, other) {
        return true;
    }
    while let Some(parent) = dom[first.0 as usize] {
        if parent == store {
            return !crate::verify::dominates(dom, first, other);
        }
        first = parent;
    }
    false
}

// TRLC-LINKS: REQ-TC-204
/// Type punning through a local (`union { float f; unsigned u; }`, `*(unsigned *)&x`): an
/// entry-block slot accessed only by whole-slot loads and stores of types that bitcast into
/// each other gets one access type; the other accesses go through
/// `bitcast`, so [`mem2reg`] can promote the slot (a bitcast is free in registers).
fn unify_slot_types(f: &mut Function, dom: &[Option<Block>]) {
    let mut scan = UnifyScan {
        words: entry_stack_slots(f),
        ty: BTreeMap::new(),
        mixed: BTreeMap::new(),
        store: BTreeMap::new(),
    };
    for bi in 0..f.blocks.len() {
        scan.block(f, Block(bi as u32), dom);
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
    let idom = idoms(f);
    unify_slot_types(f, &idom);
    let slots = collect_promotable_slots(f);
    if slots.is_empty() {
        return;
    }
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
