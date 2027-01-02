// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Redundant loads ([`load_cse`], docs/architecture.md): known words of one block, across guards and between
//! neighbouring vector maps, and the words that stores through other indices cannot reach.

use super::{address_keys, Root};
use crate::ir::*;
use crate::opt::promote::{distinct_objects, loop_mem, object_of, LoopMem, Obj};
use crate::opt::util::{apply_subst, int_consts, subst};
use crate::verify::{dominates, idoms};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::RangeInclusive;

/// The root and the offset of each known address.
type Keys = BTreeMap<Value, (Root, i64)>;
/// Words whose value is known: the type of the access and the value.
type Known = BTreeMap<(Root, i64), (Type, Value)>;
/// Pairs of addresses that never reach the same word.
type Apart = BTreeSet<(Value, Value)>;
/// The first address `base + index` of a block for every base and index.
type Indexed = BTreeMap<(Value, Value), Value>;

/// Known-word state tracked across one block during [`load_cse`].
pub(super) struct CseBlock<'a> {
    pub(super) f: &'a Function,
    pub(super) key: &'a Keys,
    pub(super) separate: Apart,
    pub(super) map: &'a mut BTreeMap<Value, Value>,
    pub(super) known: Known,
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
            if let ((Root::Val(a), 0), (Root::Val(b), 0)) = (kk, &k) {
                if w == 1 && kt.words() == 1 && self.separate.contains(&(*a, *b)) {
                    return true;
                }
            }
            kk.0 == k.0 && (kk.1 + kt.words() as i64 <= k.1 || k.1 + w <= kk.1)
        });
        self.known.insert(k, (t, v));
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// Processes one instruction in block order.
    pub(super) fn step(&mut self, i: &Inst) {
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

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// What the successors of block `b` start with. In `if (*p < limit) *p += step`, the
    /// compare already needs the old value. Carry only its operands, never through a join.
    fn carried(mut self, b: &BlockData, preds: &[Vec<Block>]) -> Vec<(Block, Known)> {
        let (Term::CondBr(c, yes, no), Some(cmp)) = (&b.term, b.insts.last()) else {
            return Vec::new();
        };
        if cmp.op != Opcode::Cmp || cmp.result != Some(*c) {
            return Vec::new();
        }
        self.known.retain(|_, (_, v)| cmp.args.contains(v));
        if self.known.is_empty() {
            return Vec::new();
        }
        [yes.block, no.block]
            .into_iter()
            .filter(|t| preds[t.0 as usize].len() == 1)
            .filter_map(|t| Some((t, self.wanted(t)?)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-214
    /// The known words to carry into block `t`. Avoid extending live ranges across unrelated
    /// work without profile data. A guarded tap often reloads its index first.
    fn wanted(&self, t: Block) -> Option<Known> {
        if self.f.attrs.heat.is_some() {
            return Some(self.known.clone());
        }
        let mut insts = self.f.block(t).insts.iter();
        let load = insts
            .find(|i| i.op != Opcode::PtrAdd)
            .filter(|i| i.op == Opcode::Load)?;
        let key = self.key_of(load.args[0]);
        let value = *self.known.get(&key)?;
        Some(BTreeMap::from([(key, value)]))
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// A pointer at a variable index.
fn is_row(i: &Inst, consts: &BTreeMap<Value, i64>) -> bool {
    i.op == Opcode::PtrAdd && !consts.contains_key(&i.args[1])
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// A pure integer operation of an index, or an address.
fn is_index_part(i: &Inst) -> bool {
    use Opcode::*;
    let integer = matches!(i.ty, Some(Type::I32 | Type::U32));
    matches!(i.op, Addr | PtrAdd) || (integer && matches!(i.op, Const | Conv | Add | Mul))
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// A table row often has a separate `base + index * stride` for each field.
/// Number pure index expressions locally, but only share the resulting row pointer.
/// Then `address_keys` sees the same root for all constant field offsets.
fn share_rows(f: &mut Function, consts: &BTreeMap<Value, i64>) {
    let mut replace = BTreeMap::new();
    let several = |b: &&BlockData| b.insts.iter().filter(|i| is_row(i, consts)).count() > 1;
    for b in f.blocks.iter().filter(several) {
        let number = number_index_parts(b);
        let rows = b.insts.iter().filter(|i| is_row(i, consts));
        replace.extend(rows.filter_map(|i| Some((i.result?, *number.get(&i.result?)?))));
    }
    apply_subst(f, &replace);
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// The index parts of block `b` that repeat an earlier one, mapped to the first.
fn number_index_parts(b: &BlockData) -> BTreeMap<Value, Value> {
    let mut known = BTreeMap::new();
    let mut number = BTreeMap::new();
    for i in b.insts.iter().filter(|i| is_index_part(i)) {
        let v = i.result.unwrap();
        let args: Vec<_> = i.args.iter().map(|a| *number.get(a).unwrap_or(a)).collect();
        let first = *known
            .entry((i.op, i.ty, &i.imm, i.flags, args))
            .or_insert(v);
        if first != v {
            number.insert(v, first);
        }
    }
    number
}

/// The indexed addresses of block `id` and the keys of all addresses.
struct WordCx<'a> {
    f: &'a Function,
    id: Block,
    key: &'a Keys,
    addresses: &'a Indexed,
}

impl WordCx<'_> {
    // TRLC-LINKS: REQ-TC-143, REQ-TC-144
    /// Whether the block has a store that another index could keep away from a load.
    fn worthwhile(&self) -> bool {
        let attrs = &self.f.attrs;
        let ranged = !attrs.no_index_spans || attrs.circbuf;
        let mut insts = self.f.block(self.id).insts.iter();
        ranged && self.addresses.len() > 1 && insts.any(|i| i.op == Opcode::Store)
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-144
    fn is_index(&self, v: Value) -> bool {
        self.addresses.keys().any(|&(_, i)| i == v)
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-144
    /// Block `g` enters this block only over the true edge of its test `x < delta`.
    fn tests_above_zero(&self, g: &BlockData, (delta, cfg): (Value, &Cfg)) -> bool {
        let (Term::CondBr(c, yes, no), Some(cmp)) = (&g.term, g.insts.last()) else {
            return false;
        };
        let less = (cmp.op, &cmp.imm, cmp.result) == (Opcode::Cmp, &Imm::Cond(Cond::Lt), Some(*c));
        if !less || cmp.args[1] != delta {
            return false;
        }
        let own_edge = ![no.block, Block(0)].contains(&yes.block)
            && cfg.preds[yes.block.0 as usize].len() == 1;
        own_edge && dominates(&cfg.dom, yes.block, self.id)
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-144
    /// The addresses of index `i`: the key of the base and the address.
    fn at(&self, i: Value) -> impl Iterator<Item = ((Root, i64), Value)> + '_ {
        let base = |v: Value| self.key.get(&v).cloned().unwrap_or((Root::Val(v), 0));
        self.addresses
            .iter()
            .filter(move |((_, j), _)| *j == i)
            .map(move |(&(a, _), &p)| (base(a), p))
    }

    // TRLC-LINKS: REQ-TC-143, REQ-TC-144
    /// Adds the pairs of addresses at `index` and at `other`, which lies `offsets` above it,
    /// whose bases have another distance.
    fn add_apart(
        &self,
        out: &mut Apart,
        (index, other): (Value, Value),
        offsets: RangeInclusive<i64>,
    ) {
        for ((root, x), p) in self.at(index) {
            let same_object = self.at(other).filter(|((r, _), _)| *r == root);
            let apart = same_object
                .filter(|((_, y), _)| !offsets.contains(&(x.wrapping_sub(*y) as u32 as i64)));
            out.extend(apart.flat_map(|(_, q)| [(p, q), (q, p)]));
        }
    }
}

/// Predecessors and dominators of a function.
struct Cfg {
    preds: Vec<Vec<Block>>,
    dom: Vec<Option<Block>>,
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-144
/// Cancel a common word index across stores. For `base[i]` and `other[i+d]`
/// the only aliasing distance is `base - other` modulo 2^32. A dominating
/// unsigned `x < d` excludes zero, even when the common index wraps.
fn separate_words(cx: &WordCx) -> Apart {
    let mut out = BTreeSet::new();
    if !cx.worthwhile() {
        return out;
    }
    let f = cx.f;
    let mut ranges = None;
    let mut cfg = None;
    let insts = f.block(cx.id).insts.iter();
    for add in insts.filter(|i| i.op == Opcode::Add && i.ty == Some(Type::U32)) {
        let sum = add.result.unwrap();
        let (index, delta) = (add.args[0], add.args[1]);
        if !cx.is_index(sum) || !cx.is_index(index) {
            continue;
        }
        let (mut lo, hi) = ranges
            .get_or_insert_with(|| crate::span::Ranges::new(f))
            .range(delta)
            .unwrap();
        if lo == 0 {
            let cfg = cfg.get_or_insert_with(|| Cfg {
                preds: f.preds(),
                dom: idoms(f),
            });
            let positive = |g: &BlockData| cx.tests_above_zero(g, (delta, cfg));
            lo = i64::from(f.blocks.iter().any(positive));
        }
        cx.add_apart(&mut out, (index, index), 0..=0);
        cx.add_apart(&mut out, (index, sum), lo..=hi);
    }
    out
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// Repeated a[k] expressions can each have their own conversion to a
/// signed word offset. Group identical base/index pairs (in `key` too) before checking
/// which stores through different indices can preserve a load.
fn indexed_addresses(
    f: &Function,
    b: &BlockData,
    (consts, key): (&BTreeMap<Value, i64>, &mut Keys),
) -> Indexed {
    let mut indices = BTreeMap::new();
    let mut addresses = BTreeMap::new();
    for i in &b.insts {
        if i.op == Opcode::Conv && i.ty == Some(Type::I32) && f.ty(i.args[0]) == Type::U32 {
            indices.insert(i.result.unwrap(), i.args[0]);
        } else if is_row(i, consts) {
            let index = *indices.get(&i.args[1]).unwrap_or(&i.args[1]);
            let p = i.result.unwrap();
            let first = addresses.entry((i.args[0], index)).or_insert(p);
            key.insert(p, (Root::Val(*first), 0));
        }
    }
    addresses
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-214
/// Redundant load elimination within a block and across guards: a load from an
/// address that an earlier load of the same type read, or an earlier store wrote, with no possibly-aliasing store, call or
/// volatile access in between, reuses that value. Addresses are compared as root plus
/// constant offset (`addr sym + k`, `ptradd p, const`): one root and different offsets never
/// alias. Different roots may alias unless their indexed words are provably separate.
pub fn load_cse(f: &mut Function) {
    let consts = int_consts(f);
    // The interchange mutation needs separate SSA addresses for loads and
    // stores of the same state word. Sharing their row would mask the bug.
    if !crate::opt::inject::on("interchange_group_per_value") {
        share_rows(f, &consts);
    }
    let mut key = address_keys(f, &consts);
    let mut separate = BTreeMap::new();
    for (bi, b) in f.blocks.iter().enumerate() {
        let addresses = indexed_addresses(f, b, (&consts, &mut key));
        let id = Block(bi as u32);
        let cx = WordCx {
            f,
            id,
            key: &key,
            addresses: &addresses,
        };
        separate.insert(id, separate_words(&cx));
    }
    let mut map: BTreeMap<Value, Value> = BTreeMap::new();
    let preds = f.preds();
    let mut guards = BTreeMap::new();
    for id in f.rpo() {
        let b = f.block(id);
        let mut st = CseBlock {
            f,
            key: &key,
            separate: separate.remove(&id).unwrap_or_default(),
            map: &mut map,
            known: guards.remove(&id).unwrap_or_default(),
        };
        for i in &b.insts {
            st.step(i);
        }
        guards.extend(st.carried(b, &preds));
    }
    if f.attrs.heat.is_some() {
        reuse_map_setup(f, &preds, &mut map);
    }
    apply_subst(f, &map);
}

/// A vector map with the blocks beside it that may hold address set-up.
struct MapLoop {
    lp: LoopMem,
    before: usize,
    after: usize,
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Up to four steps of `next` from block `b`.
fn walk(b: usize, next: impl Fn(usize) -> Option<usize>) -> usize {
    let blocks = std::iter::successors(Some(b), |b| next(*b));
    blocks.take(5).last().unwrap_or(b)
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// The loop with header `h`, if it is left at one place without calls: `before`, above blocks
/// that hold only constants, and `after`, below empty ones.
fn map_loop(
    f: &Function,
    (dom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<MapLoop> {
    dom[h]?;
    let lp = loop_mem(f, (dom, preds), h)?;
    if (lp.calls, lp.dedicated, lp.exits.len()) != (false, true, 1) {
        return None;
    }
    let before = walk(lp.e, |b| {
        let bare = f.blocks[b].insts.iter().all(|i| i.op == Opcode::Const);
        match preds[b][..] {
            [p] if bare && matches!(f.block(p).term, Term::Br(_)) => Some(p.0 as usize),
            _ => None,
        }
    });
    let after = walk(*lp.exits.first()?, |b| match &f.blocks[b].term {
        Term::Br(t) if f.blocks[b].insts.is_empty() => {
            let next = t.block.0 as usize;
            (preds[next].len() == 1).then_some(next)
        }
        _ => None,
    });
    let ordered = before != after && dominates(dom, Block(before as u32), Block(after as u32));
    ordered.then_some(MapLoop { lp, before, after })
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Address arithmetic, or a load of a word that no store of the loop can change.
fn is_setup(f: &Function, (obj, lp): (&[Obj], &LoopMem), i: &Inst) -> bool {
    let unchanged = |p| {
        let mut stores = lp.acc.iter().filter(|(_, _, store)| *store);
        stores.all(|&(q, _, _)| distinct_objects(obj, q, p))
    };
    match i.op {
        Opcode::Const | Opcode::Addr | Opcode::PtrAdd => true,
        Opcode::Mul => matches!(i.ty, Some(Type::I32 | Type::U32)),
        Opcode::Load => {
            let plain = !i.flags.vol && matches!(f.ty(i.args[0]), Type::Ptr(_));
            plain && unchanged(i.args[0])
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Maps each instruction that repeats an earlier one to that one's result.
fn share_repeated<'a>(insts: impl Iterator<Item = &'a Inst>, map: &mut BTreeMap<Value, Value>) {
    let mut known = Vec::<&Inst>::new();
    for i in insts {
        let Some(v) = i.result else { break };
        let now = |i: &Inst| -> Vec<_> { i.args.iter().map(|&a| subst(map, a)).collect() };
        let same = |p: &&&Inst| {
            (p.op, p.ty, &p.imm, p.flags) == (i.op, i.ty, &i.imm, i.flags) && now(p) == now(i)
        };
        if let Some(prev) = known.iter().find(same) {
            map.insert(v, prev.result.unwrap());
        } else {
            known.push(i);
        }
    }
}

// TRLC-LINKS: REQ-TC-143, REQ-TC-213
/// Adjacent vector maps often select two rows with the same index and gain.
/// Keep the common address arithmetic and loads only if every intervening
/// store writes a different object. LoopMem excludes volatile ops and calls.
fn reuse_map_setup(f: &Function, preds: &[Vec<Block>], map: &mut BTreeMap<Value, Value>) {
    let is_map = |h: &usize| f.blocks[*h].insts.iter().any(|i| i.flags.vector_for);
    let headers: Vec<usize> = (0..f.blocks.len()).filter(is_map).collect();
    if headers.len() < 2 {
        return;
    }
    let dom = idoms(f);
    let obj = object_of(f);
    for h in headers {
        let Some(m) = map_loop(f, (&dom, preds), h) else {
            continue;
        };
        let setup = |i: &&Inst| is_setup(f, (&obj, &m.lp), i);
        let first = f.blocks[m.before].insts.iter();
        if first.len() <= 32 && first.clone().all(|i| setup(&i)) {
            let again = f.blocks[m.after].insts.iter().take_while(setup);
            share_repeated(first.chain(again), map);
        }
    }
}
