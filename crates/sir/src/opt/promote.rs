// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Pointer-object analysis (`Obj`, `AddrFacts`), loop memory geometry (`LoopMem`), and scalar
//! promotion of loop-invariant memory words (`promote_loop_memory`).

use super::cleanup::dce;
use super::inject;
use super::mem::{address_keys, masked_spans, mem2reg, span_misses, Root};
use super::round::{first_round, lead_around, FirstRound};
use super::sure::{SureWords, When};
use super::util::{collect_natural_body, int_consts, plain_inst};
use super::version::Assumed;
use crate::ir::*;
use crate::verify::{dominates, idoms};
use crate::witness::{HomeHint, Witness};
use std::collections::{BTreeMap, BTreeSet};

/// The object a pointer value points into, for [`promote_loop_memory`]: a global (the
/// pointer is `addr @g` plus any offset, possibly through block parameters whose incoming
/// values all point into the same global), or a stack slot. C forbids pointer arithmetic
/// from one object into another (C11 6.5.6p8), so pointers into different objects never
/// address the same word.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Obj {
    Top,
    Sym(String),
    Slot(Value),
    Unknown,
}

// TRLC-LINKS: REQ-TC-213
/// Lattice meet of two pointer objects.
fn meet(a: &Obj, b: &Obj) -> Obj {
    match (a, b) {
        (Obj::Top, x) | (x, Obj::Top) => x.clone(),
        (x, y) if x == y => x.clone(),
        _ => Obj::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-213
/// Object of every pointer value (optimistic fixed point over block parameters).
pub(crate) fn object_of(f: &Function) -> Vec<Obj> {
    objects(f)
}

// TRLC-LINKS: REQ-TC-213
/// Pointers `a` and `b` point into different known objects ([`Obj`]).
pub(crate) fn distinct_objects(obj: &[Obj], a: Value, b: Value) -> bool {
    let (oa, ob) = (&obj[a.0 as usize], &obj[b.0 as usize]);
    !matches!(oa, Obj::Unknown) && !matches!(ob, Obj::Unknown) && oa != ob
}

// TRLC-LINKS: REQ-TC-213
/// Initialises pointer-object lattice values: `Top` for pointers, `Unknown` for non-pointers
/// and function entry parameters.
fn init_objects(f: &Function) -> Vec<Obj> {
    let mut obj: Vec<Obj> = f
        .values
        .iter()
        .map(|t| {
            if matches!(t, Type::Ptr(_)) {
                Obj::Top
            } else {
                Obj::Unknown
            }
        })
        .collect();
    for p in &f.blocks[0].params {
        obj[p.0 as usize] = Obj::Unknown;
    }
    obj
}

// TRLC-LINKS: REQ-TC-213
/// Updates `obj[v]` to `o`, returning whether the entry changed.
fn update_obj(obj: &mut [Obj], v: Value, o: Obj) -> bool {
    if obj[v.0 as usize] == o {
        return false;
    }
    obj[v.0 as usize] = o;
    true
}

// TRLC-LINKS: REQ-TC-213
/// Propagates pointer objects through all pointer-typed instructions in `f`.
fn propagate_inst_objects(f: &Function, obj: &mut [Obj]) -> bool {
    let mut changed = false;
    for i in f.blocks.iter().flat_map(|b| b.insts.iter()) {
        let Some(r) = i.result else { continue };
        if !matches!(f.values[r.0 as usize], Type::Ptr(_)) {
            continue;
        }
        let o = match (i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(s, _)) => Obj::Sym(s.clone()),
            (Opcode::Stack, _) => Obj::Slot(r),
            (Opcode::PtrAdd, _) | (Opcode::Bitcast, Imm::Int(_)) => {
                obj[i.args[0].0 as usize].clone()
            }
            _ => Obj::Unknown,
        };
        changed |= update_obj(obj, r, o);
    }
    changed
}

// TRLC-LINKS: REQ-TC-213
/// Meets all incoming branch arguments for parameter `k` of block `bi`.
fn incoming_param_obj(f: &Function, obj: &[Obj], (bi, k): (usize, usize)) -> Obj {
    let mut o = Obj::Top;
    for t in f
        .blocks
        .iter()
        .flat_map(|pb| pb.term.targets())
        .filter(|t| t.block.0 as usize == bi)
    {
        o = meet(&o, &obj[t.args[k].0 as usize]);
    }
    o
}

// TRLC-LINKS: REQ-TC-213
/// Propagates pointer objects across non-entry block parameters.
fn propagate_param_objects(f: &Function, obj: &mut [Obj]) -> bool {
    let mut changed = false;
    for (bi, b) in f.blocks.iter().enumerate().skip(1) {
        for (k, &p) in b
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| matches!(f.values[p.0 as usize], Type::Ptr(_)))
        {
            let o = incoming_param_obj(f, obj, (bi, k));
            changed |= update_obj(obj, p, o);
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-213
/// Computes the pointer object for every SSA value in `f` via optimistic fixpoint iteration.
pub(super) fn objects(f: &Function) -> Vec<Obj> {
    let mut obj = init_objects(f);
    while propagate_inst_objects(f, &mut obj) | propagate_param_objects(f, &mut obj) {}
    obj.into_iter()
        .map(|o| if o == Obj::Top { Obj::Unknown } else { o })
        .collect()
}

/// Scalar promotion of loop-invariant memory words: in a loop without volatile accesses and
/// without calls other than `call.nomem` (libm functions, which touch no program memory), a word at a loop-invariant address (root plus constant offset, as in
/// [`load_cse`]) that every other access of the loop provably misses (same root and other
/// words, or pointers into different objects, see [`Obj`]; for a word only read, only the
/// stores count) is loaded once before the loop into a stack slot, accessed there inside the
/// loop, and, if the loop stores it, written back at the loop exits; [`mem2reg`] then turns
/// the slot into a register. Struct state such as `f->ic1` in a filter loop stays in a
/// register, and invariant fields such as a section count are loaded once.
///
/// A word that the loop may leave as it is stays in memory: written back unchanged it would undo
/// what an interrupt handler or the DMA put there meanwhile, and a pointer that the program does
/// not follow may be to a register ([`super::sure`]). When only a first round makes sure of the
/// accesses, a test before the load leads around the loop and the write-back if none begins.
// TRLC-LINKS: REQ-TC-053, REQ-TC-213
pub fn promote_loop_memory(f: &mut Function) {
    promote_with(f, &Assumed::new());
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-107, REQ-TC-213
/// [`promote_loop_memory`], also returning the promoted words as a witness for the
/// translation validator.
pub fn promote_loop_memory_witnessed(f: &mut Function) -> Witness {
    promote_with(f, &Assumed::new())
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-213
/// Promotion by sweeps over the loop forest: one sweep promotes every loop that has
/// candidates and shares no block with a loop promoted earlier in the sweep (an outer loop
/// waits for the sweep after its inner loops', when [`mem2reg`] has turned their slots into
/// registers and their preheader loads became accesses of the outer body). The number of
/// sweeps is bounded by the loop nesting depth plus one; `mem2reg` and `dce` run once per
/// sweep, not once per loop.
/// The promoted words are returned as a [`Witness`] (header, address, type).
pub(super) fn promote_with(f: &mut Function, assume: &Assumed) -> Witness {
    let limit = f.blocks.len() + 1;
    let mut w = Witness::default();
    for _ in 0..limit {
        if !promote_sweep(f, assume, &mut w.homes) {
            break;
        }
        mem2reg(f);
        dce(f);
    }
    w
}

/// Address facts of a function that the loop memory passes share: integer constants, the
/// root and constant offset of every address ([`address_keys`]), the word ranges of indexed
/// addresses ([`masked_spans`]) and the object of every pointer ([`objects`]).
pub(crate) struct AddrFacts {
    key: BTreeMap<Value, (Root, i64)>,
    spans: BTreeMap<Value, (Root, i64, i64)>,
    obj: Vec<Obj>,
    noalias: crate::noalias::NoAlias,
}

impl AddrFacts {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-213
    pub(crate) fn new(f: &Function) -> AddrFacts {
        let consts: BTreeMap<Value, i64> = int_consts(f);
        let key = address_keys(f, &consts);
        let key_of = |v: Value| key.get(&v).cloned().unwrap_or((Root::Val(v), 0));
        let spans = masked_spans(f, &consts, &key_of);
        AddrFacts {
            key,
            spans,
            obj: objects(f),
            noalias: crate::noalias::NoAlias::of(f),
        }
    }

    /// The same facts without index spans.
    // TRLC-LINKS: REQ-TC-144
    fn without_spans(&self) -> AddrFacts {
        AddrFacts {
            key: self.key.clone(),
            spans: BTreeMap::new(),
            obj: self.obj.clone(),
            noalias: self.noalias.clone(),
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// Root and constant offset of address `v` (itself at offset 0 when unknown).
    pub(crate) fn key_of(&self, v: Value) -> (Root, i64) {
        self.key.get(&v).cloned().unwrap_or((Root::Val(v), 0))
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-361
    /// Masked index span `(root, lo, hi)` of address `v`, if known.
    pub(crate) fn span_of(&self, v: Value) -> Option<&(Root, i64, i64)> {
        self.spans.get(&v)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-213
    /// The access of type `ta` at `a` and the one of type `tb` at `b` share no word: same
    /// root and other offsets, `b` indexed within a span that misses `a`, a versioning test
    /// that proved it for the copy with header `h`, or pointers into different objects.
    pub(crate) fn disjoint(
        &self,
        (assume, h): (&Assumed, usize),
        (a, ta): (Value, Type),
        (b, tb): (Value, Type),
    ) -> bool {
        let (wa, wb) = (ta.words() as i64, tb.words() as i64);
        let (ka, kb) = (self.key_of(a), self.key_of(b));
        let same = (ka.0 == kb.0).then(|| ka.1 + wa <= kb.1 || kb.1 + wb <= ka.1);
        if let Some(miss) = span_misses(&self.spans, (&ka, wa), (b, wb)).or(same) {
            return miss;
        }
        // One access inside a `noalias` object, the other through a pointer not based on it.
        let apart = self.noalias.apart((&ka, wa), (&kb, wb));
        if apart || self.private_span((b, wb), &ka.0) || self.private_span((a, wa), &kb.0) {
            return true;
        }
        // Proved by the entry test of a versioned loop (`version_loops`).
        let assumed = matches!((&kb.0, wa), (Root::Val(p), 1)
            if assume.contains(&(h, ka.clone(), *p)));
        assumed || distinct_objects(&self.obj, a, b)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-213
    /// The indexed access of `words` words at `v` stays inside a `noalias` object that `other`
    /// is not based on. A store such as out[n & 1] is private only when the entire span,
    /// including the last access's width, fits the extent.
    fn private_span(&self, (v, words): (Value, i64), other: &Root) -> bool {
        self.span_of(v).is_some_and(|(root, lo, hi)| {
            self.noalias
                .separates(&(root.clone(), *lo), hi - lo + words, other)
        })
    }
}

/// A loop as the memory passes see it: header `h`, the single entry block `e` (which
/// branches to `h` unconditionally), the body blocks, the values they define, their memory
/// accesses (address, type, store), the exit blocks, whether every exit is entered only from
/// the body, and whether the body calls a `call.nomem` function. Loops with other calls or
/// volatile accesses have no `LoopMem`.
pub(crate) struct LoopMem {
    pub(crate) h: usize,
    pub(crate) e: usize,
    pub(crate) body: BTreeSet<usize>,
    pub(crate) defined: BTreeSet<Value>,
    pub(crate) acc: Vec<(Value, Type, bool)>,
    pub(crate) exits: BTreeSet<usize>,
    pub(crate) dedicated: bool,
    pub(crate) calls: bool,
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-213
/// The [`LoopMem`] of the loop with header `h`, if `h` heads a loop of that shape.
pub(crate) fn loop_mem(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<LoopMem> {
    let (e, body) = loop_body(f, (idom, preds), h)?;
    let (defined, acc, calls) = body_accesses(f, &body)?;
    // Exits: blocks outside the body entered from it.
    let exits: BTreeSet<usize> = body
        .iter()
        .flat_map(|b| f.blocks[*b].term.targets())
        .map(|t| t.block.0 as usize)
        .filter(|x| !body.contains(x))
        .collect();
    let dedicated = exits
        .iter()
        .all(|x| preds[*x].iter().all(|p| body.contains(&(p.0 as usize))));
    Some(LoopMem {
        h,
        e,
        body,
        defined,
        acc,
        exits,
        dedicated,
        calls,
    })
}

// TRLC-LINKS: REQ-TC-053
/// The single entry block (branching to `h` unconditionally) and the body blocks of the
/// natural loop with header `h`.
fn loop_body(
    f: &Function,
    (idom, preds): (&[Option<Block>], &[Vec<Block>]),
    h: usize,
) -> Option<(usize, BTreeSet<usize>)> {
    let (latches, entries): (Vec<usize>, Vec<usize>) = preds[h]
        .iter()
        .map(|p| p.0 as usize)
        .partition(|p| dominates(idom, Block(h as u32), Block(*p as u32)));
    let [e] = entries[..] else { return None };
    let enters = matches!(&f.blocks[e].term, Term::Br(t) if t.block.0 as usize == h);
    if latches.is_empty() || !enters {
        return None;
    }
    Some((e, collect_natural_body(preds, h, &latches)))
}

/// What a loop body defines and accesses: its values, its memory accesses (address, type,
/// store) and whether it calls a `call.nomem` function.
type BodyAccesses = (BTreeSet<Value>, Vec<(Value, Type, bool)>, bool);

/// Accumulator for [`body_accesses`].
struct AccessScan {
    defined: BTreeSet<Value>,
    acc: Vec<(Value, Type, bool)>,
    calls: bool,
}

impl AccessScan {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-143
    /// Records one instruction; returns `false` on volatile accesses or side-effecting ops.
    fn record_inst(&mut self, f: &Function, i: &Inst) -> bool {
        self.defined.extend(i.result);
        match i.op {
            Opcode::Load | Opcode::Store if i.flags.vol => return false,
            Opcode::Load => self.acc.push((i.args[0], i.ty.unwrap(), false)),
            Opcode::Store => self.acc.push((i.args[0], f.ty(i.args[1]), true)),
            Opcode::Call if i.flags.nomem => self.calls = true,
            o if o.has_side_effects() => return false,
            _ => {}
        }
        true
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-143
/// The [`BodyAccesses`] of `body`; `None` if it has volatile accesses or other calls.
fn body_accesses(f: &Function, body: &BTreeSet<usize>) -> Option<BodyAccesses> {
    let mut scan = AccessScan {
        defined: BTreeSet::new(),
        acc: Vec::new(),
        calls: false,
    };
    for &b in body {
        scan.defined.extend(f.blocks[b].params.iter().copied());
        if !f.blocks[b].insts.iter().all(|i| scan.record_inst(f, i)) {
            return None;
        }
    }
    Some((scan.defined, scan.acc, scan.calls))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-107, REQ-TC-213
/// One sweep of [`promote_with`]; whether it promoted anything. The promoted words are
/// added to `hints`.
fn promote_sweep(f: &mut Function, assume: &Assumed, hints: &mut Vec<HomeHint>) -> bool {
    let facts = AddrFacts::new(f);
    let idom = idoms(f);
    let preds = f.preds();
    // Blocks a promotion of this sweep changed (body, preheader, exits).
    let mut touched: BTreeSet<usize> = BTreeSet::new();
    let mut any = false;
    for h in 1..f.blocks.len() {
        let Some(lm) = loop_mem(f, (&idom, &preds), h) else {
            continue;
        };
        let blocks: Vec<usize> = lm
            .body
            .iter()
            .chain(&lm.exits)
            .copied()
            .chain([lm.e])
            .collect();
        if lm.acc.is_empty() || blocks.iter().any(|b| touched.contains(b)) {
            continue;
        }
        let cands = gated_candidates(f, (&facts, assume), &lm);
        if cands.is_empty() {
            continue;
        }
        let first = first_round(f, &lm);
        let sure = SureWords::new((f, &idom), &facts, &lm);
        let cands = sure_words(&sure, first.as_ref(), cands);
        if !cands.is_empty() {
            hints.extend(cands.iter().map(|c| HomeHint {
                header: lm.h as u32,
                addr: c.word.1,
                ty: c.word.2,
            }));
            promote_rewrite(f, (&facts, &lm), (cands, first));
            touched.extend(blocks);
            any = true;
        }
    }
    any
}

// TRLC-LINKS: REQ-TC-144, REQ-TC-695
/// [`promotion_candidates`], without the words that only index ranges prove disjoint when
/// the loop's register pressure plus the promoted words exceeds [`span_pressure`] (the
/// extra registers would be spilled to the stack), unless those words are [`scattered`].
fn gated_candidates(
    f: &Function,
    (facts, assume): (&AddrFacts, &Assumed),
    lm: &LoopMem,
) -> Vec<Cand> {
    let cands = promotion_candidates(f, (facts, assume), lm);
    if facts.spans.is_empty() {
        return cands;
    }
    let no_spans = facts.without_spans();
    let base = promotion_candidates(f, (&no_spans, assume), lm);
    if base.len() == cands.len() {
        return cands;
    }
    let live = crate::pressure::peak(f, &lm.body);
    if live + cands.len() > span_pressure() && !scattered(&cands) {
        base
    } else {
        cands
    }
}

/// Most 64-word spans the words of a loop may lie in and still stay in memory under
/// pressure: an access packs beside a computation only within -32..31 of an index register
/// (instruction type 4, PGR 9-17), and the backend's index windows (sharc-cc `window`) take a
/// spare index register per span.
pub(super) const WINDOW_SPANS: usize = 8;

// TRLC-LINKS: REQ-TC-695
/// The words of `cands` lie in more than [`WINDOW_SPANS`] 64-word spans of their roots: no
/// set of index windows reaches them, so every access left in memory takes an instruction of
/// its own, and promotion (with the allocator's spills in the frame's packable windows) is
/// cheaper than the pressure it adds (Faust structs whose state words sit between large
/// delay lines; research run9-ideas idea 5).
fn scattered(cands: &[Cand]) -> bool {
    let spans: BTreeSet<(&Root, i64)> = cands.iter().map(|c| (&c.0 .0, c.0 .1 >> 6)).collect();
    spans.len() > WINDOW_SPANS
}

/// Most R-values live in a loop body (before promotion, plus the promoted words) for which
/// promotion uses index spans: `SIR_SPAN_PRESSURE` or 48.
// TRLC-LINKS: REQ-TC-144
pub(super) fn span_pressure() -> usize {
    std::env::var("SIR_SPAN_PRESSURE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(48)
}

/// A promotion candidate: the word's key, an address of it, its type, whether the loop
/// stores it.
type Cand = ((Root, i64), Value, Type, bool);

// TRLC-LINKS: REQ-TC-053, REQ-TC-213
/// Returns whether candidate `c` is blocked because it is a stored `f40` word.
fn f40_store_blocked(c: &Cand, f40_store_ok: bool) -> bool {
    c.2 == Type::F40 && c.3 && !f40_store_ok
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-213
/// Returns whether candidate `c` is provably disjoint from all conflicting accesses in `lm`.
/// `incoming`: its root is a pointer that the caller passed.
fn cand_disjoint(
    (facts, assume): (&AddrFacts, &Assumed),
    lm: &LoopMem,
    (c, incoming): (&Cand, bool),
) -> bool {
    let (k, a, t, stored) = c;
    if *stored && !lm.dedicated {
        return false;
    }
    let conflicting =
        |&&(b, _, sb): &&(Value, Type, bool)| facts.key_of(b) != *k && (sb || *stored);
    lm.acc.iter().filter(conflicting).all(|&(b, tb, _)| {
        let frame = incoming && matches!(facts.obj[b.0 as usize], Obj::Slot(_));
        frame || facts.disjoint((assume, lm.h), (*a, *t), (b, tb))
    })
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-213
/// The words of loop `lm` that promotion keeps in registers.
fn promotion_candidates(
    f: &Function,
    (facts, assume): (&AddrFacts, &Assumed),
    lm: &LoopMem,
) -> Vec<Cand> {
    let (mut cands, rejected) = candidate_words(f, facts, lm);
    // A stored f40 word is not promoted. Writing back a value that the loop did not store is
    // never a no-op for it, since an f40 load ignores bits 31-8 of the second word (sir layout;
    // docs/open-questions.md compiler section 22); [`sure_words`] keeps such words out too.
    let f40_store_ok = inject::on("promote_f40_store");
    cands.retain(|c| !rejected.contains(&c.0) && !f40_store_blocked(c, f40_store_ok));
    let hot = hot_keys(f, facts, lm);
    // A call splits the loop body: the lanes' operations around it cannot share a SIMD
    // region, so their words are promoted as usual.
    let paired = if lm.calls {
        BTreeSet::new()
    } else {
        paired_lane_words(f)
    };
    cands.retain(|c| hot.contains(&c.0) && !paired.contains(&c.0));
    cands.retain(|c| {
        // A pointer passed by the caller cannot point into this invocation's stack frame.
        let incoming = matches!(&c.0 .0, Root::Val(p) if f.params().contains(p));
        cand_disjoint((facts, assume), lm, (c, incoming))
    });
    cands
}

// TRLC-LINKS: REQ-TC-176
/// Appends the stride-2 lane offsets of `l` (on parameter object `base`) into `out`.
fn add_lane_words(base: Value, l: &Lanes, out: &mut BTreeSet<(Root, i64)>) {
    for (_, &o) in l.offs.iter().enumerate().filter(|&(k, _)| l.stride(k) == 2) {
        out.extend((0..l.width).map(|i| (Root::Val(base), i64::from(o + 2 * i))));
    }
}

// TRLC-LINKS: REQ-TC-176
/// The words of interleaved lane pairs (`lanes` with stride 2 on a parameter's object): they
/// stay in memory, where one SIMD access moves the word of both lanes, instead of taking a
/// register each through the loop (`SIR_LANE_PROMOTE=1` promotes them like other words).
/// Used for loops without calls.
fn paired_lane_words(f: &Function) -> BTreeSet<(Root, i64)> {
    let mut out = BTreeSet::new();
    if std::env::var_os("SIR_LANE_PROMOTE").is_some_and(|v| v == "1") {
        return out;
    }
    for l in &f.attrs.lanes {
        let ObjRef::Param(p) = l.obj else { continue };
        if let Some(&base) = f.params().get(p as usize) {
            add_lane_words(base, l, &mut out);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-437, REQ-TC-612
/// The keys of the words that loop `lm` accesses outside its cold blocks
/// ([`crate::freq::cold_blocks`]): a word accessed only in event regions or blocks implied by
/// event flags stays in memory, so it takes no register or phi copies through the hot loop.
fn hot_keys(f: &Function, facts: &AddrFacts, lm: &LoopMem) -> BTreeSet<(Root, i64)> {
    let cold = if crate::facts::fact_off("prob_promote") {
        vec![false; f.blocks.len()]
    } else {
        crate::freq::cold_blocks(f)
    };
    lm.body
        .iter()
        .filter(|b| !cold[**b])
        .flat_map(|b| &f.blocks[*b].insts)
        .filter(|i| matches!(i.op, Opcode::Load | Opcode::Store))
        .map(|i| facts.key_of(i.args[0]))
        .collect()
}

// TRLC-LINKS: REQ-TC-053
/// One-word scalars and `f40` (one 40-bit register; never across a call); 64-bit and
/// vector values stay in memory.
fn is_promotable_scalar(t: Type, calls: bool) -> bool {
    if matches!(t, Type::Acc | Type::Circ(_)) {
        return false;
    }
    t.words() == 1 || (t == Type::F40 && !calls)
}

/// Candidate and rejection state accumulated across [`LoopMem::acc`].
struct WordCandState {
    cands: Vec<Cand>,
    rejected: BTreeSet<(Root, i64)>,
}

impl WordCandState {
    // TRLC-LINKS: REQ-TC-053
    /// Records an access to a word already present in `self.cands`, rejecting on mismatch.
    fn merge_existing(&mut self, idx: usize, (t, st, invariant): (Type, bool, bool)) {
        if self.cands[idx].2 != t || !invariant {
            self.rejected.insert(self.cands[idx].0.clone());
        }
        self.cands[idx].3 |= st;
    }

    // TRLC-LINKS: REQ-TC-053
    /// Records one memory access against the candidate table.
    fn record(
        &mut self,
        (f, facts, lm): (&Function, &AddrFacts, &LoopMem),
        (a, t, st): (Value, Type, bool),
    ) {
        let k = facts.key_of(a);
        if self.rejected.contains(&k) {
            return;
        }
        let invariant = !lm.defined.contains(&a) && matches!(f.values[a.0 as usize], Type::Ptr(_));
        if let Some(idx) = self.cands.iter().position(|c| c.0 == k) {
            self.merge_existing(idx, (t, st, invariant));
        } else if invariant && is_promotable_scalar(t, lm.calls) {
            self.cands.push((k, a, t, st));
        } else {
            self.rejected.insert(k);
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// The words loop `lm` accesses at invariant addresses with one scalar type (candidates,
/// with whether the loop stores them), and the keys rejected for another type or a
/// varying address.
fn candidate_words(
    f: &Function,
    facts: &AddrFacts,
    lm: &LoopMem,
) -> (Vec<Cand>, BTreeSet<(Root, i64)>) {
    let mut state = WordCandState {
        cands: Vec::new(),
        rejected: BTreeSet::new(),
    };
    for &acc in &lm.acc {
        state.record((f, facts, lm), acc);
    }
    (state.cands, state.rejected)
}

/// A word to promote, and whether its load before the loop and its write-back wait for the test
/// of a first round.
struct SureWord {
    word: Cand,
    load_in_round: bool,
    store_in_round: bool,
}

// TRLC-LINKS: REQ-TC-1621
/// The words of `cands` that the loop of `sure` reads and writes as promotion would, when
/// `first` is what is known of its first round.
fn sure_words(sure: &SureWords, first: Option<&FirstRound>, cands: Vec<Cand>) -> Vec<SureWord> {
    let unsure = inject::on("promote_f40_store");
    let in_round = |w: When| match (w, first) {
        _ if unsure => Some(false),
        (When::Always, _) | (When::Round, Some(FirstRound::Sure)) => Some(false),
        (When::Round, Some(FirstRound::Test(_))) => Some(true),
        _ => None,
    };
    let sure_word = |word: Cand| {
        Some(SureWord {
            load_in_round: in_round(sure.load(&word.0))?,
            store_in_round: word.3 && in_round(sure.store(&word.0))?,
            word,
        })
    };
    cands.into_iter().filter_map(sure_word).collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-213, REQ-TC-1621
/// Promotes `cands` of loop `lm`: a slot in the entry block, a load before the loop, the
/// slot inside, a write-back at the exits ([`mem2reg`] then makes the slot a register).
fn promote_rewrite(
    f: &mut Function,
    (facts, lm): (&AddrFacts, &LoopMem),
    (cands, first): (Vec<SureWord>, Option<FirstRound>),
) {
    // Loads and stores that always run, and those of a first round.
    let (mut loads, mut stores) = ([vec![], vec![]], [vec![], vec![]]);
    for SureWord {
        word: (k, a, t, stored),
        load_in_round,
        store_in_round,
    } in cands
    {
        let slot = new_slot(f, t);
        for &b in &lm.body {
            redirect(&mut f.blocks[b], |x| facts.key_of(x) == k, slot);
        }
        loads[usize::from(load_in_round)].push((t, a, slot));
        if stored {
            stores[usize::from(store_in_round)].push((t, slot, a));
        }
    }
    let before = copy_insts(f, &loads[0]);
    f.blocks[lm.e].insts.extend(before);
    for &x in &lm.exits {
        let after = [1, 0].map(|k| copy_insts(f, &stores[k])).concat();
        f.blocks[x].insts.splice(0..0, after);
    }
    let in_round = !(loads[1].is_empty() && stores[1].is_empty());
    if let (true, Some(FirstRound::Test(test))) = (in_round, first) {
        let entered = copy_insts(f, &loads[1]);
        // (a load and a store for each word)
        lead_around(f, lm, (entered, 2 * stores[1].len(), test));
    }
}

// TRLC-LINKS: REQ-TC-053
/// A new stack slot for a value of type `t`.
fn new_slot(f: &mut Function, t: Type) -> Value {
    let at = Type::Ptr(Space::Dm);
    let slot = f.new_value(at);
    let st = plain_inst((Some(slot), Some(at)), Opcode::Stack, vec![]);
    let words = Imm::Int(t.words() as i64);
    f.blocks[0].insts.insert(0, Inst { imm: words, ..st });
    slot
}

/// Words to copy: type, from, to.
type Moves = Vec<(Type, Value, Value)>;

// TRLC-LINKS: REQ-TC-053
/// The loads and stores that make `moves`.
fn copy_insts(f: &mut Function, moves: &Moves) -> Vec<Inst> {
    let mut insts = Vec::new();
    for &(t, from, to) in moves {
        let v = f.new_value(t);
        insts.push(plain_inst((Some(v), Some(t)), Opcode::Load, vec![from]));
        insts.push(plain_inst((None, None), Opcode::Store, vec![to, v]));
    }
    insts
}

// TRLC-LINKS: REQ-TC-053
/// The loads and stores of block `b` at addresses `hit` accepts access `slot` instead.
fn redirect(b: &mut BlockData, hit: impl Fn(Value) -> bool, slot: Value) {
    for i in &mut b.insts {
        if matches!(i.op, Opcode::Load | Opcode::Store) && hit(i.args[0]) {
            i.args[0] = slot;
        }
    }
}
