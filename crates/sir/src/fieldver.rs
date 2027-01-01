// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-MEMOPT
//! Loop versioning on fields read through pointers (`a->n`, `a->gain`, `a->out[i]`).
//!
//! A counted loop that reads words at loop-invariant addresses (struct fields, `out[0]`)
//! and stores through pointers it loaded from such words (`a->out[i] = ...`) reloads every
//! field every iteration: C allows the stores to hit the fields (a `float *` may point at
//! `a->gain`; with `-fno-strict-aliasing` semantics even at `a->n`), so neither promotion nor
//! the versioning of [`crate::opt`] can prove them disjoint, and the store addresses are not
//! induction pointers until the fields are known to be invariant. The loop then never
//! becomes a hardware loop.
//!
//! This pass versions such a loop on the fields' entry values. With `E(f)` the value of
//! field word `f` before the loop, `N` the trip bound and `k0..N-1` the counter's range,
//! every store of the body has an address `B + s k + c` where `B` is an invariant value or
//! some `E(f)` and `s >= 0`. The entry test checks, per store stream and per group of field
//! words with one root, that the words the stream can reach,
//! `[B + s k0 + c_lo, B + s (N - 1) + c_hi]`, miss the group's words (and `N - k0 < 2^20`,
//! so nothing wraps). If it holds, the copy of the loop reads `E(f)` instead of every field:
//! by induction over the iterations, no store hit a field, so each field still holds `E(f)`,
//! so each store address is the one the test bounded. Otherwise the original loop runs.
//! No C type rule is used: the test is exact for any aliasing the program does (the
//! firmware reads `float` state through `uint32_t` pointers, which strict aliasing would
//! not allow).
//!
//! The entry loads run behind the test that a first round begins, and only a field that such a
//! round surely reads, or that surely exists, is loaded ([`crate::opt::SureWords`]). When the header
//! stores before it loads the bound, the test may see another bound than the header does, so only
//! what the loop reads without a round counts. Loops with volatile accesses or calls (other than `call.nomem`) are
//! left alone. Design and measurements: research note asm-vs-c (reason A) and the branch
//! handoff of agent/structalias.
//!
//! Two kinds of loop are left alone because the copy does not pay there (measured on the
//! firmware, ADR-TC-FIELD-VERSION):
//! - fields in the function's own stack slots (a local pointer table whose address escaped,
//!   like the engine's `ins`/`outs`): one reload per iteration saved, and the stores go
//!   through pointers read from that table, which timing analysis cannot bound against the
//!   frame, so the proven WCET pays the entry test on top of the original loop;
//! - with a profile (`-fprofile-use`, a firmware build), loops whose bound and store bases
//!   are not fields: they already are counted loops with induction stores, the copy only
//!   saves field reloads (two cycles of 32-sample blocks in the firmware's biquads), while the
//!   timing analysis keeps the fallback wherever the output buffer is a pointer it cannot
//!   place (the block's output table).
//!
//! Sources: what C lets a store reach is ISO C11 §6.5p7 (effective types: a `float` lvalue may
//! access any `float` object, so a store through `a->out` may hit `a->gain`) and §6.7.3.1
//! (restrict, not used here); the hardware loop the copy becomes is PGR "Program Sequencer"
//! (DO UNTIL, 4-54..4-56). The decision is ADR-TC-FIELD-VERSION.

use crate::ir::*;
use crate::opt::{loop_mem, AddrFacts, Assumed, LoopMem, Root, SureWords, When};
use crate::verify::idoms;
use std::collections::{BTreeMap, BTreeSet};

/// A word's address as root plus constant word offset.
type Key = (Root, i64);

/// Bound on `N - k0` (and on `k0`): the stream ends cannot wrap and the counter's
/// conversions to `i32` are exact.
const TRIPS_MAX: i64 = 1 << 20;

/// Most (stream, field group) pairs tested at entry (two compares each).
const PAIRS_MAX: usize = 6;

/// Least share of the profiled cycles, in thousandths, of a function whose loops are
/// versioned when a profile is given (see [`pays`]).
const HEAT_MIN: u16 = 10;

/// Most loops versioned per function.
const LOOPS_MAX: usize = 4;

/// Largest loop body versioned, in instructions (the copy duplicates it, the backend's
/// SIMD and pipelined variants of the copy several times more).
const BODY_MAX: usize = 64;

/// Default of [`pressure_budget`].
const PRESSURE_BUDGET: usize = 14;

/// Largest stride of a store stream in words.
const STEP_MAX: i64 = 64;

/// Largest constant word offset of a store stream from its base (the stream's ends stay
/// far from the address space's wrap).
const OFFSET_MAX: i64 = 1 << 24;

/// The counted shape: header `h` tests `k < bound` and leaves to `exit`; the single latch
/// passes `k + 1`; `k` enters as the constant `k0`.
#[derive(Clone, Debug)]
struct Counted {
    exit: usize,
    k: Value,
    bound: Value,
    k0: i64,
}

/// Where a store stream starts: a value defined before the loop, or a field's entry value.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Base {
    Inv(Value),
    Field(Key),
}

/// Which loop counter bounds a store stream: the versioned loop's own counter, or a nested
/// inner counted loop whose bound is invariant or a field of the outer loop.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Bound {
    Outer,
    Inner {
        i0: i64,
        bound: Base,
        unsigned: bool,
    },
}

/// The words a store stream reaches: `base + step k + lo ..= base + step k + hi`.
#[derive(Clone, Debug)]
struct Stream {
    base: Base,
    step: i64,
    lo: i64,
    hi: i64,
    bound: Bound,
}

/// The field words of a loop: the key of each field load's result, and per key an address
/// of it (defined before the loop) and its type.
#[derive(Clone, Debug, Default)]
struct Fields {
    load_key: BTreeMap<Value, Key>,
    keys: BTreeMap<Key, (Value, Type)>,
}

/// A loop to version: its memory facts, shape, fields and store streams.
struct Plan {
    lm: LoopMem,
    counted: Counted,
    fields: Fields,
    streams: Vec<Stream>,
}

/// The instruction defining each value of `f`.
type Defs<'f> = BTreeMap<Value, &'f Inst>;

// TRLC-LINKS: REQ-TC-390
// ENGMODEL-LINKS: IF-TC-SIR-PASS, FLOW-TC-COMPILE-PASSES
/// Versions every counted loop of `f` whose field reads only stores through field-based
/// pointers may hit (see the module documentation). The original loop, now the fallback,
/// goes into `done`; the copy stays open to [`crate::opt`]'s versioning, which may still
/// keep the words the copy stores in registers. True if anything changed.
pub fn version_field_loops(f: &mut Function, done: &mut BTreeSet<usize>) -> bool {
    let mut any = false;
    let mut copies: BTreeSet<usize> = BTreeSet::new();
    if !pays(f) {
        return false;
    }
    // Each versioning adds blocks; plan again on the new function.
    for _ in 0..LOOPS_MAX {
        let seen: BTreeSet<usize> = done.union(&copies).copied().collect();
        let Some(p) = next_plan(f, &seen) else {
            break;
        };
        copies.insert(rewrite(f, &p));
        done.insert(p.lm.h);
        any = true;
    }
    any
}

/// What the analysis of one function reads: its address facts, the defining instruction of
/// each value, dominators and the predecessors of each block.
struct An<'a> {
    f: &'a Function,
    facts: AddrFacts,
    defs: Defs<'a>,
    idom: Vec<Option<Block>>,
    preds: Vec<Vec<Block>>,
}

// TRLC-LINKS: REQ-TC-390
/// Whether `f` is hot enough for the code the copies add: without a profile always; with
/// one (`-fprofile-use`, [`FuncAttrs::heat`]) when the function takes at least
/// `SIR_FIELD_HEAT` thousandths (default [`HEAT_MIN`]) of the profiled cycles. The copy
/// of a loop is SIMD-versioned and pipelined by the backend, several times the loop's
/// size; in the firmware only its hottest functions repay that in code memory.
fn pays(f: &Function) -> bool {
    let min = std::env::var("SIR_FIELD_HEAT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(HEAT_MIN);
    f.attrs.heat.is_none_or(|h| h >= min)
}

// TRLC-LINKS: REQ-TC-390
/// The first loop header not in `done` with a [`Plan`].
fn next_plan(f: &Function, done: &BTreeSet<usize>) -> Option<Plan> {
    let idom = idoms(f);
    let an = An {
        f,
        facts: AddrFacts::new(f),
        defs: f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| Some((i.result?, i)))
            .collect(),
        idom,
        preds: f.preds(),
    };
    (1..f.blocks.len())
        .filter(|h| !done.contains(h))
        .filter_map(|h| loop_mem(f, (&an.idom, &an.preds), h))
        .filter(|lm| body_size(f, lm) <= BODY_MAX)
        .find_map(|lm| plan(&an, lm))
}

// TRLC-LINKS: REQ-TC-390
/// The instructions of the body of loop `lm`.
fn body_size(f: &Function, lm: &LoopMem) -> usize {
    lm.body.iter().map(|b| f.blocks[*b].insts.len()).sum()
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// The [`Plan`] of loop `lm`, if it is counted, reads fields and stores only through
/// streams the entry test can bound.
fn plan(an: &An, lm: LoopMem) -> Option<Plan> {
    let counted = counted(an, &lm)?;
    let all = fields(an, &lm, counted.bound);
    let bound_ok =
        !lm.defined.contains(&counted.bound) || all.load_key.contains_key(&counted.bound);
    if all.keys.is_empty() || !bound_ok {
        return None;
    }
    let fields = gate_fields((an, &lm), &counted, &all)?;
    let inners = inner_loops(an, &lm, &fields);
    let cx = Cx {
        an,
        lm: &lm,
        fields: &fields,
        k: counted.k,
        inners: &inners,
    };
    let mut streams = streams(&cx)?;
    trace(an.f, &lm, (&all, &fields, streams.len()));
    if !plan_fits(&fields, &streams) {
        return None;
    }
    // A known first iteration makes the selected field loads safe on entry.
    // No fallback is needed then if no store can reach a field.
    let first = counted.k0.saturating_add(1);
    let runs =
        const_value(&an.defs, counted.bound).is_some_and(|n| (first..TRIPS_MAX).contains(&n));
    if runs && streams.iter().all(|s| only_scratch(an, &fields, s)) {
        streams.clear();
    }
    Some(Plan {
        lm,
        counted,
        fields,
        streams,
    })
}

// TRLC-LINKS: REQ-TC-624
/// The stream stores to nonescaping local scratch that no address of a field derives from.
fn only_scratch(an: &An, fields: &Fields, s: &Stream) -> bool {
    let Base::Inv(v) = s.base else { return false };
    frame_slot(an, v)
        .and_then(|slot| crate::noalias::derived(an.f, slot))
        .is_some_and(|may| fields.keys.values().all(|(a, _)| !may[a.0 as usize]))
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
fn gate_fields((an, lm): (&An, &LoopMem), counted: &Counted, all: &Fields) -> Option<Fields> {
    let inners = inner_loops(an, lm, all);
    let cx = Cx {
        an,
        lm,
        fields: all,
        k: counted.k,
        inners: &inners,
    };
    gated(&cx, counted.bound, &streams(&cx)?)
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
fn plan_fits(fields: &Fields, streams: &[Stream]) -> bool {
    let spans = root_spans(fields);
    let spans_ok = spans.iter().all(|&(_, lo, hi)| hi - lo <= OFFSET_MAX);
    let non_empty = !fields.keys.is_empty() && !streams.is_empty();
    non_empty && spans_ok && streams.len() * spans.len() <= PAIRS_MAX
}

// TRLC-LINKS: REQ-TC-624
/// Nested counted loops inside `lm` whose bound is loop-invariant or a field in `fields`.
fn inner_loops(an: &An, lm: &LoopMem, fields: &Fields) -> Vec<Inner> {
    let mut out = Vec::new();
    for &ih in &lm.body {
        if ih == lm.h {
            continue;
        }
        let Some(ilm) = loop_mem(an.f, (&an.idom, &an.preds), ih) else {
            continue;
        };
        let Some(ic) = counted(an, &ilm) else {
            continue;
        };
        let bound = if let Some(k) = fields.load_key.get(&ic.bound) {
            Base::Field(k.clone())
        } else if !lm.defined.contains(&ic.bound) {
            Base::Inv(ic.bound)
        } else {
            continue;
        };
        out.push(Inner {
            k: ic.k,
            bound: Bound::Inner {
                i0: ic.k0,
                bound,
                unsigned: an.f.ty(ic.k) == Type::U32,
            },
            rounds: rounds(&ilm),
        });
    }
    out
}

// TRLC-LINKS: REQ-TC-390
/// The fields the copy reads from their entry values: always the trip bound and the bases
/// of the store streams (they make the loop counted and its stores induction pointers);
/// the other fields only while the loop's register pressure plus those fields stays within
/// [`pressure_budget`] (each one holds an R register through the whole loop; past the
/// budget the allocator spills them to the stack, which costs more than their reloads).
/// `None` when neither the bound nor a stream base is a field and the loop stores words at
/// invariant addresses (state): then the stores are already induction pointers and
/// [`crate::opt`]'s versioning and promotion handle the loop, keeping the stored words in
/// registers too, which this pass does not. `None` also for such a loop in a profiled
/// function (see the module documentation): only the reloads would go.
fn gated(cx: &Cx, bound: Value, streams: &[Stream]) -> Option<Fields> {
    let needed = needed(cx, bound, streams);
    let profiled = cx.an.f.attrs.heat.is_some();
    if needed.is_empty() && (stores_state(cx.lm) || profiled) {
        return None;
    }
    let extra = cx
        .fields
        .keys
        .iter()
        .filter(|(k, (_, t))| !needed.contains(*k) && r_word(*t))
        .count();
    let live = crate::pressure::peak(cx.an.f, &cx.lm.body);
    let mut out = cx.fields.clone();
    if live + extra > pressure_budget() {
        out.load_key.retain(|_, k| needed.contains(k));
        out.keys.retain(|k, _| needed.contains(k));
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// The fields the copy must read from their entry values: the trip bound's, inner loop
/// bounds', and the store streams' bases, where they are fields.
fn needed(cx: &Cx, bound: Value, streams: &[Stream]) -> BTreeSet<Key> {
    let mut needed: BTreeSet<Key> = streams
        .iter()
        .filter_map(|s| match &s.base {
            Base::Field(k) => Some(k.clone()),
            Base::Inv(_) => None,
        })
        .collect();
    for s in streams {
        if let Bound::Inner {
            bound: Base::Field(k),
            ..
        } = &s.bound
        {
            needed.insert(k.clone());
        }
    }
    needed.extend(cx.fields.load_key.get(&bound).cloned());
    needed
}

// TRLC-LINKS: REQ-TC-390
/// Whether loop `lm` stores a word at an address defined before it (state).
fn stores_state(lm: &LoopMem) -> bool {
    lm.acc
        .iter()
        .any(|(a, _, st)| *st && !lm.defined.contains(a))
}

// TRLC-LINKS: REQ-TC-390
/// Whether a value of type `t` takes an R register (a one-word number, not a pointer).
fn r_word(t: Type) -> bool {
    !matches!(t, Type::Ptr(_) | Type::Circ(_))
}

// TRLC-LINKS: REQ-TC-390
/// Most R values live in the loop body plus the read-only fields kept in registers:
/// `SIR_FIELD_PRESSURE` or [`PRESSURE_BUDGET`].
fn pressure_budget() -> usize {
    std::env::var("SIR_FIELD_PRESSURE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(PRESSURE_BUDGET)
}

// TRLC-LINKS: REQ-TC-390
/// With `SIR_FIELDVER_TRACE` set: the loop, its pressure and how many fields it reads and
/// keeps, on standard error.
fn trace(f: &Function, lm: &LoopMem, (all, kept, streams): (&Fields, &Fields, usize)) {
    if std::env::var_os("SIR_FIELDVER_TRACE").is_none() {
        return;
    }
    let live = crate::pressure::peak(f, &lm.body);
    eprintln!(
        "fieldver {} bb{}: live {} fields {} kept {} streams {}",
        f.name,
        lm.h,
        live,
        all.keys.len(),
        kept.keys.len(),
        streams
    );
}

// TRLC-LINKS: REQ-TC-390
/// The counted shape of `lm` (see [`Counted`]).
fn counted(an: &An, lm: &LoopMem) -> Option<Counted> {
    let (exit, c) = exit_test(an, lm)?;
    let cmp = an
        .defs
        .get(&c)
        .filter(|i| i.op == Opcode::Cmp && i.imm == Imm::Cond(Cond::Lt))?;
    let (k, bound) = (cmp.args[0], cmp.args[1]);
    let kpos = an.f.blocks[lm.h].params.iter().position(|p| *p == k)?;
    let kt = an.f.ty(k);
    if !matches!(kt, Type::I32 | Type::U32) || an.f.ty(bound) != kt || !steps_by_one(an, lm, kpos) {
        return None;
    }
    let Term::Br(pre) = &an.f.blocks[lm.e].term else {
        return None;
    };
    let k0 = const_value(&an.defs, pre.args[kpos]).filter(|c| (0..TRIPS_MAX).contains(c))?;
    Some(Counted { exit, k, bound, k0 })
}

// TRLC-LINKS: REQ-TC-390
/// The exit block and the condition of the header's `cbr c, body, exit` (no arguments),
/// when that is the loop's only exit and the exit has no other predecessor.
fn exit_test(an: &An, lm: &LoopMem) -> Option<(usize, Value)> {
    let Term::CondBr(c, tin, tex) = &an.f.blocks[lm.h].term else {
        return None;
    };
    let plain = tin.args.is_empty() && tex.args.is_empty();
    let (tin, exit) = (tin.block.0 as usize, tex.block.0 as usize);
    let only_exit = lm.exits.len() == 1 && lm.exits.contains(&exit);
    let only_h = an.preds[exit].iter().all(|p| p.0 as usize == lm.h);
    let shape = [plain, lm.body.contains(&tin), only_exit, only_h];
    shape.iter().all(|x| *x).then_some((exit, *c))
}

// TRLC-LINKS: REQ-TC-390
/// Whether the loop has one latch, which passes `k + 1` for header parameter `kpos`.
fn steps_by_one(an: &An, lm: &LoopMem, kpos: usize) -> bool {
    let latches: Vec<usize> = an.preds[lm.h]
        .iter()
        .map(|p| p.0 as usize)
        .filter(|p| lm.body.contains(p))
        .collect();
    let [l] = latches[..] else { return false };
    let Term::Br(t) = &an.f.blocks[l].term else {
        return false;
    };
    let k = an.f.blocks[lm.h].params[kpos];
    matches!(an.defs.get(&t.args[kpos]), Some(i) if i.op == Opcode::Add && i.args[0] == k
        && const_value(&an.defs, i.args[1]) == Some(1))
}

// TRLC-LINKS: REQ-TC-390
/// The integer constant `v` is defined as, if any.
fn const_value(defs: &Defs, v: Value) -> Option<i64> {
    match defs.get(&v) {
        Some(Inst {
            op: Opcode::Const,
            imm: Imm::Int(n),
            ..
        }) => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-390
/// The field words of `lm`: one-word, non-volatile loads at addresses defined before the
/// loop, with one type per word, of words no store of the loop addresses by the same key,
/// outside the function's own stack slots (see the module documentation), that may be loaded
/// ahead of a first round, which begins when the counter is below `bound`.
fn fields(an: &An, lm: &LoopMem, bound: Value) -> Fields {
    let mut drop: BTreeSet<Key> = lm
        .acc
        .iter()
        .filter(|(a, _, st)| *st && !lm.defined.contains(a))
        .map(|(a, ..)| an.facts.key_of(*a))
        .collect();
    let mut out = Fields::default();
    let loads = lm.body.iter().flat_map(|b| &an.f.blocks[*b].insts);
    for (r, a, t) in loads.filter_map(|i| field_load(i, lm)) {
        let key = an.facts.key_of(a);
        if frame_slot(an, a).is_some() {
            continue;
        }
        if out.keys.entry(key.clone()).or_insert((a, t)).1 != t {
            drop.insert(key.clone());
        }
        out.load_key.insert(r, key);
    }
    let sure = SureWords::new((an.f, &an.idom), &an.facts, lm);
    let enough = match stores_before(an, lm, bound) {
        true => When::Always,
        false => When::Round,
    };
    let unsure = out.keys.keys().filter(|k| sure.load(k) > enough);
    drop.extend(unsure.cloned());
    out.load_key.retain(|_, k| !drop.contains(k));
    out.keys.retain(|k, _| !drop.contains(k));
    out
}

// TRLC-LINKS: REQ-TC-1621
/// Whether the header of `lm` loads `bound` behind a store, which may be to the bound's own word:
/// what that word holds before the loop does not tell then whether a round begins.
fn stores_before(an: &An, lm: &LoopMem, bound: Value) -> bool {
    let header = an.f.blocks[lm.h].insts.iter();
    let mut ahead = header.take_while(|i| i.result != Some(bound));
    lm.defined.contains(&bound) && ahead.any(|i| i.op.has_side_effects())
}

// TRLC-LINKS: REQ-TC-390
/// Whether address `a` points into a stack slot of the function (`stack n`, moved by any
/// `ptradd`s).
fn frame_slot(an: &An, a: Value) -> Option<Value> {
    let mut v = a;
    while let Some(i) = an.defs.get(&v) {
        match i.op {
            Opcode::PtrAdd => v = i.args[0],
            op => return (op == Opcode::Stack).then_some(v),
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-390
/// Result, address and type of `i` if it is a non-volatile one-word load at an address
/// defined before loop `lm`.
fn field_load(i: &Inst, lm: &LoopMem) -> Option<(Value, Value, Type)> {
    let (Opcode::Load, Some(r), Some(t)) = (i.op, i.result, i.ty) else {
        return None;
    };
    let one = t.words() == 1 && !matches!(t, Type::Acc | Type::Circ(_));
    let a = i.args[0];
    (one && !i.flags.vol && !lm.defined.contains(&a)).then_some((r, a, t))
}

/// A counted loop inside the versioned one: its counter, the range of the counter in its rounds,
/// and the blocks of a round.
struct Inner {
    k: Value,
    bound: Bound,
    rounds: BTreeSet<usize>,
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// The blocks of `lm` that run only after the header's test let a round begin. The counter is
/// below the bound there; in the header, and behind the loop, it can be the bound itself.
fn rounds(lm: &LoopMem) -> BTreeSet<usize> {
    lm.body.iter().copied().filter(|b| *b != lm.h).collect()
}

/// What the stream analysis of one loop reads.
struct Cx<'a> {
    an: &'a An<'a>,
    lm: &'a LoopMem,
    fields: &'a Fields,
    k: Value,
    inners: &'a [Inner],
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// Matches address `a` of a store in block `b` as an affine form of either the outer loop
/// counter or a nested inner counted loop counter, where the store runs only in the rounds of
/// that loop.
fn match_stream_addr(cx: &Cx, (b, a): (usize, Value)) -> Option<(Base, i64, i64, Bound)> {
    if let Some((base, step, off)) = affine(cx, a, 6) {
        let counts = step == 0 || b != cx.lm.h;
        return counts.then_some((base, step, off, Bound::Outer));
    }
    let around = cx.inners.iter().filter(|i| i.rounds.contains(&b));
    around.into_iter().find_map(|i| {
        let icx = Cx { k: i.k, ..*cx };
        let (base, step, off) = affine(&icx, a, 6)?;
        Some((base, step, off, i.bound.clone()))
    })
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// The store streams of the loop, merged per (base, step, bound); `None` if a store that may
/// hit a field has an address of another form.
fn streams(cx: &Cx) -> Option<Vec<Stream>> {
    let mut out: Vec<Stream> = Vec::new();
    for (b, a, t) in stores(cx) {
        if !statically_apart(cx, a, t) {
            merge_stream(cx, (b, a, t), &mut out)?;
        }
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// Block, address and type of every store of the loop.
fn stores<'a>(cx: &'a Cx) -> impl Iterator<Item = (usize, Value, Type)> + 'a {
    let f = cx.an.f;
    let insts = |b: &'a usize| f.blocks[*b].insts.iter().map(|i| (*b, i));
    let stores = cx.lm.body.iter().flat_map(insts);
    stores
        .filter(|(_, i)| i.op == Opcode::Store)
        .map(|(b, i)| (b, i.args[0], f.ty(i.args[1])))
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
fn merge_stream(cx: &Cx, (b, a, t): (usize, Value, Type), out: &mut Vec<Stream>) -> Option<()> {
    let (base, step, off, bound) = match_stream_addr(cx, (b, a))?;
    if off.abs() > OFFSET_MAX {
        return None;
    }
    let hi = off + t.words() as i64 - 1;
    match out
        .iter_mut()
        .find(|s| s.base == base && s.step == step && s.bound == bound)
    {
        Some(s) => (s.lo, s.hi) = (s.lo.min(off), s.hi.max(hi)),
        None => out.push(Stream {
            base,
            step,
            lo: off,
            hi,
            bound,
        }),
    }
    Some(())
}

// TRLC-LINKS: REQ-TC-390
/// Whether a store of type `t` at `a` provably misses every field word without a test
/// (same root and other offsets, an index range, distinct objects: [`AddrFacts::disjoint`]).
fn statically_apart(cx: &Cx, a: Value, t: Type) -> bool {
    let none = Assumed::new();
    cx.fields
        .keys
        .values()
        .all(|(fa, ft)| cx.an.facts.disjoint((&none, cx.lm.h), (*fa, *ft), (a, t)))
}

// TRLC-LINKS: REQ-TC-390
/// Address `v` as `base + step k + off` with `step` in `0..=STEP_MAX`.
fn affine(cx: &Cx, v: Value, depth: u32) -> Option<(Base, i64, i64)> {
    if let Some(k) = cx.fields.load_key.get(&v) {
        return Some((Base::Field(k.clone()), 0, 0));
    }
    if !cx.lm.defined.contains(&v) {
        return Some((Base::Inv(v), 0, 0));
    }
    let i = cx
        .an
        .defs
        .get(&v)
        .filter(|i| i.op == Opcode::PtrAdd && depth > 0)?;
    let (b, s0, o0) = affine(cx, i.args[0], depth - 1)?;
    let (s1, o1) = index(cx, i.args[1], depth - 1)?;
    let step = s0.checked_add(s1).filter(|s| (0..=STEP_MAX).contains(s))?;
    Some((b, step, o0.checked_add(o1)?))
}

// TRLC-LINKS: REQ-TC-390
/// Integer `v` as `step k + off` (constants, the counter, its conversions, sums, constant
/// multiples and shifts).
fn index(cx: &Cx, v: Value, depth: u32) -> Option<(i64, i64)> {
    if v == cx.k {
        return Some((1, 0));
    }
    let i = cx.an.defs.get(&v).filter(|_| depth > 0)?;
    let sub = |x: Value| index(cx, x, depth - 1);
    match i.op {
        Opcode::Const => constant(&i.imm),
        Opcode::Conv | Opcode::Bitcast => {
            let ints = int_word(cx.an.f, i.args[0]) && int_word(cx.an.f, v);
            ints.then(|| sub(i.args[0]))?
        }
        Opcode::Add | Opcode::Sub | Opcode::Mul | Opcode::Shl => {
            combine(i.op, sub(i.args[0])?, sub(i.args[1])?)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-390
/// `a op b` for `add`, `sub`, `mul` and `shl` of affine forms (products and shifts with one
/// constant side).
fn combine(op: Opcode, a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    match op {
        Opcode::Mul => scale(a, b),
        Opcode::Shl => scale(a, power(b)?),
        _ => sum(op, a, b),
    }
}

// TRLC-LINKS: REQ-TC-390
/// A small integer constant (`|n| <= TRIPS_MAX`) as an affine form.
fn constant(imm: &Imm) -> Option<(i64, i64)> {
    match imm {
        Imm::Int(n) if (-TRIPS_MAX..=TRIPS_MAX).contains(n) => Some((0, *n)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-390
/// `2^n` for a constant shift amount `n` in `0..8`, as an affine constant.
fn power((s, n): (i64, i64)) -> Option<(i64, i64)> {
    (s == 0 && (0..8).contains(&n)).then(|| (0, 1i64 << n))
}

// TRLC-LINKS: REQ-TC-390
/// Whether `v` is a one-word integer (`i32` or `u32`).
fn int_word(f: &Function, v: Value) -> bool {
    matches!(f.ty(v), Type::I32 | Type::U32)
}

// TRLC-LINKS: REQ-TC-390
/// The sum (`add`) or difference (`sub`) of two affine forms.
fn sum(op: Opcode, a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    let b = if op == Opcode::Sub { (-b.0, -b.1) } else { b };
    Some((a.0.checked_add(b.0)?, a.1.checked_add(b.1)?))
}

// TRLC-LINKS: REQ-TC-390
/// The product of two affine forms, one of them constant.
fn scale(a: (i64, i64), b: (i64, i64)) -> Option<(i64, i64)> {
    let ((s, o), c) = match (a, b) {
        ((0, c), x) | (x, (0, c)) => (x, c),
        _ => return None,
    };
    (c.abs() <= TRIPS_MAX).then_some(())?;
    Some((s.checked_mul(c)?, o.checked_mul(c)?))
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// The field words grouped by root: `(root_ptr, lo_off, hi_off)` using the base pointer for
/// value roots (so field `ptradd`s stay address-only in `isel`) and the lowest address for
/// symbol roots.
fn root_spans(fields: &Fields) -> Vec<(Value, i64, i64)> {
    type Ends = ((i64, Value), (i64, Value));
    let mut by: BTreeMap<&Root, Ends> = BTreeMap::new();
    for ((r, o), (a, _)) in &fields.keys {
        let e = by.entry(r).or_insert(((*o, *a), (*o, *a)));
        if *o < e.0 .0 {
            e.0 = (*o, *a);
        }
        if *o > e.1 .0 {
            e.1 = (*o, *a);
        }
    }
    by.into_iter()
        .map(|(r, ((lo_o, lo_a), (hi_o, _)))| match r {
            Root::Val(v) => (*v, lo_o, hi_o),
            Root::Sym(_) => (lo_a, 0, hi_o - lo_o),
        })
        .collect()
}

/// Instructions being built for one block, with the function that owns the values, and the
/// test blocks built so far.
struct Emit<'f> {
    f: &'f mut Function,
    insts: Vec<Inst>,
    chain: Chain,
    consts: BTreeMap<i64, Value>,
}

impl Emit<'_> {
    // TRLC-LINKS: REQ-TC-390
    /// Appends `op` on `args` with result type `ty` and returns the result.
    fn op(&mut self, (ty, op, imm): (Type, Opcode, Imm), args: Vec<Value>) -> Value {
        let r = self.f.new_value(ty);
        self.insts.push(Inst {
            result: Some(r),
            ty: Some(ty),
            op,
            flags: Flags::default(),
            imm,
            args,
        });
        r
    }

    // TRLC-LINKS: REQ-TC-390
    /// `cmp.c a, b`.
    fn cmp(&mut self, c: Cond, a: Value, b: Value) -> Value {
        self.op((Type::I1, Opcode::Cmp, Imm::Cond(c)), vec![a, b])
    }

    // TRLC-LINKS: REQ-TC-390
    /// Ends the current test block with condition `c` (`suffices`: see [`Chain`]).
    fn test(&mut self, c: Value, suffices: bool) {
        let insts = std::mem::take(&mut self.insts);
        self.chain.push((insts, c, suffices));
    }

    // TRLC-LINKS: REQ-TC-624
    /// A `u32` constant, reused across the linear guard chain when it is non-trivial (`!= 1`).
    fn u32_const(&mut self, n: i64) -> Value {
        let linear = n != 1 && !self.chain.iter().any(|(_, _, suffices)| *suffices);
        if linear {
            if let Some(&v) = self.consts.get(&n) {
                return v;
            }
        }
        let v = self.op((Type::U32, Opcode::Const, Imm::Int(n)), vec![]);
        if linear {
            self.consts.insert(n, v);
        }
        v
    }

    // TRLC-LINKS: REQ-TC-624
    /// Bitcasts pointer `p` to `u32` and adds constant word offset `off` when nonzero.
    fn ptr_u32_plus(&mut self, p: Value, off: i64) -> Value {
        let base = self.op((Type::U32, Opcode::Bitcast, Imm::None), vec![p]);
        self.u32_plus(base, off)
    }

    // TRLC-LINKS: REQ-TC-624
    /// `x + off` in `u32`, returning `x` unchanged when `off == 0`.
    fn u32_plus(&mut self, x: Value, off: i64) -> Value {
        if off == 0 {
            return x;
        }
        let c = self.u32_const(off);
        self.op((Type::U32, Opcode::Add, Imm::None), vec![x, c])
    }

    // TRLC-LINKS: REQ-TC-624
    /// Emits `n1 = (u32)(bound - k0 - 1); n1 <u TRIPS_MAX - 1` (proving `1 <= bound - k0 <
    /// TRIPS_MAX` so `n1` never wraps in disjointness bounds) and returns `n1`.
    fn trip_guard(&mut self, (bound, kt, k0): (Value, Type, i64)) -> Value {
        let n = if k0 == 0 {
            bound
        } else {
            let k0v = self.op((kt, Opcode::Const, Imm::Int(k0)), vec![]);
            self.op((kt, Opcode::Sub, Imm::None), vec![bound, k0v])
        };
        let nu = if kt == Type::U32 {
            n
        } else {
            self.op((Type::U32, Opcode::Conv, Imm::None), vec![n])
        };
        let one = self.u32_const(1);
        let n1 = self.op((Type::U32, Opcode::Sub, Imm::None), vec![nu, one]);
        let lim = self.u32_const(TRIPS_MAX - 1);
        let small = self.cmp(Cond::Lt, n1, lim);
        self.test(small, false);
        n1
    }
}

/// The entry test: the blocks of the chain (instructions, condition, whether the condition
/// alone suffices). A block whose condition is required branches to the next block (the
/// last one to the fast copy) when it holds and to the original loop otherwise; a block
/// whose condition suffices (the first of an "or" pair) skips the next block when it holds
/// and falls to it otherwise.
type Chain = Vec<(Vec<Inst>, Value, bool)>;

// TRLC-LINKS: REQ-TC-390
/// Rewrites the loop of `p`: the entry loads and the test chain after its entry block,
/// the copy reading the entry values; returns the copy's header.
fn rewrite(f: &mut Function, p: &Plan) -> usize {
    if p.streams.is_empty() {
        for &b in &p.lm.body {
            let loads: Vec<_> = f.blocks[b]
                .insts
                .extract_if(.., |i| {
                    i.result.is_some_and(|r| p.fields.load_key.contains_key(&r))
                })
                .collect();
            f.blocks[p.lm.e].insts.extend(loads);
        }
        return p.lm.h;
    }
    let mut em = Emit {
        f,
        insts: Vec::new(),
        chain: Vec::new(),
        consts: BTreeMap::new(),
    };
    let entry = test_chain(&mut em, p);
    let chain = em.chain;
    let copy = clone_loop(f, p, &entry);
    join_exit(f, p, &copy);
    enter(f, p, (chain, copy.header));
    copy.header
}

// TRLC-LINKS: REQ-TC-390, REQ-TC-624
/// Appends the test chain of `p` to `em` (see [`Chain`]): the trip count(s) in `1..TRIPS_MAX`,
/// then per stream `[first, first + span_s]` and field group `[lo, lo + span_g]` the single
/// wraparound-safe unsigned disjointness test `(u32)(hi - first) >u span_s + span_g` (where
/// `hi = lo + span_g`), which holds only when no `first + i` (`0 <= i <= span_s`) equals any
/// `lo + j` (`0 <= j <= span_g`) modulo `2^32`. Returns the entry values: the bound is loaded
/// for the first test, the other fields once a round is sure to begin.
fn test_chain(em: &mut Emit, p: &Plan) -> BTreeMap<Key, Value> {
    let c = &p.counted;
    let load = |em: &mut Emit, k: &Key| {
        let (a, t) = p.fields.keys[k];
        em.op((t, Opcode::Load, Imm::None), vec![a])
    };
    let bound_key = p.fields.load_key.get(&c.bound);
    let bound = bound_key.map_or(c.bound, |k| load(em, k));
    let first = em.trip_guard((bound, em.f.ty(c.k), c.k0));
    let others = p.fields.keys.keys().filter(|k| Some(*k) != bound_key);
    let mut entry: BTreeMap<Key, Value> = others.map(|k| (k.clone(), load(em, k))).collect();
    entry.extend(bound_key.map(|k| (k.clone(), bound)));
    let mut bounds = BTreeMap::from([(Bound::Outer, (c.k0, first))]);
    for s in &p.streams {
        ensure_inner_guard(em, (&s.bound, &entry), &mut bounds);
    }
    let groups: Vec<(Value, i64)> = root_spans(&p.fields)
        .into_iter()
        .map(|(root, lo_o, hi_o)| (em.ptr_u32_plus(root, hi_o), hi_o - lo_o))
        .collect();
    for s in &p.streams {
        let b = resolve_base(&s.base, &entry);
        let (k0, n1) = bounds[&s.bound];
        let span = stream_u32_span(em, (b, s, k0, n1));
        emit_stream_checks(em, span, &groups);
    }
    entry
}

// TRLC-LINKS: REQ-TC-624
fn resolve_base(base: &Base, entry: &BTreeMap<Key, Value>) -> Value {
    match base {
        Base::Inv(v) => *v,
        Base::Field(k) => entry[k],
    }
}

// TRLC-LINKS: REQ-TC-624
fn ensure_inner_guard(
    em: &mut Emit,
    (b, entry): (&Bound, &BTreeMap<Key, Value>),
    bounds: &mut BTreeMap<Bound, (i64, Value)>,
) {
    let Bound::Inner {
        i0,
        bound,
        unsigned,
    } = b
    else {
        return;
    };
    if bounds.contains_key(b) {
        return;
    }
    let bv = resolve_base(bound, entry);
    let ty = if *unsigned { Type::U32 } else { Type::I32 };
    let n1 = em.trip_guard((bv, ty, *i0));
    bounds.insert(b.clone(), (*i0, n1));
}

// TRLC-LINKS: REQ-TC-624
fn emit_stream_checks(em: &mut Emit, (first, span_s): (Value, Value), groups: &[(Value, i64)]) {
    for &(hi, span_g) in groups {
        let diff = em.op((Type::U32, Opcode::Sub, Imm::None), vec![hi, first]);
        let lim = em.u32_plus(span_s, span_g);
        let apart = em.cmp(Cond::Gt, diff, lim);
        em.test(apart, false);
    }
}

// TRLC-LINKS: REQ-TC-624
/// First `u32` word address and span `last - first` of store stream `s` over `n1 + 1` steps.
fn stream_u32_span(em: &mut Emit, (b, s, k0, n1): (Value, &Stream, i64, Value)) -> (Value, Value) {
    let first = em.ptr_u32_plus(b, s.step * k0 + s.lo);
    let span = if s.step == 0 {
        em.u32_const(s.hi - s.lo)
    } else {
        let scaled = if s.step == 1 {
            n1
        } else {
            let st = em.u32_const(s.step);
            em.op((Type::U32, Opcode::Mul, Imm::None), vec![n1, st])
        };
        em.u32_plus(scaled, s.hi - s.lo)
    };
    (first, span)
}

/// The copy of a loop: its first block, its header and the value renaming.
struct Copy {
    first: usize,
    header: usize,
    vmap: BTreeMap<Value, Value>,
}

// TRLC-LINKS: REQ-TC-390
/// Appends a copy of the loop body whose field loads are replaced by the entry values.
/// The copy's exit edge still targets the original exit.
fn clone_loop(f: &mut Function, p: &Plan, entry: &BTreeMap<Key, Value>) -> Copy {
    let order: Vec<usize> = p.lm.body.iter().copied().collect();
    let first = f.blocks.len();
    let bmap: BTreeMap<usize, usize> = order
        .iter()
        .enumerate()
        .map(|(n, b)| (*b, first + n))
        .collect();
    let defs: Vec<Value> = order
        .iter()
        .flat_map(|b| block_defs(&f.blocks[*b]))
        .collect();
    let vmap: BTreeMap<Value, Value> = defs
        .into_iter()
        .map(|v| match p.fields.load_key.get(&v) {
            Some(k) => (v, entry[k]),
            None => (v, f.new_value(f.ty(v))),
        })
        .collect();
    for b in &order {
        let mut blk = f.blocks[*b].clone();
        blk.insts
            .retain(|i| i.result.is_none_or(|r| !p.fields.load_key.contains_key(&r)));
        rename_block(&mut blk, &vmap, &bmap);
        f.blocks.push(blk);
    }
    Copy {
        first,
        header: bmap[&p.lm.h],
        vmap,
    }
}

// TRLC-LINKS: REQ-TC-390
/// The values block `b` defines: its parameters and its instructions' results.
fn block_defs(b: &BlockData) -> Vec<Value> {
    let results = b.insts.iter().filter_map(|i| i.result);
    b.params.iter().copied().chain(results).collect()
}

// TRLC-LINKS: REQ-TC-390
/// Renames the values `vmap` maps and the blocks `bmap` maps in `blk`.
fn rename_block(blk: &mut BlockData, vmap: &BTreeMap<Value, Value>, bmap: &BTreeMap<usize, usize>) {
    let m = |v: &mut Value| {
        if let Some(n) = vmap.get(v) {
            *v = *n;
        }
    };
    blk.params.iter_mut().for_each(m);
    for i in &mut blk.insts {
        i.result.iter_mut().for_each(m);
        i.args.iter_mut().for_each(m);
    }
    match &mut blk.term {
        Term::CondBr(c, ..) | Term::Switch(c, ..) => m(c),
        Term::Ret(Some(r)) => m(r),
        _ => {}
    }
    for t in blk.term.targets_mut() {
        t.args.iter_mut().for_each(m);
        if let Some(nb) = bmap.get(&(t.block.0 as usize)) {
            t.block = Block(*nb as u32);
        }
    }
}

// TRLC-LINKS: REQ-TC-390
/// Joins both loops at the shared exit: header values used after the loop become
/// parameters of the exit, which each header reaches through its own argument-free stub (a
/// counted-loop header branches to its exit without arguments).
fn join_exit(f: &mut Function, p: &Plan, copy: &Copy) {
    let (h, exit) = (p.lm.h, p.counted.exit);
    let used = header_values_used_outside(f, p, copy.first);
    let omap: BTreeMap<Value, Value> = used.iter().map(|v| (*v, f.new_value(f.ty(*v)))).collect();
    let outside = (0..copy.first).filter(|b| !p.lm.body.contains(b));
    for b in outside {
        rename_block(&mut f.blocks[b], &omap, &BTreeMap::new());
    }
    f.blocks[exit].params.extend(used.iter().map(|v| omap[v]));
    let copy_vals: Vec<Value> = used.iter().map(|v| copy.vmap[v]).collect();
    let stub_o = push_br(f, exit, used);
    let stub_c = push_br(f, exit, copy_vals);
    retarget(&mut f.blocks[h], exit, stub_o);
    retarget(&mut f.blocks[copy.header], exit, stub_c);
}

// TRLC-LINKS: REQ-TC-390
/// Enters the loops through the test chain: the entry block branches to the chain, whose blocks lead to the copy (header `copy`) or the original loop,
/// each through its own landing block (so each header keeps a single entry). The tests and
/// the fallback's landing block form a guard for timing analysis (REQ-TC-160).
fn enter(f: &mut Function, p: &Plan, (chain, copy): (Chain, usize)) {
    let (h, e) = (p.lm.h, p.lm.e);
    let Term::Br(pre_t) = f.blocks[e].term.clone() else {
        unreachable!("loop_mem: the entry block branches to the header")
    };
    let fast = push_br(f, copy, pre_t.args.clone());
    let slow = push_br(f, h, pre_t.args);
    let c0 = f.blocks.len();
    let len = chain.len();
    let at = |k: usize| if k < len { c0 + k } else { fast };
    for (k, (insts, c, suffices)) in chain.into_iter().enumerate() {
        let (yes, no) = if suffices {
            (at(k + 2), at(k + 1))
        } else {
            (at(k + 1), slow)
        };
        f.blocks.push(BlockData {
            params: vec![],
            insts,
            term: Term::CondBr(c, target(yes), target(no)),
            loop_count: None,
            wcet_guard: None,
            prob: None,
            private: Vec::new(),
        });
    }
    f.blocks[e].term = Term::Br(target(c0));
    let tests: Vec<usize> = (c0..c0 + len).collect();
    crate::guard::mark(f, (&tests, slow), crate::guard::GuardKind::Disjoint);
}

// TRLC-LINKS: REQ-TC-390
/// The values of the original header (parameters and results) that blocks outside both
/// loops use, in first-use order.
fn header_values_used_outside(f: &Function, p: &Plan, first: usize) -> Vec<Value> {
    let hvals: BTreeSet<Value> = block_defs(&f.blocks[p.lm.h]).into_iter().collect();
    let outside = (0..first).filter(|b| !p.lm.body.contains(b));
    let uses = outside.flat_map(|b| block_uses(&f.blocks[b]));
    let mut used: Vec<Value> = Vec::new();
    for u in uses.filter(|u| hvals.contains(u)) {
        if !used.contains(&u) {
            used.push(u);
        }
    }
    used
}

// TRLC-LINKS: REQ-TC-390
/// The values block `b` uses: instruction operands, the terminator's operand and branch
/// arguments.
fn block_uses(b: &BlockData) -> Vec<Value> {
    let args = b.insts.iter().flat_map(|i| i.args.iter().copied());
    args.chain(b.term.uses()).collect()
}

// TRLC-LINKS: REQ-TC-390
/// A target without arguments.
fn target(b: usize) -> Target {
    Target {
        block: Block(b as u32),
        args: vec![],
    }
}

// TRLC-LINKS: REQ-TC-390
/// Appends a block that branches to `to` with `args`; returns its index.
fn push_br(f: &mut Function, to: usize, args: Vec<Value>) -> usize {
    f.blocks.push(BlockData {
        params: vec![],
        insts: vec![],
        term: Term::Br(Target {
            block: Block(to as u32),
            args,
        }),
        loop_count: None,
        wcet_guard: None,
        prob: None,
        private: Vec::new(),
    });
    f.blocks.len() - 1
}

// TRLC-LINKS: REQ-TC-390
/// Redirects the edges of `blk` to `from` to `to`.
fn retarget(blk: &mut BlockData, from: usize, to: usize) {
    for t in blk.term.targets_mut() {
        if t.block.0 as usize == from {
            t.block = Block(to as u32);
        }
    }
}
