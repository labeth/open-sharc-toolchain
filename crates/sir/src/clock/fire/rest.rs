// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Shadow-promoted cloned-CFG fast-fire routine for [`Form::Rest`] and integer-div
//! fallbacks (docs/design/clocking.md section 4.21, REQ-TC-955).

use super::super::bind::{
    defs, exact_attrs, inst, touched, Cx, Exact, Form, Frame, Routine, Scope, TableWord, R,
};
use super::super::expr::Key;
use super::bkernel;
use super::fill::fill_fast;
use crate::ir::*;
use crate::opt::AddrFacts;
use std::collections::{BTreeMap, BTreeSet};

// TRLC-LINKS: REQ-TC-955
/// Number of memory words accessed by `i` (0 for non-load/store instructions).
fn access_words(c: &Function, i: &Inst) -> u32 {
    match i.op {
        Opcode::Load => i.ty.map_or(1, |t| t.words()),
        Opcode::Store => c.ty(i.args[1]).words(),
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-955
/// Collects every instance key overlapped by a multi-word load or store inside `body`.
fn collect_multiword_blocked(
    c: &Function,
    body: &BTreeSet<usize>,
    facts: &AddrFacts,
) -> BTreeSet<Key> {
    let mut blocked = BTreeSet::new();
    for i in body.iter().flat_map(|&b| &c.blocks[b].insts) {
        let words = access_words(c, i);
        if words > 1 {
            let (root, off) = facts.key_of(i.args[0]);
            blocked.extend((0..words as i64).map(|d| (root.clone(), off + d)));
        }
    }
    blocked
}

// TRLC-LINKS: REQ-TC-955
/// Predecessors within `body` of each block in `body`.
fn body_preds(c: &Function, body: &BTreeSet<usize>) -> BTreeMap<usize, Vec<usize>> {
    let mut preds: BTreeMap<usize, Vec<usize>> = body.iter().map(|&b| (b, Vec::new())).collect();
    let edges = body.iter().flat_map(|&b| {
        c.blocks[b]
            .term
            .targets()
            .into_iter()
            .map(move |t| (b, t.block.0 as usize))
    });
    for (b, dst) in edges {
        if let Some(p) = preds.get_mut(&dst) {
            p.push(b);
        }
    }
    preds
}

// TRLC-LINKS: REQ-TC-955
/// Returns `(has_store, has_load)` for accesses to `key` within `insts`.
fn block_shadow_accesses(insts: &[Inst], (facts, key): (&AddrFacts, &Key)) -> (bool, bool) {
    let mut has_store = false;
    let mut has_load = false;
    for i in insts {
        if !matches!(i.op, Opcode::Load | Opcode::Store) || facts.key_of(i.args[0]) != *key {
            continue;
        }
        has_store |= i.op == Opcode::Store;
        has_load |= i.op == Opcode::Load;
    }
    (has_store, has_load)
}

// TRLC-LINKS: REQ-TC-955
/// Scans `body` for stores and loads of `key`, returning per-block store presence and
/// whether any store or load occurs.
fn scan_shadow_accesses(
    c: &Function,
    body: &BTreeSet<usize>,
    (facts, key): (&AddrFacts, &Key),
) -> (BTreeMap<usize, bool>, bool, bool) {
    let mut stores_in = BTreeMap::new();
    let mut any_store = false;
    let mut any_load = false;
    for &b in body {
        let (s, l) = block_shadow_accesses(&c.blocks[b].insts, (facts, key));
        any_store |= s;
        any_load |= l;
        stores_in.insert(b, s);
    }
    (stores_in, any_store, any_load)
}

// TRLC-LINKS: REQ-TC-955
/// Performs one fixed-point pass updating `in_def`/`out_def` for definite-store analysis.
fn step_def_flow(
    (body, entry): (&BTreeSet<usize>, usize),
    (preds, stores_in): (&BTreeMap<usize, Vec<usize>>, &BTreeMap<usize, bool>),
    (in_def, out_def): (&mut BTreeMap<usize, bool>, &mut BTreeMap<usize, bool>),
) -> bool {
    let mut changed = false;
    for &b in body {
        let ps = &preds[&b];
        let ind = b != entry && !ps.is_empty() && ps.iter().all(|p| out_def[p]);
        let outd = ind || stores_in[&b];
        if ind != in_def[&b] || outd != out_def[&b] {
            in_def.insert(b, ind);
            out_def.insert(b, outd);
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-955
/// Computes for each block in `body` whether `key` is definitely stored on all paths from
/// `entry` before block entry.
fn compute_def_in(
    (body, entry): (&BTreeSet<usize>, usize),
    preds: &BTreeMap<usize, Vec<usize>>,
    stores_in: &BTreeMap<usize, bool>,
) -> BTreeMap<usize, bool> {
    let mut in_def: BTreeMap<usize, bool> = body.iter().map(|&b| (b, b != entry)).collect();
    let mut out_def: BTreeMap<usize, bool> = body
        .iter()
        .map(|&b| (b, (b != entry) || stores_in[&b]))
        .collect();
    while step_def_flow(
        (body, entry),
        (preds, stores_in),
        (&mut in_def, &mut out_def),
    ) {}
    in_def
}

// TRLC-LINKS: REQ-TC-955
/// Whether every load of `key` in block `b` occurs only after `def` is true.
fn block_loads_defined(insts: &[Inst], mut def: bool, (facts, key): (&AddrFacts, &Key)) -> bool {
    for i in insts.iter().filter(|i| facts.key_of(i.args[0]) == *key) {
        if i.op == Opcode::Load && !def {
            return false;
        }
        def |= i.op == Opcode::Store;
    }
    true
}

// TRLC-LINKS: REQ-TC-955
/// Checks whether every load of `key` in `body` is preceded by a store to `key` on all
/// paths from `entry`. Returns `Some(has_load)` when safe and `key` is stored at least
/// once, or `None` otherwise.
fn shadow_defined_before_load(
    (c, body, entry): (&Function, &BTreeSet<usize>, usize),
    preds: &BTreeMap<usize, Vec<usize>>,
    (facts, key): (&AddrFacts, &Key),
) -> Option<bool> {
    let (stores_in, any_store, any_load) = scan_shadow_accesses(c, body, (facts, key));
    if !any_store {
        return None;
    }
    if !any_load {
        return Some(false);
    }
    let in_def = compute_def_in((body, entry), preds, &stores_in);
    let ok = body
        .iter()
        .all(|&b| block_loads_defined(&c.blocks[b].insts, in_def[&b], (facts, key)));
    ok.then_some(true)
}

// TRLC-LINKS: REQ-TC-955
/// Removes dead stores to `shadow` from every block in `body`.
fn drop_shadow_stores(
    c: &mut Function,
    body: &BTreeSet<usize>,
    (facts, shadow): (&AddrFacts, &Key),
) {
    for &b in body {
        c.blocks[b]
            .insts
            .retain(|i| !(i.op == Opcode::Store && facts.key_of(i.args[0]) == *shadow));
    }
}

// TRLC-LINKS: REQ-TC-955
/// Redirects all loads and stores of `shadow` in `body` to a fresh 1-word stack slot in
/// `x.entry` and returns that slot value.
fn redirect_shadow_to_slot(
    x: &mut Exact,
    body: &BTreeSet<usize>,
    (facts, shadow): (&AddrFacts, &Key),
) -> Value {
    let slot = x.c.new_value(Type::Ptr(Space::Dm));
    x.entry.push(inst(
        (slot, Type::Ptr(Space::Dm)),
        Opcode::Stack,
        (Imm::Int(1), vec![]),
    ));
    let blocks =
        x.c.blocks
            .iter_mut()
            .enumerate()
            .filter_map(|(b, blk)| body.contains(&b).then_some(blk));
    for i in blocks.flat_map(|blk| &mut blk.insts) {
        if matches!(i.op, Opcode::Load | Opcode::Store) && facts.key_of(i.args[0]) == *shadow {
            i.args[0] = slot;
        }
    }
    slot
}

// TRLC-LINKS: REQ-TC-955
/// Promotes or drops dead stores for one shadow key, returning a stack slot if allocated.
fn promote_one_shadow(
    x: &mut Exact,
    (cx, preds, facts): (&Cx, &BTreeMap<usize, Vec<usize>>, &AddrFacts),
    (blocked, shadow): (&BTreeSet<Key>, &Key),
) -> Option<Value> {
    if blocked.contains(shadow) {
        return None;
    }
    let body = &cx.lf.l.body;
    let has_load = shadow_defined_before_load((&x.c, body, cx.lf.entry), preds, (facts, shadow))?;
    if !has_load {
        drop_shadow_stores(&mut x.c, body, (facts, shadow));
        return None;
    }
    Some(redirect_shadow_to_slot(x, body, (facts, shadow)))
}

// TRLC-LINKS: REQ-TC-955
/// Eliminates dead stores to shadow words of `cx.plan.shadows`, or redirects a shadow word
/// that is read after being stored within the iteration to a private 1-word stack slot.
/// Returns the stack slot values created (for [`touched`]).
fn promote_shadows(x: &mut Exact, cx: &Cx) -> Vec<Value> {
    if cx.plan.shadows.is_empty() {
        return Vec::new();
    }
    let body = &cx.lf.l.body;
    let facts = AddrFacts::new(&x.c);
    let blocked = collect_multiword_blocked(&x.c, body, &facts);
    let preds = body_preds(&x.c, body);
    cx.plan
        .shadows
        .iter()
        .filter_map(|(shadow, _)| promote_one_shadow(x, (cx, &preds, &facts), (&blocked, shadow)))
        .collect()
}

// TRLC-LINKS: REQ-TC-955
/// Removes dead instructions from the loop body of `x` when the refill spans multiple
/// blocks (`fill_blocks`), and returns the outside values needed.
fn needed_many(x: &mut Exact, fill_blocks: &[usize]) -> R<BTreeSet<Value>> {
    let body = &x.cx.lf.l.body;
    let fill_set: BTreeSet<usize> = fill_blocks.iter().copied().collect();
    let kept: Vec<usize> = body.iter().chain(fill_blocks).copied().collect();
    let mut work = Vec::new();
    for &b in &kept {
        let blk = &x.c.blocks[b];
        let is_fill = fill_set.contains(&b);
        let needed = |i: &&Inst| is_fill || i.op.has_side_effects();
        work.extend(
            blk.insts
                .iter()
                .filter(needed)
                .flat_map(|i| i.args.iter().copied()),
        );
        work.extend(blk.term.uses());
    }
    let (live, outside) = x.live(&kept, work)?;
    let keep = |i: &Inst| i.result.is_none_or(|r| live.contains(&r)) || i.op.has_side_effects();
    for b in body {
        x.c.blocks[*b].insts.retain(keep);
    }
    Ok(outside)
}

// TRLC-LINKS: REQ-TC-955
/// Like [`super::super::bind::signed`], including extra private call-frame stack pointers
/// `extra_own` when computing [`touched`].
fn signed_with_own(
    x: Exact,
    (f, cx): (&Function, &Cx),
    (name, env, extra_own): (&str, bool, &[Value]),
) -> R<Routine> {
    let (at, frame, kernel, kernel_pm) = (x.env, x.frame, x.kernel, x.kernel_pm);
    let (mut c, handed, entry) = (x.c, x.handed, x.entry);
    if !env && !handed.is_empty() {
        return Err("an outside value the table words bring in".into());
    }
    let streams = cx.streams.iter().map(|s| s.0);
    let own = cx.place.is_none().then_some(kernel);
    let params = std::iter::once(cx.inst).chain(streams).chain(own);
    let params = params.chain(env.then_some(at));
    let framed = (!frame.at.is_empty()).then_some(frame.ptr);
    let params: Vec<Value> = params.chain(framed).collect();
    c.sig = Sig {
        params: params.iter().map(|p| c.ty(*p)).collect(),
        ret: None,
        variadic: false,
    };
    let enter = Target {
        block: Block(cx.lf.l.header as u32),
        args: Vec::new(),
    };
    (c.blocks[0].params, c.blocks[0].insts, c.blocks[0].term) = (params, entry, Term::Br(enter));
    c.name = name.to_string();
    c.attrs = exact_attrs(f, cx.inst);
    crate::opt::remove_unreachable(&mut c);
    let own: Vec<Value> = [at, frame.ptr, kernel]
        .into_iter()
        .chain(kernel_pm)
        .chain(extra_own.iter().copied())
        .collect();
    let touched = touched(&c, cx, &own);
    Ok(Routine {
        func: c,
        handed,
        old: frame.at,
        touched,
    })
}

// TRLC-LINKS: REQ-TC-955
/// Initializes an [`Exact`] builder copy of `f` for `cx` and `form`.
fn init_exact<'a>(f: &'a Function, cx: &'a Cx<'a>, form: Form) -> Exact<'a> {
    let scope = Scope {
        f,
        body: &cx.lf.l.body,
        defs: defs(f),
    };
    let mut c = f.clone();
    let env = c.new_value(Type::Ptr(Space::Dm));
    let kernel = c.new_value(Type::Ptr(Space::Dm));
    let frame = Frame::new(&mut c, form);
    Exact {
        cx,
        scope,
        c,
        env,
        kernel,
        kernel_pm: None,
        handed: Vec::new(),
        done: BTreeSet::new(),
        entry: Vec::new(),
        subs: BTreeMap::new(),
        frame,
    }
}

// TRLC-LINKS: REQ-TC-955
/// Fast-fire routine function for [`Form::Rest`] (and the trap-safe fallback for
/// [`Form::Whole`]): promotes or eliminates shadow word accesses and uses [`fill_fast`].
pub(super) fn exact_rest_fast(
    (f, cx): (&Function, &Cx),
    (name, env, form): (&str, bool, Form),
    tables: &[TableWord],
) -> R<Routine> {
    let mut x = init_exact(f, cx, form);
    if let Some(base) = cx.place {
        x.placed(base);
    }
    let after = x.c.add_block();
    x.one_iteration(after);
    let mut back = Vec::new();
    if matches!(form, Form::Rest(_)) {
        x.rest(&mut back)?;
    }
    let own_slots = promote_shadows(&mut x, cx);
    let kk = bkernel((&mut x.c, after), (cx, x.kernel));
    x.kernel_pm = kk.1.map(|p| p.0);
    let empty_post = BTreeMap::new();
    fill_fast(
        (&mut x.c, after),
        (cx, kk, tables),
        (&empty_post, |_, _| Ok(())),
    )?;
    let fill_blocks: Vec<usize> = (after.0 as usize..x.c.blocks.len()).collect();
    for v in needed_many(&mut x, &fill_blocks)? {
        x.define(v)?;
    }
    x.entry.extend(back);
    signed_with_own(x, (f, cx), (name, env, &own_slots))
}
