// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Live-range splitting around natural loops during register allocation
//! (docs/architecture.md, docs/abi.md).

use super::cfg::{merged, Cfg};
use super::spill::{record_remat, reload, remat_constant, Source};
use crate::mir::{Addr, Class, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Natural loops as `(header block, body blocks)`.
pub(super) type Loops = [(usize, BTreeSet<usize>)];

// TRLC-LINKS: REQ-TC-053
/// Whether `w` may be split around a loop: not a 40-bit value (two words), an accumulator or
/// a circular-buffer index ([`MFunc::circ`]).
pub(super) fn splittable(mf: &MFunc, w: u32) -> bool {
    !mf.wide.contains(&w) && !mf.circ.contains(&w) && mf.vclass[w as usize] != Class::Mr
}

// TRLC-LINKS: REQ-TC-052
/// The exits of loop `k` where a value is live (by `live`, at a block's first position):
/// the first instruction after the labels of each such block outside the loop with a
/// predecessor in it. `None` if one of them lies in a loop that does not hold loop `k` (a
/// reload there would run on every pass of that loop).
pub(super) fn split_exits(
    (g, loops): (&Cfg, &Loops),
    k: usize,
    live: &dyn Fn(usize) -> bool,
) -> Option<Vec<usize>> {
    let (h, body) = &loops[k];
    let mut out = Vec::new();
    for (t, (ts, _)) in g.blocks.iter().enumerate() {
        let exit = !body.contains(&t) && body.iter().any(|b| g.succs[*b].contains(&t));
        if !exit || !live(2 * ts) {
            continue;
        }
        if loops
            .iter()
            .any(|(_, b2)| b2.contains(&t) && !b2.contains(h))
        {
            return None;
        }
        out.push(t);
    }
    Some(out)
}

/// Inputs for applying a round's loop splits.
pub(super) struct SplitInput<'a> {
    pub g: &'a Cfg,
    pub seg: &'a BTreeMap<Reg, Vec<(usize, usize)>>,
    pub loops: &'a Loops,
    pub reqs: &'a [(u32, usize)],
}

/// Planned insertions before and after instructions while splitting values around loops.
#[derive(Default)]
struct SplitEdits {
    before: BTreeMap<usize, Vec<MI>>,
    after: BTreeMap<usize, Vec<MI>>,
}

// TRLC-LINKS: REQ-TC-052
/// Splits each value `w` of `reqs` around its loop: the value goes to a stack slot after each
/// of its definitions (a constant needs none: [`remat_constant`]) and comes back at each exit
/// of the loop where it is live. Since the loop does not refer to it, it is then dead in the
/// loop, whose code can use its register; outside, it keeps its register. Every reload reads
/// what the value held: the slot is written after every definition, so it holds the value
/// wherever the value is live. Returns the values that could not be split (an exit or a
/// definition in a SIMD region, or no exit where it is live): the caller spills those whole.
pub(super) fn apply_splits(
    mf: &mut MFunc,
    input: &SplitInput,
    origin: &mut Vec<Option<usize>>,
) -> Vec<u32> {
    if input.reqs.is_empty() {
        return Vec::new();
    }
    let simd = simd_states_mask(mf);
    let mut edits = SplitEdits::default();
    let mut failed = Vec::new();
    for &req in input.reqs {
        if !plan_split(mf, (input, &simd), (req, &mut edits)) {
            failed.push(req.0);
        }
    }
    splice_split_edits(mf, edits, origin);
    failed
}

// TRLC-LINKS: REQ-TC-052
/// SIMD mode at each instruction position, in program order and along the control flow.
fn simd_states_mask(mf: &MFunc) -> Vec<bool> {
    let n = mf.insts.len();
    let (flow, _) = crate::simd::simd_states(mf);
    let mut simd = vec![false; n + 1];
    let mut on = false;
    for (i, mi) in mf.insts.iter().enumerate() {
        simd[i] = on || flow[i] == Some(true);
        match mi {
            MI::SimdOn(..) => on = true,
            MI::SimdOff(..) => on = false,
            _ => {}
        }
    }
    simd[n] = on;
    simd
}

// TRLC-LINKS: REQ-TC-052
fn plan_split(
    mf: &mut MFunc,
    (input, simd): (&SplitInput, &[bool]),
    ((w, k), edits): ((u32, usize), &mut SplitEdits),
) -> bool {
    let target = Reg::V(w);
    let ws = merged(input.seg.get(&target).map(Vec::as_slice).unwrap_or(&[]));
    let live = |q: usize| ws.iter().any(|x| x.0 <= q && q <= x.1);
    let Some(exits) = split_exits((input.g, input.loops), k, &live) else {
        return false;
    };
    let at = exit_positions(mf, input.g, &exits);
    let konst = remat_constant(mf, w);
    let defs = vreg_defs(mf, target);
    if !split_sites_clean(simd, (&at, &defs), konst.is_some()) {
        return false;
    }
    let class = mf.vclass[w as usize];
    let src = match konst {
        Some(imm) => {
            record_remat();
            Source::Const(imm)
        }
        None => record_split_stores(
            mf,
            (input.g, &defs, &at),
            ((target, class), &mut edits.after),
        ),
    };
    for p in at {
        let r = reload(mf, &src, (target, class));
        edits.before.entry(p).or_default().extend(r);
    }
    true
}

// TRLC-LINKS: REQ-TC-052
fn exit_positions(mf: &MFunc, g: &Cfg, exits: &[usize]) -> Vec<usize> {
    exits
        .iter()
        .map(|t| {
            let mut p = g.blocks[*t].0;
            while matches!(mf.insts.get(p), Some(MI::Label(_))) {
                p += 1;
            }
            p
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn vreg_defs(mf: &MFunc, target: Reg) -> Vec<usize> {
    (0..mf.insts.len())
        .filter(|i| mf.insts[*i].defs_uses().0.contains(&target))
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn split_sites_clean(simd: &[bool], (at, defs): (&[usize], &[usize]), is_const: bool) -> bool {
    let exits_bad = at.is_empty() || at.iter().any(|p| simd[*p]);
    let defs_bad = !is_const && defs.iter().any(|i| simd[*i] || simd[i + 1]);
    !exits_bad && !defs_bad
}

// TRLC-LINKS: REQ-TC-052
fn record_split_stores(
    mf: &mut MFunc,
    (g, defs, at): (&Cfg, &[usize], &[usize]),
    ((target, class), after): ((Reg, Class), &mut BTreeMap<usize, Vec<MI>>),
) -> Source {
    let slot = mf.slot(1);
    for i in &crate::splitstore::needed(mf, g, (defs, at)) {
        let st = split_store_insts(mf, (target, class), slot);
        if !crate::hooks::inject::on("split_no_store") {
            after.entry(*i).or_default().extend(st);
        }
    }
    Source::Slot(slot)
}

// TRLC-LINKS: REQ-TC-052
fn split_store_insts(mf: &mut MFunc, (target, class): (Reg, Class), slot: u32) -> Vec<MI> {
    if matches!(class, Class::I1 | Class::I2 | Class::M1 | Class::M2) {
        let r = mf.vreg(Class::R);
        vec![
            MI::Mov(None, r, target),
            MI::St(r, false, Addr::Slot(slot, 0)),
        ]
    } else {
        vec![MI::St(target, false, Addr::Slot(slot, 0))]
    }
}

// TRLC-LINKS: REQ-TC-052
fn splice_split_edits(mf: &mut MFunc, mut edits: SplitEdits, origin: &mut Vec<Option<usize>>) {
    let n = mf.insts.len();
    let old = std::mem::take(&mut mf.insts);
    let old_origin = std::mem::take(origin);
    for (i, (mi, o)) in old.into_iter().zip(old_origin).enumerate() {
        push_inserted(mf, origin, edits.before.remove(&i));
        mf.insts.push(mi);
        origin.push(o);
        push_inserted(mf, origin, edits.after.remove(&i));
    }
    push_inserted(mf, origin, edits.before.remove(&n));
}

// TRLC-LINKS: REQ-TC-052
fn push_inserted(mf: &mut MFunc, origin: &mut Vec<Option<usize>>, insts: Option<Vec<MI>>) {
    if let Some(v) = insts {
        origin.extend(v.iter().map(|_| None));
        mf.insts.extend(v);
    }
}
