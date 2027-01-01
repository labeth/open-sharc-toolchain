// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Spilling, constant rematerialisation, loop-hoisted reloads, SIMD-region reloads, and
//! local reload reuse during register allocation (docs/architecture.md, docs/abi.md).

use super::cfg::{cfg, live_into_entry, natural_loops, terminator, Cfg};
use super::pxsafe::{Placing, Tag};
use crate::legalize::Unsupported;
use crate::mir::{Addr, Class, Comp, Imm, MFunc, Reg, Sys, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Where a spilled value comes back from.
#[derive(Clone)]
pub(super) enum Source {
    /// Recreated by an immediate load ([`remat_constant`]); its definitions go.
    Const(Imm),
    /// Reloaded from a stack slot; every definition is followed by a store to it.
    Slot(u32),
}

/// Data registers R0-R15.
const R_REGS: usize = 16;

/// Tight window of [`Reuse`] (instructions) needing only 1 free data register.
const RELOAD_REUSE_WINDOW: usize = 12;

/// Extended window of [`Reuse`] (instructions) when at least [`EXTENDED_REUSE_MARGIN`] + 1
/// data registers are free across the span and claimed in [`PRESSURE`] so subsequent spills in
/// the same round cannot over-subscribe the freed register (REQ-TC-652).
const EXTENDED_REUSE_WINDOW: usize = 32;

/// Extra free data-register headroom required for [`Reuse`] spans longer than
/// [`RELOAD_REUSE_WINDOW`].
const EXTENDED_REUSE_MARGIN: usize = 2;

std::thread_local! {
    /// Data registers live at each original instruction in the current allocation round
    /// ([`note_pressure`]).
    static PRESSURE: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
    pub(crate) static REMATS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(crate) static SPILL_COST: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-651
pub(super) fn stats_snapshot() -> (usize, u64) {
    (remats(), spill_cost())
}

// TRLC-LINKS: REQ-TC-651
pub(super) fn restore_stats((r, c): (usize, u64)) {
    REMATS.with(|x| x.set(r));
    SPILL_COST.with(|x| x.set(c));
}

// TRLC-LINKS: REQ-TC-052
pub(super) fn record_remat() {
    REMATS.with(|c| c.set(c.get() + 1));
}

// TRLC-LINKS: REQ-TC-053
/// Weighted spill code of the allocations so far on this thread: every instruction the
/// allocator inserted (reloads, stores, rematerialised constants, split moves) counts its
/// estimated executions ([`frequencies`]). Callers take differences, like [`remats`].
pub fn spill_cost() -> u64 {
    SPILL_COST.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-053
pub(super) fn add_spill_cost(mf: &MFunc, origin: &[Option<usize>]) {
    let freq = super::frequencies_scaled(mf);
    let c: u64 = origin
        .iter()
        .zip(&freq)
        .filter(|(o, _)| o.is_none())
        .map(|(_, &w)| w)
        .sum();
    SPILL_COST.with(|x| x.set(x.get() + c));
}

// TRLC-LINKS: REQ-TC-053
/// Values rematerialised instead of spilled so far on this thread. Callers that judge a
/// variant by the spill slots its allocation needs (software pipelining, SIMD) count these
/// too: each one would have been a slot.
pub fn remats() -> usize {
    REMATS.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-052
/// Updates `simd` mode state on `SimdOn`/`SimdOff` and reports whether `mi` itself lies
/// inside or on the boundary of a SIMD region.
fn step_simd_region(mi: &MI, simd: &mut bool) -> bool {
    match mi {
        MI::SimdOn(..) => *simd = true,
        MI::SimdOff(..) => *simd = false,
        _ => {}
    }
    *simd || matches!(mi, MI::SimdOn(..) | MI::SimdOff(..))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-386
/// The constant `v` always holds, if it can be recreated instead of spilled: every
/// definition of `v` is a top-level `v = <data32>` (type 17) of the same immediate.
/// Accumulators and 40-bit values are never constants of this form. A reference inside a
/// SIMD region needs every definition inside one too ([`Uses::uniform`]): an immediate load
/// there writes the PEy complement as well (PGR 3-40), which is right for a value both lanes
/// hold (a broadcast immediate, `slpblock::bdcst`) and wrong for one defined outside.
pub(super) fn remat_constant(mf: &MFunc, v: u32) -> Option<Imm> {
    if mf.vclass[v as usize] == Class::Mr
        || mf.wide.contains(&v)
        || std::env::var_os("SHARC_CC_NO_REMAT").is_some()
    {
        return None;
    }
    let target = Reg::V(v);
    let mut u = Uses::default();
    let mut simd = false;
    for mi in &mf.insts {
        let in_region = step_simd_region(mi, &mut simd);
        if !u.note(mi, (target, in_region)) {
            return None;
        }
    }
    u.uniform().then_some(u.imm).flatten()
}

thread_local! {
    /// Constants referenced in SIMD regions are not recreated ([`without_region_remat`]).
    pub(crate) static NO_REGION_REMAT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-386
/// `f` with constants referenced in SIMD regions spilled to slots, not recreated
/// ([`Uses::uniform`]).
pub(crate) fn without_region_remat<T>(f: impl FnOnce() -> T) -> T {
    let old = NO_REGION_REMAT.with(|c| c.replace(true));
    let out = f();
    NO_REGION_REMAT.with(|c| c.set(old));
    out
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-470
/// Whether constants referenced in SIMD regions may be recreated there (not inside
/// [`without_region_remat`]; crate::slptrial keys its reuse by it).
pub(crate) fn region_remat() -> bool {
    !NO_REGION_REMAT.with(std::cell::Cell::get)
}

/// What [`remat_constant`] learns of one virtual register: the immediate of its definitions,
/// whether one lies outside a SIMD region and whether a reference lies inside one.
#[derive(Default)]
struct Uses {
    imm: Option<Imm>,
    def_out: bool,
    ref_in: bool,
}

impl Uses {
    // TRLC-LINKS: REQ-TC-052
    /// Notes `mi`'s references to `target`; false if it defines `target` other than by an
    /// immediate load of the same value.
    fn note(&mut self, mi: &MI, (target, in_region): (Reg, bool)) -> bool {
        let (d, u) = mi.defs_uses();
        let defd = d.contains(&target);
        self.ref_in |= in_region && (defd || u.contains(&target));
        if !defd {
            return true;
        }
        self.def_out |= !in_region;
        match mi {
            MI::Li(x, i) if *x == target && self.imm.as_ref().is_none_or(|j| j == i) => {
                self.imm = Some(i.clone());
                true
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-386
    /// Whether a reload of the constant is right wherever it goes: no reference inside a
    /// SIMD region, or every definition inside one (`SHARC_CC_NO_REGION_REMAT` and
    /// [`without_region_remat`] keep the constants referenced in regions as slots).
    fn uniform(&self) -> bool {
        let region_remat = std::env::var_os("SHARC_CC_NO_REGION_REMAT").is_none()
            && !NO_REGION_REMAT.with(std::cell::Cell::get);
        !self.ref_in || (!self.def_out && region_remat)
    }
}

// TRLC-LINKS: REQ-TC-052
/// The virtual registers [`remat_constant`] accepts and their constants, in one pass.
/// Valid for a whole allocation round: spilling one value rewrites only its own references.
pub(super) fn constant_vregs(mf: &MFunc) -> BTreeMap<u32, Imm> {
    let mut uses: BTreeMap<u32, (Uses, bool)> = BTreeMap::new();
    let mut simd = false;
    for mi in &mf.insts {
        let in_region = step_simd_region(mi, &mut simd);
        note_refs(&mut uses, mi, in_region);
    }
    uses.into_iter()
        .filter(|(n, _)| mf.vclass[*n as usize] != Class::Mr && !mf.wide.contains(n))
        .filter(|(_, (u, ok))| *ok && u.uniform())
        .filter_map(|(n, (u, _))| Some((n, u.imm?)))
        .collect()
}

// TRLC-LINKS: REQ-TC-052
/// [`Uses::note`] for every virtual register `mi` references (the flag: still a constant).
fn note_refs(uses: &mut BTreeMap<u32, (Uses, bool)>, mi: &MI, in_region: bool) {
    let (d, u) = mi.defs_uses();
    for n in d.iter().chain(&u).filter_map(vreg_num) {
        let e = uses.entry(n).or_insert_with(|| (Uses::default(), true));
        e.1 = e.1 && e.0.note(mi, (Reg::V(n), in_region));
    }
}

// TRLC-LINKS: REQ-TC-052
fn vreg_num(r: &Reg) -> Option<u32> {
    match r {
        Reg::V(n) => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
/// `t = <the value of the spilled register>`.
pub(super) fn reload(mf: &mut MFunc, src: &Source, (t, class): (Reg, Class)) -> Vec<MI> {
    let src = inject_reload_fault(mf, src);
    match &src {
        Source::Const(imm) => vec![MI::Li(t, imm.clone())],
        // An index register is not the data of a stack (I6) access (same DAG, PGR 9-13):
        // through a data register (dagsplit::fold joins legal pairs back).
        // M registers likewise (no ureg load of M from a stack slot is relied on).
        Source::Slot(slot) if reload_via_data(class) => {
            let r = mf.vreg(Class::R);
            vec![MI::Ld(r, false, Addr::Slot(*slot, 0)), MI::Mov(None, t, r)]
        }
        Source::Slot(slot) => vec![MI::Ld(t, false, Addr::Slot(*slot, 0))],
    }
}

// TRLC-LINKS: REQ-TC-052
fn inject_reload_fault(mf: &mut MFunc, src: &Source) -> Source {
    use crate::hooks::inject;
    match src {
        // Test switches: a rematerialised constant off by one, a reload from another slot.
        Source::Const(Imm::Num(n)) if inject::on("remat_wrong_constant") => {
            Source::Const(Imm::Num(n.wrapping_add(1)))
        }
        Source::Slot(_) if inject::on("spill_reload_wrong_slot") => Source::Slot(mf.slot(1)),
        s => s.clone(),
    }
}

// TRLC-LINKS: REQ-TC-052
fn reload_via_data(class: Class) -> bool {
    let strict_i = matches!(class, Class::I1 | Class::I2) && crate::dagsplit::strict_loads();
    matches!(class, Class::M1 | Class::M2) || strict_i
}

/// Parameters shared across helpers of [`spill_split`].
struct SpillCtx<'a> {
    v: u32,
    class: Class,
    target: Reg,
    pref: Option<u16>,
    src: Source,
    refs: &'a [(bool, bool)],
    reusable: bool,
}

impl<'a> SpillCtx<'a> {
    // TRLC-LINKS: REQ-TC-052
    fn new_reg(&self, mf: &mut MFunc) -> Reg {
        let t = mf.vreg(self.class);
        if let (Some(m), Reg::V(n)) = (self.pref, t) {
            mf.prefs.insert(n, m);
        }
        t
    }

    // TRLC-LINKS: REQ-TC-052
    fn is_const_def(&self, mi: &MI) -> bool {
        matches!(self.src, Source::Const(_)) && matches!(mi, MI::Li(x, _) if *x == self.target)
    }
}

/// Planned hoisted/region reloads and deferred post-`SimdOff` stores before rewriting a
/// spilled value.
#[derive(Default)]
struct HoistPlan {
    rename: BTreeMap<usize, Reg>,
    insert: BTreeMap<usize, Vec<MI>>,
    defer_def: BTreeSet<usize>,
    hoisted: Vec<u32>,
}

/// Output of rewriting a function's instructions for one spilled value.
struct BuiltSpill {
    insts: Vec<MI>,
    org: Vec<crate::spillidx::Source>,
    made: BTreeSet<u32>,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-253, REQ-TC-355
/// Rewrites the spilled register `v` (one data word, outside an accumulator) to come back
/// from `src`. The uses inside a loop that does not define `v` (the innermost loop holding
/// the use) share one reload at the end of each block entering the loop's header from outside,
/// so the loop itself keeps the value in a register. Other uses, and every use of a value made
/// by such a hoist (`no_hoist`, so that spilling it again converges), get their own reload
/// right before them. A reload changes no flags (immediate loads and loads from the stack), so
/// it may stand wherever a reload right before the use would.
///
/// A hoist is kept only if the new register is not live into the function entry: then every
/// path to each of its uses passes one of its reloads, and since the loop does not define `v`,
/// each of them gives the value the use would have read.
fn spill_split(
    mf: &mut MFunc,
    (v, src): (u32, Source),
    (no_hoist, origin): (&mut BTreeSet<u32>, &mut Vec<Option<usize>>),
) {
    let refs = crate::spillidx::refs(mf, v);
    let ctx = SpillCtx {
        v,
        class: mf.vclass[v as usize],
        target: Reg::V(v),
        pref: mf.prefs.get(&v).copied(),
        src,
        refs: &refs,
        reusable: !no_hoist.contains(&v),
    };
    let mut plan = plan_hoists(mf, &ctx, no_hoist);
    let old = std::mem::take(&mut mf.insts);
    let old_origin = std::mem::take(origin);
    let mut built = build_spilled(mf, &ctx, ((&old, &old_origin), &plan));
    mf.insts = built.insts;
    if !plan.hoisted.is_empty() && !keep_hoisted(mf, v, &plan.hoisted) {
        let empty = HoistPlan::default();
        built = build_spilled(mf, &ctx, ((&old, &old_origin), &empty));
        mf.insts = built.insts;
        plan.hoisted.clear();
    }
    *origin = crate::spillidx::rewritten(built.org, v);
    no_hoist.extend(plan.hoisted);
    // A register kept across several references is spilled reference by reference if it is
    // chosen again (so that spilling converges).
    no_hoist.extend(built.made);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-355, REQ-TC-671
fn plan_hoists(mf: &mut MFunc, ctx: &SpillCtx, no_hoist: &BTreeSet<u32>) -> HoistPlan {
    let mut plan = HoistPlan::default();
    let hoist = !no_hoist.contains(&ctx.v) && hoist_enabled(mf, ctx) && !in_region_def(mf, ctx);
    if hoist {
        hoist_loop_reloads(mf, ctx, &mut plan);
    }
    if !no_hoist.contains(&ctx.v) && std::env::var_os("SHARC_CC_NO_REGION_RELOAD").is_none() {
        region_reloads(mf, ctx, &mut plan);
    }
    plan
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-386
/// Whether a definition of `v` lies inside a SIMD region: a constant defined there holds in
/// both lanes ([`remat_constant`]), and its reloads stay at its uses in the region (a
/// reload hoisted before the loop would write only the PEx half).
fn in_region_def(mf: &MFunc, ctx: &SpillCtx) -> bool {
    let simd = simd_after_mask(mf);
    (0..mf.insts.len()).any(|i| ctx.refs[i].0 && simd[i])
}

// TRLC-LINKS: REQ-TC-052
/// Hoist invariant comparison thresholds: a reload immediately before the
/// comparison cannot pack with its consumer. Hoisting all slots instead
/// can displace loop-carried values (LSTM and WaveNet).
fn hoist_enabled(mf: &MFunc, ctx: &SpillCtx) -> bool {
    match ctx.src {
        Source::Const(_) => std::env::var_os("SHARC_CC_NO_REMAT_HOIST").is_none(),
        Source::Slot(_) if std::env::var_os("SHARC_CC_SPILL_HOIST").is_some() => true,
        Source::Slot(_) => {
            let compares = |mi: &MI| matches!(mi, MI::Comp(None, Comp::FComp(..)));
            let mut refs = ctx.refs.iter().zip(&mf.insts);
            let speed = crate::target::five_stage() && !mf.opt_size;
            speed && refs.all(|((_, used), mi)| !used || compares(mi))
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn hoist_loop_reloads(mf: &mut MFunc, ctx: &SpillCtx, plan: &mut HoistPlan) {
    let g = cfg(mf);
    let block_of = block_of_insts(&g, mf.insts.len());
    let simd = simd_after_mask(mf);
    let loops = loops_without_defs(mf, (&g, ctx), &block_of);
    let uses_in = collect_loop_uses(ctx.refs, &block_of, &loops);
    for (k, uses) in uses_in {
        // An entry reload would populate PEx only, not the paired lane.
        if matches!(ctx.src, Source::Slot(_)) && uses.iter().any(|&i| simd[i]) {
            continue;
        }
        hoist_one_loop(
            mf,
            (ctx, &g, &simd),
            (
                LoopUses {
                    lp: &loops[k],
                    uses,
                },
                plan,
            ),
        );
    }
}

/// Natural loop and the use sites inside it sharing a hoisted reload.
struct LoopUses<'a> {
    lp: &'a (usize, BTreeSet<usize>),
    uses: Vec<usize>,
}

// TRLC-LINKS: REQ-TC-052
fn block_of_insts(g: &Cfg, n: usize) -> Vec<usize> {
    let mut block_of = vec![0usize; n];
    for (bi, &(s, e)) in g.blocks.iter().enumerate() {
        block_of[s..e].fill(bi);
    }
    block_of
}

// TRLC-LINKS: REQ-TC-052
fn simd_after_mask(mf: &MFunc) -> Vec<bool> {
    let mut simd = vec![false; mf.insts.len() + 1];
    let mut on = false;
    for (i, mi) in mf.insts.iter().enumerate() {
        match mi {
            MI::SimdOn(..) => on = true,
            MI::SimdOff(..) => on = false,
            _ => {}
        }
        simd[i + 1] = on;
    }
    simd
}

// TRLC-LINKS: REQ-TC-052
fn loops_without_defs(
    mf: &MFunc,
    (g, ctx): (&Cfg, &SpillCtx),
    block_of: &[usize],
) -> Vec<(usize, BTreeSet<usize>)> {
    // Blocks defining `v` (other than by the dropped constant loads).
    let def_blocks: BTreeSet<usize> = (0..mf.insts.len())
        .filter(|&i| ctx.refs[i].0 && !ctx.is_const_def(&mf.insts[i]))
        .map(|i| block_of[i])
        .collect();
    natural_loops(g)
        .into_iter()
        .filter(|(_, body)| body.is_disjoint(&def_blocks))
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn collect_loop_uses(
    refs: &[(bool, bool)],
    block_of: &[usize],
    loops: &[(usize, BTreeSet<usize>)],
) -> BTreeMap<usize, Vec<usize>> {
    let mut uses_in: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, _) in refs.iter().enumerate().filter(|(_, r)| r.1) {
        let b = block_of[i];
        let innermost = (0..loops.len())
            .filter(|k| loops[*k].1.contains(&b))
            .min_by_key(|k| loops[*k].1.len());
        if let Some(k) = innermost {
            uses_in.entry(k).or_default().push(i);
        }
    }
    uses_in
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-623
fn hoist_one_loop(
    mf: &mut MFunc,
    (ctx, g, simd): (&SpillCtx, &Cfg, &[bool]),
    (lu, plan): (LoopUses, &mut HoistPlan),
) {
    let Some(mut at) = loop_entry_positions(mf, (g, simd), lu.lp) else {
        return;
    };
    // A hoisted register lives across the loop: keep its operand-group preference for
    // rematerialised constants (which loop dual-compute prefs depend on) or when
    // SHARC_CC_HOIST_PREFS=1, so hoisted constants do not break dual-compute bundling.
    let keep_pref =
        matches!(ctx.src, Source::Const(_)) || std::env::var_os("SHARC_CC_HOIST_PREFS").is_some();
    let t = if keep_pref {
        ctx.new_reg(mf)
    } else {
        mf.vreg(ctx.class)
    };
    if crate::hooks::inject::on("spill_hoist_no_reload") {
        at.clear();
    }
    for pos in at {
        let r = reload(mf, &ctx.src, (t, ctx.class));
        plan.insert.entry(pos).or_default().extend(r);
    }
    plan.rename.extend(lu.uses.into_iter().map(|i| (i, t)));
    if let Reg::V(tn) = t {
        plan.hoisted.push(tn);
    }
}

// TRLC-LINKS: REQ-TC-052
fn loop_entry_positions(
    mf: &MFunc,
    (g, simd): (&Cfg, &[bool]),
    (h, body): &(usize, BTreeSet<usize>),
) -> Option<Vec<usize>> {
    let mut at = Vec::new();
    let ok = (0..g.blocks.len())
        .filter(|p| g.succs[*p].contains(h) && !body.contains(p))
        .all(|p| {
            let Some(pos) = block_exit_insert_pos(mf, g.blocks[p]) else {
                return false;
            };
            at.push(pos);
            !simd[pos]
        });
    (ok && !at.is_empty()).then_some(at)
}

// TRLC-LINKS: REQ-TC-052
fn block_exit_insert_pos(mf: &MFunc, (s, e): (usize, usize)) -> Option<usize> {
    let t = terminator(&mf.insts, (s, e));
    if t + 1 < e {
        return None;
    }
    match &mf.insts[t] {
        MI::Jump(_, _, false) | MI::Do(..) => Some(e - 1),
        MI::Jump(..) | MI::JumpInd(..) | MI::LoopEnd(_) | MI::Ret | MI::Rti | MI::RestoreRet(_) => {
            None
        }
        _ => Some(e),
    }
}

/// Mutable state used while rebuilding a function body during [`spill_split`].
struct SpillBuilder {
    out: Vec<MI>,
    /// `(original instruction, index in old)` of every instruction.
    org: Vec<crate::spillidx::Source>,
    reuse: Reuse,
}

impl SpillBuilder {
    // TRLC-LINKS: REQ-TC-052
    fn new(len: usize, reusable: bool) -> Self {
        SpillBuilder {
            out: Vec::with_capacity(len + 8),
            org: Vec::with_capacity(len + 8),
            reuse: Reuse::new(reusable),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    /// Spill code pushed since the last original instruction is inserted (`None`).
    fn pad(&mut self) {
        self.org.resize(self.out.len(), (None, None));
    }

    // TRLC-LINKS: REQ-TC-052
    fn push_inserted(&mut self, insts: Option<&Vec<MI>>) {
        if let Some(v) = insts {
            self.out.extend(v.iter().cloned());
            self.pad();
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn push_kept(&mut self, mi: MI, o: Option<usize>, i: usize) {
        self.out.push(mi);
        self.org.push((o, Some(i)));
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-253
fn build_spilled(mf: &mut MFunc, ctx: &SpillCtx, (old, plan): (Code, &HoistPlan)) -> BuiltSpill {
    let mut b = SpillBuilder::new(old.0.len(), ctx.reusable);
    for (i, (mi, &o)) in old.0.iter().zip(old.1).enumerate() {
        b.push_inserted(plan.insert.get(&i));
        rewrite_spilled_inst(mf, (&mut b, ctx), ((old, plan), (i, mi, o)));
    }
    b.push_inserted(plan.insert.get(&old.0.len()));
    BuiltSpill {
        insts: b.out,
        org: b.org,
        made: b.reuse.made,
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-253
fn rewrite_spilled_inst(
    mf: &mut MFunc,
    (b, ctx): (&mut SpillBuilder, &SpillCtx),
    ((old, plan), (i, mi, o)): ((Code, &HoistPlan), (usize, &MI, Option<usize>)),
) {
    if ctx.is_const_def(mi) {
        return;
    }
    let (defd, used) = ctx.refs[i];
    if !used && !defd {
        b.push_kept(mi.clone(), o, i);
        return;
    }
    let t = acquire_spill_reg(mf, (b, ctx), (old, plan.rename.get(&i).copied(), i, used));
    let mut mi = mi.clone();
    mi.map_regs(&mut |r, _| if r == ctx.target { t } else { r });
    emit_spilled_ref(
        mf,
        (b, ctx),
        SpilledRef {
            mi,
            o,
            i,
            t,
            defd,
            used,
            defer: plan.defer_def.contains(&i),
        },
    );
}

/// One rewritten instruction referencing a spilled value.
struct SpilledRef {
    mi: MI,
    o: Option<usize>,
    i: usize,
    t: Reg,
    defd: bool,
    used: bool,
    defer: bool,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-253
fn acquire_spill_reg(
    mf: &mut MFunc,
    (b, ctx): (&mut SpillBuilder, &SpillCtx),
    (old, renamed, i, used): (Code, Option<Reg>, usize, bool),
) -> Reg {
    if let Some(t) = b.reuse.take(old, i, renamed) {
        return t;
    }
    let t = ctx.new_reg(mf);
    if used {
        let r = reload(mf, &ctx.src, (t, ctx.class));
        b.out.extend(r);
        b.pad();
    }
    b.reuse.note(i, t);
    t
}

// TRLC-LINKS: REQ-TC-052
fn emit_spilled_ref(mf: &mut MFunc, (b, ctx): (&mut SpillBuilder, &SpillCtx), r: SpilledRef) {
    // Test switches: the store of a definition left out, or put before it.
    // (Only for a definition that also reads the value: the store then writes the
    // reloaded old value.)
    let early = r.used && crate::hooks::inject::on("spill_store_before_def");
    let store = r.defd && !r.defer && !crate::hooks::inject::on("spill_no_store");
    if !early {
        b.push_kept(r.mi.clone(), r.o, r.i);
    }
    if let (true, Source::Slot(slot)) = (store, &ctx.src) {
        push_spill_slot_store(mf, &mut b.out, (r.t, ctx.class, *slot));
        b.pad();
    }
    if early {
        b.push_kept(r.mi, r.o, r.i);
    }
}

// TRLC-LINKS: REQ-TC-052
fn push_spill_slot_store(mf: &mut MFunc, out: &mut Vec<MI>, (t, class, slot): (Reg, Class, u32)) {
    if matches!(class, Class::I1 | Class::I2 | Class::M1 | Class::M2) {
        let r = mf.vreg(Class::R);
        out.push(MI::Mov(None, r, t));
        out.push(MI::St(r, false, Addr::Slot(slot, 0)));
    } else {
        out.push(MI::St(t, false, Addr::Slot(slot, 0)));
    }
}

// TRLC-LINKS: REQ-TC-052
fn keep_hoisted(mf: &MFunc, v: u32, hoisted: &[u32]) -> bool {
    let regs: BTreeSet<Reg> = hoisted.iter().map(|t| Reg::V(*t)).collect();
    let entry_live = live_into_entry(mf, &cfg(mf), &regs);
    let keep = !entry_live || crate::hooks::inject::on("spill_hoist_no_reload");
    if std::env::var_os("SHARC_CC_SPILL_TRACE").is_some() {
        let note = if keep {
            ""
        } else {
            ": live into the entry, undone"
        };
        eprintln!(
            "{}: %v{} reloaded before {} loop(s){note}",
            mf.name,
            v,
            hoisted.len()
        );
    }
    keep
}

// TRLC-LINKS: REQ-TC-355, REQ-TC-671
/// For each straight-line SIMD region ([`crate::slpblock`]), in program order:
/// - Read-only uses of `v` share one reload placed right before `SimdOn` (so PEy copies name
///   the reloaded register and no stack load enters `SimdOn..SimdOff`).
/// - A single unconditional definition of `v` strictly inside `SimdOn..SimdOff` (with no
///   earlier use in the region) keeps one temporary through `SimdOff` and any trailing
///   `MI::FromS` read-backs, placing its spill store immediately after them in SISD mode.
///
/// New registers go to `plan.hoisted` (so a second spill of one converges).
fn region_reloads(mf: &mut MFunc, ctx: &SpillCtx, plan: &mut HoistPlan) {
    for region in super::simd::straight_regions(mf) {
        if !(region.0..=region.1).any(|i| ctx.refs[i].0) {
            plan_region_reload(mf, region, (ctx, plan));
            continue;
        }
        if let Source::Slot(slot) = ctx.src {
            plan_defer_region_def(mf, (region, slot), (ctx, plan));
        }
    }
}

// TRLC-LINKS: REQ-TC-355
fn plan_region_reload(
    mf: &mut MFunc,
    (on, off): (usize, usize),
    (ctx, plan): (&SpillCtx, &mut HoistPlan),
) {
    let uses: Vec<usize> = (on..=off).filter(|i| ctx.refs[*i].1).collect();
    if uses.is_empty() || uses.iter().any(|i| plan.rename.contains_key(i)) {
        return;
    }
    let t = mf.vreg(ctx.class);
    let r = reload(mf, &ctx.src, (t, ctx.class));
    plan.insert.entry(on).or_default().extend(r);
    plan.rename.extend(uses.into_iter().map(|i| (i, t)));
    if let Reg::V(n) = t {
        plan.hoisted.push(n);
    }
}

// TRLC-LINKS: REQ-TC-671
fn plan_defer_region_def(
    mf: &mut MFunc,
    (region, slot): ((usize, usize), u32),
    (ctx, plan): (&SpillCtx, &mut HoistPlan),
) {
    if !matches!(mf.insts[region.1], MI::SimdOff(_)) {
        return;
    }
    let Some(def) = super::simd::find_defer_def(mf, region, (ctx.target, ctx.refs)) else {
        return;
    };
    if def.renames.iter().any(|i| plan.rename.contains_key(i)) {
        return;
    }
    let t = ctx.new_reg(mf);
    plan.defer_def.extend(def.def_ats);
    plan.rename.extend(def.renames.into_iter().map(|i| (i, t)));
    let mut st = Vec::new();
    push_spill_slot_store(mf, &mut st, (t, ctx.class, slot));
    plan.insert.entry(def.store_at).or_default().extend(st);
    if let Reg::V(n) = t {
        plan.hoisted.push(n);
    }
}

/// Reloads of a spilled value shared by references close together in one block
/// ([`spill_split`]): a use within `window` instructions of the previous reference (a reload or
/// a definition) reads that reference's register instead of a new reload, unless control flow,
/// a call or a SIMD mode switch lies between. `SHARC_CC_RELOAD_REUSE=k` sets the window (0: off).
struct Reuse {
    window: usize,
    /// The last reference rewritten without a hoist: (index, its register).
    last: Option<(usize, Reg)>,
    /// The registers kept across several references.
    made: BTreeSet<u32>,
}

impl Reuse {
    // TRLC-LINKS: REQ-TC-253, REQ-TC-652
    fn new(enabled: bool) -> Reuse {
        let window = std::env::var("SHARC_CC_RELOAD_REUSE")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(EXTENDED_REUSE_WINDOW);
        Reuse {
            window: if enabled { window } else { 0 },
            last: None,
            made: BTreeSet::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-253, REQ-TC-652
    /// The register the reference at `i` reads without a new reload: the hoisted one
    /// (`renamed`), or the register of the previous reference when it is near.
    fn take(&mut self, old: Code, i: usize, renamed: Option<Reg>) -> Option<Reg> {
        if renamed.is_some() {
            self.last = None;
            return renamed;
        }
        let (j, t) = self.last.filter(|(j, _)| self.near(old, (*j, i)))?;
        claim_room(&old.1[j + 1..i]);
        if let Reg::V(n) = t {
            self.made.insert(n);
        }
        self.last = Some((i, t));
        Some(t)
    }

    // TRLC-LINKS: REQ-TC-253
    /// The reference at `i` got the new register `t`.
    fn note(&mut self, i: usize, t: Reg) {
        self.last = Some((i, t));
    }

    // TRLC-LINKS: REQ-TC-253, REQ-TC-652
    /// Whether the reference at `i` may read the register of the reference at `j`: close
    /// enough, nothing between that ends the block or the register's life, and sufficient
    /// free data registers at every original instruction between ([`PRESSURE`]). Spans
    /// beyond [`RELOAD_REUSE_WINDOW`] require [`EXTENDED_REUSE_MARGIN`] extra headroom.
    fn near(&self, (old, org): Code, (j, i): (usize, usize)) -> bool {
        let dist = i.saturating_sub(j);
        if dist == 0 || dist > self.window {
            return false;
        }
        let margin = if dist > RELOAD_REUSE_WINDOW {
            EXTENDED_REUSE_MARGIN
        } else {
            0
        };
        old[j + 1..i].iter().all(|m| !barrier(m)) && room(&org[j + 1..i], margin)
    }
}

/// A function body during spilling: its instructions and, for each, the original
/// instruction it is (`None`: inserted).
type Code<'a> = (&'a [MI], &'a [Option<usize>]);

// TRLC-LINKS: REQ-TC-652
/// Records that [`Reuse`] claimed one data register across `org` so subsequent spills in the
/// same round do not over-subscribe the same free register slot.
fn claim_room(org: &[Option<usize>]) {
    PRESSURE.with(|p| {
        let mut p = p.borrow_mut();
        for o in org.iter().flatten() {
            if let Some(n) = p.get_mut(*o) {
                *n += 1;
            }
        }
    });
}

// TRLC-LINKS: REQ-TC-253, REQ-TC-652
/// Whether at least `margin + 1` data registers are free at every original instruction of
/// `org` in the allocation round's liveness ([`PRESSURE`]; inserted instructions count as
/// free).
fn room(org: &[Option<usize>], margin: usize) -> bool {
    PRESSURE.with(|p| {
        let p = p.borrow();
        org.iter()
            .flatten()
            .all(|o| p.get(*o).is_none_or(|n| (*n as usize) + margin < R_REGS))
    })
}

// TRLC-LINKS: REQ-TC-253
/// Records for [`Reuse`] how many data registers stay live at each original instruction once
/// the values spilled in this round (`spills`) are gone ([`PRESSURE`]); `vseg`: the round's
/// merged live segments, `origin`: the original instruction of each current one.
pub(super) fn note_pressure(
    mf: &MFunc,
    vseg: &BTreeMap<Reg, Vec<(usize, usize)>>,
    (origin, spills): (&[Option<usize>], &[u32]),
) {
    let n = 2 * mf.insts.len() + 2;
    let mut delta = vec![0i64; n + 1];
    let kept = |r: &Reg| match r {
        Reg::V(v) => mf.vclass[*v as usize] == Class::R && !spills.contains(v),
        Reg::R(_) => true,
        _ => false,
    };
    for (a, b) in vseg.iter().filter(|(r, _)| kept(r)).flat_map(|(_, ss)| ss) {
        delta[(*a).min(n)] += 1;
        delta[(*b + 1).min(n)] -= 1;
    }
    let live: Vec<u32> = delta
        .iter()
        .scan(0i64, |c, d| {
            *c += d;
            Some(*c as u32)
        })
        .collect();
    let mut press = vec![0u32; origin.iter().flatten().max().map_or(0, |m| m + 1)];
    for (i, o) in origin.iter().enumerate() {
        if let Some(o) = o {
            press[*o] = live[2 * i].max(live[2 * i + 1]);
        }
    }
    PRESSURE.with(|p| *p.borrow_mut() = press);
}

// TRLC-LINKS: REQ-TC-253
/// Control flow, a call, a SIMD mode switch or inline assembly: no register is kept across it
/// by [`Reuse`].
fn barrier(m: &MI) -> bool {
    matches!(
        m,
        MI::Label(_)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::SimdOn(..)
            | MI::SimdOff(_)
            | MI::Ret
            | MI::Rti
            | MI::RestoreRet(_)
            | MI::Asm(_)
    )
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-543, REQ-TC-555
/// Rewrites every reference to `v` through a new stack slot, or recreates it when it is a
/// constant (`konst`, the round's [`constant_vregs`] entry of `v`); reloads in loops that do not define it go before the loop
/// ([`spill_split`]). The reloads of a constant made by an earlier spill (`no_hoist`) join
/// `no_hoist` too: otherwise two reloads before one instruction take turns being hoisted and
/// spilled again and the allocation never converges (REQ-TC-555).
pub(super) fn spill(
    mf: &mut MFunc,
    (v, konst): (u32, Option<&Imm>),
    (no_hoist, origin): (&mut BTreeSet<u32>, &mut Vec<Option<usize>>),
) -> Result<(), Unsupported> {
    super::within_limit(mf)?;
    let class = mf.vclass[v as usize];
    let konst = konst.filter(|_| std::env::var_os("SHARC_CC_NO_REMAT").is_none());
    if let Some(imm) = konst.cloned() {
        record_remat();
        let first_new = mf.vclass.len() as u32;
        let again = no_hoist.contains(&v);
        spill_split(mf, (v, Source::Const(imm)), (no_hoist, origin));
        if again {
            no_hoist.extend(first_new..mf.vclass.len() as u32);
        }
        return Ok(());
    }
    if class == Class::Mr {
        return spill_acc(mf, v, origin);
    }
    if mf.wide.contains(&v) {
        return spill_wide(mf, v, origin);
    }
    let slot = mf.slot(1);
    spill_split(mf, (v, Source::Slot(slot)), (no_hoist, origin));
    Ok(())
}

/// Output buffers while spilling a wide or accumulator register.
struct SpillBuf<'a> {
    insts: &'a mut Vec<MI>,
    origin: &'a mut Vec<Option<usize>>,
}

// TRLC-LINKS: REQ-TC-052
/// Spills a 40-bit float: two words through PX (PX1 = bits 7-0 in its top byte, then PX2 =
/// bits 39-8, PGR 2-10; the memory layout of `sir::arith::f40_words`). PX transfers leave
/// the ALU flags alone. The code is placed where PX is free (super::pxsafe).
fn spill_wide(mf: &mut MFunc, v: u32, origin: &mut Vec<Option<usize>>) -> Result<(), Unsupported> {
    let slot = mf.slot(2);
    let old = std::mem::take(&mut mf.insts);
    let mut insts = Vec::with_capacity(old.len() + 16);
    let target = Reg::V(v);
    let old_origin = std::mem::take(origin);
    // What each instruction is to this spill, for the placement of its code where PX is
    // free (super::pxsafe).
    let mut tags = Vec::with_capacity(old.len() + 16);
    for (mi, o) in old.into_iter().zip(old_origin) {
        let (d, u) = mi.defs_uses();
        let (used, defd) = (u.contains(&target), d.contains(&target));
        let mut buf = SpillBuf {
            insts: &mut insts,
            origin: &mut *origin,
        };
        spill_wide_inst(mf, (target, slot), (&mut buf, (mi, o)));
        let group = |on: bool, t: Tag| [t; 3].into_iter().take(if on { 3 } else { 0 });
        tags.extend(group(used, Tag::Reload));
        tags.push(Tag::Code);
        tags.extend(group(defd, Tag::Store));
    }
    let mut placing = Placing {
        insts: &mut insts,
        origin,
        tags,
    };
    placing.place(mf)?;
    mf.insts = insts;
    Ok(())
}

// TRLC-LINKS: REQ-TC-052
fn spill_wide_inst(
    mf: &mut MFunc,
    (target, slot): (Reg, u32),
    (buf, (mut mi, o)): (&mut SpillBuf, (MI, Option<usize>)),
) {
    let (d, u) = mi.defs_uses();
    let (used, defd) = (u.contains(&target), d.contains(&target));
    if !used && !defd {
        buf.insts.push(mi);
        buf.origin.push(o);
        return;
    }
    let t = mf.vreg(Class::R);
    if let Reg::V(n) = t {
        mf.wide.insert(n);
    }
    if used {
        push_wide_reload(mf, buf.insts, (t, slot));
    }
    buf.origin.resize(buf.insts.len(), None);
    mi.map_regs(&mut |r, _| if r == target { t } else { r });
    buf.insts.push(mi);
    buf.origin.push(o);
    if defd {
        push_wide_store(mf, buf.insts, (t, slot));
    }
    buf.origin.resize(buf.insts.len(), None);
}

// TRLC-LINKS: REQ-TC-052
fn push_wide_reload(_mf: &mut MFunc, out: &mut Vec<MI>, (t, slot): (Reg, u32)) {
    out.push(MI::Ld(Reg::Sys(Sys::Px1), false, Addr::Slot(slot, 0)));
    out.push(MI::Ld(Reg::Sys(Sys::Px2), false, Addr::Slot(slot, 1)));
    out.push(MI::Mov(None, t, Reg::Sys(Sys::Px)));
}

// TRLC-LINKS: REQ-TC-052
fn push_wide_store(_mf: &mut MFunc, out: &mut Vec<MI>, (t, slot): (Reg, u32)) {
    out.push(MI::Mov(None, Reg::Sys(Sys::Px), t));
    out.push(MI::St(Reg::Sys(Sys::Px1), false, Addr::Slot(slot, 0)));
    out.push(MI::St(Reg::Sys(Sys::Px2), false, Addr::Slot(slot, 1)));
}

// TRLC-LINKS: REQ-TC-052
/// Spills an accumulator: three words (MR0, MR1, MR2) moved through data registers
/// (PGR 3-15). MR transfers are multiplier operations and leave the ALU flags alone.
fn spill_acc(mf: &mut MFunc, v: u32, origin: &mut Vec<Option<usize>>) -> Result<(), Unsupported> {
    let slot = mf.slot(3);
    let old = std::mem::take(&mut mf.insts);
    let mut insts = Vec::with_capacity(old.len() + 16);
    let target = Reg::V(v);
    let old_origin = std::mem::take(origin);
    let mut buf = SpillBuf {
        insts: &mut insts,
        origin,
    };
    for (mi, o) in old.into_iter().zip(old_origin) {
        spill_acc_inst(mf, (target, slot), (&mut buf, (mi, o)));
    }
    mf.insts = insts;
    Ok(())
}

// TRLC-LINKS: REQ-TC-052
fn spill_acc_inst(
    mf: &mut MFunc,
    (target, slot): (Reg, u32),
    (buf, (mut mi, o)): (&mut SpillBuf, (MI, Option<usize>)),
) {
    let (d, u) = mi.defs_uses();
    let (used, defd) = (u.contains(&target), d.contains(&target));
    if !used && !defd {
        buf.insts.push(mi);
        buf.origin.push(o);
        return;
    }
    let t = mf.vreg(Class::Mr);
    if used {
        push_acc_reload(mf, buf.insts, (t, slot));
    }
    buf.origin.resize(buf.insts.len(), None);
    mi.map_regs(&mut |r, _| if r == target { t } else { r });
    buf.insts.push(mi);
    buf.origin.push(o);
    if defd {
        push_acc_store(mf, buf.insts, (t, slot));
    }
    buf.origin.resize(buf.insts.len(), None);
}

// TRLC-LINKS: REQ-TC-052
fn push_acc_reload(mf: &mut MFunc, out: &mut Vec<MI>, (t, slot): (Reg, u32)) {
    out.push(MI::Comp(None, Comp::MrClear(t)));
    for k in 0..3u8 {
        let r = mf.vreg(Class::R);
        out.push(MI::Ld(r, false, Addr::Slot(slot, k as i32)));
        out.push(MI::Comp(None, Comp::MrWrite(t, k, r)));
    }
}

// TRLC-LINKS: REQ-TC-052
fn push_acc_store(mf: &mut MFunc, out: &mut Vec<MI>, (t, slot): (Reg, u32)) {
    for k in 0..3u8 {
        let r = mf.vreg(Class::R);
        out.push(MI::Comp(None, Comp::MrRead(r, t, k)));
        out.push(MI::St(r, false, Addr::Slot(slot, k as i32)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::Op2;

    /// `k = 2.0` loaded where `inside` says (in a SIMD region or before it) and read by a
    /// region computation and after the region.
    fn constant_read_in_region(inside: bool) -> (MFunc, u32) {
        let mut mf = MFunc {
            name: "region_const".into(),
            ..Default::default()
        };
        let a = mf.vreg(Class::R);
        let k = mf.vreg(Class::R);
        let out = mf.vreg(Class::R);
        mf.insts.push(MI::Li(a, Imm::Num(7)));
        let li = MI::Li(k, Imm::Num(0x4000_0000));
        if !inside {
            mf.insts.push(li.clone());
        }
        mf.insts.push(MI::SimdOn(vec![(a, a)], 0));
        if inside {
            mf.insts.push(li);
        }
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FMul, out, a, k)));
        mf.insts.push(MI::SimdOff(0));
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FAdd, out, out, k)));
        let Reg::V(n) = k else { unreachable!() };
        (mf, n)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-386
    /// A constant loaded inside the SIMD region holds in both lanes and is recreated there;
    /// one loaded before the region holds only in PEx and is not recreated inside it.
    #[test]
    fn a_constant_defined_in_its_region_is_recreated_there() {
        let (mf, k) = constant_read_in_region(true);
        assert_eq!(remat_constant(&mf, k), Some(Imm::Num(0x4000_0000)));
        assert!(constant_vregs(&mf).contains_key(&k));
        let (mf, k) = constant_read_in_region(false);
        assert_eq!(remat_constant(&mf, k), None);
        assert!(!constant_vregs(&mf).contains_key(&k));
    }
}
