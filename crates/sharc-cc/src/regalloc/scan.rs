// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Linear-scan register allocation loop: per-round liveness/interval construction,
//! operand-group preference handling, SHARC+ register pairs, flexible pointer relocation,
//! loop splitting, and spill selection (docs/architecture.md, docs/abi.md).

use super::cfg::{calls_across, cfg, merged, natural_loops, overlaps, segments, segs_overlap, Cfg};
use super::coalesce::coalesce;
use super::flex::{flexible_pointers, lru_data, rotate_m, rotate_window, steering, Steering};
use super::index::{self, Assign, PrefStarts, SegIndex};
use super::shome;
use super::simd::SimdInfo;
use super::spill::{
    add_spill_cost, constant_vregs, note_pressure, restore_stats, spill, stats_snapshot,
};
use super::split::{apply_splits, split_exits, splittable, SplitInput};
use super::{caller_saved, check_assignment, check_enabled, clobbered_by, order};
use crate::legalize::Unsupported;
use crate::mir::{Addr, Class, Imm, MFunc, Reg, MI};
use crate::recolor;
use std::collections::{BTreeMap, BTreeSet};

/// The error of an allocation that would spill a circular-buffer index register
/// ([`MFunc::circ`]); the caller selects the function again without them (crate::lib).
pub const CIRC_SPILLED: &str = "circular buffer index register spilled";

/// Rounds of spilling after which an allocation with circular-buffer index registers gives
/// up ([`CIRC_SPILLED`]): the rings may hold so many index registers that the reloads of
/// the other pointers find none.
const CIRC_ROUNDS: usize = 6;

// TRLC-LINKS: REQ-TC-053
/// Whether `e` is [`CIRC_SPILLED`].
pub fn circ_spilled(e: &Unsupported) -> bool {
    e.0.starts_with(CIRC_SPILLED)
}

/// Candidate-order preferences computed once before the allocation rounds.
struct AllocPrefs {
    flex: BTreeSet<u32>,
    loaded: BTreeSet<u32>,
    steer: Option<Steering>,
    evict_dag2: bool,
    dm_paired: BTreeSet<u32>,
    dag2_first: bool,
    /// True during a `cpool`-base rescue attempt: keep `I5` out of `I1` allocation.
    forbid_i5: bool,
}

impl AllocPrefs {
    // TRLC-LINKS: REQ-TC-096, REQ-TC-620, REQ-TC-651
    fn build(mf: &MFunc, forbid_i5: bool) -> Self {
        let flex = flexible_pointers(mf);
        let dag2_first = std::env::var_os("SHARC_CC_FLEX_DAG2").is_some();
        let loaded = loaded_pointers(mf);
        let steer = steering(mf, &flex);
        // Only disturb a steered allocation for read-only gathers.
        let crowded = |s: &Steering| {
            let (dag1, dag2) = (order(Class::I1).len(), order(Class::I2).len());
            flex.len() - s.cold.len() + 1 >= dag1 && flex.len() > dag1 + dag2
        };
        let evict_dag2 =
            super::settings().0 && steer.as_ref().is_none_or(|s| crowded(s) && deep_gather(mf));
        if std::env::var_os("SHARC_CC_STEER_TRACE").is_some() {
            eprintln!(
                "steer {}: flex {:?} loaded {:?} cold {:?} busiest {:?}",
                mf.name,
                flex,
                loaded,
                steer.as_ref().map(|s| &s.cold),
                steer.as_ref().map(|s| s.busiest)
            );
        }
        let mut prefs = AllocPrefs {
            flex,
            loaded,
            steer,
            evict_dag2,
            dm_paired: BTreeSet::new(),
            dag2_first,
            forbid_i5,
        };
        let dag2_vregs: BTreeSet<u32> = prefs
            .flex
            .iter()
            .copied()
            .filter(|&v| prefs.prefer_dag2(v))
            .collect();
        prefs.dm_paired = dm_paired_pointers(mf, &dag2_vregs);
        prefs
    }

    // TRLC-LINKS: REQ-TC-096
    fn prefer_dag2(&self, v: u32) -> bool {
        if self.dag2_first {
            return true;
        }
        match &self.steer {
            Some(s) if s.cold.contains(&v) => true,
            Some(s) if s.grouped || s.busiest == v => false,
            _ => self.loaded.contains(&v) && crate::dagsplit::strict_loads(),
        }
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-651
    fn i1_order(&self) -> Vec<Reg> {
        let mut o = order(Class::I1);
        if self.forbid_i5 {
            o.retain(|r| *r != Reg::I(5));
        }
        o
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-620, REQ-TC-651
    fn cands(&self, v: u32, class: Class) -> Vec<Reg> {
        match class {
            Class::I2 => i2_cands(),
            Class::I1 if self.flex.contains(&v) => self.flex_cands(v),
            Class::I1 => self.i1_order(),
            _ => order(class),
        }
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-620, REQ-TC-651
    /// The registers of both address generators for the flexible pointer `v`.
    fn flex_cands(&self, v: u32) -> Vec<Reg> {
        let (i1, i2) = (self.i1_order(), i2_cands());
        let dag2 = self.prefer_dag2(v);
        let grouped = self.steer.as_ref().is_some_and(|s| s.grouped);
        if !dag2 && (grouped || self.dm_paired.contains(&v)) {
            return i1.into_iter().chain(i2).collect();
        }
        let (first, second) = if dag2 { (i2, i1) } else { (i1, i2) };
        let (fc, fs): (Vec<Reg>, Vec<Reg>) = first.into_iter().partition(|r| caller_saved(*r));
        let (sc, ss): (Vec<Reg>, Vec<Reg>) = second.into_iter().partition(|r| caller_saved(*r));
        fc.into_iter().chain(sc).chain(fs).chain(ss).collect()
    }
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-651
/// Whether the loops of depth three and more gather by index and store nothing. A deep
/// store stream competes for the very cursor an eviction would take.
fn deep_gather(mf: &MFunc) -> bool {
    let depths = super::cfg::loop_depths(mf);
    let deep: Vec<&MI> = mf
        .insts
        .iter()
        .zip(depths)
        .filter(|(_, depth)| *depth >= 3)
        .flat_map(|(m, _)| crate::mi_parts(m))
        .collect();
    let stores = deep.iter().any(|m| matches!(m, MI::St(..)));
    let gathers = |m: &&MI| matches!(m, MI::Ld(_, _, Addr::PreM(..)));
    !stores && deep.iter().any(gathers)
}

// TRLC-LINKS: REQ-TC-620
/// Flexible `Class::I1` pointers accessed on DM inside a hardware `DO` loop that already
/// contains an explicit PM (`pm == true`) access or a `dag2_vregs`-steered pointer: these
/// must stay on DAG1 (even if a callee-saved DAG1 register is needed) so they keep pairing
/// with the PM bus.
fn dm_paired_pointers(mf: &MFunc, dag2_vregs: &BTreeSet<u32>) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    for (d, mi) in mf.insts.iter().enumerate() {
        let MI::Do(_, end) = mi else { continue };
        let Some(body) = do_loop_body(&mf.insts, d, *end) else {
            continue;
        };
        if body.iter().any(|m| has_pm_mem(m, dag2_vregs)) {
            body.iter()
                .for_each(|inst| collect_dm_bases(inst, dag2_vregs, &mut out));
        }
    }
    extend_dm_paired_sources(mf, dag2_vregs, &mut out);
    out
}

// TRLC-LINKS: REQ-TC-620
/// Propagates `dm_paired` backwards through plain `v_dst = v_src` copies so copy-coalescing
/// hints do not pull a DM-paired loop pointer onto caller-saved DAG2 (`I13`).
fn extend_dm_paired_sources(mf: &MFunc, dag2_vregs: &BTreeSet<u32>, out: &mut BTreeSet<u32>) {
    while dm_paired_copy_step(&mf.insts, dag2_vregs, out) {}
}

// TRLC-LINKS: REQ-TC-620
fn dm_paired_copy_step(insts: &[MI], dag2_vregs: &BTreeSet<u32>, out: &mut BTreeSet<u32>) -> bool {
    let mut changed = false;
    for mi in insts {
        let MI::Mov(None, Reg::V(d), Reg::V(s)) = *mi else {
            continue;
        };
        if out.contains(&d) && !dag2_vregs.contains(&s) {
            changed |= out.insert(s);
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-620
/// Slice of instructions inside the `DO .. LoopEnd(end)` loop starting at `d`.
fn do_loop_body(insts: &[MI], d: usize, end: u32) -> Option<&[MI]> {
    let len = insts[d + 1..]
        .iter()
        .position(|m| matches!(m, MI::LoopEnd(l) if *l == end))?;
    Some(&insts[d + 1..d + 1 + len])
}

// TRLC-LINKS: REQ-TC-620
fn has_pm_mem(mi: &MI, dag2_vregs: &BTreeSet<u32>) -> bool {
    match mi {
        MI::Ld(_, true, _) | MI::St(_, true, _) | MI::LdC(_, true, _) | MI::StC(_, true, _) => true,
        MI::Ld(_, false, a) | MI::St(_, false, a) | MI::LdC(_, false, a) | MI::StC(_, false, a) => {
            addr_base_any(a).is_some_and(|v| dag2_vregs.contains(&v))
        }
        MI::Multi(v) => v.iter().any(|m| has_pm_mem(m, dag2_vregs)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-620
fn collect_dm_bases(mi: &MI, dag2_vregs: &BTreeSet<u32>, out: &mut BTreeSet<u32>) {
    match mi {
        MI::Ld(_, false, a) | MI::St(_, false, a) | MI::LdC(_, false, a) | MI::StC(_, false, a) => {
            if let Some(v) = addr_base_any(a).filter(|v| !dag2_vregs.contains(v)) {
                out.insert(v);
            }
        }
        MI::Multi(v) => v.iter().for_each(|m| collect_dm_bases(m, dag2_vregs, out)),
        _ => {}
    }
}

// TRLC-LINKS: REQ-TC-620
fn addr_base_any(a: &Addr) -> Option<u32> {
    match a {
        Addr::Off(Reg::V(b), _)
        | Addr::PostImm(Reg::V(b), _)
        | Addr::Post(Reg::V(b), _)
        | Addr::PreM(Reg::V(b), _) => Some(*b),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-620
/// DAG2 index candidates with `I13` preferred over `I12` so leaf functions keep `I12` free
/// for the return-address preload.
fn i2_cands() -> Vec<Reg> {
    let mut o = order(Class::I2);
    if let (Some(a), Some(b)) = (
        o.iter().position(|r| *r == Reg::I(12)),
        o.iter().position(|r| *r == Reg::I(13)),
    ) {
        if a < b {
            o.swap(a, b);
        }
    }
    o
}

/// State persisted across allocation rounds of one function.
struct AllocCtx {
    original: Vec<MI>,
    original_wide: BTreeSet<u32>,
    origin: Vec<Option<usize>>,
    prefs: AllocPrefs,
    /// Constants already rematerialised once per loop entry.
    no_hoist: BTreeSet<u32>,
    /// Bound retries even when a split changes the next round's register choices.
    split_done: BTreeMap<u32, u8>,
    split_on: bool,
    /// Read-backs moved to their first use (shome::sink), and those whose PEy source was
    /// spilled or split (indices in the code before the move).
    sunk: shome::Homes,
    sunk_lost: shome::Keep,
    /// The values holding homes this round (shome::homed).
    homed: BTreeSet<u32>,
}

/// Owned analysis data for one allocation round.
struct RoundData {
    g: Cfg,
    seg: BTreeMap<Reg, Vec<(usize, usize)>>,
    vseg: BTreeMap<Reg, Vec<(usize, usize)>>,
    pairs: crate::dp::Pairs,
    crossed: BTreeMap<u32, Vec<usize>>,
    hints: BTreeMap<u32, Vec<Reg>>,
    intervals: Vec<(u32, usize, usize)>,
    ival: BTreeMap<u32, (usize, usize)>,
    consts: BTreeMap<u32, Imm>,
    loops: Vec<(usize, BTreeSet<usize>)>,
    block_at: Vec<usize>,
    ref_blocks: BTreeMap<u32, BTreeSet<usize>>,
    pref_ivals: Vec<(u32, usize, u16)>,
    weighted: bool,
    weight: BTreeMap<u32, f64>,
    simd: SimdInfo,
}

/// Mutable state of the linear scan within one round.
#[derive(Default)]
struct ScanState {
    assign: Assign,
    /// Active intervals: `(end, vreg, reg)`.
    active: Vec<(usize, u32, Reg)>,
    spills: Vec<u32>,
    /// `(value, loop)` pairs to split instead of spilling.
    splits: Vec<(u32, usize)>,
}

/// Borrowed view over one round's lookup tables during linear scan.
struct RoundView<'a> {
    mf: &'a MFunc,
    ctx: &'a AllocCtx,
    data: &'a RoundData,
    segix: SegIndex<'a>,
    prefs: PrefStarts<'a>,
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-514, REQ-TC-541, REQ-TC-651
/// One allocation of `mf` (the allocator proper; [`super::allocate_dp`] adds the fall-back
/// for SHARC+ register pairs): the 64-bit operations' register pairs (crate::dp::Pairs) are
/// placed together, and [`crate::dp::PAIR_BROKEN`] is the error when one could not be.
pub fn allocate(mf: &mut MFunc) -> Result<BTreeSet<Reg>, Unsupported> {
    // Before the checker's copy: a rewrite of the program (exit copies), not allocation.
    crate::carried::sink_exit_copies(mf);
    let before_stats = stats_snapshot();
    let saved = can_try_cpool_rescue(mf).then(|| mf.clone());
    let used = allocate_inner(mf, false)?;
    if let Some(orig) = saved {
        if let Some(alt) = try_cpool_rescue(mf, orig, (&used, before_stats)) {
            return Ok(alt);
        }
    }
    Ok(used)
}

// TRLC-LINKS: REQ-TC-651
/// Retries allocation with `I5` held out of `Class::I1` when the primary SHARC+ allocation
/// consumed every DAG1 `cpool` base and left many loop immediates; restores stats if unused.
fn try_cpool_rescue(
    mf: &mut MFunc,
    orig: MFunc,
    (used, before_stats): (&BTreeSet<Reg>, (usize, u64)),
) -> Option<BTreeSet<Reg>> {
    if !needs_cpool_base(mf, used) {
        return None;
    }
    let after_first = stats_snapshot();
    let first_slots = mf.slots.len();
    restore_stats(before_stats);
    let mut retry = orig;
    let alt_used = allocate_inner(&mut retry, true).ok();
    if let Some(u) = alt_used.filter(|u| cpool_rescue_worth(&retry, u, first_slots)) {
        *mf = retry;
        return Some(u);
    }
    restore_stats(after_first);
    None
}

// TRLC-LINKS: REQ-TC-651
/// True when `allocate` may attempt a `cpool`-base rescue if the primary allocation consumes
/// every DAG1 candidate register: SHARC+, no external reservation or spill budget cap,
/// steering either already active or inapplicable, and many loop constants.
fn can_try_cpool_rescue(mf: &MFunc) -> bool {
    let blocked = !crate::target::cpu().has_dp()
        || crate::regalloc::reserved().is_some()
        || crate::regalloc::spill_budget().is_some();
    if blocked || std::env::var_os("SHARC_CC_NO_CPOOL_RESCUE").is_some() {
        return false;
    }
    if !crate::regalloc::settings().0 && crate::regalloc::steer_differs(mf) {
        return false;
    }
    many_loop_consts(mf)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-514, REQ-TC-541
fn allocate_inner(mf: &mut MFunc, forbid_i5: bool) -> Result<BTreeSet<Reg>, Unsupported> {
    shome::note_homes(mf);
    let pre = shome::may_home(mf).then(|| mf.clone());
    let mut keep = shome::Keep::default();
    loop {
        let stats = stats_snapshot();
        let sunk = shome::homes(mf, &keep);
        let mut ctx = init_alloc_ctx(mf, forbid_i5);
        ctx.sunk = sunk;
        let res = allocate_rounds(mf, &mut ctx);
        match (res, &pre) {
            (Err(e), Some(pre)) if e.0 == shome::SHOME_SPILLED => {
                keep.extend(std::mem::take(&mut ctx.sunk_lost));
                restore_stats(stats);
                *mf = pre.clone();
            }
            (res, _) => return res,
        }
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-514, REQ-TC-541
/// The allocation rounds of `mf` until no value is spilled or split.
fn allocate_rounds(mf: &mut MFunc, ctx: &mut AllocCtx) -> Result<BTreeSet<Reg>, Unsupported> {
    for round in 0..32 {
        if let Some(used) = run_round(mf, ctx, round)? {
            return Ok(used);
        }
    }
    Err(Unsupported(format!(
        "register allocation did not converge in @{}",
        mf.name
    )))
}

// TRLC-LINKS: REQ-TC-651
/// True when `mf` has no free DAG1 register left for `cpool::free_base` and has enough
/// loop-body immediates that freeing `I5` for the constant pool pays off.
fn needs_cpool_base(mf: &MFunc, used: &BTreeSet<Reg>) -> bool {
    let has_calls = mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Call(_) | MI::CallInd(_)));
    let bases: &[u8] = if has_calls {
        &[0, 2, 3, 5]
    } else {
        &[4, 0, 2, 3, 5]
    };
    let all_busy = bases.iter().all(|n| used.contains(&Reg::I(*n)));
    all_busy && crate::cpool::candidates(mf).len() >= 32
}

// TRLC-LINKS: REQ-TC-651
/// True when the `forbid_i5` retry actually left `I5` free, did not add excessive spill
/// slots, and still has enough loop immediates for `cpool` to pay off.
fn cpool_rescue_worth(retry: &MFunc, used: &BTreeSet<Reg>, first_slots: usize) -> bool {
    !used.contains(&Reg::I(5))
        && retry.slots.len() <= first_slots + 2
        && crate::cpool::candidates(retry).len() >= 24
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-096
fn init_alloc_ctx(mf: &mut MFunc, forbid_i5: bool) -> AllocCtx {
    // The code as given, for the checker ([`crate::racheck`]), and for every instruction the
    // one of it that instruction is (`None`: inserted by spilling or splitting).
    let original = mf.insts.clone();
    let original_wide = mf.wide.clone();
    let mut origin: Vec<Option<usize>> = (0..mf.insts.len()).map(Some).collect();
    let flex0 = flexible_pointers(mf);
    coalesce(mf, &flex0, &mut origin);
    let prefs = AllocPrefs::build(mf, forbid_i5);
    AllocCtx {
        original,
        original_wide,
        origin,
        prefs,
        no_hoist: BTreeSet::new(),
        split_done: BTreeMap::new(),
        split_on: std::env::var_os("SHARC_CC_NO_SPLIT").is_none(),
        sunk: shome::Homes::default(),
        sunk_lost: shome::Keep::default(),
        homed: BTreeSet::new(),
    }
}

// TRLC-LINKS: REQ-TC-541
/// An empty assignment for a round: one that keeps its holders' ends in least-recently-freed
/// order ([`Assign::with_ends`]).
fn round_assign(data: &RoundData) -> Assign {
    if lru_data(Class::R) {
        Assign::with_ends(data.ival.iter().map(|(&v, &(_, e))| (v, e)).collect())
    } else {
        Assign::default()
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-514, REQ-TC-541
fn run_round(
    mf: &mut MFunc,
    ctx: &mut AllocCtx,
    round: usize,
) -> Result<Option<BTreeSet<Reg>>, Unsupported> {
    let data = RoundData::build(mf);
    // Opt-in: protecting homes made trk slower (266.8 vs 262.4 c/s, 2146x); others spilled.
    if std::env::var_os("SHARC_CC_SHOME_RANK").is_some_and(|v| v == "1") {
        ctx.homed = shome::homed(mf, (&ctx.sunk, &ctx.origin));
    }
    let mut st = ScanState {
        assign: round_assign(&data),
        ..ScanState::default()
    };
    let view = RoundView::new(mf, ctx, &data);
    for &ival in &data.intervals {
        view.allocate_interval(&mut st, ival);
    }
    if std::env::var("SHARC_CC_RA_DUMP").is_ok_and(|f| f == mf.name) {
        dump_round(mf, round, (&data, &st));
    }
    circ_kept(mf, &st.spills, round)?;
    if !st.spills.is_empty() || !st.splits.is_empty() {
        apply_round_spills(mf, (ctx, &data), (round, st))?;
        return Ok(None);
    }
    let restores = view.improve(&mut st.assign);
    for (at, reload) in restores.into_iter().rev() {
        mf.insts.insert(at, reload);
        ctx.origin.insert(at, None);
    }
    finish_allocation(mf, ctx, &st.assign).map(Some)
}

// TRLC-LINKS: REQ-TC-096
/// Pointers loaded from memory through a DAG1 address (`Rt = DM(.., Ix); %p = Rt`, after
/// dagsplit::split) and the pointers such loads/stores go through: in a DAG2 register the
/// pair folds back into one load/store (PGR 9-13).
fn loaded_pointers(mf: &MFunc) -> BTreeSet<u32> {
    let mut loaded = BTreeSet::new();
    for w in mf.insts.windows(2) {
        if let Some(p) = loaded_pair(&w[0], &w[1]) {
            loaded.insert(p);
        }
    }
    loaded
}

// TRLC-LINKS: REQ-TC-096
fn loaded_pair(first: &MI, second: &MI) -> Option<u32> {
    let (a, p) = match (first, second) {
        (MI::Ld(t, _, a), MI::Mov(None, Reg::V(p), s)) if s == t => (a, *p),
        (MI::Mov(None, t, Reg::V(p)), MI::St(x, _, a)) if x == t => (a, *p),
        _ => return None,
    };
    match addr_base_vreg(a) {
        Some(b) => Some(b),
        None if crate::dagsplit::addr_dag(a) == Some(0) => Some(p),
        None => None,
    }
}

// TRLC-LINKS: REQ-TC-096
fn addr_base_vreg(a: &Addr) -> Option<u32> {
    match a {
        Addr::Off(Reg::V(b), _) | Addr::PostImm(Reg::V(b), _) => Some(*b),
        _ => None,
    }
}

impl RoundData {
    // TRLC-LINKS: REQ-TC-052, REQ-TC-541
    fn build(mf: &MFunc) -> Self {
        let g = cfg(mf);
        let seg = segments(mf, &g);
        let pairs = crate::dp::Pairs::of(mf);
        let vseg: BTreeMap<Reg, Vec<(usize, usize)>> =
            seg.iter().map(|(r, s)| (*r, merged(s))).collect();
        let crossed = collect_crossed(mf, &vseg);
        let hints = collect_hints(mf);
        let intervals = collect_intervals(&seg);
        let ival = intervals.iter().map(|&(v, a, b)| (v, (a, b))).collect();
        let consts = constant_vregs(mf);
        let loops = natural_loops(&g);
        let block_at = build_block_at(&g, mf.insts.len());
        let ref_blocks = collect_ref_blocks(mf, &block_at);
        let pref_ivals = intervals
            .iter()
            .filter_map(|&(v, a, _)| mf.prefs.get(&v).map(|m| (v, a, *m)))
            .collect();
        let weighted = std::env::var_os("SHARC_CC_SPILL_WEIGHT").is_none_or(|v| v != "0");
        let weight = if weighted {
            collect_weights(mf, &g, &loops)
        } else {
            BTreeMap::new()
        };
        let simd = SimdInfo::build(mf);
        RoundData {
            g,
            seg,
            vseg,
            pairs,
            crossed,
            hints,
            intervals,
            ival,
            consts,
            loops,
            block_at,
            ref_blocks,
            pref_ivals,
            weighted,
            weight,
            simd,
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn collect_crossed(
    mf: &MFunc,
    vseg: &BTreeMap<Reg, Vec<(usize, usize)>>,
) -> BTreeMap<u32, Vec<usize>> {
    if crate::hooks::inject::on("regalloc_ignore_calls") {
        return BTreeMap::new();
    }
    let calls: Vec<(usize, usize)> = mf
        .insts
        .iter()
        .enumerate()
        .filter(|(_, m)| matches!(m, MI::Call(_) | MI::CallInd(_)))
        .map(|(i, _)| (2 * i + 1, i))
        .collect();
    vseg.iter()
        .filter_map(|(r, s)| match r {
            Reg::V(n) => Some((*n, calls_across(&calls, s))),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-052
fn collect_hints(mf: &MFunc) -> BTreeMap<u32, Vec<Reg>> {
    let mut hints: BTreeMap<u32, Vec<Reg>> = BTreeMap::new();
    for mi in &mf.insts {
        let (MI::Mov(None, d, s) | MI::MrCopy(d, s, _)) = mi else {
            continue;
        };
        if let Reg::V(n) = d {
            hints.entry(*n).or_default().push(*s);
        }
        if let Reg::V(n) = s {
            hints.entry(*n).or_default().push(*d);
        }
    }
    hints
}

// TRLC-LINKS: REQ-TC-052
fn collect_intervals(seg: &BTreeMap<Reg, Vec<(usize, usize)>>) -> Vec<(u32, usize, usize)> {
    let mut intervals: Vec<(u32, usize, usize)> = seg
        .iter()
        .filter_map(|(r, s)| match r {
            Reg::V(n) => {
                let a = s.iter().map(|x| x.0).min().unwrap();
                let b = s.iter().map(|x| x.1).max().unwrap();
                Some((*n, a, b))
            }
            _ => None,
        })
        .collect();
    intervals.sort_by_key(|x| (x.1, x.0));
    intervals
}

// TRLC-LINKS: REQ-TC-052
fn build_block_at(g: &Cfg, n: usize) -> Vec<usize> {
    let mut block_at = vec![0usize; n];
    for (bi, &(bs, be)) in g.blocks.iter().enumerate() {
        block_at[bs..be].fill(bi);
    }
    block_at
}

// TRLC-LINKS: REQ-TC-052
fn collect_ref_blocks(mf: &MFunc, block_at: &[usize]) -> BTreeMap<u32, BTreeSet<usize>> {
    let mut ref_blocks: BTreeMap<u32, BTreeSet<usize>> = BTreeMap::new();
    for (i, mi) in mf.insts.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        for n in d.iter().chain(&u).filter_map(vreg_of) {
            ref_blocks.entry(n).or_default().insert(block_at[i]);
        }
    }
    ref_blocks
}

// TRLC-LINKS: REQ-TC-651
/// True when `mf` has a loop and enough distinct numeric constants that keeping one DAG1
/// index register free for `cpool` pays for itself.
fn many_loop_consts(mf: &MFunc) -> bool {
    if mf.interrupt || mf.fast_interrupt {
        return false;
    }
    let g = cfg(mf);
    if natural_loops(&g).is_empty() {
        return false;
    }
    let consts = constant_vregs(mf);
    let uniq: BTreeSet<u32> = consts
        .values()
        .filter_map(|i| match i {
            Imm::Num(v) => Some(*v),
            _ => None,
        })
        .collect();
    uniq.len() >= 12
}

// TRLC-LINKS: REQ-TC-052
fn collect_weights(mf: &MFunc, g: &Cfg, loops: &[(usize, BTreeSet<usize>)]) -> BTreeMap<u32, f64> {
    let mut weight: BTreeMap<u32, f64> = BTreeMap::new();
    let fac = mf.freq_factors();
    for (bi, &(bs, be)) in g.blocks.iter().enumerate() {
        let depth = loops.iter().filter(|l| l.1.contains(&bi)).count().min(4);
        // For size, count static reload sites with a modest bias against
        // spilling inside loops. A cold arm still occupies program memory.
        let w = if mf.opt_size {
            2f64.powi(depth as i32)
        } else {
            10f64.powi(depth as i32) * fac.get(bs).copied().unwrap_or(1.0)
        };
        add_block_weights(&mf.insts[bs..be], w, &mut weight);
    }
    weight
}

// TRLC-LINKS: REQ-TC-052
fn add_block_weights(insts: &[MI], w: f64, weight: &mut BTreeMap<u32, f64>) {
    for mi in insts {
        let (d, u) = mi.defs_uses();
        for n in d.iter().chain(&u).filter_map(vreg_of) {
            *weight.entry(n).or_default() += w;
        }
    }
}

// TRLC-LINKS: REQ-TC-052
fn vreg_of(r: &Reg) -> Option<u32> {
    match r {
        Reg::V(n) => Some(*n),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
fn pref_mask_has(mask: u16, r: Reg) -> bool {
    match r {
        Reg::R(n) => mask & (1 << n) != 0,
        Reg::Mr(b) => mask & (1 << b as u8) != 0,
        _ => false,
    }
}

impl<'a> RoundView<'a> {
    // TRLC-LINKS: REQ-TC-541
    fn new(mf: &'a MFunc, ctx: &'a AllocCtx, data: &'a RoundData) -> Self {
        RoundView {
            mf,
            ctx,
            data,
            segix: SegIndex::new(&data.vseg),
            prefs: PrefStarts::new(&data.pref_ivals),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn vs(&self, v: u32) -> &'a [(usize, usize)] {
        self.segix.of(v)
    }

    // TRLC-LINKS: REQ-TC-052
    fn across(&self, v: u32) -> &'a [usize] {
        self.data.crossed.get(&v).map(Vec::as_slice).unwrap_or(&[])
    }

    // TRLC-LINKS: REQ-TC-052
    fn clobbered(&self, v: u32, r: Reg) -> bool {
        self.across(v)
            .iter()
            .any(|i| clobbered_by(self.mf, &self.mf.insts[*i], r))
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-541
    fn free_with(&self, holders: &mut dyn Iterator<Item = u32>, (w, r): (u32, Reg)) -> bool {
        let vw = self.vs(w);
        let no_holder = !index::any_of(holders, |u| u != w && segs_overlap(self.vs(u), vw));
        let no_phys = self.segix.get(r).is_none_or(|ps| !segs_overlap(ps, vw));
        !self.clobbered(w, r) && no_holder && no_phys
    }

    // TRLC-LINKS: REQ-TC-541
    fn free_for(&self, assign: &Assign, (w, r): (u32, Reg)) -> bool {
        self.free_with(&mut assign.holding(r), (w, r))
    }

    // TRLC-LINKS: REQ-TC-052
    fn free_in(&self, assign: &BTreeMap<u32, Reg>, (w, r): (u32, Reg)) -> bool {
        self.free_with(
            &mut assign.iter().filter(|x| *x.1 == r).map(|x| *x.0),
            (w, r),
        )
    }

    // TRLC-LINKS: REQ-TC-052
    fn ok(&self, v: u32, (r, active): (Reg, &[(usize, u32, Reg)])) -> bool {
        let wide_cross = !self.across(v).is_empty() && self.mf.wide.contains(&v);
        if wide_cross || self.clobbered(v, r) {
            return false;
        }
        let vv = self.vs(v);
        if active
            .iter()
            .any(|a| a.2 == r && segs_overlap(self.vs(a.1), vv))
        {
            return false;
        }
        self.segix.get(r).is_none_or(|ps| !segs_overlap(ps, vv))
    }

    // TRLC-LINKS: REQ-TC-052
    fn ok_free(&self, v: u32, (r, w): (Reg, u32), active: &[(usize, u32, Reg)]) -> bool {
        let rest: Vec<(usize, u32, Reg)> = active.iter().filter(|x| x.1 != w).copied().collect();
        self.ok(v, (r, &rest))
    }

    // TRLC-LINKS: REQ-TC-053
    fn wants(&self, w: u32, r: Reg) -> bool {
        self.mf.prefs.get(&w).is_some_and(|&m| pref_mask_has(m, r))
    }

    // TRLC-LINKS: REQ-TC-052
    /// The loop to split `w` around to free its register at position `p`: the outermost loop
    /// holding `p` that `w` is live through without being referred to in it, and whose exits
    /// lie in no loop that does not hold it too ([`apply_splits`]).
    fn split_loop(&self, w: u32, p: usize) -> Option<usize> {
        if !self.ctx.split_on || !splittable(self.mf, w) {
            return None;
        }
        let b = *self.data.block_at.get(p / 2)?;
        // Two successive dense kernels can need the same bank. A constant
        // costs one immediate at the second exit, with no spill store.
        let done = self.ctx.split_done.get(&w);
        if done.is_some_and(|&n| n > 1 || !self.splits_again(w, b)) {
            return None;
        }
        (0..self.data.loops.len())
            .filter(|&k| self.loop_splittable_for(w, (b, k)))
            .max_by_key(|&k| self.data.loops[k].1.len())
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether `w`, split once, is a constant that the dense kernel in block `b` may displace.
    fn splits_again(&self, w: u32, b: usize) -> bool {
        let speed = crate::target::five_stage() && !self.mf.opt_size;
        if !speed || !self.data.consts.contains_key(&w) {
            return false;
        }
        let (start, end) = self.data.g.blocks[b];
        let kernel = &self.mf.insts[start..end];
        let duals = kernel.iter().filter(|m| is_dual(m)).count();
        kernel.iter().any(|m| matches!(m, MI::LoopEnd(_))) && duals >= 3.max(kernel.len() / 2)
    }

    // TRLC-LINKS: REQ-TC-052
    fn loop_splittable_for(&self, w: u32, (b, k): (usize, usize)) -> bool {
        let (h, body) = &self.data.loops[k];
        if !body.contains(&b) {
            return false;
        }
        let vw = self.vs(w);
        let live = |q: usize| vw.iter().any(|x| x.0 <= q && q <= x.1);
        let live_in = live(2 * self.data.g.blocks[*h].0);
        let untouched = self
            .data
            .ref_blocks
            .get(&w)
            .is_none_or(|r| r.is_disjoint(body));
        live_in && untouched && split_exits((&self.data.g, &self.data.loops), k, &live).is_some()
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-170
    fn allocate_interval(&self, st: &mut ScanState, (v, s, e): (u32, usize, usize)) {
        st.active.retain(|a| a.0 >= s);
        if st.assign.contains_key(&v) {
            return; // the other half of a pair, placed with it
        }
        let pick = self.choose_reg(st, (v, s, e));
        self.trace_missed_pref(st, (v, s, e), pick);
        match pick {
            Some(r) => {
                st.assign.insert(v, r);
                st.active.push((e, v, r));
            }
            None if self.mf.vclass[v as usize] == Class::I1 && self.relocate_flex(st, (v, e)) => {}
            None => self.spill_or_split(st, (v, s, e)),
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-170
    fn choose_reg(&self, st: &mut ScanState, (v, s, e): (u32, usize, usize)) -> Option<Reg> {
        let mut pick = self.pick_by_pref(st, (v, s));
        if pick.is_none() {
            pick = self.pick_pair(st, v);
        }
        if pick.is_some() {
            return pick;
        }
        let least = self.least_demand(st, (v, s, e));
        self.pick_hinted(st, ((v, s, e), least))
            .or_else(|| self.pick_free(st, ((v, s, e), least)))
    }

    // TRLC-LINKS: REQ-TC-053
    fn pick_by_pref(&self, st: &mut ScanState, (v, s): (u32, usize)) -> Option<Reg> {
        let mask = self.mf.prefs.get(&v).copied()?;
        self.pick_pref_direct(st, (v, mask))
            .or_else(|| self.move_for_pref(st, (v, mask)))
            .or_else(|| self.split_for_pref(st, (v, s, mask)))
            .or_else(|| self.evict_const_for_pref(st, (v, mask)))
    }

    // TRLC-LINKS: REQ-TC-053
    fn pick_pref_direct(&self, st: &ScanState, (v, mask): (u32, u16)) -> Option<Reg> {
        let class = self.mf.vclass[v as usize];
        let ord = order(class);
        let hinted = self
            .data
            .hints
            .get(&v)
            .into_iter()
            .flatten()
            .filter_map(|h| resolve_hint(*h, &st.assign));
        hinted
            .chain(ord.iter().copied())
            .find(|r| pref_mask_has(mask, *r) && ord.contains(r) && self.ok(v, (*r, &st.active)))
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-623
    fn move_for_pref(&self, st: &mut ScanState, (v, mask): (u32, u16)) -> Option<Reg> {
        let class = self.mf.vclass[v as usize];
        let ord = order(class);
        let free_alt = |a: (usize, u32, Reg)| {
            ord.iter()
                .copied()
                .filter(|r2| !pref_mask_has(mask, *r2) && *r2 != a.2)
                .find(|r2| self.free_for(&st.assign, (a.1, *r2)))
                .map(|r2| (a.1, a.2, r2))
        };
        let found = st
            .active
            .iter()
            .filter(|a| self.can_move_occupant(st, (v, mask, &ord), **a))
            .find_map(|a| free_alt(*a))
            .or_else(|| self.move_lower_dual_occupant(st, (v, mask, &ord), &free_alt));
        let (w, r, r2) = found?;
        reassign_active(st, w, r2);
        Some(r)
    }

    // TRLC-LINKS: REQ-TC-623
    /// When every register in `mask` is held by another preferred value, moves the active
    /// occupant with strictly fewer dual-compute operand uses than `v` to a free register
    /// outside `mask`, strictly increasing the number of satisfied dual-compute bundles.
    fn move_lower_dual_occupant(
        &self,
        st: &ScanState,
        (v, mask, ord): (u32, u16, &[Reg]),
        free_alt: &impl Fn((usize, u32, Reg)) -> Option<(u32, Reg, Reg)>,
    ) -> Option<(u32, Reg, Reg)> {
        let v_uses = dual_comp_uses(self.mf, v);
        if v_uses < 2 {
            return None;
        }
        st.active
            .iter()
            .filter(|a| self.is_dual_move_candidate(st, (v, mask, ord), **a))
            .filter_map(|a| {
                let wu = dual_comp_uses(self.mf, a.1);
                (wu < v_uses).then(|| free_alt(*a).map(|m| (wu, m)))?
            })
            .min_by_key(|(wu, _)| *wu)
            .map(|(_, m)| m)
    }

    // TRLC-LINKS: REQ-TC-623
    fn is_dual_move_candidate(
        &self,
        st: &ScanState,
        (v, mask, ord): (u32, u16, &[Reg]),
        a: (usize, u32, Reg),
    ) -> bool {
        let in_mask = pref_mask_has(mask, a.2) && ord.contains(&a.2);
        in_mask && !self.data.pairs.has(a.1) && self.ok_free(v, (a.2, a.1), &st.active)
    }

    // TRLC-LINKS: REQ-TC-053
    fn can_move_occupant(
        &self,
        st: &ScanState,
        (v, mask, ord): (u32, u16, &[Reg]),
        a: (usize, u32, Reg),
    ) -> bool {
        let wanted = pref_mask_has(mask, a.2) && ord.contains(&a.2);
        let movable = !self.wants(a.1, a.2) && !self.data.pairs.has(a.1);
        wanted && movable && self.ok_free(v, (a.2, a.1), &st.active)
    }

    // TRLC-LINKS: REQ-TC-053
    fn split_for_pref(&self, st: &mut ScanState, (v, s, mask): (u32, usize, u16)) -> Option<Reg> {
        let ord = order(self.mf.vclass[v as usize]);
        // A pipelined operand needs its kernel bank one bundle before DO.
        // Reserve a bank early only in dense kernels. On one- and two-pair
        // loops, disturbing surrounding spills can cost more than local repair.
        let pos = s / 2;
        let feeds_kernel = match self.mf.insts.get(pos..) {
            Some([MI::Multi(_), MI::Do(_, label), body @ ..])
                if crate::target::five_stage()
                    && !self.mf.opt_size
                    && !crate::cstream::in_simd(self.mf, pos) =>
            {
                let mut kernel = body
                    .iter()
                    .take_while(|m| !matches!(m, MI::LoopEnd(l) if l == label));
                kernel.clone().filter(|m| is_dual(m)).nth(2).is_some()
                    && kernel.any(|m| dual_use(m, Reg::V(v)))
            }
            _ => false,
        };
        let (w, r, k) = st
            .active
            .iter()
            .filter(|a| self.can_split_occupant(st, (v, mask, &ord), **a))
            .filter_map(|a| {
                let k = self.split_loop(a.1, s).or_else(|| {
                    if !feeds_kernel || !self.data.consts.contains_key(&a.1) {
                        return None;
                    }
                    self.split_loop(a.1, 2 * (pos + 2))
                })?;
                Some((a.1, a.2, k))
            })
            .max_by_key(|x| self.data.ival[&x.0].1)?;
        st.active.retain(|a| a.1 != w);
        st.assign.remove(&w);
        st.splits.push((w, k));
        Some(r)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-670
    fn can_split_occupant(
        &self,
        st: &ScanState,
        (v, mask, ord): (u32, u16, &[Reg]),
        a: (usize, u32, Reg),
    ) -> bool {
        let wanted = pref_mask_has(mask, a.2) && ord.contains(&a.2);
        let fresh = !self.wants(a.1, a.2) && !st.splits.iter().any(|x| x.0 == a.1);
        if !wanted || !fresh {
            return false;
        }
        let clean = !self.data.simd.pollutes((self.mf, &self.ctx.no_hoist), a.1);
        clean && self.ok_free(v, (a.2, a.1), &st.active)
    }

    // TRLC-LINKS: REQ-TC-053
    fn evict_const_for_pref(&self, st: &mut ScanState, (v, mask): (u32, u16)) -> Option<Reg> {
        let (_, w, r) = st
            .active
            .iter()
            .filter(|a| self.can_evict_const(st, (v, mask), **a))
            .max_by_key(|a| a.0)
            .copied()?;
        st.active.retain(|a| a.1 != w);
        st.assign.remove(&w);
        st.spills.push(w);
        Some(r)
    }

    // TRLC-LINKS: REQ-TC-053
    fn can_evict_const(&self, st: &ScanState, (v, mask): (u32, u16), a: (usize, u32, Reg)) -> bool {
        let (ws, we) = self.data.ival[&a.1];
        let is_const = self.data.consts.contains_key(&a.1) && !self.ctx.no_hoist.contains(&a.1);
        let long_const = is_const && we - ws > 2;
        let in_pref = pref_mask_has(mask, a.2) && order(self.mf.vclass[v as usize]).contains(&a.2);
        long_const && in_pref && self.ok_free(v, (a.2, a.1), &st.active)
    }

    // TRLC-LINKS: REQ-TC-170
    fn pick_pair(&self, st: &mut ScanState, v: u32) -> Option<Reg> {
        let class = self.mf.vclass[v as usize];
        let cs = hinted(
            self.data.hints.get(&v),
            &st.assign,
            self.ctx.prefs.cands(v, class),
        );
        let (r, w, rw) = self.data.pairs.pick(v, &cs, &|u, reg| {
            if u == v {
                self.ok(v, (reg, &st.active))
            } else {
                self.free_for(&st.assign, (u, reg))
            }
        })?;
        st.assign.insert(w, rw);
        st.active.push((self.data.ival[&w].1, w, rw));
        Some(r)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-541
    /// How many later overlapping intervals with a preference want `r`.
    fn demand(&self, (v, s, e): (u32, usize, usize), r: Reg) -> usize {
        if self.mf.prefs.contains_key(&v) {
            return 0;
        }
        self.prefs
            .starting_in(v, (s, e))
            .filter(|&mask| pref_mask_has(mask, r))
            .count()
    }

    // TRLC-LINKS: REQ-TC-053
    fn least_demand(&self, st: &ScanState, (v, s, e): (u32, usize, usize)) -> usize {
        let class = self.mf.vclass[v as usize];
        self.ctx
            .prefs
            .cands(v, class)
            .iter()
            .filter(|&&r| self.ok(v, (r, &st.active)))
            .map(|&r| self.demand((v, s, e), r))
            .min()
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-052
    fn pick_hinted(
        &self,
        st: &ScanState,
        ((v, s, e), least): ((u32, usize, usize), usize),
    ) -> Option<Reg> {
        let cs = self.ctx.prefs.cands(v, self.mf.vclass[v as usize]);
        self.data
            .hints
            .get(&v)?
            .iter()
            .filter_map(|&h| resolve_hint(h, &st.assign))
            .find(|&hr| {
                cs.contains(&hr)
                    && self.ok(v, (hr, &st.active))
                    && self.demand((v, s, e), hr) <= least
            })
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-096, REQ-TC-202
    fn pick_free(
        &self,
        st: &ScanState,
        ((v, s, e), least): ((u32, usize, usize), usize),
    ) -> Option<Reg> {
        let class = self.mf.vclass[v as usize];
        let mut free: Vec<Reg> = self
            .ctx
            .prefs
            .cands(v, class)
            .into_iter()
            .filter(|&r| self.ok(v, (r, &st.active)) && self.demand((v, s, e), r) <= least)
            .collect();
        if rotate_m(class) {
            // Modify registers whose last value died just before go last.
            free.sort_by_cached_key(|&r| self.recently_used_m(&st.assign, r, s));
        }
        if lru_data(class) {
            free.sort_by_cached_key(|&r| (!caller_saved(r), self.last_end(&st.assign, r, s)));
        }
        // -fsearch-seed: any of the free registers as good as the first (the same
        // save class); seed 0 takes the first.
        let same: Vec<Reg> = free
            .iter()
            .copied()
            .take_while(|r| {
                free.first()
                    .is_some_and(|f| caller_saved(*f) == caller_saved(*r))
            })
            .collect();
        same.get(crate::seed::pick(same.len())).copied()
    }

    // TRLC-LINKS: REQ-TC-052
    /// One past the end of the latest interval on `r` that ends before `s` (0 if none):
    /// how recently `r` was freed ([`super::with_lru_data`]).
    fn last_end(&self, assign: &Assign, r: Reg, s: usize) -> usize {
        if let Some(e) = assign.freed_before(r, s) {
            return e;
        }
        assign
            .holding(r)
            .filter_map(|w| self.data.ival.get(&w).map(|iv| iv.1))
            .filter(|&ew| ew < s)
            .map(|ew| ew + 1)
            .max()
            .unwrap_or(0)
    }

    // TRLC-LINKS: REQ-TC-096
    fn recently_used_m(&self, assign: &Assign, r: Reg, s: usize) -> bool {
        let window = rotate_window();
        self.data
            .intervals
            .iter()
            .any(|&(w, _, ew)| assign.get(&w) == Some(&r) && ew < s && ew + 2 * window >= s)
    }

    // TRLC-LINKS: REQ-TC-053
    fn trace_missed_pref(&self, st: &ScanState, (v, s, e): (u32, usize, usize), pick: Option<Reg>) {
        if std::env::var_os("SHARC_CC_PREFS_TRACE").is_none() {
            return;
        }
        let Some(mask) = self.mf.prefs.get(&v).copied() else {
            return;
        };
        if pick.is_some_and(|r| pref_mask_has(mask, r)) {
            return;
        }
        let class = self.mf.vclass[v as usize];
        let crosses = !self.across(v).is_empty();
        let why: Vec<String> = order(class)
            .into_iter()
            .filter(|&r| pref_mask_has(mask, r))
            .map(|r| format!("{:?}: {}", r, self.why_reg_busy(st, (r, s, e), crosses)))
            .collect();
        eprintln!(
            "{}: %v{} {:?} mask {:#06x} got {:?}; {}",
            self.mf.name,
            v,
            (s, e),
            mask,
            pick,
            why.join(", ")
        );
    }

    // TRLC-LINKS: REQ-TC-053
    fn why_reg_busy(
        &self,
        st: &ScanState,
        (r, s, e): (Reg, usize, usize),
        crosses: bool,
    ) -> String {
        if let Some(a) = st.active.iter().find(|a| a.2 == r) {
            return format!("%v{} {:?}", a.1, self.data.ival[&a.1]);
        }
        let phys = self
            .data
            .seg
            .get(&r)
            .is_some_and(|ps| ps.iter().any(|p| overlaps(*p, (s, e))));
        if phys {
            return "physical".into();
        }
        if crosses && caller_saved(r) {
            "call"
        } else {
            "?"
        }
        .into()
    }

    // TRLC-LINKS: REQ-TC-096
    /// A flexible pointer holding a DAG1 register moves to a free DAG2 one.
    fn relocate_flex(&self, st: &mut ScanState, (v, e): (u32, usize)) -> bool {
        let mv = st.active.iter().find_map(|a| {
            let dag1_flex = self.ctx.prefs.flex.contains(&a.1) && matches!(a.2, Reg::I(n) if n < 8);
            if !dag1_flex {
                return None;
            }
            order(Class::I2)
                .into_iter()
                .find(|&r2| self.free_for(&st.assign, (a.1, r2)))
                .map(|r2| (a.1, a.2, r2))
        });
        let Some((w, r, r2)) = mv.filter(|&(w, r, _)| self.ok_free(v, (r, w), &st.active)) else {
            return false;
        };
        reassign_active(st, w, r2);
        st.assign.insert(v, r);
        st.active.push((e, v, r));
        true
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-670
    fn spill_or_split(&self, st: &mut ScanState, (v, s, e): (u32, usize, usize)) {
        let usable = self.usable_active(st, (v, s, e));
        let cand = self.choose_spill_victim(st, (v, s, e), &usable);
        let Some((_, w, r)) = cand else {
            st.spills.push(v);
            return;
        };
        st.active.retain(|a| a.1 != w);
        st.assign.remove(&w);
        match self
            .split_loop(w, s)
            .filter(|_| !st.splits.iter().any(|x| x.0 == w))
        {
            Some(k) => st.splits.push((w, k)),
            None => st.spills.push(w),
        }
        st.assign.insert(v, r);
        st.active.push((e, v, r));
    }

    // TRLC-LINKS: REQ-TC-670
    fn spill_rank(&self, v: u32, s: usize) -> u8 {
        let rank = self
            .data
            .simd
            .spill_rank((self.mf, &self.ctx.no_hoist), (v, s));
        rank.max(u8::from(self.ctx.homed.contains(&v)))
    }

    // TRLC-LINKS: REQ-TC-670
    /// Whether active value `w` may be evicted even when it ends before `v` so a SIMD-region
    /// value does not have to spill inside `SimdOn..SimdOff`: `w` must have strictly better
    /// SIMD spill rank and either cross the current SIMD region live-through or span more than
    /// one instruction (guaranteeing convergence).
    fn can_evict_for_simd(&self, w: u32, (s, v_rank): (usize, u8)) -> bool {
        if self.data.simd.is_empty() || v_rank == 0 || self.spill_rank(w, s) >= v_rank {
            return false;
        }
        let (a, b) = self.data.ival[&w];
        b - a > 2 || self.data.simd.is_live_through(w, s)
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-670
    fn usable_active(
        &self,
        st: &ScanState,
        (v, s, e): (u32, usize, usize),
    ) -> Vec<(usize, u32, Reg)> {
        // In the costed steering trial a flexible pointer can displace a
        // cold DAG2 cursor as well as taking a free DAG2 register.
        let ord = if self.ctx.prefs.evict_dag2 {
            self.ctx.prefs.cands(v, self.mf.vclass[v as usize])
        } else if self.mf.vclass[v as usize] == Class::I1 {
            self.ctx.prefs.i1_order()
        } else {
            order(self.mf.vclass[v as usize])
        };
        let v_circ = self.mf.circ.contains(&v);
        let v_rank = self.spill_rank(v, s);
        st.active
            .iter()
            .filter(|a| ord.contains(&a.2) && !self.mf.circ.contains(&a.1))
            .filter(|a| a.0 > e || v_circ || self.can_evict_for_simd(a.1, (s, v_rank)))
            .filter(|a| self.ok_free(v, (a.2, a.1), &st.active))
            .copied()
            .collect()
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-670
    fn choose_spill_victim(
        &self,
        st: &ScanState,
        (v, s, e): (u32, usize, usize),
        usable: &[(usize, u32, Reg)],
    ) -> Option<(usize, u32, Reg)> {
        let best_rank = usable.iter().map(|a| self.spill_rank(a.1, s)).min();
        let ranked = self.filter_by_rank(usable, (s, best_rank));
        if self.data.weighted {
            return self.weighted_victim((v, s, e), (&ranked, best_rank));
        }
        if self.cur_beats_rank((v, s, e), best_rank) {
            return None;
        }
        // A value not referred to in a loop around this point is split out
        // of that loop rather than spilled ([`apply_splits`]).
        ranked
            .iter()
            .filter(|a| !st.splits.iter().any(|x| x.0 == a.1) && self.split_loop(a.1, s).is_some())
            .max_by_key(|a| a.0)
            .or_else(|| ranked.iter().max_by_key(|a| a.0))
            .copied()
    }

    // TRLC-LINKS: REQ-TC-670
    fn filter_by_rank(
        &self,
        usable: &[(usize, u32, Reg)],
        (s, best_rank): (usize, Option<u8>),
    ) -> Vec<(usize, u32, Reg)> {
        match best_rank {
            Some(r) if !self.data.simd.is_empty() => usable
                .iter()
                .copied()
                .filter(|a| self.spill_rank(a.1, s) == r)
                .collect(),
            _ => usable.to_vec(),
        }
    }

    // TRLC-LINKS: REQ-TC-670
    fn cur_beats_rank(&self, (v, s, e): (u32, usize, usize), best_rank: Option<u8>) -> bool {
        let Some(br) = best_rank else {
            return false;
        };
        if self.data.simd.is_empty() || e - s <= 2 {
            return false;
        }
        !self.mf.circ.contains(&v) && self.spill_rank(v, s) < br
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-670
    fn weighted_victim(
        &self,
        (v, s, e): (u32, usize, usize),
        (usable, best_rank): (&[(usize, u32, Reg)], Option<u8>),
    ) -> Option<(usize, u32, Reg)> {
        let score = |n: u32| {
            let (a, b) = self.data.ival[&n];
            // A long interval spanning several arms can replace many loads.
            // In size mode discount its span less than its reference count.
            let len = (b - a) as f64 + 1.0;
            self.data.weight.get(&n).copied().unwrap_or(0.0)
                / if self.mf.opt_size { len.sqrt() } else { len }
        };
        let best = usable
            .iter()
            .min_by(|x, y| score(x.1).total_cmp(&score(y.1)))
            .copied();
        let v_rank = self.spill_rank(v, s);
        let spill_cur = best.is_some_and(|b| {
            let br = best_rank.unwrap_or(v_rank);
            let cur_better = v_rank < br || (v_rank == br && score(v) < score(b.1));
            e - s > 2 && cur_better
        });
        if spill_cur && !self.mf.circ.contains(&v) {
            None
        } else {
            best
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-053, REQ-TC-555
    /// Better registers for a round without spills, with the constants to load again after
    /// the code that borrows theirs.
    fn improve(&self, assign: &mut Assign) -> Vec<(usize, MI)> {
        self.recolor_assign(assign);
        if crate::target::five_stage() && !self.mf.opt_size {
            self.borrow_constants(assign.map_mut())
        } else {
            Vec::new()
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-555
    /// A pipelined value can span the fill, kernel and drain. When its group
    /// is full, borrow a live-through constant's register for that entire run
    /// and restore it once, rather than splitting a bundle on every iteration.
    fn borrow_constants(&self, assign: &mut BTreeMap<u32, Reg>) -> Vec<(usize, MI)> {
        let mut restores: Vec<(usize, MI)> = Vec::new();
        for &ival in &self.data.intervals {
            let Some(mask) = self.misplaced(ival, assign) else {
                continue;
            };
            let free = restores.last().map_or(0, |r| r.0);
            if ival.1 / 2 < free || !self.spans_pipeline(ival) {
                continue;
            }
            if let Some((w, r, imm)) = self.lent_constant(ival, mask, assign) {
                assign.insert(ival.0, r);
                restores.push((ival.2 / 2 + 1, MI::Li(Reg::V(w), imm.clone())));
            }
        }
        restores
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-555
    /// The preferred registers of a single value that did not get one of them and that
    /// explicit instructions define and read last.
    fn misplaced(
        &self,
        (v, s, e): (u32, usize, usize),
        assign: &BTreeMap<u32, Reg>,
    ) -> Option<u16> {
        let &mask = self.mf.prefs.get(&v)?;
        let &old @ Reg::R(_) = assign.get(&v)? else {
            return None;
        };
        // Odd starts and even ends are explicit definitions and uses,
        // not values entering or leaving the region on a control edge.
        let explicit = (s % 2, e % 2) == (1, 0);
        let single = explicit && !self.data.pairs.has(v);
        (single && !pref_mask_has(mask, old)).then_some(mask)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-555
    /// Whether the value lives from the fill of a SISD kernel that reads it in a
    /// multifunction instruction to its drain, in code without a branch.
    fn spans_pipeline(&self, (v, s, e): (u32, usize, usize)) -> bool {
        let (start, end) = (s / 2, e / 2);
        let Some([MI::Multi(_), MI::Do(_, label), body @ ..]) = self.mf.insts.get(start..=end)
        else {
            return false;
        };
        let ends = |i: &MI| matches!(i, MI::LoopEnd(l) if l == label);
        let straight = |i: &MI| match i {
            MI::Loc(..) | MI::Multi(_) | MI::Li(..) | MI::St(..) | MI::Comp(None, _) => {
                !i.is_branch()
            }
            i => ends(i),
        };
        let Some(exit) = body.iter().position(ends) else {
            return false;
        };
        let read = body[..exit].iter().any(|i| dual_use(i, Reg::V(v)));
        read && body.iter().all(straight) && !crate::cstream::in_simd(self.mf, start)
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-555
    /// A constant in a register of `mask` that lives through the interval unread, with that
    /// register and its value.
    fn lent_constant(
        &self,
        (_, s, e): (u32, usize, usize),
        mask: u16,
        assign: &BTreeMap<u32, Reg>,
    ) -> Option<(u32, Reg, &Imm)> {
        let run = &self.mf.insts[s / 2..=e / 2];
        let named = |w: u32| {
            run.iter().any(|mi| {
                let (d, u) = mi.defs_uses();
                d.contains(&Reg::V(w)) || u.contains(&Reg::V(w))
            })
        };
        // Continuous liveness reserves this physical register throughout,
        // including the write half of the drain's last instruction.
        let through = |w: u32| self.vs(w).iter().any(|&(a, b)| a < s && b > e + 1);
        let lends = |w: u32| !self.data.pairs.has(w) && through(w) && !named(w);
        self.data.consts.iter().find_map(|(&w, imm)| {
            let &r @ Reg::R(_) = assign.get(&w)? else {
                return None;
            };
            (pref_mask_has(mask, r) && lends(w)).then_some((w, r, imm))
        })
    }

    // TRLC-LINKS: REQ-TC-052
    fn recolor_assign(&self, assign: &mut Assign) {
        let paired = |v: u32| self.data.pairs.has(v);
        let free_in = |a: &BTreeMap<u32, Reg>, w: u32, r: Reg| self.free_in(a, (w, r));
        recolor::prefer_caller_saved(
            &recolor::Round {
                mf: self.mf,
                flex: &self.ctx.prefs.flex,
                paired: &paired,
                free_for: &free_in,
            },
            assign.map_mut(),
        );
    }
}

// TRLC-LINKS: REQ-TC-052
fn resolve_hint(h: Reg, assign: &Assign) -> Option<Reg> {
    match h {
        Reg::V(n) => assign.get(&n).copied(),
        p => Some(p),
    }
}

// TRLC-LINKS: REQ-TC-052
fn reassign_active(st: &mut ScanState, w: u32, r2: Reg) {
    for x in st.active.iter_mut() {
        if x.1 == w {
            x.2 = r2;
        }
    }
    st.assign.insert(w, r2);
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-170, REQ-TC-514
fn finish_allocation(
    mf: &mut MFunc,
    ctx: &mut AllocCtx,
    assign: &Assign,
) -> Result<BTreeSet<Reg>, Unsupported> {
    if !crate::dp::pairs_ok(mf, assign) {
        return Err(Unsupported(crate::dp::PAIR_BROKEN.into()));
    }
    let _homes = crate::spillhome::apply(crate::spillhome::Final {
        mf,
        origin: &mut ctx.origin,
        orig: &ctx.original,
        assign,
    });
    run_ra_check(mf, ctx, assign)?;
    add_spill_cost(mf, &ctx.origin);
    Ok(rewrite_physical_regs(mf, assign))
}

// TRLC-LINKS: REQ-TC-219, REQ-TC-1607
/// The independent check of the allocation: always for a function with 40-bit values, whose
/// spill code shares PX with the function's own moves, and for every function where
/// [`check_enabled`] says so.
fn run_ra_check(mf: &mut MFunc, ctx: &AllocCtx, assign: &Assign) -> Result<(), Unsupported> {
    if ctx.original_wide.is_empty() && !check_enabled() {
        return Ok(());
    }
    let res = check_assignment(&crate::racheck::Allocation {
        orig: &ctx.original,
        orig_wide: &ctx.original_wide,
        mf,
        origin: &ctx.origin,
        assign,
    });
    let Err(e) = res else {
        return Ok(());
    };
    let msg = format!("register allocation check of @{}: {}", mf.name, e);
    // Stack accesses in a SIMD region: the caller discards this trial.
    if crate::simd::regions_clean(mf) {
        return Err(Unsupported(msg));
    }
    mf.ra_check_failed = Some(msg);
    Ok(())
}

// TRLC-LINKS: REQ-TC-052
fn rewrite_physical_regs(mf: &mut MFunc, assign: &Assign) -> BTreeSet<Reg> {
    let mut used = BTreeSet::new();
    for mi in &mut mf.insts {
        mi.map_regs(&mut |r, _| match r {
            Reg::V(n) => assign.get(&n).copied().unwrap_or(Reg::R(0)),
            p => p,
        });
        let (d, u) = mi.defs_uses();
        used.extend(d);
        used.extend(u);
    }
    mf.insts
        .retain(|mi| !matches!(mi, MI::Mov(None, a, b) if a == b));
    used
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-253
fn apply_round_spills(
    mf: &mut MFunc,
    (ctx, data): (&mut AllocCtx, &RoundData),
    (round, mut st): (usize, ScanState),
) -> Result<(), Unsupported> {
    trace_round_spills(mf, (&ctx.prefs.flex, round), (&st.spills, &st.splits));
    let lost: BTreeSet<u32> = st
        .spills
        .iter()
        .copied()
        .chain(st.splits.iter().map(|x| x.0))
        .collect();
    ctx.sunk_lost = shome::hits(mf, (&ctx.sunk, &ctx.origin, &ctx.original), &lost);
    if !ctx.sunk_lost.is_empty() {
        return Err(Unsupported(shome::SHOME_SPILLED.into()));
    }
    // Splits first (they use this round's positions), whole spills for those that fail.
    st.spills.retain(|w| !st.splits.iter().any(|x| x.0 == *w));
    note_pressure(mf, &data.vseg, (&ctx.origin, &st.spills));
    let split_in = SplitInput {
        g: &data.g,
        seg: &data.seg,
        loops: &data.loops,
        reqs: &st.splits,
    };
    let failed = apply_splits(mf, &split_in, &mut ctx.origin);
    crate::spillidx::begin(mf, st.spills.iter().chain(&failed));
    for &(w, _) in &st.splits {
        *ctx.split_done.entry(w).or_default() += 1;
    }
    st.spills.extend(failed);
    for v in st.spills {
        spill(
            mf,
            (v, data.consts.get(&v)),
            (&mut ctx.no_hoist, &mut ctx.origin),
        )?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-052
fn trace_round_spills(
    mf: &MFunc,
    (flex, round): (&BTreeSet<u32>, usize),
    (spills, splits): (&[u32], &[(u32, usize)]),
) {
    if std::env::var_os("SHARC_CC_SPILL_TRACE").is_none() {
        return;
    }
    let items: Vec<_> = spills
        .iter()
        .map(|v| (v, mf.vclass[*v as usize], flex.contains(v)))
        .collect();
    eprintln!("{} round {}: spill {:?}", mf.name, round, items);
    if !splits.is_empty() {
        eprintln!("{} round {}: split {:?}", mf.name, round, splits);
    }
}

// TRLC-LINKS: REQ-TC-170
/// The candidate registers `cands` of a value with those of its move hints `hints`
/// (registers, or values already assigned in `assign`) first.
fn hinted(hints: Option<&Vec<Reg>>, assign: &BTreeMap<u32, Reg>, cands: Vec<Reg>) -> Vec<Reg> {
    let mut out: Vec<Reg> = hints
        .into_iter()
        .flatten()
        .filter_map(|h| match h {
            Reg::V(n) => assign.get(n).copied(),
            p => Some(*p),
        })
        .filter(|r| cands.contains(r))
        .collect();
    out.extend(cands);
    out
}

// TRLC-LINKS: REQ-TC-053
/// Fails with [`CIRC_SPILLED`] if `spills` holds a circular-buffer index register, or round
/// `round` still spills with some in the function.
fn circ_kept(mf: &MFunc, spills: &[u32], round: usize) -> Result<(), Unsupported> {
    let stuck = !mf.circ.is_empty() && !spills.is_empty() && round >= CIRC_ROUNDS;
    match spills.iter().find(|v| mf.circ.contains(v)) {
        Some(v) => Err(Unsupported(format!(
            "{} in @{}: %v{}",
            CIRC_SPILLED, mf.name, v
        ))),
        None if stuck => Err(Unsupported(format!(
            "{} in @{}: round {}",
            CIRC_SPILLED, mf.name, round
        ))),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-052
/// `SHARC_CC_RA_DUMP=<function>`: the code of one allocation round with instruction
/// positions, every interval with its preference and register, and the spills chosen.
fn dump_round(mf: &MFunc, round: usize, (data, st): (&RoundData, &ScanState)) {
    eprintln!("== {} round {}", mf.name, round);
    for (i, mi) in mf.insts.iter().enumerate() {
        eprintln!("{:5} {}", 2 * i, mi.asm(&mf.name));
    }
    for &(v, s, e) in &data.intervals {
        eprintln!(
            "  %v{} [{}, {}] pref {:?} -> {:?}{}",
            v,
            s,
            e,
            mf.prefs.get(&v).map(|m| format!("{:#06x}", m)),
            st.assign.get(&v),
            if st.spills.contains(&v) { " SPILL" } else { "" }
        );
    }
}

// TRLC-LINKS: REQ-TC-623
/// Number of dual-compute `MI::Multi` bundles in `mf` that read virtual register `v` as a
/// computation operand.
fn dual_comp_uses(mf: &MFunc, v: u32) -> usize {
    mf.insts.iter().filter(|mi| dual_use(mi, Reg::V(v))).count()
}

// TRLC-LINKS: REQ-TC-623
fn is_dual(mi: &MI) -> bool {
    let MI::Multi(ops) = mi else { return false };
    ops.iter().filter(|m| matches!(m, MI::Comp(..))).count() >= 2
}

// TRLC-LINKS: REQ-TC-623
fn dual_use(mi: &MI, target: Reg) -> bool {
    let MI::Multi(ops) = mi else { return false };
    is_dual(mi)
        && ops
            .iter()
            .any(|m| matches!(m, MI::Comp(..)) && m.defs_uses().1.contains(&target))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-555
#[test]
fn pipeline_preserves_a_hoisted_constant_under_group_pressure() {
    use crate::mir::{
        Comp, Op2,
        Reg::{R, V},
    };
    crate::target::with(sharc_isa::target::Cpu::Adsp21489, || {
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, R(6), V(1), R(4)));
        let add = MI::Comp(None, Comp::Op2(Op2::FAdd, R(8), R(8), R(12)));
        let fill = MI::Multi(vec![
            MI::Ld(V(1), false, Addr::PostImm(Reg::I(0), 1)),
            add.clone(),
        ]);
        let mut mf = MFunc {
            name: "ramp".into(),
            insts: vec![
                MI::Li(V(0), Imm::Num(37)),
                fill.clone(),
                MI::Do(Reg::LoopImm(14), 1),
                MI::Multi(vec![mul.clone(), add]),
                fill,
                MI::LoopEnd(1),
                mul,
                MI::St(V(0), false, Addr::Off(Reg::I(0), 0)),
            ],
            vclass: vec![Class::R; 2],
            prefs: [(0, 15), (1, 15)].into(),
            ..Default::default()
        };
        // The other three low registers are live throughout the loop.
        for n in 1..=3 {
            mf.insts
                .push(MI::St(R(n), false, Addr::Off(Reg::I(0), n.into())));
        }
        let mut ctx = init_alloc_ctx(&mut mf, false);
        ctx.no_hoist.insert(0);
        allocate_rounds(&mut mf, &mut ctx).unwrap();
        let MI::Multi(parts) = &mf.insts[3] else {
            panic!()
        };
        assert!(
            crate::bundle::realize(&mf, parts).is_some(),
            "{}",
            mf.listing()
        );
        assert!(mf.insts[6..].windows(2).any(|p| matches!(p,
            [MI::Li(r, Imm::Num(37)), MI::St(s, ..)] if r == s)));
    });
}
