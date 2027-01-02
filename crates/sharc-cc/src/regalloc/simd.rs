// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SIMD-region analysis for register allocation: identifies straight-line and loop
//! `SimdOn..SimdOff` regions, classifies whether spilling a virtual register would place
//! stack accesses inside a SIMD region or relieve pressure at a scan point, and plans
//! deferred post-`SimdOff` spill stores for single live-out definitions (REQ-TC-670,
//! REQ-TC-671).

use crate::mir::{Class, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// One or more definitions (starting with an unconditional write) of a spilled value inside
/// a straight-line SIMD region whose spill store can be deferred until immediately after
/// `SimdOff` (and any trailing `MI::FromS` read-backs of its PEy half).
pub(super) struct DeferDef {
    pub def_ats: Vec<usize>,
    pub renames: Vec<usize>,
    pub store_at: usize,
}

/// Summary of one virtual register's references inside one SIMD region.
struct RegionRef {
    ri: usize,
    straight: bool,
    read_only: bool,
    deferrable_def: bool,
}

/// Raw per-region reference stats accumulated in one pass over a region's instructions.
#[derive(Default)]
struct RawRef {
    def_count: usize,
    first_def: Option<(usize, bool)>,
    last_def: usize,
    first_use: Option<usize>,
}

/// Per-round SIMD region index used by linear-scan victim selection.
#[derive(Default)]
pub(super) struct SimdInfo {
    /// Whether any SIMD region exists in this function.
    has_simd: bool,
    /// For each instruction index, the SIMD region index containing it (if any).
    inst_region: Vec<Option<usize>>,
    /// Per virtual register referenced in at least one SIMD region, its per-region summaries.
    vregs: BTreeMap<u32, Vec<RegionRef>>,
    /// With pair spills on (crate::pairspill): the values whose spill code would only add
    /// pair-slot accesses in SIMD mode ([`pairable`]).
    pairable: BTreeSet<u32>,
}

// TRLC-LINKS: REQ-TC-355, REQ-TC-671
/// Whether `mi` is control flow, a call, or inline assembly that ends a straight-line region
/// or trailing `FromS` scan.
pub(super) fn is_region_barrier(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Label(_)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Ret
            | MI::Rti
            | MI::RestoreRet(_)
            | MI::Asm(_)
    )
}

// TRLC-LINKS: REQ-TC-671
/// Whether `mi` defines its destinations unconditionally (conditional writes preserve the
/// prior value on the false path and cannot be deferred without a pre-load).
pub(super) fn is_uncond_inst(mi: &MI) -> bool {
    match mi {
        MI::Comp(Some(_), _) | MI::Mov(Some(_), ..) => false,
        MI::Multi(v) => v.iter().all(is_uncond_inst),
        _ => true,
    }
}

// TRLC-LINKS: REQ-TC-355, REQ-TC-671
/// The SIMD regions of `mf` without control flow between their `SimdOn` and `SimdOff`:
/// `(on, off)` instruction indices.
pub(super) fn straight_regions(mf: &MFunc) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut on = None;
    for (i, mi) in mf.insts.iter().enumerate() {
        match mi {
            MI::SimdOn(..) => on = Some(i),
            MI::SimdOff(_) | MI::Do(..) => out.extend(on.take().map(|s| (s, i))),
            _ if is_region_barrier(mi) => on = None,
            _ => {}
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-671
fn is_froms_of(mi: &MI, target: Reg) -> bool {
    matches!(mi, MI::FromS(_, y) if *y == target)
}

// TRLC-LINKS: REQ-TC-671
/// Scans trailing straight-line instructions after `off` for `MI::FromS(_, target)`
/// read-backs of `target`'s PEy half. Returns `None` if a `FromS` self-redefines `target`
/// (`FromS(target, target)`), else the index of the last `FromS(_, target)` (or `off`).
fn scan_trailing_froms(mf: &MFunc, off: usize, target: Reg) -> Option<usize> {
    let mut last = off;
    for (j, mi) in mf.insts.iter().enumerate().skip(off + 1) {
        if is_region_barrier(mi) || matches!(mi, MI::SimdOn(..) | MI::SimdOff(_)) {
            break;
        }
        let (d, _) = mi.defs_uses();
        if d.contains(&target) {
            return (!is_froms_of(mi, target)).then_some(last);
        }
        if is_froms_of(mi, target) {
            last = j;
        }
    }
    Some(last)
}

// TRLC-LINKS: REQ-TC-671
fn refs_use_outside(refs: &[(bool, bool)], (on, last_froms): (usize, usize)) -> bool {
    refs.iter()
        .enumerate()
        .any(|(i, r)| r.1 && (i < on || i > last_froms))
}

// TRLC-LINKS: REQ-TC-671
/// Plans a deferred post-`SimdOff` spill store for `target` in straight-line SIMD region
/// `(on, off)` when `target` is defined strictly inside `(on, off)` starting with an
/// unconditional write, has no uses in `on..=first_def`, and has at least one use outside
/// `on..=last_froms`. Conditional updates inside `(on, off)` (e.g. compare+select chains)
/// and trailing `MI::FromS(_, target)` read-backs share the same temporary register so the
/// PEy half survives until read back.
pub(super) fn find_defer_def(
    mf: &MFunc,
    (on, off): (usize, usize),
    (target, refs): (Reg, &[(bool, bool)]),
) -> Option<DeferDef> {
    let def_ats: Vec<usize> = (on..=off).filter(|&i| refs[i].0).collect();
    let (&d, &last_d) = (def_ats.first()?, def_ats.last()?);
    if d <= on || last_d >= off || !is_uncond_inst(&mf.insts[d]) {
        return None;
    }
    if (on..=d).any(|i| refs[i].1) {
        return None;
    }
    let last_froms = scan_trailing_froms(mf, off, target)?;
    if !refs_use_outside(refs, (on, last_froms)) {
        return None;
    }
    let renames = (d..=last_froms)
        .filter(|&i| refs[i].0 || refs[i].1)
        .collect();
    Some(DeferDef {
        def_ats,
        renames,
        store_at: last_froms + 1,
    })
}

/// One SIMD span: `(start_inst, end_inst, is_straight_line)`.
type SimdSpan = (usize, usize, bool);

// TRLC-LINKS: REQ-TC-670
/// Collects all SIMD spans `(start, end, is_straight)` and maps each instruction to its span.
fn collect_spans(mf: &MFunc) -> (Vec<SimdSpan>, Vec<Option<usize>>) {
    let straight = straight_regions(mf);
    let mut spans: Vec<SimdSpan> = straight.iter().map(|&(s, e)| (s, e, true)).collect();
    let mut inst_region = vec![None; mf.insts.len()];
    for (ri, &(s, e)) in straight.iter().enumerate() {
        inst_region[s..=e].fill(Some(ri));
    }
    let (flow, _) = crate::simd::simd_states(mf);
    add_nonstraight_spans(mf, &flow, (&mut spans, &mut inst_region));
    (spans, inst_region)
}

// TRLC-LINKS: REQ-TC-670
fn add_nonstraight_spans(
    mf: &MFunc,
    flow: &[Option<bool>],
    (spans, inst_region): (&mut Vec<SimdSpan>, &mut [Option<usize>]),
) {
    let mut cur: Option<usize> = None;
    for (i, mi) in mf.insts.iter().enumerate() {
        let in_other =
            inst_region[i].is_none() && (flow[i] == Some(true) || matches!(mi, MI::SimdOn(..)));
        if in_other {
            let ri = *cur.get_or_insert_with(|| {
                spans.push((i, i, false));
                spans.len() - 1
            });
            spans[ri].1 = i;
            inst_region[i] = Some(ri);
        } else {
            cur = None;
        }
    }
}

// TRLC-LINKS: REQ-TC-670
/// Scans instructions `s..=e` once to accumulate raw def/use stats per virtual register.
fn scan_span_refs(mf: &MFunc, (s, e): (usize, usize)) -> BTreeMap<u32, RawRef> {
    let mut raw: BTreeMap<u32, RawRef> = BTreeMap::new();
    for (i, mi) in mf.insts.iter().enumerate().take(e + 1).skip(s) {
        let (d, u) = mi.defs_uses();
        let uncond = is_uncond_inst(mi);
        record_raw_defs((i, uncond), &d, &mut raw);
        record_raw_uses(i, &u, &mut raw);
    }
    raw
}

// TRLC-LINKS: REQ-TC-670
fn record_raw_defs((i, uncond): (usize, bool), defs: &[Reg], raw: &mut BTreeMap<u32, RawRef>) {
    for r in defs {
        let Reg::V(v) = *r else { continue };
        let e = raw.entry(v).or_default();
        e.def_count += 1;
        e.first_def.get_or_insert((i, uncond));
        e.last_def = i;
    }
}

// TRLC-LINKS: REQ-TC-670
fn record_raw_uses(i: usize, uses: &[Reg], raw: &mut BTreeMap<u32, RawRef>) {
    for r in uses {
        let Reg::V(v) = *r else { continue };
        raw.entry(v).or_default().first_use.get_or_insert(i);
    }
}

// TRLC-LINKS: REQ-TC-671
fn is_clean_def(r: &RawRef, (s, e): (usize, usize), straight: bool) -> bool {
    let Some((d, uncond)) = r.first_def else {
        return false;
    };
    if !straight || !uncond {
        return false;
    }
    d > s && r.last_def < e && r.first_use.is_none_or(|u| u > d)
}

// TRLC-LINKS: REQ-TC-671
/// The first and last instruction that reads each virtual register.
fn read_spans(mf: &MFunc) -> BTreeMap<u32, (usize, usize)> {
    let mut reads: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    let insts = mf.insts.iter().enumerate();
    for (i, r) in insts.flat_map(|(i, mi)| mi.defs_uses().1.into_iter().map(move |r| (i, r))) {
        if let Reg::V(v) = r {
            reads.entry(v).or_insert((i, i)).1 = i;
        }
    }
    reads
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
fn summarize_ref(
    (mf, reads): (&MFunc, &BTreeMap<u32, (usize, usize)>),
    (ri, s, e, straight): (usize, usize, usize, bool),
    (v, r): (u32, &RawRef),
) -> RegionRef {
    let read_only = r.def_count == 0;
    let clean = is_clean_def(r, (s, e), straight);
    let target = Reg::V(v);
    let read_outside = |last: usize| reads.get(&v).is_some_and(|(a, b)| *a < s || *b > last);
    let deferrable_def = clean && scan_trailing_froms(mf, e, target).is_some_and(read_outside);
    RegionRef {
        ri,
        straight,
        read_only,
        deferrable_def,
    }
}

// TRLC-LINKS: REQ-TC-670
/// `SHARC_CC_NO_REGION_RELOAD`: every spill of a region value pollutes it.
fn no_region_reload() -> bool {
    std::env::var_os("SHARC_CC_NO_REGION_RELOAD").is_some()
}

// TRLC-LINKS: REQ-TC-670, REQ-TC-671
/// Whether spilling a value with references `refs` in SIMD regions puts spill code into one:
/// a region that is not straight-line, or that defines the value without a deferrable store
/// (every reference, with `SHARC_CC_NO_REGION_RELOAD`).
fn refs_pollute(refs: &[RegionRef]) -> bool {
    no_region_reload()
        || refs
            .iter()
            .any(|r| !r.straight || (!r.read_only && !r.deferrable_def))
}

// TRLC-LINKS: REQ-TC-385
/// With pair spills on (crate::pairspill): the data-register values (not 40-bit) referenced
/// only in straight-line regions, every definition inside one, where in each region that
/// defines the value its first reference is an unconditional definition strictly inside it,
/// and that live more than [`PAIR_MIN_LIFE`] instructions. Their spill stores then all run in
/// SIMD mode (each storing the lane pair of the region that defined it), so a reload in any
/// region finds the pair and a SISD reload the PEx half.
fn pairable(mf: &MFunc, raws: &RegionRaws) -> BTreeSet<u32> {
    if raws.is_empty() {
        return BTreeSet::new();
    }
    let (defs, life) = defs_and_lives(mf);
    raws.iter()
        .filter(|(v, rs)| {
            let long = life.get(v).is_some_and(|(a, b)| b - a > PAIR_MIN_LIFE);
            pair_data(mf, **v) && defs_inside(rs, defs.get(v)) && long
        })
        .map(|(v, _)| *v)
        .collect()
}

/// Per value referenced in a SIMD span, its raw references in each span.
type RegionRaws = BTreeMap<u32, Vec<(SimdSpan, RawRef)>>;

// TRLC-LINKS: REQ-TC-385
/// Whether `v` is a 32-bit data-register value.
fn pair_data(mf: &MFunc, v: u32) -> bool {
    mf.vclass.get(v as usize) == Some(&Class::R) && !mf.wide.contains(&v)
}

// TRLC-LINKS: REQ-TC-385
/// Whether the regions `rs` hold all `defs` definitions of a value, each region straight and,
/// where it defines the value, first defining it unconditionally strictly inside.
fn defs_inside(rs: &[(SimdSpan, RawRef)], defs: Option<&usize>) -> bool {
    let inside: usize = rs.iter().map(|(_, r)| r.def_count).sum();
    let first_defs = rs.iter().all(|((s, e, straight), r)| {
        *straight && (r.def_count == 0 || is_clean_def(r, (*s, *e), true))
    });
    inside > 0 && defs == Some(&inside) && first_defs
}

// TRLC-LINKS: REQ-TC-385
/// The number of definitions of each value of `mf` and its first and last reference.
fn defs_and_lives(mf: &MFunc) -> (BTreeMap<u32, usize>, BTreeMap<u32, (usize, usize)>) {
    let mut defs: BTreeMap<u32, usize> = BTreeMap::new();
    let mut life: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    for (i, mi) in mf.insts.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        let vs = |rs: &[Reg]| {
            rs.iter()
                .filter_map(|r| match r {
                    Reg::V(v) => Some(*v),
                    _ => None,
                })
                .collect::<Vec<u32>>()
        };
        for v in vs(&d).into_iter().chain(vs(&u)) {
            life.entry(v).or_insert((i, i)).1 = i;
        }
        for v in vs(&d) {
            *defs.entry(v).or_default() += 1;
        }
    }
    (defs, life)
}

/// The shortest life (instructions from first to last reference) of a value spilled to a
/// pair slot: a spill reload's own short temporaries are never spilled again.
const PAIR_MIN_LIFE: usize = 4;

impl SimdInfo {
    // TRLC-LINKS: REQ-TC-670
    /// Builds the per-round SIMD region summary. Returns an empty summary immediately when
    /// `mf` contains no `MI::SimdOn`.
    pub(super) fn build(mf: &MFunc) -> Self {
        if !mf.insts.iter().any(|m| matches!(m, MI::SimdOn(..))) {
            return Self::default();
        }
        let (spans, inst_region) = collect_spans(mf);
        let reads = read_spans(mf);
        let mut vregs: BTreeMap<u32, Vec<RegionRef>> = BTreeMap::new();
        let mut raws = RegionRaws::new();
        let pairs = crate::pairspill::enabled();
        for (ri, &(s, e, straight)) in spans.iter().enumerate() {
            for (v, raw) in scan_span_refs(mf, (s, e)) {
                let rr = summarize_ref((mf, &reads), (ri, s, e, straight), (v, &raw));
                vregs.entry(v).or_default().push(rr);
                raws.entry(v).or_default().push(((s, e, straight), raw));
            }
        }
        if !pairs {
            raws.clear();
        }
        SimdInfo {
            has_simd: true,
            inst_region,
            vregs,
            pairable: pairable(mf, &raws),
        }
    }

    // TRLC-LINKS: REQ-TC-670
    pub(super) fn is_empty(&self) -> bool {
        !self.has_simd
    }

    // TRLC-LINKS: REQ-TC-670
    /// Region index containing linear-scan position `pos` (`2*i` or `2*i + 1`), if any.
    pub(super) fn region_at(&self, pos: usize) -> Option<usize> {
        self.inst_region.get(pos / 2).copied().flatten()
    }

    // TRLC-LINKS: REQ-TC-670, REQ-TC-671
    /// True if spilling `v` would place a stack access or unsupported spill instruction inside
    /// any SIMD region.
    pub(super) fn pollutes(&self, (mf, no_hoist): (&MFunc, &BTreeSet<u32>), v: u32) -> bool {
        let Some(refs) = self.vregs.get(&v) else {
            return false;
        };
        if no_hoist.contains(&v) || mf.wide.contains(&v) {
            return true;
        }
        if self.pairable.contains(&v) {
            return false;
        }
        if mf.vclass[v as usize] == Class::Mr {
            return true;
        }
        refs_pollute(refs)
    }

    // TRLC-LINKS: REQ-TC-670
    /// True if `pos` lies inside a SIMD region and `v` has zero references in that region
    /// (live-through across it).
    pub(super) fn is_live_through(&self, v: u32, pos: usize) -> bool {
        let Some(ri) = self.region_at(pos) else {
            return false;
        };
        self.vregs
            .get(&v)
            .is_none_or(|rs| rs.iter().all(|r| r.ri != ri))
    }

    // TRLC-LINKS: REQ-TC-670
    /// True if `v` is defined inside SIMD region `ri`.
    fn is_def_in(&self, v: u32, ri: usize) -> bool {
        !self.pairable.contains(&v)
            && self
                .vregs
                .get(&v)
                .is_some_and(|rs| rs.iter().any(|r| r.ri == ri && !r.read_only))
    }

    // TRLC-LINKS: REQ-TC-670, REQ-TC-671
    /// Spill-victim priority rank for `v` at linear-scan position `pos` (lower = spill first):
    /// - `0`: spilling `v` will not place stack accesses inside any SIMD region (and is not a
    ///   definition inside the SIMD region currently being scanned)
    /// - `1`: spilling `v` would pollute a SIMD region (`no_hoist` region-reload temp, SIMD
    ///   loop value, SIMD-internal temp, or non-deferrable def) or is defined inside the
    ///   current SIMD region (last resort)
    pub(super) fn spill_rank(&self, ctx: (&MFunc, &BTreeSet<u32>), (v, pos): (u32, usize)) -> u8 {
        if !self.has_simd {
            return 0;
        }
        if self.pollutes(ctx, v) {
            return 1;
        }
        if self.region_at(pos).is_some_and(|ri| self.is_def_in(v, ri)) {
            return 1;
        }
        0
    }
}

#[cfg(test)]
mod tests {
    use super::super::allocate;
    use crate::mir::{Addr, Class, Comp, Imm, MFunc, Op2, Reg, MI};

    // TRLC-LINKS: REQ-TC-670
    fn emit_simd_body(mf: &mut MFunc, ins: &[Reg]) -> (Vec<Reg>, Vec<Reg>) {
        let copies: Vec<(Reg, Reg)> = ins.iter().map(|&r| (r, r)).collect();
        mf.insts.push(MI::SimdOn(copies, 0));
        let cur: Vec<Reg> = (0..4)
            .map(|k| {
                let t = mf.vreg(Class::R);
                mf.insts.push(MI::Comp(
                    None,
                    Comp::Op2(Op2::FAdd, t, ins[k], ins[(k + 1) % 6]),
                ));
                t
            })
            .collect();
        let outs: Vec<Reg> = (0..4)
            .map(|k| {
                let o = mf.vreg(Class::R);
                mf.insts.push(MI::Comp(
                    None,
                    Comp::Op2(Op2::FMul, o, cur[k], ins[(k + 2) % 6]),
                ));
                o
            })
            .collect();
        mf.insts.push(MI::SimdOff(0));
        let s_outs: Vec<Reg> = outs
            .iter()
            .map(|&o| {
                let sy = mf.vreg(Class::R);
                mf.insts.push(MI::FromS(sy, o));
                sy
            })
            .collect();
        (outs, s_outs)
    }

    // TRLC-LINKS: REQ-TC-670
    /// Builds a function with `n_thru` live-through SISD scalars (used heavily outside the
    /// SIMD region) and a straight-line SIMD region using 6 inputs and computing 4 outputs.
    fn make_live_through_simd_func(n_thru: usize) -> MFunc {
        let mut mf = MFunc {
            name: "simd_thru".into(),
            ..Default::default()
        };
        let p = mf.vreg(Class::I1);
        mf.insts.push(MI::Mov(None, p, Reg::I(4)));
        let load_vec = |f: &mut MFunc, base: i32, count: usize| -> Vec<Reg> {
            (0..count)
                .map(|k| {
                    let v = f.vreg(Class::R);
                    f.insts
                        .push(MI::Ld(v, false, Addr::Off(p, base + k as i32)));
                    v
                })
                .collect()
        };
        let thru = load_vec(&mut mf, 0, n_thru);
        let ins = load_vec(&mut mf, 40, 6);
        let (outs, s_outs) = emit_simd_body(&mut mf, &ins);
        let acc = mf.vreg(Class::R);
        mf.insts.push(MI::Li(acc, Imm::Num(0)));
        for &v in &thru {
            for _ in 0..3 {
                mf.insts
                    .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, v)));
            }
        }
        for &o in outs.iter().chain(&s_outs) {
            mf.insts
                .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, o)));
        }
        mf.insts.push(MI::Mov(None, Reg::R(0), acc));
        mf.insts.push(MI::Ret);
        mf
    }

    // TRLC-LINKS: REQ-TC-670, REQ-TC-671
    /// Under heavy live-through SISD register pressure (18 hot live-through scalars), the
    /// allocator spills live-through values outside the SIMD region and defers any live-out
    /// SIMD-def spill store past `SimdOff` + `FromS`, keeping `SimdOn..SimdOff` stack-free and
    /// passing `racheck` on both 2146x and SHARC+.
    #[test]
    fn live_through_spills_keep_simd_region_clean() {
        use sharc_isa::target::Cpu;
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let mut mf = make_live_through_simd_func(18);
            crate::hooks::inject::set("check_ra", true);
            let res = crate::target::with(cpu, || allocate(&mut mf));
            crate::hooks::inject::set("check_ra", false);
            assert!(res.is_ok(), "{cpu:?}: {res:?}");
            assert!(
                mf.ra_check_failed.is_none(),
                "{cpu:?}: racheck failed: {:?}",
                mf.ra_check_failed
            );
            assert!(
                crate::simd::regions_clean(&mf),
                "{cpu:?}: SIMD region polluted:\n{}",
                mf.listing()
            );
            assert_eq!(crate::simd::check_stack_free(&mf), Ok(()));
        }
    }

    // TRLC-LINKS: REQ-TC-671
    /// A value defined inside a straight-line SIMD region and read by `MI::FromS` after
    /// `SimdOff`, then live across a high-pressure SISD tail, defers its spill store until
    /// right after `FromS` so neither `SimdOn..SimdOff` gets a stack store nor `FromS` loses
    /// its PEy complement.
    #[test]
    fn deferred_live_out_simd_def_preserves_froms_and_clean_region() {
        let mut mf = MFunc {
            name: "simd_live_out".into(),
            ..Default::default()
        };
        let p = mf.vreg(Class::I1);
        mf.insts.push(MI::Mov(None, p, Reg::I(4)));
        let a = mf.vreg(Class::R);
        let b = mf.vreg(Class::R);
        mf.insts.push(MI::Ld(a, false, Addr::Off(p, 0)));
        mf.insts.push(MI::Ld(b, false, Addr::Off(p, 2)));
        mf.insts.push(MI::SimdOn(vec![(a, a), (b, b)], 0));
        let out = mf.vreg(Class::R);
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FAdd, out, a, b)));
        mf.insts.push(MI::SimdOff(0));
        let out_y = mf.vreg(Class::R);
        mf.insts.push(MI::FromS(out_y, out));
        // High SISD register pressure (20 hot values) forces `out` to spill for its late use.
        let mut hot = Vec::new();
        for k in 0..20 {
            let h = mf.vreg(Class::R);
            mf.insts.push(MI::Ld(h, false, Addr::Off(p, 10 + k)));
            hot.push(h);
        }
        let acc = mf.vreg(Class::R);
        mf.insts.push(MI::Mov(None, acc, out_y));
        for _ in 0..3 {
            for &h in &hot {
                mf.insts
                    .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, h)));
            }
        }
        mf.insts
            .push(MI::Comp(None, Comp::Op2(Op2::FAdd, acc, acc, out)));
        mf.insts.push(MI::Mov(None, Reg::R(0), acc));
        mf.insts.push(MI::Ret);

        crate::hooks::inject::set("check_ra", true);
        let res = allocate(&mut mf);
        crate::hooks::inject::set("check_ra", false);
        assert!(res.is_ok(), "{res:?}");
        assert!(mf.ra_check_failed.is_none(), "{:?}", mf.ra_check_failed);
        assert!(crate::simd::regions_clean(&mf), "\n{}", mf.listing());
        assert_eq!(crate::simd::check_stack_free(&mf), Ok(()));
    }

    // TRLC-LINKS: REQ-TC-670
    /// A `region_reloads` temp recorded in `no_hoist` receives maximum spill rank (`3`) even
    /// before `SimdOn` so live-through SISD values (`0`) are evicted ahead of it.
    #[test]
    fn region_reload_temp_in_no_hoist_outranks_live_through() {
        let mf = make_live_through_simd_func(4);
        let on = mf
            .insts
            .iter()
            .position(|m| matches!(m, MI::SimdOn(..)))
            .unwrap();
        let info = super::SimdInfo::build(&mf);
        // v1..=v4 are live-through SISD; v5 is a SIMD region input.
        let (thru_v, simd_in_v) = (1u32, 5u32);
        let no_hoist = std::collections::BTreeSet::from([simd_in_v]);
        assert_eq!(
            (
                info.pollutes((&mf, &no_hoist), thru_v),
                info.pollutes((&mf, &no_hoist), simd_in_v)
            ),
            (false, true)
        );
        assert_eq!(
            (
                info.spill_rank((&mf, &no_hoist), (thru_v, 2 * on + 2)),
                info.spill_rank((&mf, &no_hoist), (simd_in_v, 2 * on + 2))
            ),
            (0, 1)
        );
        // Even outside `SimdOn..SimdOff` (right before `SimdOn`), the `no_hoist` temp is rank 1.
        assert_eq!(
            (
                info.spill_rank((&mf, &no_hoist), (thru_v, 2 * on - 1)),
                info.spill_rank((&mf, &no_hoist), (simd_in_v, 2 * on - 1))
            ),
            (0, 1)
        );
    }

    // TRLC-LINKS: REQ-TC-385
    /// With pair spills on: a long-lived value defined in a straight-line region before any
    /// use there is pairable (its spill code only adds SIMD pair-slot stores); a live-in
    /// defined in SISD code and a short-lived region value are not. Off: none.
    #[test]
    fn region_defined_values_are_pairable() {
        let mut mf = MFunc::default();
        let p = mf.vreg(Class::I1);
        let (a, t, u) = (mf.vreg(Class::R), mf.vreg(Class::R), mf.vreg(Class::R));
        mf.insts = vec![
            MI::Mov(None, p, Reg::I(4)),
            MI::Ld(a, false, Addr::Off(p, 0)),
            MI::SimdOn(Vec::new(), 0),
            MI::Comp(None, Comp::Op2(Op2::FAdd, t, a, a)),
            MI::Comp(None, Comp::Op2(Op2::FMul, u, t, t)),
            MI::SimdOff(0),
            MI::St(u, false, Addr::Off(p, 2)),
            MI::St(a, false, Addr::Off(p, 1)),
            MI::St(t, false, Addr::Off(p, 3)),
        ];
        let Reg::V(tv) = t else { unreachable!() };
        let on = crate::pairspill::with_pairspill(true, || super::SimdInfo::build(&mf));
        assert_eq!(on.pairable, std::collections::BTreeSet::from([tv]));
        let off = crate::pairspill::with_pairspill(false, || super::SimdInfo::build(&mf));
        assert!(off.pairable.is_empty());
    }
}
