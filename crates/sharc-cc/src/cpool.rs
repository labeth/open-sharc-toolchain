// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Constant pool for loops, after register allocation.
//!
//! `Rn = <data32>` (type 17a, PGR 9-61) is an instruction of its own: it never shares an
//! instruction with a computation. Inside loops, where the allocator rematerialises float
//! constants instead of keeping them in registers, they cost one instruction each (about 30
//! of the 78 instructions of the fast `tanhf`). A load `Rn = DM(k, Ik)` from a pool of the
//! function's constants is a data move that the packer can put beside a computation
//! (type 4a, compute with a DM access and a 6-bit immediate modifier, PGR 9-17).
//!
//! The pool is a read-only DM object per function; its base lives in an index register of
//! DAG1 that the function does not use otherwise, loaded once at the entry (the frame
//! pass saves it when it is callee-saved). Up to [`MAX_ENTRIES`] values, so every offset fits
//! the 6-bit immediate: up to 32 from the pool's start, more from its word 32 (offsets
//! -32..31). Without a free index register the constants go into the frame instead
//! ([`frame_constants`]): stored once at the entry, loaded through I6 or I7 like spill
//! slots, which the frame layout places in its imm6 windows by their accesses. Immediates in SIMD regions are left alone (there a load would fetch
//! PEy's complement register from the next word, PGR 6-27, so the pool would have to hold
//! every value twice; type 17 writes both, PGR 9-62). I1 is never the base: with BDCST1 set, loads through I1
//! broadcast (crate::mir::BDCST1). Interrupt handlers are left alone.

use crate::mir::{Addr, Imm, MFunc, Reg, MI};
use std::collections::BTreeMap;

/// Most pool entries (offsets -32..31 from the pool's word 32: the 6-bit immediate).
pub const MAX_ENTRIES: usize = 64;

/// Entries reached from the pool's start (offsets 0..31); a larger pool's base is its word
/// 32.
pub const UNBIASED_ENTRIES: usize = 32;

/// Most constants kept in the frame ([`frame_constants`]).
pub const MAX_FRAME: usize = 32;

/// Fewest estimated loads per call (regalloc::frequencies) for a frame constant: it costs
/// two instructions at the entry and gains when the packer finds a computation for its
/// loads (about 0.3 per load measured, research note packing D5).
pub const MIN_FRAME_LOADS: u64 = 10;

/// Fewest loop immediates worth a pool (twice as many with a callee-saved base): the base
/// costs a load at the entry and, when callee-saved, a save and a restore, and an immediate
/// gains only when the packer finds a computation for it (measured: bq_block, svf_voices
/// and fir_cab_pm with a few sites 5 cycles slower or faster, the fast tanh with about 30
/// sites 13 % faster).
pub const MIN_SITES: usize = 4;

/// A pool made for one function: the base register and the words, in offset order.
#[derive(Debug)]
pub struct Pool {
    pub base: Reg,
    pub words: Vec<u32>,
}

// TRLC-LINKS: REQ-TC-053
/// The data-register immediates in loops outside SIMD regions: (instruction index, value).
pub(crate) fn candidates(mf: &MFunc) -> Vec<(usize, u32)> {
    let depths = crate::regalloc::loop_depths(mf);
    let live = crate::peep_proven::liveness(&mf.insts);
    let mut simd = false;
    let mut out = Vec::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        match mi {
            MI::SimdOn(..) => simd = true,
            MI::SimdOff(_) => simd = false,
            MI::Li(r @ Reg::R(_), Imm::Num(v))
                if !simd && poolable_loop_imm((mf, &depths, &live), k, *r) =>
            {
                out.push((k, *v))
            }
            _ => {}
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-110
fn poolable_loop_imm((mf, depths, live): (&MFunc, &[u32], &[u32]), k: usize, r: Reg) -> bool {
    if depths.get(k).copied().unwrap_or(0) == 0 {
        return false;
    }
    !loop_count(mf, r) || float_operand_only(mf, live, k)
}

// TRLC-LINKS: REQ-TC-110
/// Whether `r` holds a hardware-loop count anywhere in the function (`LCNTR = r`, after
/// allocation): its immediates stay immediates, so WCET analysis sees the trip counts
/// (a pooled count is a memory word it does not track).
fn loop_count(mf: &MFunc, r: Reg) -> bool {
    mf.insts
        .iter()
        .any(|mi| matches!(mi, MI::Do(c, _) if *c == r))
}

// TRLC-LINKS: REQ-TC-053
/// A DAG1 index register the function never names (I4 only without calls: it is
/// caller-saved).
fn free_base(mf: &MFunc) -> Option<Reg> {
    let calls = mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Call(_) | MI::CallInd(_)));
    let named = |r: Reg| {
        mf.insts.iter().any(|m| {
            let (d, u) = m.defs_uses();
            d.contains(&r) || u.contains(&r)
        })
    };
    let order: &[u8] = if calls {
        &[0, 2, 3, 5]
    } else {
        &[4, 0, 2, 3, 5]
    };
    let reserved = crate::regalloc::reserved();
    order
        .iter()
        .map(|n| Reg::I(*n))
        .find(|r| !named(*r) && Some(*r) != reserved)
}

// TRLC-LINKS: REQ-TC-053
/// The most used values (weighted by loop depth, then by value), at most [`MAX_ENTRIES`].
fn choose(mf: &MFunc, cands: &[(usize, u32)]) -> Vec<u32> {
    choose_n(mf, cands, MAX_ENTRIES)
}

// TRLC-LINKS: REQ-TC-053
/// The at most `max` most used values (weighted by loop depth, then by value), sorted.
fn choose_n(mf: &MFunc, cands: &[(usize, u32)], max: usize) -> Vec<u32> {
    let depths = crate::regalloc::loop_depths(mf);
    let mut weight: BTreeMap<u32, u64> = BTreeMap::new();
    for (k, v) in cands {
        *weight.entry(*v).or_default() += 10u64.pow(depths[*k].min(4));
    }
    let mut vals: Vec<(u32, u64)> = weight.into_iter().collect();
    vals.sort_by_key(|(v, w)| (std::cmp::Reverse(*w), *v));
    vals.truncate(max);
    let mut words: Vec<u32> = vals.into_iter().map(|(v, _)| v).collect();
    words.sort_unstable();
    words
}

// ENGMODEL-LINKS: SM-TC-IMM-REUSE, STATE-IMM-SCANNING
// TRLC-LINKS: REQ-TC-314
/// Removes each `Rn = k` (data register, outside SIMD regions) whose register still holds
/// `k` from an earlier `Rn = k` on every path to it: no instruction in between defines `Rn`,
/// and control only falls through (a label, a DO loop's first instruction, a call, a SIMD
/// mode switch or anything not plain forgets every register). The allocator rematerialises
/// constants at each use, so back-to-back uses of one constant (a float compare with 0,
/// then another) load it twice. Returns how many it removed.
pub fn drop_repeated_immediates(mf: &mut MFunc) -> usize {
    let mut held: BTreeMap<Reg, u32> = BTreeMap::new();
    let mut simd = false;
    let before = mf.insts.len();
    let old = std::mem::take(&mut mf.insts);
    for mi in old {
        if !simd && holds_already(&held, &mi) {
            continue;
        }
        simd = track_immediates(&mut held, simd, &mi);
        mf.insts.push(mi);
    }
    before - mf.insts.len()
}

// ENGMODEL-LINKS: TR-IMM-DROP, TR-IMM-KEEP, EVT-SM-IMM-LOAD
// TRLC-LINKS: REQ-TC-314
/// `mi` is `Rn = k` with `Rn` known to hold `k`.
fn holds_already(held: &BTreeMap<Reg, u32>, mi: &MI) -> bool {
    matches!(mi, MI::Li(r @ Reg::R(_), Imm::Num(v)) if held.get(r) == Some(v))
}

// ENGMODEL-LINKS: TR-IMM-DEFINE, TR-IMM-FORGET, EVT-SM-IMM-DEFINE, EVT-SM-IMM-NOT-FALLTHROUGH
// TRLC-LINKS: REQ-TC-314
/// What [`drop_repeated_immediates`] knows after `mi`: the data registers that hold an
/// immediate, and whether a SIMD region is open (returned).
fn track_immediates(held: &mut BTreeMap<Reg, u32>, simd: bool, mi: &MI) -> bool {
    let simd = match mi {
        MI::SimdOn(..) => true,
        MI::SimdOff(_) => false,
        _ => simd,
    };
    let plain = matches!(
        mi,
        MI::Comp(..)
            | MI::Mov(..)
            | MI::Li(..)
            | MI::Ld(..)
            | MI::St(..)
            | MI::Modify(..)
            | MI::ModifyM(..)
            | MI::Jump(..)
            | MI::Nop
            | MI::Loc(..)
            | MI::LoopEnd(_)
    );
    if !plain || simd {
        held.clear();
        return simd;
    }
    for d in mi.defs_uses().0 {
        held.remove(&d);
    }
    if let MI::Li(r @ Reg::R(_), Imm::Num(v)) = mi {
        held.insert(*r, *v);
    }
    simd
}

// TRLC-LINKS: REQ-TC-053
/// The data-register immediates in loops inside SIMD regions: (instruction index, value).
/// Pooled as adjacent `[v, v]` pairs so SIMD `DM(off, base)` loads `v` into both PEx and PEy
/// and packs beside a computation.
fn simd_candidates(mf: &MFunc) -> Vec<(usize, u32)> {
    let depths = crate::regalloc::loop_depths(mf);
    let mut simd = false;
    let mut out = Vec::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        match mi {
            MI::SimdOn(..) => simd = true,
            MI::SimdOff(_) => simd = false,
            MI::Li(r @ Reg::R(_), Imm::Num(v))
                if simd && depths.get(k).copied().unwrap_or(0) > 0 && !loop_count(mf, *r) =>
            {
                out.push((k, *v))
            }
            _ => {}
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-053
/// Moves the loop immediates of `mf` into a pool named `sym`; None if there are none or no
/// index register is free.
pub fn pool(mf: &mut MFunc, sym: &str) -> Option<Pool> {
    if mf.interrupt || mf.fast_interrupt {
        return None;
    }
    if std::env::var("SHARC_CC_DROP_IMM").map_or(true, |v| v != "0") {
        drop_repeated_immediates(mf);
    }
    let cands = candidates(mf);
    let simd_cands = simd_candidates(mf);
    let Some(base) = free_base(mf) else {
        frame_constants(mf, &cands);
        return None;
    };
    // A callee-saved base also costs its save and restore.
    let min = if base == Reg::I(4) {
        MIN_SITES
    } else {
        2 * MIN_SITES
    };
    if cands.len() + simd_cands.len() < min {
        return None;
    }
    let (words, sisd_off, simd_off) = build_pool_layout(mf, &cands, &simd_cands);
    let p = Pool { base, words };
    let bias = load_from_pool_mapped(mf, ((&cands, &sisd_off), (&simd_cands, &simd_off)), &p);
    let at = mf
        .insts
        .iter()
        .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
        .unwrap_or(mf.insts.len());
    mf.insts
        .insert(at, MI::Li(base, Imm::Sym(sym.to_string(), bias)));
    Some(p)
}

type PoolOffsets = (BTreeMap<u32, usize>, BTreeMap<u32, usize>);
type PoolSites<'a> = (&'a [(usize, u32)], &'a BTreeMap<u32, usize>);

// TRLC-LINKS: REQ-TC-053
/// Lays out `.cpool` words: doubled `[v, v]` pairs for SIMD immediates (which also serve SISD
/// loads of `v`) plus single words for SISD-only immediates, bounded by [`MAX_ENTRIES`].
fn build_pool_layout(
    mf: &MFunc,
    cands: &[(usize, u32)],
    simd_cands: &[(usize, u32)],
) -> (Vec<u32>, BTreeMap<u32, usize>, BTreeMap<u32, usize>) {
    if simd_cands.is_empty() {
        let words = choose(mf, cands);
        let sisd_off = words.iter().enumerate().map(|(i, &v)| (v, i)).collect();
        return (words, sisd_off, BTreeMap::new());
    }
    let mut words = Vec::with_capacity(MAX_ENTRIES);
    let (mut sisd_off, simd_off) = append_simd_pairs(mf, simd_cands, &mut words);
    append_sisd_words(mf, cands, (&mut words, &mut sisd_off));
    (words, sisd_off, simd_off)
}

// TRLC-LINKS: REQ-TC-053
fn append_simd_pairs(mf: &MFunc, simd_cands: &[(usize, u32)], words: &mut Vec<u32>) -> PoolOffsets {
    let mut sisd_off = BTreeMap::new();
    let mut simd_off = BTreeMap::new();
    for v in choose_n(mf, simd_cands, MAX_ENTRIES / 4) {
        let pos = words.len();
        words.extend([v, v]);
        simd_off.insert(v, pos);
        sisd_off.insert(v, pos);
    }
    (sisd_off, simd_off)
}

// TRLC-LINKS: REQ-TC-053
fn append_sisd_words(
    mf: &MFunc,
    cands: &[(usize, u32)],
    (words, sisd_off): (&mut Vec<u32>, &mut BTreeMap<u32, usize>),
) {
    for v in choose_n(mf, cands, MAX_ENTRIES) {
        if !sisd_off.contains_key(&v) && words.len() < MAX_ENTRIES {
            let pos = words.len();
            words.push(v);
            sisd_off.insert(v, pos);
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Rewrites SISD and SIMD candidate immediates into loads through `p.base`.
fn load_from_pool_mapped(mf: &mut MFunc, (sisd, simd): (PoolSites, PoolSites), p: &Pool) -> i32 {
    let bias = if p.words.len() > UNBIASED_ENTRIES {
        32
    } else {
        0
    };
    rewrite_pool_sites(mf, sisd, (p.base, bias));
    rewrite_pool_sites(mf, simd, (p.base, bias));
    bias
}

// TRLC-LINKS: REQ-TC-053
fn rewrite_pool_sites(mf: &mut MFunc, (sites, offs): PoolSites, (base, bias): (Reg, i32)) {
    for (k, v) in sites {
        let Some(&off) = offs.get(v) else {
            continue;
        };
        if let MI::Li(r, _) = mf.insts[*k] {
            mf.insts[*k] = MI::Ld(r, false, Addr::Off(base, off as i32 - bias));
        }
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-141
/// Whether `m` is a float computation (one that never decides control flow, a loop count
/// or an address).
fn float_comp(m: &MI) -> bool {
    use crate::mir::{Comp, Op2};
    matches!(
        m,
        MI::Comp(
            _,
            Comp::Op2(
                Op2::FAdd
                    | Op2::FSub
                    | Op2::FMul
                    | Op2::FMin
                    | Op2::FMax
                    | Op2::FCopysign
                    | Op2::FClip,
                ..
            )
        )
    )
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-141, REQ-TC-462
/// Whether every sub-instruction of `m` that reads `r` is a float computation.
fn float_only_use(m: &MI, r: Reg) -> bool {
    match m {
        MI::Multi(parts) => parts
            .iter()
            .all(|p| !p.defs_uses().1.contains(&r) || float_comp(p)),
        _ => !m.defs_uses().1.contains(&r) || float_comp(m),
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-141, REQ-TC-462
/// Whether the immediate (or the word, crate::cstream) loaded at `k` is read only by float
/// computations: up to the next write of its register, or up to the end of its block if it
/// is dead there (`live`: crate::peep_proven::liveness, registers live after each
/// instruction). Others (loop counts, compared bounds, integer and address arithmetic) stay
/// immediates: the WCET analysis (sharc-wcet) bounds loops from such constants and cannot see
/// a value through a frame slot.
pub(crate) fn float_operand_only(mf: &MFunc, live: &[u32], k: usize) -> bool {
    let (MI::Li(Reg::R(n), _) | MI::Ld(Reg::R(n), ..)) = mf.insts[k] else {
        return false;
    };
    let r = Reg::R(n);
    for (j, m) in mf.insts.iter().enumerate().skip(k + 1) {
        if !float_only_use(m, r) {
            return false;
        }
        if m.defs_uses().0.contains(&r) {
            return true;
        }
        let boundary = matches!(
            m,
            MI::Label(_)
                | MI::Jump(..)
                | MI::Do(..)
                | MI::LoopEnd(_)
                | MI::Ret
                | MI::Call(_)
                | MI::CallInd(_)
        );
        if boundary {
            return live[j - 1] & (1 << n) == 0;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-141
/// Frame-resident constants, for a function without a free DAG1 index register: each of
/// the most loaded loop immediates that only float computations read
/// ([`float_operand_only`]) (at least [`MIN_FRAME_LOADS`] estimated loads per call,
/// at most [`MAX_FRAME`]) gets a slot that the entry fills (`R2 = data32; DM(slot) = R2`;
/// R2 is free there: the call sequence writes it and the prologue uses it as its
/// temporary), and its loop sites load from the slot. Not with -Os. Returns the number of
/// constants.
pub fn frame_constants(mf: &mut MFunc, cands: &[(usize, u32)]) -> usize {
    // Two instructions per constant at the entry: not for code built for size.
    if mf.opt_size || !crate::frame::knob("SHARC_CC_FRAME_CONSTS") {
        return 0;
    }
    let keep = frame_candidates(mf, cands);
    let vals = choose_n(mf, &keep, MAX_FRAME);
    if vals.is_empty() {
        return 0;
    }
    let slots: Vec<u32> = vals.iter().map(|_| mf.slot(1)).collect();
    for (k, v) in keep {
        let (Ok(i), MI::Li(r, _)) = (vals.binary_search(&v), &mf.insts[k]) else {
            continue;
        };
        mf.insts[k] = MI::Ld(*r, false, Addr::Slot(slots[i], 0));
    }
    let at = mf
        .insts
        .iter()
        .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
        .unwrap_or(mf.insts.len());
    let init: Vec<MI> = vals
        .iter()
        .zip(&slots)
        .flat_map(|(v, s)| {
            [
                MI::Li(Reg::R(2), Imm::Num(*v)),
                MI::St(Reg::R(2), false, Addr::Slot(*s, 0)),
            ]
        })
        .collect();
    mf.insts.splice(at..at, init);
    vals.len()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-141
/// The candidates worth a frame slot: values with at least [`MIN_FRAME_LOADS`] estimated
/// loads per call, at sites whose immediate only float computations read (skipping registers
/// also used as hardware-loop counts so frame slots are not added to tight inner loops).
fn frame_candidates(mf: &MFunc, cands: &[(usize, u32)]) -> Vec<(usize, u32)> {
    let freq = crate::regalloc::frequencies(mf);
    let live = crate::peep_proven::liveness(&mf.insts);
    let mut loads: BTreeMap<u32, u64> = BTreeMap::new();
    for (k, v) in cands {
        if !site_uses_loop_count(mf, *k) {
            *loads.entry(*v).or_default() += freq[*k];
        }
    }
    cands
        .iter()
        .copied()
        .filter(|(k, v)| {
            !site_uses_loop_count(mf, *k)
                && loads.get(v).copied().unwrap_or(0) >= MIN_FRAME_LOADS
                && float_operand_only(mf, &live, *k)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-110
fn site_uses_loop_count(mf: &MFunc, k: usize) -> bool {
    matches!(mf.insts[k], MI::Li(r, _) if loop_count(mf, r))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2};

    // TRLC-LINKS: REQ-TC-546
    /// The pool's base is the first free DAG1 register, never a reserved one.
    #[test]
    fn reserved_register_is_no_pool_base() {
        let mf = MFunc {
            name: "f".into(),
            insts: [4, 0, 2, 3]
                .map(|n| MI::Li(Reg::I(n), Imm::Num(0)))
                .to_vec(),
            ..Default::default()
        };
        assert_eq!(free_base(&mf), Some(Reg::I(5)));
        let none = crate::regalloc::with_reserved(Some(Reg::I(5)), || free_base(&mf));
        assert_eq!(none, None);
    }

    /// `F5 = F5 * F4`: a float use of R4.
    fn fmul() -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, Reg::R(5), Reg::R(5), Reg::R(4)))
    }

    /// A loop (label 1 .. conditional jump back) that loads `vals` as immediates, in a
    /// function that names every DAG1 index register the pool could use.
    fn func(vals: &[u32]) -> MFunc {
        let mut insts: Vec<MI> = [0u8, 2, 3, 4, 5]
            .iter()
            .map(|n| MI::Li(Reg::I(*n), Imm::Num(0)))
            .collect();
        insts.push(MI::Label(1));
        for v in vals {
            insts.push(MI::Li(Reg::R(4), Imm::Num(*v)));
            insts.push(fmul());
        }
        // R4 written again before the loop's end: each immediate is read only by its fmul.
        insts.push(MI::Mov(None, Reg::R(4), Reg::R(5)));
        insts.push(MI::Jump(Some(Cc::Ne), 1, false));
        insts.push(MI::Ret);
        MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        }
    }

    /// `R4 = 7` again with R4 unchanged is dropped; after a label, a write of R4, a call or
    /// in a SIMD region it stays.
    // TRLC-LINKS: REQ-TC-314
    #[test]
    fn repeated_immediates_are_dropped_only_on_straight_paths() {
        let li = || MI::Li(Reg::R(4), Imm::Num(7));
        let insts = vec![
            li(),
            fmul(),
            li(), // dropped: R4 still holds 7
            fmul(),
            MI::Label(1),
            li(), // a jump may arrive here
            MI::Mov(None, Reg::R(4), Reg::R(5)),
            li(), // R4 was written
            MI::Call("g".into()),
            li(), // the call may change it
            MI::SimdOn(Vec::new(), 0),
            li(),
            li(), // in a SIMD region (the immediate writes PEy too)
            MI::SimdOff(0),
            MI::Ret,
        ];
        let mut mf = MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        };
        assert_eq!(drop_repeated_immediates(&mut mf), 1);
        let left = mf.insts.iter().filter(|m| **m == li()).count();
        assert_eq!(left, 6);
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-141
    #[test]
    fn constants_go_to_the_frame_without_a_free_base() {
        let mut mf = func(&[7, 9, 7]);
        assert!(pool(&mut mf, "f.cpool").is_none());
        assert_eq!(mf.slots, vec![1, 1]);
        // The entry fills both slots through R2 before the loop.
        let entry: Vec<&MI> = mf.insts[0..4].iter().collect();
        assert!(matches!(entry[0], MI::Li(Reg::R(2), Imm::Num(7))));
        assert!(matches!(
            entry[1],
            MI::St(Reg::R(2), false, Addr::Slot(0, 0))
        ));
        assert!(matches!(
            entry[3],
            MI::St(Reg::R(2), false, Addr::Slot(1, 0))
        ));
        let loads = mf
            .insts
            .iter()
            .filter(|m| matches!(m, MI::Ld(Reg::R(4), false, Addr::Slot(..))))
            .count();
        assert_eq!(loads, 3);
        // An immediate that an integer computation or a compare reads stays (sharc-wcet
        // bounds loops from such constants).
        let mut count = func(&[7]);
        count.insts[7] = MI::Comp(None, Comp::Comp(Reg::R(4), Reg::R(5)));
        assert!(pool(&mut count, "f.cpool").is_none());
        assert!(count.slots.is_empty());
        // Not with -Os.
        let mut small = func(&[7, 9, 7]);
        small.opt_size = true;
        assert!(pool(&mut small, "f.cpool").is_none());
        assert!(small.slots.is_empty());
    }

    // TRLC-LINKS: REQ-TC-053
    #[test]
    fn a_large_pool_is_addressed_from_its_word_32() {
        let vals: Vec<u32> = (100..150).collect();
        let mut mf = func(&vals);
        // Free I4 for the base.
        mf.insts.remove(3);
        let p = pool(&mut mf, "f.cpool").unwrap();
        assert_eq!(p.words.len(), 50);
        assert!(mf
            .insts
            .iter()
            .any(|m| matches!(m, MI::Li(Reg::I(4), Imm::Sym(s, 32)) if s == "f.cpool")));
        let offs: Vec<i32> = mf
            .insts
            .iter()
            .filter_map(|m| match m {
                MI::Ld(_, _, Addr::Off(Reg::I(4), o)) => Some(*o),
                _ => None,
            })
            .collect();
        assert_eq!(offs.len(), 50);
        assert!(offs.iter().all(|o| (-32..=31).contains(o)));
        assert_eq!((offs[0], offs[49]), (-32, 17));
    }

    // TRLC-LINKS: REQ-TC-053
    #[test]
    fn float_operand_only_accepts_multi_float_compute() {
        let mut mf = func(&[0x3F80_0000]);
        mf.insts[7] = MI::Multi(vec![
            MI::Comp(None, Comp::Op2(Op2::FMul, Reg::R(6), Reg::R(4), Reg::R(5))),
            MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(8), Reg::R(8), Reg::R(9))),
        ]);
        let live = crate::peep_proven::liveness(&mf.insts);
        assert!(float_operand_only(&mf, &live, 6));
    }
}
