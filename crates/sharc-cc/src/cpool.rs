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
//! broadcast (crate::mir::BDCST1). Interrupt handlers never get a pool or extra registers.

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

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// [`drop_repeated_immediates`] along the control flow (`SHARC_CC_IMM_FLOW`, on by default,
/// REQ-TC-1353; `0` gives the straight-line version): an `Rn = k`
/// goes when `Rn` holds `k` on every path to it, joins and loop back edges included (a
/// forward must-analysis over crate::regalloc::cfg, as GCC's post-reload CSE does over
/// extended blocks). The straight-line version forgets everything at a label, so a constant
/// rematerialised on both sides of a branch inside a loop, or at the top of a loop that sets
/// it before its back edge and never changes it, was loaded again. SIMD code, and code whose
/// mode is not known along every path, forgets every register as before. Returns how many it
/// removed.
pub fn drop_repeated_immediates_flow(mf: &mut MFunc) -> usize {
    let g = crate::regalloc::cfg(mf);
    if g.blocks.is_empty() {
        return 0;
    }
    let sisd = sisd_flags(mf);
    let held_in = held_at_block_starts(mf, &g, &sisd);
    let reuse = sir::clock::settings::switch_on("SHARC_CC_IMM_REUSE");
    let mut drop = vec![false; mf.insts.len()];
    let mut renames: Vec<(usize, Reg, Reg)> = Vec::new();
    for (b, &span) in g.blocks.iter().enumerate() {
        let held = held_in[b].clone().unwrap_or_default();
        let found = drops_in_block(mf, (held, &sisd, reuse), span);
        found.0.iter().for_each(|k| drop[*k] = true);
        renames.extend(found.1);
    }
    for (j, r, q) in renames {
        mf.insts[j].map_regs(&mut |x, def| if !def && x == r { q } else { x });
    }
    remove_marked(mf, &drop)
}

// TRLC-LINKS: REQ-TC-1350
/// Per instruction of `mf`: whether it runs in SISD mode on every path to it and is no mode
/// toggle (crate::simd::simd_states).
fn sisd_flags(mf: &MFunc) -> Vec<bool> {
    let (at, _) = crate::simd::simd_states(mf);
    (0..mf.insts.len())
        .map(|k| at[k] == Some(false) && !matches!(mf.insts[k], MI::SimdOn(..) | MI::SimdOff(_)))
        .collect()
}

// TRLC-LINKS: REQ-TC-1350
/// The immediate loads of the block `(s, e)` that [`drop_repeated_immediates_flow`] removes,
/// given what is `held` at its start, and with `reuse` the readers that read another holder
/// instead: `(instruction, from, to)`.
type BlockDrops = (Vec<usize>, Vec<(usize, Reg, Reg)>);
fn drops_in_block(
    mf: &MFunc,
    (mut held, sisd, reuse): (BTreeMap<Reg, u32>, &[bool], bool),
    (s, e): (usize, usize),
) -> BlockDrops {
    let mut out: BlockDrops = (Vec::new(), Vec::new());
    for k in s..e {
        if sisd[k] && holds_already(&held, &mf.insts[k]) {
            out.0.push(k);
            continue;
        }
        let holder = reuse
            .then(|| reuse_holder(mf, (&held, sisd), (k, e)))
            .flatten();
        let Some((r, q, users)) = holder else {
            step_held(&mut held, &mf.insts[k], sisd[k]);
            continue;
        };
        out.0.push(k);
        held.remove(&r);
        out.1.extend(users.into_iter().map(|j| (j, r, q)));
    }
    out
}

// TRLC-LINKS: REQ-TC-1350
/// Removes the instructions of `mf` marked in `drop`; returns how many.
fn remove_marked(mf: &mut MFunc, drop: &[bool]) -> usize {
    let before = mf.insts.len();
    let mut k = 0;
    mf.insts.retain(|_| {
        k += 1;
        !drop[k - 1]
    });
    before - mf.insts.len()
}

// TRLC-LINKS: REQ-TC-1350
/// With `SHARC_CC_IMM_REUSE=1`, for an `Rr = k` at `k` whose value another data register `Rq`
/// holds (`held`): `(Rr, Rq, users)` when every reader of this `Rr` can read `Rq` instead,
/// so the load goes. The readers must lie before a write of `Rr` in the same block (`end`
/// exclusive), in plain SISD instructions that do not write `Rr` or `Rq` before that; a
/// multifunction instruction reads `Rq` only from `Rr`'s operand group (PGR 9-6). Ending at
/// a write of `Rr` in the block leaves what the later blocks know unchanged.
fn reuse_holder(
    mf: &MFunc,
    (held, sisd): (&BTreeMap<Reg, u32>, &[bool]),
    (k, end): (usize, usize),
) -> Option<(Reg, Reg, Vec<usize>)> {
    let MI::Li(r @ Reg::R(_), Imm::Num(v)) = mf.insts[k] else {
        return None;
    };
    let q = sisd[k]
        .then(|| held.iter().find(|(x, y)| **y == v && **x != r))
        .flatten()
        .map(|(x, _)| *x)?;
    let mut users = Vec::new();
    for (j, (mi, &plain_mode)) in mf.insts.iter().zip(sisd).enumerate().take(end).skip(k + 1) {
        match reuse_step(mi, plain_mode, (r, q)) {
            Reuse::Abort => return None,
            Reuse::Pass => {}
            Reuse::Read => users.push(j),
            Reuse::Ends => return (!users.is_empty()).then_some((r, q, users)),
        }
    }
    None
}

/// What one instruction after a reusable `Rr = k` means to [`reuse_holder`].
enum Reuse {
    /// The readers cannot all move to the holder.
    Abort,
    /// It neither reads nor writes `Rr`.
    Pass,
    /// It reads `Rr` and can read the holder instead.
    Read,
    /// It writes `Rr` without reading it: the readers end before it.
    Ends,
}

// TRLC-LINKS: REQ-TC-1350
/// [`Reuse`] of `mi` (in SISD mode on every path when `plain_mode`) for moving the readers of
/// `r` to its holder `q`.
fn reuse_step(mi: &MI, plain_mode: bool, (r, q): (Reg, Reg)) -> Reuse {
    if !plain_mode || reuse_blocked(mi, (r, q)) {
        return Reuse::Abort;
    }
    let (d, u) = mi.defs_uses();
    match (u.contains(&r), d.contains(&r)) {
        (true, _) => Reuse::Read,
        (false, true) => Reuse::Ends,
        _ if matches!(mi, MI::Jump(..)) => Reuse::Abort,
        _ => Reuse::Pass,
    }
}

// TRLC-LINKS: REQ-TC-1350
/// Whether `mi` keeps the readers of `r` from moving to its holder `q`: it is not plain, is a
/// label, writes `q`, reads and writes `r`, or is a multifunction instruction that reads `r`
/// with `q` in another operand group.
fn reuse_blocked(mi: &MI, (r, q): (Reg, Reg)) -> bool {
    if !flow_plain(mi) || matches!(mi, MI::Label(_)) {
        return true;
    }
    let (d, u) = mi.defs_uses();
    if !u.contains(&r) {
        return d.contains(&q);
    }
    let other_group = matches!((r, q), (Reg::R(a), Reg::R(b)) if a / 4 != b / 4);
    let split_multi = matches!(mi, MI::Multi(_)) && other_group;
    split_multi || d.contains(&q) || d.contains(&r)
}

// TRLC-LINKS: REQ-TC-1350
/// The data registers known to hold an immediate at the start of each block of `g` on every
/// path from the entry (`None`: not reached).
fn held_at_block_starts(
    mf: &MFunc,
    g: &crate::regalloc::Cfg,
    sisd: &[bool],
) -> Vec<Option<BTreeMap<Reg, u32>>> {
    let mut held_in: Vec<Option<BTreeMap<Reg, u32>>> = vec![None; g.blocks.len()];
    held_in[0] = Some(BTreeMap::new());
    let mut changed = true;
    while changed {
        changed = false;
        for (b, &(s, e)) in g.blocks.iter().enumerate() {
            let Some(mut held) = held_in[b].clone() else {
                continue;
            };
            let block = mf.insts[s..e].iter().zip(&sisd[s..e]);
            block.for_each(|(mi, &on)| step_held(&mut held, mi, on));
            let succs = g.succs[b].iter();
            changed |= succs.fold(false, |c, &t| meet_into(&mut held_in[t], &held) | c);
        }
    }
    held_in
}

// TRLC-LINKS: REQ-TC-1350
/// Meets `held` into what a block start knows (`slot`; `None`: nothing yet); whether that
/// changed.
fn meet_into(slot: &mut Option<BTreeMap<Reg, u32>>, held: &BTreeMap<Reg, u32>) -> bool {
    let next: BTreeMap<Reg, u32> = match slot {
        None => held.clone(),
        Some(prev) => prev
            .iter()
            .filter(|(r, v)| held.get(r) == Some(*v))
            .map(|(r, v)| (*r, *v))
            .collect(),
    };
    let changed = slot.as_ref() != Some(&next);
    *slot = Some(next);
    changed
}

// TRLC-LINKS: REQ-TC-1350
/// What [`drop_repeated_immediates_flow`] knows after `mi` (known SISD when `sisd`): labels
/// and the DO instruction keep what is held (the control flow joins at block starts), and so
/// does a multifunction instruction of plain parts (it writes the registers it defines);
/// anything else not plain, and any SIMD code, forgets every register.
fn step_held(held: &mut BTreeMap<Reg, u32>, mi: &MI, sisd: bool) {
    if !sisd || !flow_plain(mi) {
        held.clear();
        return;
    }
    for d in mi.defs_uses().0 {
        held.remove(&d);
    }
    if let MI::Li(r @ Reg::R(_), Imm::Num(v)) = mi {
        held.insert(*r, *v);
    }
}

// TRLC-LINKS: REQ-TC-1350
/// Whether [`step_held`] can follow `mi` by its definitions alone.
fn flow_plain(mi: &MI) -> bool {
    if let MI::Multi(v) = mi {
        return v.iter().all(flow_plain);
    }
    // The next access still sees the old SYSCTL (PGR 4-109). Never elide
    // a load of an immediate separating that write from a memory access.
    if matches!(mi, MI::St(_, false, Addr::Abs(s, 0x30024)) if s.is_empty()) {
        return false;
    }
    // Vol only records the access order. The accompanying Ld/St already
    // describes all register writes; keep the access itself in place.
    matches!(
        mi,
        MI::Comp(..)
            | MI::Vol(_)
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
            | MI::Label(_)
            | MI::Do(..)
    )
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

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// Straight-line instructions in a run of volatile IOP writes and masked updates.
/// A SYSCTL write, control transfer or mode change ends the run.
fn iop_step(mi: &MI) -> bool {
    use crate::mir::{Comp, Op2, REGISTERS_END};
    match mi {
        MI::Multi(v) => matches!(v.as_slice(),
            [MI::Ld(Reg::R(_), false, Addr::Abs(s, a)) | MI::St(Reg::R(_), false, Addr::Abs(s, a)), MI::Vol(_)]
                if s.is_empty() && (*a as u32) < REGISTERS_END && flow_plain(mi)),
        MI::Li(Reg::R(_), Imm::Num(_))
        | MI::Loc(..)
        | MI::Comp(None, Comp::Op2(Op2::And | Op2::Or, ..)) => true,
        _ => false,
    }
}

/// A constant loaded for the next instruction alone.
struct Site {
    /// The index of the load, its register, and the next site with the same constant.
    at: usize,
    reg: Reg,
    again: Option<usize>,
}

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// The loads in `run` of constants that only the next instruction reads before a definite
/// overwrite in the run, in order.
fn constant_sites(run: &[MI]) -> Vec<Site> {
    let mut dead = std::collections::BTreeSet::new();
    let mut next = BTreeMap::new();
    let mut sites = Vec::new();
    for k in (1..run.len()).rev() {
        let (defs, uses) = run[k].defs_uses();
        let single = |r: &Reg| uses.contains(r) && (defs.contains(r) || dead.contains(r));
        match run[k - 1] {
            MI::Li(reg, Imm::Num(v)) if single(&reg) => sites.push(Site {
                at: k - 1,
                reg,
                again: next.insert(v, k - 1),
            }),
            _ => {}
        }
        dead.extend(defs);
        for r in uses {
            dead.remove(&r);
        }
    }
    sites.reverse();
    sites
}

/// The constants in the scratch registers.
struct Holders {
    /// By the next site that reads them.
    held: BTreeMap<usize, Reg>,
    free: Vec<Reg>,
}

impl Holders {
    // TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
    /// A register for a constant read again at site `j`. When full, discard the most distant
    /// one.
    fn take(&mut self, j: usize) -> Option<Reg> {
        self.free.pop().or_else(|| {
            self.held
                .last_entry()
                .filter(|entry| *entry.key() > j)
                .map(|entry| entry.remove())
        })
    }
}

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// Give repeated masks and store data their own unused caller-saved registers.
/// Only redirect a single reader followed by a definite overwrite in this run:
/// every register live on exit keeps its value. Never change a memory operation,
/// its order marker, or the computation that sets flags.
fn cache_iop_run(run: &mut [MI], scratch: &[Reg], drop: &mut [bool]) {
    let mut regs = Holders {
        held: BTreeMap::new(),
        free: scratch.to_vec(),
    };
    for Site { at, reg, again } in constant_sites(run) {
        let holder = regs.held.remove(&at);
        drop[at] = holder.is_some();
        let Some(q) = holder.or_else(|| regs.take(again?)) else {
            continue;
        };
        if !drop[at] {
            run[at].map_regs(&mut |_, _| q);
        }
        run[at + 1].map_regs(&mut |x, def| if !def && x == reg { q } else { x });
        if let Some(j) = again {
            regs.held.insert(j, q);
        } else {
            regs.free.push(q);
        }
    }
}

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
fn cache_iop_constants(mf: &mut MFunc) {
    let touched: std::collections::BTreeSet<Reg> = mf
        .insts
        .iter()
        .map(MI::defs_uses)
        .flat_map(|(d, u)| d.into_iter().chain(u))
        .collect();
    let mut scratch = crate::regalloc::order(crate::mir::Class::R);
    scratch.retain(|r| crate::regalloc::caller_saved(*r) && !touched.contains(r));
    if scratch.is_empty() {
        return;
    }
    let mut drop = vec![false; mf.insts.len()];
    for run in iop_runs(mf) {
        cache_iop_run(&mut mf.insts[run.clone()], &scratch, &mut drop[run]);
    }
    remove_marked(mf, &drop);
}

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// The runs of at least four IOP steps in SISD mode with a memory access among them.
fn iop_runs(mf: &MFunc) -> Vec<std::ops::Range<usize>> {
    let sisd = sisd_flags(mf);
    let steps = (0..mf.insts.len()).filter(|&k| !(sisd[k] && iop_step(&mf.insts[k])));
    let mut runs = Vec::new();
    let mut start = 0;
    for end in steps.chain([mf.insts.len()]) {
        runs.push(start..end);
        start = end + 1;
    }
    let accesses = |run: &std::ops::Range<usize>| {
        run.len() >= 4
            && mf.insts[run.clone()]
                .iter()
                .any(|m| matches!(m, MI::Multi(_)))
    };
    runs.retain(accesses);
    runs
}

// TRLC-LINKS: REQ-TC-053
/// Drops immediate loads of `mf` that repeat an earlier one (`SHARC_CC_DROP_IMM=0`: none).
fn drop_repeated(mf: &mut MFunc, handler: bool) {
    let off = std::env::var("SHARC_CC_DROP_IMM").is_ok_and(|v| v == "0");
    match sir::clock::settings::switch_on("SHARC_CC_IMM_FLOW") {
        _ if off => {}
        true => drop_repeated_flow(mf, handler),
        false if handler => {}
        false => {
            drop_repeated_immediates(mf);
        }
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1350, REQ-TC-1353
/// [`drop_repeated`] over the whole control flow.
fn drop_repeated_flow(mf: &mut MFunc, handler: bool) {
    // Handlers save exactly the registers used before this pass. They
    // may omit redundant loads, but cannot take another scratch register.
    let size_iop = mf.opt_size && accesses_iop(&mf.insts);
    if size_iop || !handler {
        drop_repeated_immediates_flow(mf);
    }
    if size_iop && !handler {
        cache_iop_constants(mf);
    }
}

// TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
/// Whether `code` has a volatile access to a memory-mapped register.
fn accesses_iop(code: &[MI]) -> bool {
    code.iter()
        .any(|m| matches!(m, MI::Multi(_)) && iop_step(m))
}

// TRLC-LINKS: REQ-TC-053
/// Moves the loop immediates of `mf` into a pool named `sym`; None if there are none or no
/// index register is free.
pub fn pool(mf: &mut MFunc, sym: &str) -> Option<Pool> {
    let handler = mf.interrupt || mf.fast_interrupt;
    drop_repeated(mf, handler);
    if handler {
        return None;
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
/// loads per call, at sites whose immediate only float computations read.
fn frame_candidates(mf: &MFunc, cands: &[(usize, u32)]) -> Vec<(usize, u32)> {
    let freq = crate::regalloc::frequencies(mf);
    let live = crate::peep_proven::liveness(&mf.insts);
    // A register overwritten before its first use also passes float_operand_only.
    // Keep a dead immediate out of both the load estimate and the frame.
    let select = |allow_count_regs: bool| {
        let eligible = |k: usize| {
            matches!(mf.insts[k], MI::Li(Reg::R(n), _) if live[k] & (1 << n) != 0)
                && (allow_count_regs || !site_uses_loop_count(mf, k))
        };
        let mut loads: BTreeMap<u32, u64> = BTreeMap::new();
        for &(k, v) in cands {
            if eligible(k) {
                *loads.entry(v).or_default() += freq[k];
            }
        }
        cands
            .iter()
            .copied()
            .filter(|&(k, v)| {
                eligible(k) && loads[&v] >= MIN_FRAME_LOADS && float_operand_only(mf, &live, k)
            })
            .collect::<Vec<_>>()
    };
    // Avoid adding frame traffic to an existing pool. Rescue a large pool
    // lost to unrelated loop counters only when the ordinary selection
    // is too small. float_operand_only still rejects any actual count.
    let normal = select(false);
    if normal.len() < MIN_SITES && cands.len() >= 2 * MIN_SITES {
        let full = select(true);
        if full
            .iter()
            .map(|&(_, v)| v)
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            >= 2 * MIN_SITES
        {
            return full;
        }
    }
    normal
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-110
fn site_uses_loop_count(mf: &MFunc, k: usize) -> bool {
    matches!(mf.insts[k], MI::Li(r, _) if loop_count(mf, r))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2};

    fn write(r: Reg, addr: u32, order: u32) -> MI {
        MI::Multi(vec![
            MI::St(r, false, crate::mir::register(addr)),
            MI::Vol(order),
        ])
    }

    // TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
    #[test]
    fn size_reuses_iop_data_and_masks_without_merging_accesses() {
        let (x, y) = (Reg::R(0), Reg::R(1));
        let li = |r, v| MI::Li(r, Imm::Num(v));
        let load = |n| {
            MI::Multi(vec![
                MI::Ld(x, false, crate::mir::register(0x410)),
                MI::Vol(n),
            ])
        };
        let op = |op, r| MI::Comp(None, Comp::Op2(op, x, x, r));
        let mut mf = MFunc {
            opt_size: true,
            ..Default::default()
        };
        for n in [0, 3, 6] {
            mf.insts.extend([
                li(x, 42),
                write(x, 0x410, n),
                load(n + 1),
                li(y, !7),
                op(Op2::And, y),
                li(y, n + 1),
                op(Op2::Or, y),
                write(x, 0x410, n + 2),
            ]);
        }
        mf.insts.push(MI::Ret);
        let mut speed = mf.clone();
        speed.opt_size = false;
        pool(&mut speed, "speed");
        assert_eq!(speed.insts, mf.insts);
        pool(&mut mf, "size");
        let MI::Li(data, _) = mf.insts[0] else {
            panic!()
        };
        let MI::Li(mask, _) = mf.insts[3] else {
            panic!()
        };
        assert_ne!(data, mask);
        let mut expected = vec![li(data, 42), write(data, 0x410, 0), load(1), li(mask, !7)];
        for n in [0, 3, 6] {
            if n != 0 {
                expected.extend([write(data, 0x410, n), load(n + 1)]);
            }
            expected.extend([
                op(Op2::And, mask),
                li(y, n + 1),
                op(Op2::Or, y),
                write(x, 0x410, n + 2),
            ]);
        }
        expected.push(MI::Ret);
        assert_eq!(mf.insts, expected);
    }

    // TRLC-LINKS: REQ-TC-1350, REQ-TC-1353
    #[test]
    fn size_handler_drops_only_reloads_and_respects_sysctl_and_simd() {
        let x = Reg::R(0);
        let li = || MI::Li(x, Imm::Num(0));
        let mut mf = MFunc {
            opt_size: true,
            interrupt: true,
            insts: vec![
                li(),
                write(x, 0x400, 0),
                li(),
                write(x, 0x30024, 1),
                li(),
                write(x, 0x401, 2),
                MI::SimdOn(Vec::new(), 0),
                li(),
                write(x, 0x402, 3),
                li(),
                write(x, 0x403, 4),
                MI::SimdOff(0),
                MI::Ret,
            ],
            ..Default::default()
        };
        let mut expected = mf.insts.clone();
        expected.remove(2);
        assert!(pool(&mut mf, "handler").is_none());
        assert_eq!(mf.insts, expected);
    }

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

    /// Along the control flow, `R4 = 7` goes when every path brings 7 in R4: through a
    /// multifunction instruction, after a join whose sides both load it, and at a loop's top
    /// when nothing in the loop changes R4. It stays where one path lacks it (the loop back
    /// edge after a write of R4) and after a call.
    // TRLC-LINKS: REQ-TC-1350
    #[test]
    fn repeated_immediates_are_dropped_along_the_control_flow() {
        let li = || MI::Li(Reg::R(4), Imm::Num(7));
        let fadd = MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(9), Reg::R(9), Reg::R(8)));
        let insts = vec![
            li(),
            MI::Multi(vec![fmul(), fadd]),
            li(), // dropped: a multifunction instruction that leaves R4
            MI::Jump(Some(Cc::Eq), 2, false),
            fmul(),
            MI::Label(2),
            li(), // dropped: both ways into label 2 hold 7
            MI::Label(3),
            li(), // dropped: the loop keeps 7 in R4
            fmul(),
            MI::Jump(Some(Cc::Ne), 3, false),
            MI::Label(4),
            li(), // stays: the back edge below writes R4 first
            MI::Mov(None, Reg::R(4), Reg::R(5)),
            MI::Jump(Some(Cc::Ne), 4, false),
            MI::Call("g".into()),
            li(), // stays: the call may change it
            MI::Ret,
        ];
        let mut mf = MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        };
        let mut plain = mf.clone();
        assert_eq!(drop_repeated_immediates(&mut plain), 0);
        assert_eq!(drop_repeated_immediates_flow(&mut mf), 3);
        let left = mf.insts.iter().filter(|m| **m == li()).count();
        assert_eq!(left, 3);
    }

    /// With `SHARC_CC_IMM_REUSE=1`, `R8 = 7` goes while R4 holds 7 and its reader reads R4;
    /// `R12 = 7` stays when a multifunction instruction reads it (R4 is in another operand
    /// group), and `R9 = 7` stays when its register is not written again in the block.
    // TRLC-LINKS: REQ-TC-1350
    #[test]
    fn a_held_immediate_is_read_from_its_holder() {
        let fadd = |d: u8, a: u8, b: u8| {
            MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
        };
        let insts = vec![
            MI::Li(Reg::R(4), Imm::Num(7)),
            fmul(),
            MI::Li(Reg::R(8), Imm::Num(7)),
            fadd(9, 9, 8),
            MI::Li(Reg::R(8), Imm::Num(3)),
            MI::Li(Reg::R(12), Imm::Num(7)),
            MI::Multi(vec![fmul(), fadd(13, 13, 12)]),
            MI::Li(Reg::R(12), Imm::Num(3)),
            MI::Li(Reg::R(9), Imm::Num(7)),
            fadd(10, 10, 9),
            MI::Ret,
        ];
        let mf = MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        };
        let mut off = mf.clone();
        assert_eq!(drop_repeated_immediates_flow(&mut off), 0);
        let mut on = mf.clone();
        let n = sir::clock::settings::with("SHARC_CC_IMM_REUSE", "1", || {
            drop_repeated_immediates_flow(&mut on)
        });
        assert_eq!(n, 1);
        assert_eq!(on.insts[2], fadd(9, 9, 4));
        assert!(on.insts.contains(&MI::Li(Reg::R(12), Imm::Num(7))));
        assert!(on.insts.contains(&MI::Li(Reg::R(9), Imm::Num(7))));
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
        let mut dead = func(&[7]);
        dead.insts[7] = MI::Li(Reg::R(4), Imm::Num(0));
        assert!(pool(&mut dead, "f.cpool").is_none());
        assert!(dead.slots.is_empty());
        // A later definition of R4 feeds a loop count. The hot float
        // constants can use the frame, but the trip count must stay visible.
        let mut shared = func(&[1, 2, 3, 4, 5, 6, 7, 8]);
        let at = shared.insts.len() - 3;
        shared.insts.splice(
            at..=at,
            [
                MI::Li(Reg::R(4), Imm::Num(17)),
                MI::Do(Reg::R(4), 2),
                MI::Nop,
                MI::LoopEnd(2),
            ],
        );
        assert!(pool(&mut shared, "f.cpool").is_none());
        assert_eq!(shared.slots.len(), 8);
        assert!(shared.insts.contains(&MI::Li(Reg::R(4), Imm::Num(17))));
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
