// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Constant streams (research DESIGN (a) SF-4, the PM constant stream): the float immediates
//! of a DO loop's spine are read from a compiler-made table, one word per use point in the
//! order the loop reads them, through an index register that steps by one with every read
//! (post-modify, PGR 6-20). A post-modify read is a move that packs beside a computation, and
//! a DM and a PM post-modify read share one instruction (type 1, PGR 9-5): with the table in
//! `.pmdata` (a block of its own, ADR-TC-PMDATA-BLOCK) the constants leave the DM bus, which
//! the memory-bound loops of the Faust kernels (trk) are short of. [`Mode::Split`] puts every
//! other use point into a DM table instead, so two constants share an instruction even where
//! the loop has no other post-modify DM access.
//!
//! The *spine* of a loop is its blocks that every iteration runs exactly once: blocks of an
//! innermost DO loop that every path from the loop's first block to its last one passes. Its
//! use points are numbered in the order of execution, so the stream position at every spine
//! point is the same on all paths. The last read of an iteration steps back to the table's
//! start (a modify register set to `1 - n` before the loop, or the constant modify registers
//! for tables of one or two words), so the pointer is linear (L = 0, as at every call) and
//! the loop may call functions (the registers are then callee-saved ones, which the frame
//! saves). Leaving the loop early leaves the pointer anywhere; every entry sets it again.
//!
//! The tables are constants. A function may run in an interrupt while another call of it waits, so
//! nothing of one call may be kept in them.
//!
//! Only immediates that float computations alone read are taken (cpool's rule): loop counts,
//! bounds and address arithmetic stay immediates for the WCET analysis. Integer immediates and
//! the loop immediates of other blocks remain crate::cpool's. Which [`Mode`], if any, is
//! decided by the cost of the finished function (crate::lib `finish_streams`).

use crate::mir::{Addr, Imm, MFunc, Reg, MI};
use crate::regalloc::Cfg;
use std::collections::{BTreeMap, BTreeSet};

/// Fewest use points of one loop worth a stream (its set-up costs one or two instructions per
/// loop entry and an index register).
pub const MIN_USES: usize = 4;

/// Where the use points of a loop go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// All into one `.pmdata` table.
    Pm,
    /// Alternately into a DM and a `.pmdata` table (DM first).
    Split,
}

thread_local! {
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-462
/// Runs `f` with constant streams forced on or off (tests: the environment is shared by
/// threads).
pub fn with_streams<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-462
/// Whether constant streams are tried: on the ADSP-2146x (like slot filling, which pairs
/// their reads); `SHARC_CC_CSTREAM=0` turns them off, `=1` on for SHARC+ too; [`with_streams`]
/// overrides both.
pub fn enabled() -> bool {
    if let Some(on) = FORCE.with(std::cell::Cell::get) {
        return on;
    }
    match std::env::var("SHARC_CC_CSTREAM").ok().as_deref() {
        Some("0") => false,
        Some("1") => true,
        _ => !crate::target::cpu().has_dp(),
    }
}

// TRLC-LINKS: REQ-TC-462
/// The modes tried (`SHARC_CC_CSTREAM_MODE=pm|split`: only that one, for measurements).
pub fn modes() -> Vec<Mode> {
    match std::env::var("SHARC_CC_CSTREAM_MODE").ok().as_deref() {
        Some("pm") => vec![Mode::Pm],
        Some("split") => vec![Mode::Split],
        _ => vec![Mode::Pm, Mode::Split],
    }
}

/// A table made for a stream: its symbol, space and words (one per use point, in order).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub sym: String,
    pub pm: bool,
    pub words: Vec<u32>,
}

/// A stream's registers: the index register and the modify register for the step back
/// (unused for tables of at most two words).
#[derive(Clone, Copy, Debug)]
struct Regs {
    index: Reg,
    back: Reg,
}

/// A use point: the index of an instruction that loads a float immediate, and that immediate.
type Use = (usize, u32);

/// An innermost DO loop: the index of its `Do`, and its use points in execution order.
struct Loop {
    at: usize,
    uses: Vec<Use>,
}

// TRLC-LINKS: REQ-TC-462
/// Whether `mf` has a loop whose spine has at least [`MIN_USES`] float immediates, and the
/// function may get streams (no assembly, not an interrupt handler).
pub fn applicable(mf: &MFunc) -> bool {
    eligible(mf) && !loops(mf).is_empty()
}

// TRLC-LINKS: REQ-TC-462
/// The function may get streams: no assembly (it may use any register), not an interrupt
/// handler (whose registers are all saved by hand).
pub(crate) fn eligible(mf: &MFunc) -> bool {
    let asm = mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Raw(_) | MI::Asm(_)));
    !(mf.interrupt || mf.fast_interrupt || asm)
}

// TRLC-LINKS: REQ-TC-462
/// Rewrites the spine immediates of the loops of `mf` into stream reads (`mode`), adds the
/// set-up before each loop's DO and the registers to `used` (the frame saves the
/// callee-saved ones); returns the tables, empty when no loop qualifies or registers are
/// short.
pub fn apply(mf: &mut MFunc, mode: Mode, used: &mut BTreeSet<Reg>) -> Vec<Table> {
    if !eligible(mf) {
        return Vec::new();
    }
    let lps = loops(mf);
    let calls = lps.iter().any(|l| loop_calls(mf, l.at));
    let Some(regs) = choose_regs(mf, mode, calls) else {
        return Vec::new();
    };
    let mut tables = Vec::new();
    // From the last loop up, so the indices of the earlier ones stay valid.
    for (n, lp) in lps.iter().enumerate().rev() {
        let (split, pairs) = split_uses(mf, &lp.uses, mode);
        if split.iter().map(|s| s.1.len()).sum::<usize>() < MIN_USES {
            continue;
        }
        let mut setup = Vec::new();
        for (pm, uses) in split {
            let r = regs[usize::from(pm)].expect("chosen for the mode");
            let sym = format!("{}.cs{}{}", mf.name, n, if pm { "p" } else { "d" });
            let side = Side {
                uses: &uses,
                pm,
                sym: &sym,
            };
            setup.extend(rewrite(mf, side, r));
            tables.push(Table {
                sym: sym.clone(),
                pm,
                words: uses.iter().map(|u| u.1).collect(),
            });
            mf.data_syms.insert(sym, pm);
        }
        join_pairs(mf, &pairs);
        mf.insts.splice(lp.at..lp.at, setup);
    }
    for r in regs.iter().flatten() {
        used.extend([r.index, r.back]);
    }
    tables.sort_by(|a, b| a.sym.cmp(&b.sym));
    tables
}

/// The use points of the tables of one loop, (`.pmdata`, use points in order) each.
type Sides = Vec<(bool, Vec<Use>)>;

// TRLC-LINKS: REQ-TC-462
/// The use points of each table and the pairs of instructions (DM read, PM read) to join.
/// [`Mode::Pm`]: all on PM. [`Mode::Split`]: the first of each [`pairs`] on DM, everything else
/// on PM.
fn split_uses(mf: &MFunc, uses: &[Use], mode: Mode) -> (Sides, Vec<(usize, usize)>) {
    match mode {
        Mode::Pm => (vec![(true, uses.to_vec())], Vec::new()),
        Mode::Split => {
            let pairs = pairs(mf, uses);
            let first: BTreeSet<usize> = pairs.iter().map(|p| p.0).collect();
            let side = |pm: bool| -> Vec<Use> {
                uses.iter()
                    .filter(|u| first.contains(&u.0) != pm)
                    .copied()
                    .collect()
            };
            (vec![(false, side(false)), (true, side(true))], pairs)
        }
    }
}

// TRLC-LINKS: REQ-TC-462
/// Consecutive use points (i, j) of one block whose second read may move up to the first:
/// its register differs from the first's and no instruction between them reads or writes
/// it. Taken greedily in order.
fn pairs(mf: &MFunc, uses: &[Use]) -> Vec<(usize, usize)> {
    let reg = |k: usize| match &mf.insts[k] {
        MI::Li(d, _) => Some(*d),
        _ => None,
    };
    let movable = |i: usize, j: usize| -> bool {
        let Some(d) = reg(j) else { return false };
        reg(i) != Some(d)
            && mf.insts[i + 1..j].iter().all(|m| {
                let (w, r) = m.defs_uses();
                let boundary = matches!(m, MI::Label(_) | MI::Jump(..) | MI::LoopEnd(_));
                !boundary && !w.contains(&d) && !r.contains(&d)
            })
    };
    let mut out = Vec::new();
    let mut k = 0;
    while k + 1 < uses.len() {
        let (i, j) = (uses[k].0, uses[k + 1].0);
        if movable(i, j) {
            out.push((i, j));
            k += 2;
        } else {
            k += 1;
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-462
/// Moves the second read of each pair into one instruction with the first (type 1 without a
/// computation, which packing may still join with one).
fn join_pairs(mf: &mut MFunc, pairs: &[(usize, usize)]) {
    for (i, j) in pairs.iter().rev() {
        let second = mf.insts.remove(*j);
        let first = std::mem::replace(&mut mf.insts[*i], MI::Nop);
        mf.insts[*i] = MI::Multi(vec![first, second]);
    }
}

/// One table's use points, space and symbol.
#[derive(Clone, Copy)]
struct Side<'a> {
    uses: &'a [Use],
    pm: bool,
    sym: &'a str,
}

// TRLC-LINKS: REQ-TC-462
/// Turns the use points of `side` into reads through `r` (the last one steps back to the
/// start); returns the set-up: the index register at the table, the step-back modify
/// register when the constant ones (-1, 0, 1) do not fit.
fn rewrite(mf: &mut MFunc, side: Side, r: Regs) -> Vec<MI> {
    let n = side.uses.len();
    let back = 1 - n as i32;
    for (k, (at, _)) in side.uses.iter().enumerate() {
        let MI::Li(d, _) = mf.insts[*at] else {
            unreachable!("use points are immediates")
        };
        mf.insts[*at] = MI::Ld(d, side.pm, read_addr(r, k + 1 == n, back));
    }
    let mut setup = vec![MI::Li(r.index, Imm::Sym(side.sym.to_string(), 0))];
    if !(-1..=1).contains(&back) {
        setup.push(MI::Li(r.back, Imm::Num(back as u32)));
    }
    setup
}

// TRLC-LINKS: REQ-TC-462
/// The address of a stream read through `r`: post-modify +1, or by `back` for the `last`
/// read of an iteration (through the step-back register unless a constant one fits).
fn read_addr(r: Regs, last: bool, back: i32) -> Addr {
    match (last, (-1..=1).contains(&back)) {
        (false, _) => Addr::PostImm(r.index, 1),
        (true, true) => Addr::PostImm(r.index, back),
        (true, false) => Addr::Post(r.index, r.back),
    }
}

// TRLC-LINKS: REQ-TC-462
/// The registers for the streams of `mode`, by space (`[DM, PM]`), none unless all are free:
/// registers no instruction of `mf` names (an index register of the space's DAG and a modify
/// register of it), callee-saved ones when a loop calls. I1 is never a DM stream's (with
/// BDCST1 a load through it broadcasts, crate::mir::BDCST1).
fn choose_regs(mf: &MFunc, mode: Mode, calls: bool) -> Option<[Option<Regs>; 2]> {
    let named = named_regs(mf);
    let free = |cands: &[Reg]| -> Option<Reg> {
        cands
            .iter()
            .copied()
            .find(|r| !(named.contains(r) || calls && crate::regalloc::caller_saved(*r)))
    };
    let pick = |is: &[u8], ms: &[u8]| -> Option<Regs> {
        Some(Regs {
            index: free(&is.iter().map(|n| Reg::I(*n)).collect::<Vec<_>>())?,
            back: free(&ms.iter().map(|n| Reg::M(*n)).collect::<Vec<_>>())?,
        })
    };
    let pm = pick(&[12, 13, 8, 9, 10, 11, 14, 15], &[12, 8, 9, 10, 11])?;
    let dm = match mode {
        Mode::Pm => None,
        Mode::Split => Some(pick(&[4, 0, 2, 3, 5], &[4, 0, 1, 2, 3])?),
    };
    Some([dm, Some(pm)])
}

// TRLC-LINKS: REQ-TC-462
/// Every register an instruction of `mf` reads or writes.
pub(crate) fn named_regs(mf: &MFunc) -> BTreeSet<Reg> {
    mf.insts
        .iter()
        .flat_map(|m| {
            let (d, u) = m.defs_uses();
            d.into_iter().chain(u)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-462
/// Whether the DO loop at `at` calls a function (between its DO and its end).
pub(crate) fn loop_calls(mf: &MFunc, at: usize) -> bool {
    let end = loop_end(mf, at);
    mf.insts[at..end].iter().any(crate::peep::is_call)
}

// TRLC-LINKS: REQ-TC-462
/// The index of the `LoopEnd` of the DO loop at `at` (the end of the function if missing).
pub(crate) fn loop_end(mf: &MFunc, at: usize) -> usize {
    let MI::Do(_, l) = mf.insts[at] else {
        return mf.insts.len();
    };
    mf.insts
        .iter()
        .position(|m| matches!(m, MI::LoopEnd(x) if *x == l))
        .unwrap_or(mf.insts.len())
}

// TRLC-LINKS: REQ-TC-462
/// The innermost DO loops of `mf` with at least [`MIN_USES`] use points on their spine, in
/// instruction order.
fn loops(mf: &MFunc) -> Vec<Loop> {
    let g = crate::regalloc::cfg(mf);
    let nat = crate::regalloc::natural_loops(&g);
    let imms: BTreeMap<usize, u32> = float_immediates(mf).into_iter().collect();
    (0..mf.insts.len())
        .filter(|k| matches!(mf.insts[*k], MI::Do(..)))
        .filter_map(|at| {
            let spine = loop_spine(mf, (&g, &nat), at)?;
            let uses: Vec<Use> = spine
                .iter()
                .flat_map(|b| g.blocks[*b].0..g.blocks[*b].1)
                .filter(|k| !in_simd(mf, *k))
                .filter_map(|k| Some((k, *imms.get(&k)?)))
                .collect();
            (uses.len() >= MIN_USES).then_some(Loop { at, uses })
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-462
/// The spine of the DO loop at `at` if it is an innermost loop of `g` (natural loops `nat`).
pub(crate) fn loop_spine(
    mf: &MFunc,
    (g, nat): (&Cfg, &[(usize, BTreeSet<usize>)]),
    at: usize,
) -> Option<Vec<usize>> {
    loop_body(mf, (g, nat), at)?.spine()
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-463
/// The blocks of the DO loop at `at` if it is an innermost loop of `g` (natural loops `nat`).
pub(crate) fn loop_body<'n>(
    mf: &MFunc,
    (g, nat): (&'n Cfg, &'n [(usize, BTreeSet<usize>)]),
    at: usize,
) -> Option<Body<'n>> {
    let head = g.blocks.iter().position(|(s, _)| *s == at + 1)?;
    let (_, blocks) = nat.iter().find(|(h, _)| *h == head)?;
    if nat.iter().any(|(h, _)| *h != head && blocks.contains(h)) {
        return None;
    }
    let end = loop_end(mf, at);
    let latch = g.blocks.iter().position(|(s, e)| (*s..*e).contains(&end))?;
    Some(Body {
        g,
        head,
        latch,
        blocks,
    })
}

// TRLC-LINKS: REQ-TC-462
/// Whether instruction `k` of `mf` lies in a SIMD region.
pub(crate) fn in_simd(mf: &MFunc, k: usize) -> bool {
    let last = mf.insts[..k]
        .iter()
        .rev()
        .find(|m| matches!(m, MI::SimdOn(..) | MI::SimdOff(_)));
    matches!(last, Some(MI::SimdOn(..)))
}

// TRLC-LINKS: REQ-TC-462
/// The float immediates of `mf` in loops outside SIMD regions (crate::cpool's candidates
/// that only float computations read).
fn float_immediates(mf: &MFunc) -> Vec<(usize, u32)> {
    let live = crate::peep_proven::liveness(&mf.insts);
    crate::cpool::candidates(mf)
        .into_iter()
        .filter(|(k, _)| crate::cpool::float_operand_only(mf, &live, *k))
        .collect()
}

/// A loop's blocks: the graph, the first block, the last one (holding its end) and all.
pub(crate) struct Body<'a> {
    pub g: &'a Cfg,
    pub head: usize,
    pub latch: usize,
    pub blocks: &'a BTreeSet<usize>,
}

impl Body<'_> {
    // TRLC-LINKS: REQ-TC-462
    /// The spine in execution order: the blocks every path from the first block to the last
    /// one passes. None when the body without its back edges is not acyclic.
    pub(crate) fn spine(&self) -> Option<Vec<usize>> {
        let order = self.forward_order()?;
        let (head, latch) = (self.head, self.latch);
        Some(
            order
                .into_iter()
                .filter(|b| *b == head || *b == latch || !self.reaches_without(*b))
                .collect(),
        )
    }

    // TRLC-LINKS: REQ-TC-462
    /// The successors of block `b` inside the body, back edges left out.
    pub(crate) fn inner(&self, b: usize) -> Vec<usize> {
        self.g.succs[b]
            .iter()
            .copied()
            .filter(|s| *s != self.head && self.blocks.contains(s))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-462
    /// Whether the last block is reached from the first without passing block `cut`.
    fn reaches_without(&self, cut: usize) -> bool {
        let mut seen = BTreeSet::from([self.head]);
        let mut work = vec![self.head];
        while let Some(b) = work.pop() {
            if b == self.latch {
                return true;
            }
            let next: Vec<usize> = self
                .inner(b)
                .into_iter()
                .filter(|s| *s != cut && seen.insert(*s))
                .collect();
            work.extend(next);
        }
        false
    }

    // TRLC-LINKS: REQ-TC-462
    /// A topological order of the body from its first block over [`Body::inner`] edges;
    /// None if those form a cycle.
    pub(crate) fn forward_order(&self) -> Option<Vec<usize>> {
        let mut indeg: BTreeMap<usize, usize> = self.blocks.iter().map(|b| (*b, 0)).collect();
        for s in self.blocks.iter().flat_map(|b| self.inner(*b)) {
            *indeg.get_mut(&s)? += 1;
        }
        let mut ready = vec![self.head];
        let mut out = Vec::new();
        while let Some(b) = ready.pop() {
            out.push(b);
            for s in self.inner(b) {
                let d = indeg.get_mut(&s)?;
                *d -= 1;
                ready.extend((*d == 0).then_some(s));
            }
        }
        (out.len() == self.blocks.len()).then_some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2};

    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    fn li(d: u8, v: u32) -> MI {
        MI::Li(Reg::R(d), Imm::Num(v))
    }

    /// Eight iterations of a DO loop whose body is `body`.
    fn do_loop(body: Vec<MI>) -> MFunc {
        let mut mf = MFunc {
            name: "f".into(),
            ..Default::default()
        };
        mf.insts.push(MI::Label(1));
        mf.insts.push(li(0, 8));
        mf.insts.push(MI::Do(Reg::R(0), 2));
        mf.insts.extend(body);
        mf.insts.push(MI::LoopEnd(2));
        mf.insts.push(MI::Label(2));
        mf.insts.push(MI::Ret);
        mf
    }

    /// Six constants added into R5, one of them in a side block.
    fn body_with_side_block() -> Vec<MI> {
        vec![
            li(1, 0x3f80_0000),
            fadd(5, 5, 1),
            li(2, 0x4000_0000),
            fadd(5, 5, 2),
            MI::Comp(None, Comp::FComp(Reg::R(5), Reg::R(6))),
            MI::Jump(Some(Cc::Lt), 3, false),
            li(3, 0x4040_0000),
            fadd(5, 5, 3),
            MI::Label(3),
            li(1, 0x4080_0000),
            fadd(5, 5, 1),
            li(2, 0x40a0_0000),
            fadd(5, 5, 2),
            li(3, 0x40c0_0000),
            fadd(5, 5, 3),
            // The constants' registers end here (cpool's float-only rule looks no further).
            fadd(1, 5, 5),
            fadd(2, 5, 5),
            fadd(3, 5, 5),
        ]
    }

    // TRLC-LINKS: REQ-TC-462
    #[test]
    fn spine_immediates_become_a_pm_stream() {
        let mut mf = do_loop(body_with_side_block());
        let mut used = BTreeSet::new();
        let t = apply(&mut mf, Mode::Pm, &mut used);
        // The side block's 3.0 stays an immediate.
        let words = vec![
            0x3f80_0000,
            0x4000_0000,
            0x4080_0000,
            0x40a0_0000,
            0x40c0_0000,
        ];
        assert_eq!(
            t,
            vec![Table {
                sym: "f.cs0p".into(),
                pm: true,
                words,
            }]
        );
        assert!(mf.insts.contains(&li(3, 0x4040_0000)));
        assert_eq!(mf.data_syms.get("f.cs0p"), Some(&true));
        assert!(used.contains(&Reg::I(12)));
    }

    // TRLC-LINKS: REQ-TC-462
    #[test]
    fn the_last_read_steps_back() {
        let mut mf = do_loop(body_with_side_block());
        apply(&mut mf, Mode::Pm, &mut BTreeSet::new());
        let reads: Vec<&Addr> = mf
            .insts
            .iter()
            .filter_map(|m| match m {
                MI::Ld(_, true, a) => Some(a),
                _ => None,
            })
            .collect();
        let step = Addr::PostImm(Reg::I(12), 1);
        let back = Addr::Post(Reg::I(12), Reg::M(12));
        let want: Vec<&Addr> = [&step; 4].into_iter().chain([&back]).collect();
        assert_eq!(reads, want);
        assert!(mf
            .insts
            .contains(&MI::Li(Reg::M(12), Imm::Num((-4i32) as u32))));
    }

    // TRLC-LINKS: REQ-TC-462
    #[test]
    fn split_mode_pairs_neighbouring_reads() {
        let mut mf = do_loop(body_with_side_block());
        let t = apply(&mut mf, Mode::Split, &mut BTreeSet::new());
        let words = |pm: bool| t.iter().find(|x| x.pm == pm).unwrap().words.clone();
        assert_eq!(words(false), vec![0x3f80_0000, 0x4080_0000]);
        assert_eq!(words(true), vec![0x4000_0000, 0x40a0_0000, 0x40c0_0000]);
        // The first pair is one instruction; the DM side's last read steps back by -1.
        let ld = |d: u8, pm: bool, a: Addr| MI::Ld(Reg::R(d), pm, a);
        assert!(mf.insts.contains(&MI::Multi(vec![
            ld(1, false, Addr::PostImm(Reg::I(4), 1)),
            ld(2, true, Addr::PostImm(Reg::I(12), 1)),
        ])));
        assert!(mf.insts.contains(&MI::Multi(vec![
            ld(1, false, Addr::PostImm(Reg::I(4), -1)),
            ld(2, true, Addr::PostImm(Reg::I(12), 1)),
        ])));
        assert!(mf
            .insts
            .contains(&ld(3, true, Addr::Post(Reg::I(12), Reg::M(12)))));
    }

    // TRLC-LINKS: REQ-TC-462
    #[test]
    fn too_few_uses_and_assembly_leave_the_loop() {
        let mut few = do_loop(vec![li(1, 0x3f80_0000), fadd(5, 5, 1)]);
        assert!(!applicable(&few));
        assert!(apply(&mut few, Mode::Pm, &mut BTreeSet::new()).is_empty());
        let mut asm = do_loop(body_with_side_block());
        asm.insts.insert(0, MI::Raw("NOP;".into()));
        assert!(!applicable(&asm));
    }

    // TRLC-LINKS: REQ-TC-462
    /// A frame word the loop only reads stays in the frame: the table is one for all calls of
    /// the function, also for one from an interrupt in the middle of another.
    #[test]
    fn frame_words_stay_in_the_frame() {
        let load = MI::Ld(Reg::R(7), false, Addr::Slot(0, 0));
        let mut body = body_with_side_block();
        body.splice(0..0, [load.clone(), fadd(5, 5, 7), fadd(7, 5, 5)]);
        let mut mf = do_loop(body);
        let tables = apply(&mut mf, Mode::Split, &mut BTreeSet::new());
        assert!(mf.insts.contains(&load));
        assert!(!mf.insts.iter().any(|m| matches!(m, MI::St(..))));
        assert_eq!(tables.iter().map(|t| t.words.len()).sum::<usize>(), 5);
    }
}
