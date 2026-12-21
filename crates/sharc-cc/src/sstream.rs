// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Struct streams (research DESIGN (a) SF-1, streams over any base): the far loads (offset
//! outside six bits) a DO loop's spine makes through a base register the loop does not write
//! (a DSP state pointer) are made through a stream register that visits their addresses in the
//! spine's order, each read post-modifying it by the distance to the next one (PGR 6-20):
//! by a six-bit immediate, or by a modify register loaded before the DO (the steps that do not
//! fit six bits). Such a read packs beside a computation like a near one (type 4, PGR 9-17),
//! with one register for reads spread over more than an index window's 64 words. Near reads
//! stay on the base: streaming them only chains them (each read then waits for the previous
//! one's update), which measured slower; so did modify registers for six-bit steps (saved and
//! loaded for a type-1 DM/PM pairing that the scheduled order did not offer).
//!
//! The layout is not changed: the stream reads each word at its actual offset, so any field
//! order works (an order that makes the steps small and equal is only a performance hint).
//! The last read steps back to the first word, so the register is linear (L = 0) on every
//! iteration. Every other access of the loop through the base stays as it is, except a far
//! one (offset outside six bits) that the stream register reaches within six bits at its
//! static place: that becomes relative to the stream register, as an index window would make
//! it. The stream position at every point of the loop is the number of spine reads before it,
//! the same on all paths (crate::cstream's spine argument). Reads in SIMD regions, bundles
//! and conditional reads are not stream reads.
//!
//! Registers are free in the loop: named by none of its instructions and dead after its DO
//! (guard code before a loop often uses the index registers a loop leaves free); the stream
//! register is never I1, which BDCST1 makes broadcast; callee-saved ones when the loop calls.
//! They are chosen on a trial of the finished frame ([`wanted`]) and added to the registers
//! the frame saves; [`apply`] then rewrites the loops (stage `sstream`, after
//! `fstream`, before `windows`). Which functions keep their streams is decided by the cost of
//! the finished code (crate::lib `with_streams`).

use crate::cstream;
use crate::mir::{Addr, Imm, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest stream reads of one loop worth a stream (set-up: one instruction per loop entry).
pub const MIN_READS: usize = 4;

/// The offsets and post-modify steps of six-bit immediates (PGR 9-17).
const REACH: std::ops::RangeInclusive<i32> = -32..=31;

/// A stream read: its instruction and its offset from the base.
type Read = (usize, i32);

/// Index registers a stream may take, in order of preference (I1 never: BDCST1).
const INDEX: [u8; 5] = [0, 2, 3, 5, 4];

/// Modify registers a step may take (not the ABI's constant M5..M7).
const MODIFY: [u8; 5] = [0, 1, 2, 3, 4];

thread_local! {
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-535
/// Runs `f` with struct streams on or off (crate::lib's stream variants; tests).
pub fn with_struct_streams<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-535
/// Whether the function being finished gets struct streams: only inside
/// [`with_struct_streams`] (off by default).
pub fn enabled() -> bool {
    FORCE.with(std::cell::Cell::get).unwrap_or(false)
}

// TRLC-LINKS: REQ-TC-535
/// Whether struct stream variants are tried: with constant streams (crate::cstream::enabled),
/// unless `SHARC_CC_SSTREAM=0`.
pub fn tried() -> bool {
    std::env::var("SHARC_CC_SSTREAM").ok().as_deref() != Some("0") && cstream::enabled()
}

/// One loop's stream: the DO's index, the base, the stream register, the reads (instruction,
/// offset from the base) in order, and the modify register of each step value that has one.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Stream {
    at: usize,
    base: Reg,
    index: Reg,
    reads: Vec<(usize, i32)>,
    steps: BTreeMap<i32, Reg>,
}

impl Stream {
    // TRLC-LINKS: REQ-TC-535
    /// The post-modify step of read `j`: to the next read's word, the last one back to the
    /// first (the seeded bug `sstream_wrong_step`: the last one steps on by one word more).
    fn step(&self, j: usize) -> i32 {
        let n = self.reads.len();
        let d = self.reads[(j + 1) % n].1 - self.reads[j].1;
        let seeded = j + 1 == n && crate::hooks::inject::on("sstream_wrong_step");
        d + i32::from(seeded)
    }

    // TRLC-LINKS: REQ-TC-535
    /// The address of read `j`: post-modify by the step's modify register, else by the
    /// immediate.
    fn read_addr(&self, j: usize) -> Addr {
        let d = self.step(j);
        match self.steps.get(&d) {
            Some(m) => Addr::Post(self.index, *m),
            None => Addr::PostImm(self.index, d),
        }
    }

    // TRLC-LINKS: REQ-TC-535
    /// The set-up before the DO: the step registers, then the stream register at the first
    /// read's word.
    fn setup(&self) -> Vec<MI> {
        let mut out: Vec<MI> = self
            .steps
            .iter()
            .map(|(d, m)| MI::Li(*m, Imm::Num(*d as u32)))
            .collect();
        out.push(MI::Modify(self.index, self.base, self.reads[0].1));
        out
    }
}

/// The registers a function's streams may take.
#[derive(Clone, Debug, Default)]
struct Regs {
    index: Vec<Reg>,
    modify: Vec<Reg>,
}

impl Regs {
    // TRLC-LINKS: REQ-TC-535
    /// Every register a stream may take, in order of preference.
    fn all() -> Regs {
        Regs {
            index: INDEX.map(Reg::I).to_vec(),
            modify: MODIFY.map(Reg::M).to_vec(),
        }
    }

    // TRLC-LINKS: REQ-TC-535
    /// The registers of `regs` sorted into index and modify registers.
    fn of(regs: &[Reg]) -> Regs {
        Regs {
            index: regs
                .iter()
                .copied()
                .filter(|r| matches!(r, Reg::I(_)))
                .collect(),
            modify: regs
                .iter()
                .copied()
                .filter(|r| matches!(r, Reg::M(_)))
                .collect(),
        }
    }

    // TRLC-LINKS: REQ-TC-535
    /// Those the loop of `lp` (DO at `at`) may use: named by no instruction of the loop, dead
    /// after its DO (so no value lives across the loop in them), callee-saved ones only when
    /// the loop calls.
    fn for_loop(&self, lp: &LoopView, at: usize) -> Regs {
        let calls = cstream::loop_calls(lp.mf, at);
        let mut busy = lp.named();
        busy.extend(crate::slp_tv::live_after(lp.mf, at));
        let clobbered = |r: &Reg| calls && crate::regalloc::caller_saved(*r);
        let ok = |r: &Reg| !busy.contains(r) && !clobbered(r);
        Regs {
            index: self.index.iter().copied().filter(ok).collect(),
            modify: self.modify.iter().copied().filter(ok).collect(),
        }
    }
}

// TRLC-LINKS: REQ-TC-535
/// Whether some loop of `mf` would get a struct stream with all spare registers.
pub fn applicable(mf: &MFunc) -> bool {
    cstream::eligible(mf) && !choose(mf, &Regs::all()).is_empty()
}

// TRLC-LINKS: REQ-TC-535
/// The registers the struct streams of `mf` (its frame finished) would take
/// ([`Regs::for_loop`]); empty unless [`enabled`]. They go into the registers the frame saves.
pub fn wanted(mf: &MFunc) -> Vec<Reg> {
    if !enabled() || !cstream::eligible(mf) {
        return Vec::new();
    }
    let streams = choose(mf, &Regs::all());
    let mut regs: BTreeSet<Reg> = streams.iter().map(|s| s.index).collect();
    regs.extend(streams.iter().flat_map(|s| s.steps.values().copied()));
    regs.into_iter().collect()
}

// TRLC-LINKS: REQ-TC-535
/// Stage `sstream`: rewrites the loops of `mf` (frame finished) into struct streams using
/// the registers `regs` ([`wanted`]) and sets each stream up before its DO.
pub fn apply(mf: &mut MFunc, regs: &[Reg]) {
    if regs.is_empty() || !cstream::eligible(mf) {
        return;
    }
    let mut streams = choose(mf, &Regs::of(regs));
    // From the last loop up, so the indices of the earlier ones stay valid.
    streams.sort_by_key(|s| std::cmp::Reverse(s.at));
    for s in streams {
        let Some(edits) = edits(mf, &s) else {
            continue;
        };
        for (k, mi) in edits {
            mf.insts[k] = mi;
        }
        for mi in s.setup().into_iter().rev() {
            mf.insts.insert(s.at, mi);
        }
    }
}

// TRLC-LINKS: REQ-TC-535
/// The streams of the innermost DO loops of `mf` outside cold guard fallbacks, each through
/// the base its spine loads most through, with registers of `regs`.
fn choose(mf: &MFunc, regs: &Regs) -> Vec<Stream> {
    choose_in(mf, regs, true)
}

// TRLC-LINKS: REQ-TC-546
/// Whether some loop of `mf` would get a struct stream if every stream register were free in
/// it (crate::lib reserves one in allocation when none is).
pub fn planned(mf: &MFunc) -> bool {
    cstream::eligible(mf) && !choose_in(mf, &Regs::all(), false).is_empty()
}

// TRLC-LINKS: REQ-TC-535, REQ-TC-546
/// [`choose`]; with `free_only` false, as if `regs` were all free in every loop.
fn choose_in(mf: &MFunc, regs: &Regs, free_only: bool) -> Vec<Stream> {
    let g = crate::regalloc::cfg(mf);
    let nat = crate::regalloc::natural_loops(&g);
    let cold = crate::fstream::cold_insts(mf, &g);
    let circular = crate::window::circular_regs(mf);
    let mut out = Vec::new();
    for at in 0..mf.insts.len() {
        if !matches!(mf.insts[at], MI::Do(..)) || cold.contains(&at) {
            continue;
        }
        let Some(body) = cstream::loop_body(mf, (&g, &nat), at) else {
            continue;
        };
        let lp = LoopView {
            mf,
            body: &body,
            circular: &circular,
        };
        let r = if free_only {
            regs.for_loop(&lp, at)
        } else {
            regs.clone()
        };
        if let Some(s) = lp.stream(at, &r).filter(|s| edits(mf, s).is_some()) {
            out.push(s);
        }
    }
    out
}

/// A loop being looked at: the function, the loop's blocks and the circular registers.
struct LoopView<'a> {
    mf: &'a MFunc,
    body: &'a cstream::Body<'a>,
    circular: &'a BTreeSet<Reg>,
}

impl LoopView<'_> {
    // TRLC-LINKS: REQ-TC-535, REQ-TC-546
    /// The loop's stream (DO at `at`) with registers of `regs`: through the base with the
    /// most spine reads, fitted to the steps the registers can make ([`fit`]).
    fn stream(&self, at: usize, regs: &Regs) -> Option<Stream> {
        // The first candidate other than the base (a base named in the loop is never one
        // when the registers are the loop's free ones).
        let other = |b: &Reg| regs.index.iter().copied().find(|i| i != b);
        let (base, reads) = self
            .spine_reads()?
            .into_iter()
            .filter(|(b, _)| other(b).is_some())
            .max_by_key(|(b, v)| (v.len(), std::cmp::Reverse(*b)))?;
        let index = other(&base)?;
        let (reads, steps) = fit(reads, &regs.modify)?;
        Some(Stream {
            at,
            base,
            index,
            reads,
            steps,
        })
    }

    // TRLC-LINKS: REQ-TC-535
    /// The spine's plain DM loads into data registers outside SIMD regions whose offset does
    /// not fit six bits (a near read would only chain the stream: measured slower), by base (a DAG1
    /// register other than the frame and stack pointers that the loop does not write and
    /// that is not circular), in execution order.
    fn spine_reads(&self) -> Option<BTreeMap<Reg, Vec<(usize, i32)>>> {
        let (mf, g) = (self.mf, self.body.g);
        let written = self.written();
        let fixed = |b: &Reg| {
            matches!(b, Reg::I(n) if *n < 6) && !written.contains(b) && !self.circular.contains(b)
        };
        let far_read = |k: usize| match mf.insts[k] {
            MI::Ld(Reg::R(_), false, Addr::Off(base, o)) if fixed(&base) && !REACH.contains(&o) => {
                (!cstream::in_simd(mf, k)).then_some((base, (k, o)))
            }
            _ => None,
        };
        let mut out: BTreeMap<Reg, Vec<(usize, i32)>> = BTreeMap::new();
        let insts = self
            .body
            .spine()?
            .into_iter()
            .flat_map(|b| g.blocks[b].0..g.blocks[b].1);
        for (base, read) in insts.filter_map(far_read) {
            out.entry(base).or_default().push(read);
        }
        Some(out)
    }

    // TRLC-LINKS: REQ-TC-535
    /// The registers an instruction of the loop writes.
    fn written(&self) -> BTreeSet<Reg> {
        self.insts()
            .flat_map(|k| self.mf.insts[k].defs_uses().0)
            .collect()
    }

    // TRLC-LINKS: REQ-TC-535
    /// The registers an instruction of the loop reads or writes.
    fn named(&self) -> BTreeSet<Reg> {
        self.insts()
            .flat_map(|k| {
                let (d, u) = self.mf.insts[k].defs_uses();
                d.into_iter().chain(u)
            })
            .collect()
    }

    // TRLC-LINKS: REQ-TC-535
    /// The instructions of the loop's blocks.
    fn insts(&self) -> impl Iterator<Item = usize> + '_ {
        let g = self.body.g;
        self.body
            .blocks
            .iter()
            .flat_map(|b| g.blocks[*b].0..g.blocks[*b].1)
    }
}

// TRLC-LINKS: REQ-TC-535
/// The `reads` (instruction, offset) that a stream can make with the modify registers
/// `modify`, and the step values those hold ([`step_registers`]); a read whose incoming step
/// neither fits six bits nor has a register is left out (it keeps its base address), until
/// all fit. None when fewer than [`MIN_READS`] are left.
fn fit(mut reads: Vec<(usize, i32)>, modify: &[Reg]) -> Option<(Vec<Read>, BTreeMap<i32, Reg>)> {
    loop {
        if reads.len() < MIN_READS {
            return None;
        }
        let steps = step_registers(&reads, modify);
        let n = reads.len();
        let bad = (0..n).find(|j| {
            let d = reads[(j + 1) % n].1 - reads[*j].1;
            !REACH.contains(&d) && !steps.contains_key(&d)
        });
        match bad {
            Some(j) => {
                reads.remove((j + 1) % n);
            }
            None => return Some((reads, steps)),
        }
    }
}

// TRLC-LINKS: REQ-TC-535
/// The step values of `reads` (wrapping) outside six bits that get the modify registers
/// `modify`, the most frequent first ([`fit`]).
fn step_registers(reads: &[(usize, i32)], modify: &[Reg]) -> BTreeMap<i32, Reg> {
    let n = reads.len();
    let mut count: BTreeMap<i32, usize> = BTreeMap::new();
    for j in 0..n {
        let d = reads[(j + 1) % n].1 - reads[j].1;
        if !REACH.contains(&d) {
            *count.entry(d).or_default() += 1;
        }
    }
    let mut vals: Vec<(i32, usize)> = count.into_iter().collect();
    vals.sort_by_key(|(d, c)| (std::cmp::Reverse(*c), *d));
    vals.into_iter()
        .map(|v| v.0)
        .zip(modify.iter().copied())
        .collect()
}

/// Where a rewrite stands in a loop: the stream reads so far on the current path.
struct Walk<'a> {
    s: &'a Stream,
    reads: BTreeMap<usize, usize>,
    pos: usize,
}

impl Walk<'_> {
    // TRLC-LINKS: REQ-TC-535
    /// Instruction `k` (`mi`) rewritten at the current position (`simd`: in a SIMD region);
    /// None when a read comes out of order; `Some(None)`: unchanged.
    fn step(&mut self, k: usize, mi: &MI, simd: bool) -> Option<Option<MI>> {
        if let Some(j) = self.reads.get(&k).copied() {
            if j != self.pos {
                return None;
            }
            self.pos += 1;
            return Some(Some(with_addr(mi, self.s.read_addr(j))));
        }
        if simd {
            return Some(None);
        }
        Some(self.relative(mi))
    }

    // TRLC-LINKS: REQ-TC-535
    /// A far access of `mi` through the base that the stream register reaches within six
    /// bits here, relative to the stream register.
    fn relative(&self, mi: &MI) -> Option<MI> {
        let Some(Addr::Off(b, o)) = dm_addr(mi) else {
            return None;
        };
        let cur = self.s.reads[self.pos % self.s.reads.len()].1;
        let rel = o - cur;
        (*b == self.s.base && !REACH.contains(o) && REACH.contains(&rel))
            .then(|| with_addr(mi, Addr::Off(self.s.index, rel)))
    }
}

// TRLC-LINKS: REQ-TC-535
/// The rewritten instructions of the loop of stream `s`; None when the positions differ
/// between paths or the spine does not make the reads in order.
fn edits(mf: &MFunc, s: &Stream) -> Option<Vec<(usize, MI)>> {
    let g = crate::regalloc::cfg(mf);
    let nat = crate::regalloc::natural_loops(&g);
    let body = cstream::loop_body(mf, (&g, &nat), s.at)?;
    let reads: BTreeMap<usize, usize> = s.reads.iter().enumerate().map(|(j, r)| (r.0, j)).collect();
    let mut entry: BTreeMap<usize, usize> = BTreeMap::from([(body.head, 0)]);
    let mut out = Vec::new();
    for b in body.forward_order()? {
        let mut w = Walk {
            s,
            reads: reads.clone(),
            pos: *entry.get(&b)?,
        };
        for k in g.blocks[b].0..g.blocks[b].1 {
            let simd = cstream::in_simd(mf, k);
            out.extend(w.step(k, &mf.insts[k], simd)?.map(|m| (k, m)));
        }
        let closed = b != body.latch || w.pos == s.reads.len();
        let agree =
            |e: &mut BTreeMap<usize, usize>, x: usize| *e.entry(x).or_insert(w.pos) == w.pos;
        if !(closed && body.inner(b).into_iter().all(|x| agree(&mut entry, x))) {
            return None;
        }
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-535
/// The address of a DM load or store `m` (no bundle).
fn dm_addr(m: &MI) -> Option<&Addr> {
    match m {
        MI::Ld(_, false, a) | MI::St(_, false, a) | MI::LdC(_, false, a) | MI::StC(_, false, a) => {
            Some(a)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-535
/// The load or store `mi` with address `a`.
fn with_addr(mi: &MI, a: Addr) -> MI {
    let mut m = mi.clone();
    if let MI::Ld(_, _, x) | MI::St(_, _, x) | MI::LdC(_, _, x) | MI::StC(_, _, x) = &mut m {
        *x = a;
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Op2};

    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    fn ld(d: u8, o: i32) -> MI {
        MI::Ld(Reg::R(d), false, Addr::Off(Reg::I(4), o))
    }

    /// A DO loop over `body` (eight iterations).
    fn do_loop(body: Vec<MI>) -> MFunc {
        let mut mf = MFunc {
            name: "f".into(),
            ..Default::default()
        };
        mf.insts.push(MI::Label(1));
        mf.insts.push(MI::Li(Reg::R(0), Imm::Num(8)));
        mf.insts.push(MI::Do(Reg::R(0), 2));
        mf.insts.extend(body);
        mf.insts.push(MI::LoopEnd(2));
        mf.insts.push(MI::Label(2));
        mf.insts.push(MI::Ret);
        mf
    }

    /// Reads at I4 offsets 40, 42, 54, 98, 102 into R5, a store to word 99.
    fn body() -> Vec<MI> {
        let mut v: Vec<MI> = [40, 42, 54, 98, 102]
            .into_iter()
            .flat_map(|o| [ld(1, o), fadd(5, 5, 1)])
            .collect();
        v.push(MI::St(Reg::R(5), false, Addr::Off(Reg::I(4), 99)));
        v
    }

    // TRLC-LINKS: REQ-TC-535
    #[test]
    fn spine_reads_become_a_stream_at_their_offsets() {
        let mut mf = do_loop(body());
        let regs = with_struct_streams(true, || wanted(&mf));
        // Steps 2, 12, 44 (a register: outside six bits), 4, -62 (a register).
        let want: BTreeSet<Reg> = [Reg::I(0), Reg::M(0), Reg::M(1)].into();
        assert_eq!(regs.iter().copied().collect::<BTreeSet<Reg>>(), want);
        apply(&mut mf, &regs);
        let (i0, m) = (Reg::I(0), Reg::M);
        let at = |a: Addr| MI::Ld(Reg::R(1), false, a);
        let want = [
            (2, MI::Li(m(0), Imm::Num(-62i32 as u32))),
            (3, MI::Li(m(1), Imm::Num(44))),
            (4, MI::Modify(i0, Reg::I(4), 40)),
            (6, at(Addr::PostImm(i0, 2))),
            (8, at(Addr::PostImm(i0, 12))),
            (10, at(Addr::Post(i0, m(1)))),
            (12, at(Addr::PostImm(i0, 4))),
            (14, at(Addr::Post(i0, m(0)))),
            // After the last read the register is back at offset 40: 99 is out of reach.
            (16, MI::St(Reg::R(5), false, Addr::Off(Reg::I(4), 99))),
        ];
        for (k, mi) in want {
            assert_eq!(mf.insts[k], mi, "instruction {k}");
        }
    }

    // TRLC-LINKS: REQ-TC-535
    #[test]
    fn a_far_access_goes_relative_and_steps_without_registers_drop_reads() {
        let mut v = body();
        // The store to 99 between the reads of 98 and 102: three words before the register.
        let st = v.pop().unwrap();
        v.insert(8, st);
        let mut mf = do_loop(v);
        // No modify register: the reads of 98 and 102 cannot be reached (step 44) and the
        // step back from 54 to 40 fits: three reads are too few.
        assert!(choose(&mf, &Regs::of(&[Reg::I(0)])).is_empty());
        let regs = [Reg::I(0), Reg::M(0), Reg::M(1)];
        apply(&mut mf, &regs);
        assert_eq!(
            mf.insts[14],
            MI::St(Reg::R(5), false, Addr::Off(Reg::I(0), -3))
        );
    }

    // TRLC-LINKS: REQ-TC-535
    #[test]
    fn a_loop_writing_its_base_gets_none() {
        let mut v = body();
        v.push(MI::Modify(Reg::I(4), Reg::I(4), 1));
        assert!(!applicable(&do_loop(v)));
        assert!(applicable(&do_loop(body())));
        assert!(with_struct_streams(false, || wanted(&do_loop(body()))).is_empty());
    }
}
