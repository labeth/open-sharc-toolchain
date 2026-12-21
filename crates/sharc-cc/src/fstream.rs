// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Frame streams (research DESIGN (a) SF-1, the stream part): the frame words a DO loop's
//! spine loads are laid out in the order the spine first loads them and read there through an
//! index register that steps by one with every read (post-modify, PGR 6-20). A post-modify
//! DM read pairs with a PM read in one instruction (type 1, PGR 9-5), which an
//! immediate-offset frame access never does: so the PM constant stream (crate::cstream) has
//! DM partners in the loops that keep their state in the frame.
//!
//! Two steps. [`plan`] (on the allocation, slots still symbolic) picks the words of each
//! innermost DO loop and merges them into one new slot, word k being the k-th word the spine
//! first loads, so crate::frame lays them out in that order ([`MFunc::fstreams`]). [`apply`]
//! (stage `fstream`, right after the frame is laid out, so the load order is still the
//! allocation's) rewrites the loop: the first spine load of word k becomes a read through the
//! stream register at stream position k; every other access of the loop to the words (stores,
//! second loads, side blocks) is addressed relative to the register at its static position
//! (the number of stream reads before it, the same on every path, crate::cstream's spine
//! argument). The last read steps back to word 0 (post-modify by the immediate `1 - n` up to
//! [`IMM_WORDS`] words, else by a modify register set to it before the DO), so the register
//! is linear (L = 0, as at every call) and the loop may call functions (it is then a
//! callee-saved register). A word that some other access of the loop would reach out of a
//! six-bit offset from the register stays out of the stream (in the frame and its index
//! windows), so those accesses still pack. Accesses outside the loop keep the frame pointer.
//! When the loop's code does not match the plan, it keeps its frame-pointer addresses.

use crate::cstream;
use crate::mir::{Addr, FrameStream, Imm, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// Fewest words of one loop worth a stream (set-up: one instruction per loop entry).
pub const MIN_WORDS: usize = 4;

/// Most words of one loop's stream whose last read steps back by the six-bit post-modify
/// immediate `1 - n` (PGR 9-17); a longer stream steps back through a modify register.
pub const IMM_WORDS: usize = 33;

/// Most words of one loop's stream.
pub const MAX_WORDS: usize = 128;

/// The offsets an access relative to the stream register may have and still pack with a
/// computation (six-bit immediate, PGR 9-17).
const REACH: std::ops::RangeInclusive<i32> = -32..=31;

thread_local! {
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-463
/// Runs `f` with frame streams forced on or off (tests).
pub fn with_frame_streams<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-463
/// Whether frame streams are tried: with constant streams (crate::cstream::enabled), unless
/// `SHARC_CC_FSTREAM=0`; [`with_frame_streams`] overrides both.
pub fn enabled() -> bool {
    if let Some(on) = FORCE.with(std::cell::Cell::get) {
        return on;
    }
    std::env::var("SHARC_CC_FSTREAM").ok().as_deref() != Some("0") && cstream::enabled()
}

/// The words picked for one loop: the DO's index, its end label and the slots in rank order.
struct Pick {
    at: usize,
    label: u32,
    slots: Vec<u32>,
}

// TRLC-LINKS: REQ-TC-463
/// Whether `mf` has a loop whose spine loads at least [`MIN_WORDS`] frame words.
pub fn applicable(mf: &MFunc) -> bool {
    cstream::eligible(mf) && !picks(mf).is_empty()
}

// TRLC-LINKS: REQ-TC-463
/// Plans the frame streams of `mf` (module doc): merges each loop's words into a new slot,
/// sets the stream register to its address before the DO, records it in
/// [`MFunc::fstreams`] and adds the register to `used` (the frame saves a callee-saved one).
/// False when no loop qualifies or no register is free.
pub fn plan(mf: &mut MFunc, used: &mut BTreeSet<Reg>) -> bool {
    if !cstream::eligible(mf) {
        return false;
    }
    let ps = picks(mf);
    let calls = ps.iter().any(|p| cstream::loop_calls(mf, p.at));
    let Some(index) = register(mf, used, calls) else {
        return false;
    };
    let long = ps.iter().any(|p| p.slots.len() > IMM_WORDS);
    let back = long.then(|| back_register(mf, used, calls));
    let ps: Vec<Pick> = ps
        .into_iter()
        .filter(|p| p.slots.len() <= IMM_WORDS || back.flatten().is_some())
        .collect();
    if ps.is_empty() {
        return false;
    }
    // From the last loop up, so the indices of the earlier ones stay valid.
    for p in ps.into_iter().rev() {
        let n = p.slots.len();
        let slot = merge(mf, &p.slots);
        // The set-up names the register (crate::cpool and others choose around it).
        mf.insts.insert(p.at, MI::SlotAddr(index, slot, 0));
        let back = back.flatten().filter(|_| n > IMM_WORDS);
        if let Some(m) = back {
            mf.insts
                .insert(p.at, MI::Li(m, Imm::Num((1 - n as i32) as u32)));
            used.insert(m);
        }
        mf.fstreams.push(FrameStream {
            slot,
            words: n as u32,
            label: p.label,
            index,
            back,
            at: None,
            applied: false,
        });
    }
    used.insert(index);
    true
}

// TRLC-LINKS: REQ-TC-463
/// The words of each innermost DO loop of `mf` outside cold guard fallbacks: slots that
/// [`plain_slots`] allows, in the order the loop's spine first loads them (a slot goes to the
/// first loop that loads it).
fn picks(mf: &MFunc) -> Vec<Pick> {
    let g = crate::regalloc::cfg(mf);
    let nat = crate::regalloc::natural_loops(&g);
    let plain = plain_slots(mf);
    let cold = cold_insts(mf, &g);
    let mut taken = BTreeSet::new();
    let mut out = Vec::new();
    for at in 0..mf.insts.len() {
        let MI::Do(_, label) = mf.insts[at] else {
            continue;
        };
        if cold.contains(&at) {
            continue;
        }
        let Some(spine) = cstream::loop_spine(mf, (&g, &nat), at).map(|s| s.0) else {
            continue;
        };
        let insts = spine.iter().flat_map(|b| g.blocks[*b].0..g.blocks[*b].1);
        let wanted = |s: &u32| plain.contains(s) && !taken.contains(s);
        let slots = within_reach(mf, at, first_loads(mf, insts, wanted));
        if slots.len() >= MIN_WORDS {
            taken.extend(slots.iter().copied());
            out.push(Pick { at, label, slots });
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-465
/// The instructions of `mf` only a cold guard fallback reaches (regalloc::cold_blocks): their
/// loops get no stream (the versioned copy runs instead).
pub(crate) fn cold_insts(mf: &MFunc, g: &crate::regalloc::Cfg) -> BTreeSet<usize> {
    crate::regalloc::cold_blocks(mf, g)
        .into_iter()
        .flat_map(|b| g.blocks[b].0..g.blocks[b].1)
        .collect()
}

// TRLC-LINKS: REQ-TC-463
/// The `wanted` slots that the instructions `insts` load into data registers, in the order of
/// their first loads, at most [`MAX_WORDS`].
fn first_loads(
    mf: &MFunc,
    insts: impl Iterator<Item = usize>,
    wanted: impl Fn(&u32) -> bool,
) -> Vec<u32> {
    let mut slots: Vec<u32> = Vec::new();
    for k in insts {
        let MI::Ld(Reg::R(_), false, Addr::Slot(s, 0)) = mf.insts[k] else {
            continue;
        };
        if wanted(&s) && !slots.contains(&s) && slots.len() < MAX_WORDS {
            slots.push(s);
        }
    }
    slots
}

// TRLC-LINKS: REQ-TC-463
/// One-word slots whose every access is a plain single-word load or store of word 0 outside
/// SIMD regions and bundles, and whose address is never taken.
fn plain_slots(mf: &MFunc) -> BTreeSet<u32> {
    let mut bad = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut simd = false;
    for mi in &mf.insts {
        simd = matches!(mi, MI::SimdOn(..)) || simd && !matches!(mi, MI::SimdOff(_));
        let refs = slot_refs(mi);
        seen.extend(refs.iter().map(|r| r.0));
        bad.extend(refs.iter().filter(|r| !r.1 || simd).map(|r| r.0));
    }
    seen.into_iter()
        .filter(|s| !bad.contains(s) && mf.slots.get(*s as usize) == Some(&1))
        .collect()
}

// TRLC-LINKS: REQ-TC-463
/// The slots instruction `mi` names, and whether as a plain access of word 0.
fn slot_refs(mi: &MI) -> Vec<(u32, bool)> {
    match mi {
        MI::Ld(_, false, Addr::Slot(s, w))
        | MI::St(_, false, Addr::Slot(s, w))
        | MI::LdC(_, false, Addr::Slot(s, w))
        | MI::StC(_, false, Addr::Slot(s, w)) => vec![(*s, *w == 0)],
        MI::SlotAddr(_, s, _) => vec![(*s, false)],
        MI::Multi(v) => v
            .iter()
            .flat_map(slot_refs)
            .map(|(s, _)| (s, false))
            .collect(),
        m => slot_of(m).map(|s| vec![(s, false)]).unwrap_or_default(),
    }
}

// TRLC-LINKS: REQ-TC-463
/// The slot of any other access of `m` (PM, or a form not listed in [`slot_refs`]).
fn slot_of(m: &MI) -> Option<u32> {
    match m {
        MI::Ld(_, _, Addr::Slot(s, _))
        | MI::St(_, _, Addr::Slot(s, _))
        | MI::LdC(_, _, Addr::Slot(s, _))
        | MI::StC(_, _, Addr::Slot(s, _)) => Some(*s),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-463
/// The stream register: a DAG1 index register no instruction of `mf` names and not in `used`
/// (a callee-saved one when a loop calls). I1 is never one (with BDCST1 a load through it
/// broadcasts, crate::mir::BDCST1).
fn register(mf: &MFunc, used: &BTreeSet<Reg>, calls: bool) -> Option<Reg> {
    let named = cstream::named_regs(mf);
    let clobbered = |r: &Reg| calls && crate::regalloc::caller_saved(*r);
    let taken = |r: &Reg| named.contains(r) || used.contains(r);
    [0, 2, 3, 5, 4]
        .map(Reg::I)
        .into_iter()
        .find(|r| !(taken(r) || clobbered(r)))
}

// TRLC-LINKS: REQ-TC-467
/// The modify register of a long stream's step back: a DAG1 modify register (not the ABI's
/// constant M5..M7) no instruction of `mf` names and not in `used` (callee-saved when a loop
/// calls).
fn back_register(mf: &MFunc, used: &BTreeSet<Reg>, calls: bool) -> Option<Reg> {
    let named = cstream::named_regs(mf);
    let clobbered = |r: &Reg| calls && crate::regalloc::caller_saved(*r);
    let taken = |r: &Reg| named.contains(r) || used.contains(r);
    [0, 1, 2, 3, 4]
        .map(Reg::M)
        .into_iter()
        .find(|r| !(taken(r) || clobbered(r)))
}

// TRLC-LINKS: REQ-TC-467
/// The `slots` (rank order) of the loop whose DO is at `at` whose every other access in the
/// loop is within [`REACH`] of the stream register at its place (so it still packs with a
/// computation; a word out of reach stays in the frame, in an index window), dropping the
/// furthest words until all are; empty when the loop does not match a stream at all.
fn within_reach(mf: &MFunc, at: usize, mut slots: Vec<u32>) -> Vec<u32> {
    while slots.len() >= MIN_WORDS {
        let mut trial = mf.clone();
        let slot = merge(&mut trial, &slots);
        let f = FrameStream {
            slot,
            words: slots.len() as u32,
            label: 0,
            index: Reg::I(0),
            back: Some(Reg::M(0)),
            at: None,
            applied: false,
        };
        let Some(edits) = edits(&trial, at, (&f, Words::Slot(slot))) else {
            return Vec::new();
        };
        let far: BTreeSet<u32> = edits
            .iter()
            .filter_map(|(k, mi)| far_word(&trial.insts[*k], mi))
            .collect();
        if far.is_empty() {
            break;
        }
        slots = (0..)
            .zip(slots)
            .filter(|(k, _)| !far.contains(k))
            .map(|x| x.1)
            .collect();
    }
    slots
}

// TRLC-LINKS: REQ-TC-467
/// The stream word of `old` (an access `Slot(_, w)`) when its rewrite `new` addresses it
/// relative to the stream register out of [`REACH`].
fn far_word(old: &MI, new: &MI) -> Option<u32> {
    let (Addr::Slot(_, w), Addr::Off(_, o)) = (mem_addr(old)?, mem_addr(new)?) else {
        return None;
    };
    (!REACH.contains(o)).then_some(*w as u32)
}

// TRLC-LINKS: REQ-TC-463
/// Merges the one-word `slots` into a new slot (word k = `slots[k]`) throughout `mf`; the old
/// slots keep no words. Returns the new slot.
fn merge(mf: &mut MFunc, slots: &[u32]) -> u32 {
    let new = mf.slots.len() as u32;
    mf.slots.push(slots.len() as u32);
    let rank: BTreeMap<u32, i32> = slots.iter().zip(0..).map(|(s, k)| (*s, k)).collect();
    for s in slots {
        mf.slots[*s as usize] = 0;
    }
    for a in mf.insts.iter_mut().filter_map(mem_addr_mut) {
        let Addr::Slot(s, 0) = a else {
            continue;
        };
        if let Some(k) = rank.get(s) {
            *a = Addr::Slot(new, *k);
        }
    }
    new
}

// TRLC-LINKS: REQ-TC-463
/// Stage `fstream`: rewrites the loops of the planned streams of `mf` (frame laid out) and
/// marks those done as applied; a loop that does not match its plan loses the set-up.
pub fn apply(mf: &mut MFunc) {
    let mut streams = std::mem::take(&mut mf.fstreams);
    let mut todo: Vec<(usize, usize)> = streams
        .iter()
        .enumerate()
        .filter_map(|(i, f)| Some((do_at(mf, f.label)?, i)))
        .collect();
    // From the last loop up, so the indices of the earlier ones stay valid.
    todo.sort_by(|a, b| b.cmp(a));
    for (at, i) in todo {
        let f = &mut streams[i];
        let setup = f.at.map(|(b, o)| MI::Modify(f.index, b, o));
        if at > 0 && setup.as_ref() == Some(&mf.insts[at - 1]) && back_set(mf, at, f) {
            f.applied = rewrite(mf, at, f);
        }
    }
    mf.fstreams = streams;
}

// TRLC-LINKS: REQ-TC-463
/// Rewrites the loop whose DO is at `at` (its set-up right before it) for stream `f`, or
/// removes the set-up when the loop does not match the plan; whether rewritten.
fn rewrite(mf: &mut MFunc, at: usize, f: &FrameStream) -> bool {
    let Some(edits) = f.at.and_then(|b| edits(mf, at, (f, Words::Frame(b)))) else {
        mf.insts.remove(at - 1);
        if f.back.is_some() {
            mf.insts.remove(at - 2);
        }
        return false;
    };
    for (k, mi) in edits {
        mf.insts[k] = mi;
    }
    true
}

// TRLC-LINKS: REQ-TC-467
/// Whether the step-back register of `f` (if any) is set right before the set-up of the
/// stream register, which is right before the DO at `at`.
fn back_set(mf: &MFunc, at: usize, f: &FrameStream) -> bool {
    let Some(m) = f.back else {
        return true;
    };
    let step = MI::Li(m, Imm::Num((1 - f.words as i32) as u32));
    at > 1 && mf.insts[at - 2] == step
}

// TRLC-LINKS: REQ-TC-463
/// The index of the `Do` whose loop ends at `label`.
fn do_at(mf: &MFunc, label: u32) -> Option<usize> {
    mf.insts
        .iter()
        .position(|m| matches!(m, MI::Do(_, l) if *l == label))
}

/// How the loop addresses the stream words: through the frame (word 0 at base register +
/// offset, after crate::frame::finish) or as the merged slot (before it, [`plan`]).
#[derive(Clone, Copy)]
enum Words {
    Frame((Reg, i32)),
    Slot(u32),
}

/// Where a rewrite stands in a loop: the stream reads so far on the current path.
struct Walk<'a> {
    f: &'a FrameStream,
    words: Words,
    reads: u32,
}

impl Walk<'_> {
    // TRLC-LINKS: REQ-TC-463, REQ-TC-467
    /// The stream word `a` addresses, if any.
    fn word(&self, a: &Addr) -> Option<u32> {
        let n = self.f.words as i32;
        match (self.words, a) {
            (Words::Frame((b, o0)), Addr::Off(r, o)) if *r == b && (o0..o0 + n).contains(o) => {
                Some((o - o0) as u32)
            }
            (Words::Slot(s), Addr::Slot(t, w)) if *t == s && (0..n).contains(w) => Some(*w as u32),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-463, REQ-TC-642
    /// Instruction `mi` rewritten at the current position (`spine`: in a spine block,
    /// `simd`: inside a SIMD region); None if it touches the words in a form the stream
    /// cannot address or inside a SIMD region; `Some(None)`: unchanged.
    fn step(&mut self, mi: &MI, spine: bool, simd: bool) -> Option<Option<MI>> {
        if simd || matches!(mi, MI::SimdOn(..) | MI::SimdOff(_)) {
            return (!self.touches(mi)).then_some(None);
        }
        let a = match dm_addr(mi) {
            Some(a) => a,
            None => return (!self.touches(mi)).then_some(None),
        };
        let Some(w) = self.word(a) else {
            return Some(None);
        };
        let read = spine && self.next(w) && matches!(mi, MI::Ld(Reg::R(_), ..));
        let addr = self.address(read, w);
        self.reads += u32::from(read);
        Some(Some(with_addr(mi, addr)))
    }

    // TRLC-LINKS: REQ-TC-463, REQ-TC-467
    /// The address of an access to word `w` at the current position: the next stream read
    /// (`read`; the last one steps back by an immediate or the step-back register), else
    /// relative to the stream register.
    fn address(&self, read: bool, w: u32) -> Addr {
        let n = self.f.words;
        let at = (self.reads % n) as i32;
        let last = self.reads + 1 == n && !seeded_no_step_back();
        match (read, last, self.f.back) {
            (false, ..) => Addr::Off(self.f.index, w as i32 - at),
            (true, false, _) => Addr::PostImm(self.f.index, 1),
            (true, true, None) => Addr::PostImm(self.f.index, 1 - n as i32),
            (true, true, Some(m)) => Addr::Post(self.f.index, m),
        }
    }

    // TRLC-LINKS: REQ-TC-463
    /// Whether word `w` is the next one the stream reads.
    fn next(&self, w: u32) -> bool {
        self.reads < self.f.words && w == self.reads
    }

    // TRLC-LINKS: REQ-TC-463
    /// Whether `m` (any other instruction, or a bundle) accesses a stream word.
    fn touches(&self, m: &MI) -> bool {
        let parts: Vec<&MI> = match m {
            MI::Multi(v) => v.iter().collect(),
            m => vec![m],
        };
        parts
            .into_iter()
            .any(|p| mem_addr(p).is_some_and(|a| self.word(a).is_some()))
    }
}

// TRLC-LINKS: REQ-TC-468
/// The seeded bug `fstream_wrong_step` (crate::hooks::inject): the last read of a stream
/// steps on instead of back, so the next iteration reads the words after the stream.
fn seeded_no_step_back() -> bool {
    crate::hooks::inject::on("fstream_wrong_step")
}

// TRLC-LINKS: REQ-TC-463
/// The address of a memory access `m` (no bundle).
fn mem_addr(m: &MI) -> Option<&Addr> {
    match m {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-463
/// The address of a DM load or store `m` (no bundle).
fn dm_addr(m: &MI) -> Option<&Addr> {
    match m {
        MI::Ld(_, false, a) | MI::St(_, false, a) | MI::LdC(_, false, a) | MI::StC(_, false, a) => {
            Some(a)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-463
/// The address of a memory access `m` (no bundle), to change.
fn mem_addr_mut(m: &mut MI) -> Option<&mut Addr> {
    match m {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-463
/// The load or store `mi` with address `a`.
fn with_addr(mi: &MI, a: Addr) -> MI {
    let mut m = mi.clone();
    if let Some(x) = mem_addr_mut(&mut m) {
        *x = a;
    }
    m
}

// TRLC-LINKS: REQ-TC-463
/// The rewritten instructions of the loop whose DO is at `at` for stream `f`; None when the
/// loop does not match the plan (a word touched in another form or inside a SIMD region,
/// positions that differ between paths, the spine not reading every word at its rank, a
/// SIMD region in the loop).
fn edits(mf: &MFunc, at: usize, (f, words): (&FrameStream, Words)) -> Option<Vec<(usize, MI)>> {
    let g = crate::regalloc::cfg(mf);
    let nat = crate::regalloc::natural_loops(&g);
    let body = cstream::loop_body(mf, (&g, &nat), at)?;
    let spine: BTreeSet<usize> = body.spine()?.into_iter().collect();
    let mut entry: BTreeMap<usize, u32> = BTreeMap::from([(body.head, 0)]);
    let mut out = Vec::new();
    for b in body.forward_order()? {
        let mut w = Walk {
            f,
            words,
            reads: *entry.get(&b)?,
        };
        let insts =
            (g.blocks[b].0..g.blocks[b].1).map(|k| (k, &mf.insts[k], cstream::in_simd(mf, k)));
        out.extend(w.block(insts, spine.contains(&b))?);
        let closed = b != body.latch || w.reads == f.words;
        let agree =
            |e: &mut BTreeMap<usize, u32>, s: usize| *e.entry(s).or_insert(w.reads) == w.reads;
        if !(closed && body.inner(b).into_iter().all(|s| agree(&mut entry, s))) {
            return None;
        }
    }
    Some(out)
}

impl Walk<'_> {
    // TRLC-LINKS: REQ-TC-463, REQ-TC-642
    /// The rewritten instructions of a block (`spine`: a spine block); None as [`Walk::step`].
    fn block<'m>(
        &mut self,
        insts: impl Iterator<Item = (usize, &'m MI, bool)>,
        spine: bool,
    ) -> Option<Vec<(usize, MI)>> {
        let mut out = Vec::new();
        for (k, mi, simd) in insts {
            out.extend(self.step(mi, spine, simd)?.map(|m| (k, m)));
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Cc, Comp, Op2};

    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(d), Reg::R(a), Reg::R(b)))
    }

    fn ld(d: u8, s: u32) -> MI {
        MI::Ld(Reg::R(d), false, Addr::Slot(s, 0))
    }

    /// A DO loop over `body` with `n` one-word slots.
    fn do_loop(body: Vec<MI>, n: u32) -> MFunc {
        let mut mf = MFunc {
            name: "f".into(),
            slots: vec![1; n as usize],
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

    /// Loads slots 3, 1, 0, 2 on the spine, a side block loads slot 1 again, slot 0 is stored.
    fn body() -> Vec<MI> {
        vec![
            ld(1, 3),
            ld(2, 1),
            fadd(5, 1, 2),
            ld(3, 0),
            MI::Comp(None, Comp::FComp(Reg::R(5), Reg::R(3))),
            MI::Jump(Some(Cc::Lt), 3, false),
            ld(4, 1),
            fadd(5, 5, 4),
            MI::Label(3),
            ld(4, 2),
            fadd(5, 5, 4),
            MI::St(Reg::R(5), false, Addr::Slot(0, 0)),
        ]
    }

    /// The frame pass for the stream slot at `I6 - 20` (`slot`: the only one accessed).
    fn lay_out(mf: &mut MFunc, slot: Option<u32>) {
        for mi in &mut mf.insts {
            if let MI::SlotAddr(d, _, w) = mi {
                *mi = MI::Modify(*d, Reg::I(6), -20 + *w);
            }
            let Some(Addr::Slot(s, w)) = mem_addr_mut(mi) else {
                continue;
            };
            assert!(slot.is_none_or(|x| x == *s));
            let w = *w;
            *mem_addr_mut(mi).expect("an access") = Addr::Off(Reg::I(6), -20 + w);
        }
    }

    /// Plans `mf`, lays the new slot out at `I6 - 20` and applies the stream.
    fn planned_and_applied(mf: &mut MFunc) {
        let mut used = BTreeSet::new();
        assert!(plan(mf, &mut used));
        let slot = mf.fstreams[0].slot;
        mf.fstreams[0].at = Some((Reg::I(6), -20));
        lay_out(mf, Some(slot));
        apply(mf);
    }

    // TRLC-LINKS: REQ-TC-463
    #[test]
    fn spine_loads_become_a_stream_in_rank_order() {
        let mut mf = do_loop(body(), 4);
        planned_and_applied(&mut mf);
        let f = &mf.fstreams[0];
        assert_eq!((f.applied, f.words, f.index), (true, 4, Reg::I(0)));
        let i0 = Reg::I(0);
        let ld = |d: u8, a: Addr| MI::Ld(Reg::R(d), false, a);
        let want = [
            // Set-up before the DO, then the reads of words 0, 1, 2 in order.
            (2, MI::Modify(i0, Reg::I(6), -20)),
            (4, ld(1, Addr::PostImm(i0, 1))),
            (5, ld(2, Addr::PostImm(i0, 1))),
            (7, ld(3, Addr::PostImm(i0, 1))),
            // The side block's second load of word 1 (slot 1) at position 3.
            (10, ld(4, Addr::Off(i0, -2))),
            // The last read steps back; the store of word 2 (slot 0) is relative to position 0.
            (13, ld(4, Addr::PostImm(i0, -3))),
            (15, MI::St(Reg::R(5), false, Addr::Off(i0, 2))),
        ];
        for (k, mi) in want {
            assert_eq!(mf.insts[k], mi, "instruction {k}");
        }
    }

    // TRLC-LINKS: REQ-TC-463
    #[test]
    fn a_loop_that_does_not_match_keeps_its_addresses() {
        let mut mf = do_loop(body(), 4);
        let mut used = BTreeSet::new();
        assert!(plan(&mut mf, &mut used));
        // Swap the first two loads: the spine no longer reads the words in rank order.
        mf.insts.swap(4, 5);
        mf.fstreams[0].at = Some((Reg::I(6), -20));
        lay_out(&mut mf, None);
        let mut before = mf.insts.clone();
        apply(&mut mf);
        assert!(!mf.fstreams[0].applied);
        // Only the set-up is gone.
        before.remove(2);
        assert_eq!(mf.insts, before);
    }

    // TRLC-LINKS: REQ-TC-463
    #[test]
    fn taken_and_wide_slots_stay_out() {
        let mut mf = do_loop(body(), 4);
        mf.insts.insert(0, MI::SlotAddr(Reg::I(4), 3, 0));
        // Three words are left: fewer than MIN_WORDS.
        assert!(picks(&mf).is_empty());
        let mut mf = do_loop(body(), 4);
        mf.slots[2] = 2;
        assert!(picks(&mf).is_empty());
        assert_eq!(picks(&do_loop(body(), 4))[0].slots, vec![3, 1, 0, 2]);
    }

    /// A loop loading `n` words in slot order, each added to R5 (a chain of reads).
    fn chain(n: u32) -> Vec<MI> {
        (0..n).flat_map(|s| [ld(1, s), fadd(5, 5, 1)]).collect()
    }

    // TRLC-LINKS: REQ-TC-467
    #[test]
    fn a_long_stream_steps_back_through_a_modify_register() {
        let n = 40;
        let mut mf = do_loop(chain(n), n);
        planned_and_applied(&mut mf);
        let f = &mf.fstreams[0];
        assert_eq!((f.applied, f.words, f.back), (true, n, Some(Reg::M(0))));
        let step = MI::Li(Reg::M(0), Imm::Num((1 - n as i32) as u32));
        assert_eq!(
            mf.insts[2], step,
            "the step back is set before the stream register"
        );
        let last = MI::Ld(Reg::R(1), false, Addr::Post(Reg::I(0), Reg::M(0)));
        assert_eq!(mf.insts[5 + 2 * (n as usize - 1)], last);
    }

    // TRLC-LINKS: REQ-TC-467
    #[test]
    fn a_word_stored_out_of_reach_stays_in_the_frame() {
        // Word 0 is stored after the 35th read: 35 words behind the register.
        let mut body = chain(40);
        body.insert(70, MI::St(Reg::R(5), false, Addr::Slot(0, 0)));
        let ps = picks(&do_loop(body, 40));
        assert_eq!(ps[0].slots, (1..40).collect::<Vec<u32>>());
    }

    // TRLC-LINKS: REQ-TC-642
    #[test]
    fn simd_region_in_loop_excludes_simd_slots_only() {
        let mut b = body();
        b.extend([MI::SimdOn(Vec::new(), 0), ld(2, 4), MI::SimdOff(0)]);
        let ps = picks(&do_loop(b, 5));
        assert_eq!(ps.len(), 1);
        assert_eq!(ps[0].slots, vec![3, 1, 0, 2]);
    }
}
