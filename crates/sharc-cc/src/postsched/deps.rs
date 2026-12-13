// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-SCHED
//! The dependences of a run for the post-allocation scheduler without the edges other
//! edges imply, and the issue cycles of a run from the few dependences that can stall it.
//!
//! The scheduler and its cycle count asked crate::sched::straight_deps for every pair of the
//! run's thousands of operations on every estimate. The schedule ([`super::bundles`]) needs
//! only the edges no chain of other edges implies with at least their latency: a part is
//! then released when its last predecessor is placed and ready at the same cycle, and its
//! critical path is the same, so the schedule is the one of all edges.
//! - Registers: crate::sched::View::reg_edges.
//! - Memory (latency 1, so any chain implies one): an access depends on the earlier accesses
//!   it may meet, one of the two a store. Two accesses never meet when:
//!   - one is a fully exclusive home word (`loads == true`, outside SIMD) and the other does
//!     not name that exact word;
//!   - both name constant offsets from one base (including index windows in `MFunc::windows`)
//!     or one global symbol at distance >= width (1 scalar, 2 SIMD);
//!   - one is on the frame and the other in a known global, or they name different globals,
//!     or the stack frame is private and one is an own-frame word and the other non-frame.
//!
//!   A store covers an earlier access it meets when everything that access may meet the store
//!   meets too; later accesses then reach the covered one through the store.
//!
//! The cycle count ([`waits`]) issues each instruction one cycle after the previous one or
//! later for an operand: a dependence of latency `l` on an instruction `d` back only adds
//! when `l > d`, so only register dependences on the last `max_latency() - 1` instructions
//! can (every other edge has latency at most 1).

use super::{access, frame, part_count, Cx};
use crate::mir::{Addr, Comp, MFunc, Op1, Op2, Reg, MI};
use crate::sched::View;
use sharc_isa::machine::Dep;
use std::collections::{BTreeMap, BTreeSet};

/// Canonical address key of a memory access: a base register or interned symbol plus offset.
#[derive(Clone, Copy, PartialEq, Eq)]
enum MemKey {
    Reg(Reg, i64),
    Abs(usize, i64),
}

/// Memory region of an access for disjointness checks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Region {
    OwnFrame,
    OtherFrame,
    Global(usize),
    PrivTable(usize),
    NonFrame,
    Unknown,
}

/// Precomputed memory alias facts of one operation in a run.
#[derive(Clone, Copy)]
struct AccessInfo {
    key: Option<MemKey>,
    region: Region,
    /// Fully exclusive home word (`loads == true`, outside SIMD): meets only itself.
    excl: Option<(Reg, i64)>,
}

/// Per-run memory model used by [`graph`] and [`all_mem_edges`].
struct Mem<'a> {
    view: &'a View<'a>,
    info: Vec<AccessInfo>,
    width: i64,
    private: bool,
    lat: i32,
}

/// Interning table for global symbol names within a run.
#[derive(Default)]
struct Syms<'a> {
    ids: BTreeMap<&'a str, usize>,
}

impl<'a> Syms<'a> {
    // TRLC-LINKS: REQ-TC-556
    fn id(&mut self, name: &'a str) -> usize {
        let next = self.ids.len();
        *self.ids.entry(name).or_insert(next)
    }
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Registers defined anywhere in `ops`.
fn run_defs(ops: &[MI]) -> BTreeSet<Reg> {
    ops.iter().flat_map(|mi| mi.defs_uses().0).collect()
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Base register of an address, if it addresses through one.
fn addr_base(a: &Addr) -> Option<Reg> {
    match a {
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) => Some(*r),
        Addr::Abs(..) | Addr::Slot(..) => None,
    }
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Whether `a` addresses through I6/I7, a frame window, or an applied frame stream.
fn is_framey(mf: &MFunc, a: &Addr) -> bool {
    let fp = |r: Reg| matches!(r, Reg::I(6 | 7));
    if frame(a) {
        return true;
    }
    let Some(b) = addr_base(a) else {
        return false;
    };
    mf.windows.iter().any(|w| w.0 == b && fp(w.1))
        || mf.fstreams.iter().any(|f| f.applied && f.index == b)
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Unique `(base, offset)` window of `r` when neither `r` nor `base` is written in the run.
fn unique_window(mf: &MFunc, written: &BTreeSet<Reg>, r: Reg) -> Option<(Reg, i32)> {
    let mut it = mf.windows.iter().filter(|w| w.0 == r);
    let &(_, base, c) = it.next()?;
    let unique = it.next().is_none();
    (unique && !written.contains(&r) && !written.contains(&base)).then_some((base, c))
}

/// Helper state for constructing [`AccessInfo`] across a run.
struct InfoCx<'a> {
    cx: &'a Cx<'a>,
    view: &'a View<'a>,
    written: BTreeSet<Reg>,
    syms: Syms<'a>,
}

impl<'a> InfoCx<'a> {
    // TRLC-LINKS: REQ-TC-503, REQ-TC-556
    /// Canonical key of plain access `a` at part `k` (unwindowed when safe, or `Abs`).
    fn canon_key(&mut self, k: usize, a: &'a Addr) -> Option<MemKey> {
        if let Addr::Abs(sym, off) = a {
            return Some(MemKey::Abs(self.syms.id(sym), i64::from(*off)));
        }
        let (r, o) = self.view.key(k)?;
        match unique_window(self.cx.mf, &self.written, r) {
            Some((base, c)) => Some(MemKey::Reg(base, o + i64::from(c))),
            None => Some(MemKey::Reg(r, o)),
        }
    }

    // TRLC-LINKS: REQ-TC-503, REQ-TC-517, REQ-TC-556
    /// Computes alias info for part `k`.
    fn access_info(&mut self, k: usize, mi: &'a MI) -> AccessInfo {
        let Some(a) = access(mi) else {
            return AccessInfo {
                key: None,
                region: Region::Unknown,
                excl: None,
            };
        };
        let key = self.canon_key(k, a);
        let region = region_of(self.cx, (a, key, &mut self.syms));
        let excl = excl_word(self.cx, a, key);
        AccessInfo { key, region, excl }
    }
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Whether plain access `a` (with canonical key `key`) addresses a word of the own frame.
fn is_own_frame(a: &Addr, key: Option<MemKey>) -> bool {
    let i6_own = matches!(key, Some(MemKey::Reg(Reg::I(6), o)) if o <= 0);
    let i7_off = matches!(a, Addr::Off(..)) && matches!(key, Some(MemKey::Reg(Reg::I(7), _)));
    i6_own || i7_off || matches!(a, Addr::Off(Reg::I(7), _))
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-556
/// Region classification of a plain access `a`.
fn region_of<'a>(
    cx: &'a Cx<'a>,
    (a, key, syms): (&'a Addr, Option<MemKey>, &mut Syms<'a>),
) -> Region {
    let framey = is_framey(cx.mf, a);
    let obj = crate::peep::object_of(a, cx.objs);
    if !framey {
        if let Some(s) = obj.filter(|s| crate::slotfill::is_priv_table_sym(s)) {
            return Region::PrivTable(syms.id(s));
        }
    }
    let global = obj.map(|s| syms.id(s));
    match (framey, global) {
        (true, Some(_)) => Region::Unknown,
        (true, None) if is_own_frame(a, key) => Region::OwnFrame,
        (true, None) => Region::OtherFrame,
        (false, Some(g)) => Region::Global(g),
        (false, None) => Region::NonFrame,
    }
}

// TRLC-LINKS: REQ-TC-517, REQ-TC-556
/// Full exclusive home word (`loads == true`, outside SIMD) of plain `Off` access `a`.
fn excl_word(cx: &Cx, a: &Addr, key: Option<MemKey>) -> Option<(Reg, i64)> {
    if cx.simd || !matches!(a, Addr::Off(..)) {
        return None;
    }
    let Some(MemKey::Reg(b, o)) = key else {
        return None;
    };
    let o32 = i32::try_from(o).ok()?;
    (cx.excl.get(&(b, o32)) == Some(&true)).then_some((b, o))
}

impl<'a> Mem<'a> {
    // TRLC-LINKS: REQ-TC-503, REQ-TC-517, REQ-TC-556
    fn new(cx: &'a Cx<'a>, view: &'a View<'a>, ops: &'a [MI]) -> Mem<'a> {
        let mut icx = InfoCx {
            cx,
            view,
            written: run_defs(ops),
            syms: Syms::default(),
        };
        let info = ops
            .iter()
            .enumerate()
            .map(|(k, mi)| icx.access_info(k, mi))
            .collect();
        Mem {
            view,
            info,
            width: if cx.simd { 2 } else { 1 },
            private: cx.private,
            lat: crate::target::machine().latency(Dep::Memory),
        }
    }

    // TRLC-LINKS: REQ-TC-503, REQ-TC-517, REQ-TC-556
    /// Whether two memory accesses `a` and `b` may touch a common word (symmetric).
    fn meet(&self, a: usize, b: usize) -> bool {
        let (x, y) = (self.info[a], self.info[b]);
        if let Some((eb, eo)) = x.excl {
            return y.key == Some(MemKey::Reg(eb, eo));
        }
        if let Some((eb, eo)) = y.excl {
            return x.key == Some(MemKey::Reg(eb, eo));
        }
        if !self.keys_meet(x.key, y.key) {
            return false;
        }
        self.regions_meet(x.region, y.region)
    }

    // TRLC-LINKS: REQ-TC-556
    /// Whether keys `kx` and `ky` are not known to be separated by at least `self.width`.
    fn keys_meet(&self, kx: Option<MemKey>, ky: Option<MemKey>) -> bool {
        match (kx, ky) {
            (Some(MemKey::Reg(x, o)), Some(MemKey::Reg(y, p))) if x == y => {
                (o - p).abs() < self.width
            }
            (Some(MemKey::Abs(s1, o)), Some(MemKey::Abs(s2, p))) => {
                s1 == s2 && (o - p).abs() < self.width
            }
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-503, REQ-TC-556
    /// Whether regions `rx` and `ry` may overlap.
    fn regions_meet(&self, rx: Region, ry: Region) -> bool {
        use Region::*;
        match (rx, ry) {
            (PrivTable(a), PrivTable(b)) => a == b,
            (PrivTable(_), _) | (_, PrivTable(_)) => false,
            (OwnFrame | OtherFrame, Global(_)) | (Global(_), OwnFrame | OtherFrame) => false,
            (Global(a), Global(b)) => a == b,
            (OwnFrame, NonFrame) | (NonFrame, OwnFrame) => !self.private,
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// Store `s` covers the earlier access `a`: `s` meets `a`, and every future access `c`
    /// that `a` may meet is also met by `s`.
    fn covers(&self, s: usize, a: usize) -> bool {
        self.meet(a, s) && info_covers(self.info[s], self.info[a])
    }

    // TRLC-LINKS: REQ-TC-556
    /// Reduced memory edges from uncovered earlier accesses only.
    fn edges(&self, n: usize) -> Vec<(usize, usize, i32)> {
        let (mut stores, mut loads): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
        let mut out = Vec::new();
        for b in 0..n {
            let Some(store) = self.view.mem(b) else {
                continue;
            };
            let earlier = stores.iter().chain(if store { &loads[..] } else { &[] });
            out.extend(
                earlier
                    .filter(|&&a| self.meet(a, b))
                    .map(|&a| (a, b, self.lat)),
            );
            if store {
                stores.retain(|&a| !self.covers(b, a));
                loads.retain(|&a| !self.covers(b, a));
                stores.push(b);
            } else {
                loads.push(b);
            }
        }
        out
    }

    // TRLC-LINKS: REQ-TC-556
    /// All pairwise memory edges (reference for tests).
    #[cfg(test)]
    fn all_edges(&self, n: usize) -> Vec<(usize, usize, i32)> {
        (0..n)
            .flat_map(|a| (a + 1..n).map(move |b| (a, b)))
            .filter(|&(a, b)| self.pair_mem_edge(a, b))
            .map(|(a, b)| (a, b, self.lat))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-556
    #[cfg(test)]
    fn pair_mem_edge(&self, a: usize, b: usize) -> bool {
        let Some((sa, sb)) = self.view.mem(a).zip(self.view.mem(b)) else {
            return false;
        };
        (sa || sb) && self.meet(a, b)
    }
}

// TRLC-LINKS: REQ-TC-556
/// Whether store info `xs` covers earlier access info `xa`.
fn info_covers(xs: AccessInfo, xa: AccessInfo) -> bool {
    match (xs.excl, xa.excl) {
        (Some(es), Some(ea)) => es == ea && xs.key == xa.key,
        (None, None) => plain_covers(xs, xa),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-556
/// Whether non-exclusive store info `xs` covers non-exclusive access info `xa`.
fn plain_covers(xs: AccessInfo, xa: AccessInfo) -> bool {
    let key_ok = xs.key.is_none() || xs.key == xa.key;
    let reg_ok = xs.region == Region::Unknown || xs.region == xa.region;
    key_ok && reg_ok
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-517, REQ-TC-556, REQ-TC-605, REQ-TC-640
/// The dependences of the parts `ops` the schedule needs (module comment); `None` when the
/// run has a rebased access (the caller falls back to every pair).
pub(super) fn graph(cx: &Cx, ops: &[MI]) -> Option<Vec<(usize, usize, i32)>> {
    let view = View::new(cx.mf, ops);
    if view.rebased() {
        return None;
    }
    let mem = Mem::new(cx, &view, ops);
    let mut out: Vec<(usize, usize, i32)> = view.fixed().to_vec();
    out.extend(view.reg_edges());
    out.extend(mem.edges(ops.len()));
    if !crate::target::cpu().has_dp() {
        extend_flag_order(ops, &mut out);
    }
    Some(out)
}

// TRLC-LINKS: REQ-TC-640
/// On ADSP-2146x (1-cycle compute latency), preserves the relative order of consecutive
/// ALU-flag writers and consecutive shifter-flag writers so every post-scheduled run matches
/// the MIR validator's sticky-flag model without impeding MUL+ALU pairing (`MUL` writes no
/// status flags, PGR 3-13).
pub(super) fn extend_flag_order(ops: &[MI], out: &mut Vec<(usize, usize, i32)>) {
    let (mut last_alu, mut last_shift) = (None, None);
    for (i, mi) in ops.iter().enumerate() {
        let (alu, shift) = flag_writes(mi);
        if alu {
            push_chain(&mut last_alu, i, out);
        }
        if shift {
            push_chain(&mut last_shift, i, out);
        }
    }
}

// TRLC-LINKS: REQ-TC-640
fn push_chain(last: &mut Option<usize>, cur: usize, out: &mut Vec<(usize, usize, i32)>) {
    if let Some(prev) = *last {
        out.push((prev, cur, crate::target::machine().latency(Dep::Output)));
    }
    *last = Some(cur);
}

// TRLC-LINKS: REQ-TC-640
/// `(writes_alu_flags, writes_shift_flags)` for a single MIR part (`PGR 3-13`, matching
/// `sharc-cc-tv`'s status model).
fn flag_writes(mi: &MI) -> (bool, bool) {
    let MI::Comp(_, k) = mi else {
        return (false, false);
    };
    match k {
        Comp::Op2(Op2::Mul(..) | Op2::FMul, ..)
        | Comp::MrMul(..)
        | Comp::MrMac(..)
        | Comp::MrSat(..)
        | Comp::MrRnd(..)
        | Comp::MrSatTo(..)
        | Comp::MrClear(..)
        | Comp::MrRead(..)
        | Comp::MrWrite(..)
        | Comp::Dp(crate::dp::DpKind::Mul, _) => (false, false),
        Comp::Op2(Op2::Lshift | Op2::Ashift | Op2::Rot, ..)
        | Comp::Btst(..)
        | Comp::Op1(
            Op1::LshiftI(_)
            | Op1::AshiftI(_)
            | Op1::RotI(_)
            | Op1::Fext(..)
            | Op1::Fdep(..)
            | Op1::BsetI(_)
            | Op1::BclrI(_)
            | Op1::Leftz,
            ..,
        ) => (false, true),
        Comp::Fixup(..) => (true, true),
        _ => (true, false),
    }
}

// TRLC-LINKS: REQ-TC-503, REQ-TC-517, REQ-TC-556, REQ-TC-640
/// All pairwise dependences under the same memory model as [`graph`] (used by tests).
#[cfg(test)]
fn all_graph(cx: &Cx, ops: &[MI]) -> Vec<(usize, usize, i32)> {
    let view = View::new(cx.mf, ops);
    let mem = Mem::new(cx, &view, ops);
    let mut out: Vec<(usize, usize, i32)> = view.fixed().to_vec();
    let pairs = (0..ops.len()).flat_map(|a| (a + 1..ops.len()).map(move |b| (a, b)));
    out.extend(pairs.filter_map(|p| view.lat(p).map(|l| (p.0, p.1, l))));
    out.extend(mem.all_edges(ops.len()));
    if !crate::target::cpu().has_dp() {
        extend_flag_order(ops, &mut out);
    }
    out
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-556
/// Per instruction of `seq`: the earlier instructions whose latency can delay it, with the
/// latency (module comment); `None` when an edge other than a register one could (a
/// rebased access, memory latency above 1).
pub(super) fn waits(cx: &Cx, seq: &[MI]) -> Option<Vec<Vec<(usize, i32)>>> {
    let mem_lat = crate::target::machine().latency(Dep::Memory);
    let parts = super::flatten(seq);
    let view = View::new(cx.mf, &parts);
    if view.rebased() || mem_lat > 1 {
        return None;
    }
    // The first part of every instruction, and one past the last.
    let mut start = vec![0usize];
    for mi in seq {
        start.push(start.last().copied().unwrap_or(0) + part_count(mi));
    }
    let reach = crate::sched::max_latency() as usize;
    let mut into: Vec<Vec<(usize, i32)>> = vec![Vec::new(); seq.len()];
    for (b, w) in into.iter_mut().enumerate() {
        for d in (1..reach).filter(|d| *d <= b) {
            w.extend(stalls(&view, (&start, b - d, b), d as i32));
        }
    }
    Some(into)
}

// TRLC-LINKS: REQ-TC-500, REQ-TC-556
/// The latencies above `d` of the register dependences of instruction `b` on instruction
/// `o` (`start`: first part of each instruction), as (o, latency).
fn stalls(view: &View, (start, o, b): (&[usize], usize, usize), d: i32) -> Vec<(usize, i32)> {
    let pairs =
        (start[b]..start[b + 1]).flat_map(|t| (start[o]..start[o + 1]).map(move |f| (f, t)));
    pairs
        .filter_map(|p| view.lat(p).filter(|l| *l > d))
        .map(|l| (o, l))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::{bundles_on, last_issue, waits as all_waits};
    use super::*;
    use crate::mir::{Cc, Comp, Imm, MFunc, Op2, Reg};
    use crate::peep::Objs;

    // TRLC-LINKS: REQ-TC-556
    /// A random part over R0-R7, I1-I4/I8/I10/I11/M4 and the frame: loads and stores through
    /// the frame (I6, I7), known globals (I2, Abs), struct windows (I8, I10, I11), unknown
    /// pointers (I3, I4 post-modified, M4 indexed), DAG writes, float ops and flags.
    fn part(next: &mut impl FnMut(u32) -> u32) -> MI {
        let r = |n: u32| Reg::R(n as u8);
        let (a, b, c) = (r(next(8)), r(next(8)), r(next(8)));
        match next(9) {
            0 | 1 => MI::Ld(a, false, address(next)),
            2 | 3 => MI::St(a, false, address(next)),
            4 => MI::Comp(None, Comp::Op2(Op2::FMul, a, b, c)),
            5 => MI::Comp(None, Comp::Op2(Op2::FAdd, a, b, c)),
            6 => MI::Comp(None, Comp::Comp(a, b)),
            7 => MI::Mov(Some(Cc::Lt), a, b),
            _ => register_write(next, (a, b)),
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// A random address exercising frame, globals, windows, exclusive words and unknown bases.
    fn address(next: &mut impl FnMut(u32) -> u32) -> Addr {
        let base_off = [
            (Reg::I(6), -(next(4) as i32) - 1),
            (Reg::I(7), next(3) as i32 + 1),
            (Reg::I(2), next(4) as i32),
            (Reg::I(8), next(4) as i32),
            (Reg::I(10), next(4) as i32),
            (Reg::I(11), next(4) as i32),
        ];
        match next(9) as usize {
            i @ 0..=5 => Addr::Off(base_off[i].0, base_off[i].1),
            6 => Addr::Abs("tbl".into(), next(3) as i32),
            7 => Addr::PostImm(Reg::I(4), 1),
            _ => Addr::PreM(Reg::I(1), Reg::M(4)),
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// A DAG register write (M4 from a data register, I3 from an immediate) or a copy.
    fn register_write(next: &mut impl FnMut(u32) -> u32, (a, b): (Reg, Reg)) -> MI {
        match next(3) {
            0 => MI::Mov(None, Reg::M(4), a),
            1 => MI::Li(Reg::I(3), Imm::Num(next(64))),
            _ => MI::Mov(None, a, b),
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// Checks one random run against all-pairs dependences and cycle counts.
    fn check_random_run(cx: &Cx, next: &mut impl FnMut(u32) -> u32) {
        let n = 2 + next(60) as usize;
        let ops: Vec<MI> = (0..n).map(|_| part(next)).collect();
        let reduced = graph(cx, &ops).expect("no rebased access");
        let new = bundles_on(cx.mf, &ops, &reduced);
        assert_eq!(
            new,
            bundles_on(cx.mf, &ops, &all_graph(cx, &ops)),
            "{ops:?}"
        );
        for seq in [ops.clone(), new.clone(), [new.clone(), new].concat()] {
            let fast = waits(cx, &seq).expect("register stalls only");
            assert_eq!(last_issue(&fast), last_issue(&all_waits(cx, &seq)));
        }
    }

    // TRLC-LINKS: REQ-TC-556
    /// On random runs at SHARC+ (both scalar with private frame/windows/exclusive and SIMD):
    /// the schedule on the reduced dependences ([`graph`]) equals the schedule on all of them,
    /// and [`waits`] equals the cycle count from all pairs.
    #[test]
    fn reduced_dependences_give_the_same_schedule_and_cycles() {
        let mut x = 0x2545_F491u32;
        let mut next = |m: u32| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x % m
        };
        crate::target::with(sharc_isa::target::Cpu::Adsp2156x, || {
            let mut mf = MFunc::default();
            mf.windows.push((Reg::I(10), Reg::I(8), 2));
            mf.windows.push((Reg::I(11), Reg::I(8), 10));
            let mut objs = Objs::new();
            objs.insert(Reg::I(2), "state".into());
            let mut excl = BTreeMap::new();
            excl.insert((Reg::I(8), 1), true);
            excl.insert((Reg::I(8), 3), false);
            for simd in [false, true] {
                let cx = Cx {
                    mf: &mf,
                    objs: &objs,
                    private: true,
                    excl: if simd { BTreeMap::new() } else { excl.clone() },
                    simd,
                };
                for _ in 0..250 {
                    check_random_run(&cx, &mut next);
                }
            }
        });
    }
}
