// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Slot filling (research DESIGN (a) SF-2): after packing, a data move that still takes an
//! instruction of its own (a *guest*: a load, a store or a register transfer) moves into the
//! free move slot of a computation (a *host*) elsewhere in its straight-line run, so its own
//! instruction disappears. `peep::pack` only merges neighbours; here a guest may move past
//! up to [`WINDOW`] instructions in either direction.
//!
//! Hosts stay where they are: computations keep their order (multiplier/ALU pairing is a
//! scheduling question of its own, decided before allocation). A guest moves up past an
//! instruction, or down past it, only when neither reads what the other writes, they write
//! no common register and their memory accesses are independent ([`Run::passes`]); it joins
//! a host when the bundle is encodable (`bundle::realize`) and the host neither writes what
//! the guest reads (moving up) nor reads what it writes (moving down): the one parallel
//! read that remains, of a value the other part overwrites, reads the value the original
//! order read (`MI::Multi`: all parts read the registers before any writes one).
//!
//! Memory: two accesses are independent when neither stores or their words certainly
//! differ: one base register with different offsets, two absolute addresses of different
//! globals or words, a global and a stack frame word (the stack region holds no globals,
//! docs/abi.md), or a frame word of a function whose frame address never leaves I6/I7 and
//! an access through any other pointer ([`frame_private`]). These are the facts the MIR
//! check (sharc-cc-tv) proves the result with; pointer objects (`peep::pointer_objects`)
//! are not used, as the check does not know them.
//!
//! A run keeps its new order only when it is shorter counting the DAG write-to-use stalls
//! (`crate::dag_stall`) it would add. Runs inside SIMD regions are left alone (a SISD move
//! there would also transfer its PEy half).

use crate::bundle;
use crate::mir::{Addr, MFunc, Reg, MI};
use crate::regs::Regs;
use std::collections::{BTreeMap, BTreeSet};

mod cache;
mod pair;
mod pmpair;
mod rebase;
mod simd_live;
mod simd_mf;

/// How many instructions a guest may move past, in either direction.
pub const WINDOW: usize = 64;

thread_local! {
    pub(crate) static FORCE: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
    pub(crate) static QUICK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-537
/// Runs `f` with slot filling in its quick form (the estimates of allocation trials,
/// crate::lib weighted_size): chains are kept without the comparison against the function
/// without them ([`run`]).
pub fn with_quick<T>(f: impl FnOnce() -> T) -> T {
    let old = QUICK.with(|c| c.replace(true));
    let r = f();
    QUICK.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-331
/// Runs `f` with slot filling forced on or off (tests: the environment is shared by threads).
pub fn with_slotfill<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = FORCE.with(|c| c.replace(Some(on)));
    let r = f();
    FORCE.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-505
/// Whether slot filling is on: by default on the ADSP-2146x, and on SHARC+ while its
/// post-allocation scheduler (crate::postsched) places the filled instructions by latency
/// (ADR-TC-SHARCPLUS-POSTSCHED); `SHARC_CC_SLOTFILL=0` turns it off (measurements), `=1` on;
/// [`with_slotfill`] overrides both.
pub fn enabled() -> bool {
    if let Some(on) = FORCE.with(std::cell::Cell::get) {
        return on;
    }
    match std::env::var("SHARC_CC_SLOTFILL").ok().as_deref() {
        Some("0") => false,
        Some("1") => true,
        _ => !crate::target::cpu().has_dp() || crate::postsched::enabled(),
    }
}

/// One memory access of an instruction.
#[derive(Clone, Debug)]
struct Acc {
    store: bool,
    /// Over the PM bus.
    pm: bool,
    addr: Addr,
    /// Relative to the frame or stack pointer, or through an index window of one.
    framey: bool,
    /// A word only accesses at this address touch (crate::spillhome::Exclusive), and
    /// whether other accesses do not read it either.
    excl: Option<bool>,
    /// Through the register of an applied frame stream (crate::fstream): the words it
    /// reaches, `(base, first offset, words)`.
    region: Option<(Reg, i32, i32)>,
    /// Compiler-private constant pool/stream table symbol ID (`.cpool`, `.cs<n><p|d>`):
    /// disjoint from every access to a different object or pointer.
    priv_sym: Option<usize>,
}

/// An instruction of a run: its parts (one, or a bundle's), registers and memory accesses.
#[derive(Clone, Debug)]
struct Item {
    parts: Vec<MI>,
    defs: Regs,
    uses: Regs,
    mem: Vec<Acc>,
    /// A move-only instruction that may move.
    guest: bool,
    /// Calls a run-time stub (a fix-up computation): nothing moves past it.
    stub: bool,
    /// Merged into another instruction.
    gone: bool,
}

/// Function-wide alias and liveness facts shared across runs of `mf`.
struct FillCtx {
    private: bool,
    data: BTreeMap<Reg, bool>,
    circular: BTreeSet<Reg>,
    priv_tables: BTreeMap<Reg, usize>,
    homes: crate::spillhome::ExclusiveIndex,
    live_out: Vec<u16>,
    live_out_simd: Vec<u16>,
    allowed_r: u16,
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-517, REQ-TC-641, REQ-TC-660
fn build_ctx(mf: &MFunc, quick: bool) -> FillCtx {
    let (live_out, allowed_r) = if quick {
        (Vec::new(), 0)
    } else {
        crate::postsched::live_out_and_allowed(mf)
    };
    let has_simd = !quick && mf.insts.iter().any(|m| matches!(m, MI::SimdOn(..)));
    let live_out_simd = if has_simd {
        simd_live::live_out_simd(mf)
    } else {
        Vec::new()
    };
    FillCtx {
        private: frame_private(mf),
        data: data_bases(mf),
        circular: crate::window::circular_regs(mf),
        priv_tables: priv_table_bases(mf),
        homes: crate::spillhome::ExclusiveIndex::of(mf),
        live_out,
        live_out_simd,
        allowed_r,
    }
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-517, REQ-TC-641, REQ-TC-660
// ENGMODEL-LINKS: SM-TC-SLOTFILL-RUN, STATE-SF-NEW-ORDER, STATE-SF-OLD-ORDER, TR-SF-NOT-COSTLIER, TR-SF-NOTHING-MOVED, TR-SF-COSTLIER, EVT-SM-SF-NOT-COSTLIER, EVT-SM-SF-COSTLIER
/// Fills the free move slots of the straight-line runs of `mf` (module doc).
pub fn run(mf: &mut MFunc) {
    if !enabled() {
        return;
    }
    let quick = QUICK.with(std::cell::Cell::get);
    let ctx = build_ctx(mf, quick);
    let (mut out, chained) = filled(mf, &ctx, pair::on("chain"));
    if chained && !quick {
        // An eviction chain takes moves out of the places where crate::dagdist would later
        // hide a DAG write's stall behind them: the function without chains, if it then costs
        // less.
        let (plain, _) = filled(mf, &ctx, false);
        if settled_cost(mf, &plain) < settled_cost(mf, &out) {
            out = plain;
        }
    }
    // Fewer instructions can still cost more: a PM-bus access whose cache set moved may
    // conflict now (crate::pm_cached); then the function keeps its order.
    let new = MFunc {
        insts: out,
        ..mf.clone()
    };
    if crate::ordered_cost(&new) <= crate::ordered_cost(mf) {
        mf.insts = new.insts;
    }
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-517, REQ-TC-537, REQ-TC-641
/// The instructions of `mf` with the free move slots of its straight-line runs filled
/// (eviction chains if `chains`), and whether a chain was made.
fn filled(mf: &MFunc, ctx: &FillCtx, chains: bool) -> (Vec<MI>, bool) {
    let old = &mf.insts;
    let mut out = Vec::with_capacity(old.len());
    let (mut k, mut simd, mut chained) = (0, false, false);
    while k < old.len() {
        let n = old[k..]
            .iter()
            .take_while(|m| crate::dagdist::simple(m))
            .count();
        if n == 0 {
            simd = simd_after(&old[k], simd);
            out.push(old[k].clone());
            k += 1;
            continue;
        }
        let excl = if simd {
            Exclusive::new()
        } else {
            ctx.homes.at(k)
        };
        let before = context_before(&old[..k]);
        let lo_tbl = if simd {
            &ctx.live_out_simd
        } else {
            &ctx.live_out
        };
        let lo = lo_tbl.get(k + n - 1).copied().unwrap_or(0xFFFF);
        let opts = RunOpts {
            excl: &excl,
            live_out: lo,
            simd,
            chains,
        };
        let run = fill((mf, ctx), opts, (&before, &old[k..k + n]));
        match run {
            Some((v, c)) => {
                out.extend(v);
                chained |= c;
            }
            None => out.extend_from_slice(&old[k..k + n]),
        }
        k += n;
    }
    (out, chained)
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-537
/// [`crate::ordered_cost`] of `mf` with the instructions `insts` once crate::dagdist has
/// moved its DAG register writes (as the finished function will have them).
fn settled_cost(mf: &MFunc, insts: &[MI]) -> u64 {
    let mut m = MFunc {
        insts: insts.to_vec(),
        ..mf.clone()
    };
    crate::dagdist::run(&mut m);
    crate::ordered_cost(&m)
}

// TRLC-LINKS: REQ-TC-538
/// Stage `pmcache` (ADSP-2146x, after slot filling): moves PM-bus accesses out of cache sets
/// that miss in a loop (crate::slotfill::cache), kept when the estimate ([`crate::ordered_cost`])
/// does not rise. Not part of the estimates of allocation trials (compile time).
pub fn balance_pm_cache(mf: &mut MFunc) {
    if !enabled() || !pair::on("cache") || crate::target::cpu().has_dp() {
        return;
    }
    let (data, circular) = (data_bases(mf), crate::window::circular_regs(mf));
    let mut new = mf.clone();
    cache::balance(&mut new, (frame_private(mf), &data, &circular));
    if new.insts != mf.insts && crate::ordered_cost(&new) <= crate::ordered_cost(mf) {
        *mf = new;
    }
}

// TRLC-LINKS: REQ-TC-331
/// Whether the code after `mi` runs in SIMD mode (`simd`: before it).
fn simd_after(mi: &MI, simd: bool) -> bool {
    match mi {
        MI::SimdOn(..) => true,
        MI::SimdOff(_) => false,
        _ => simd,
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
/// Whether the stack frame of `mf` is private: no inline assembly, and no instruction copies
/// the frame or stack pointer (I6, I7) or an active frame window/stream register derived from
/// them into another register or memory, so no other pointer can reach the frame's words.
pub fn frame_private(mf: &MFunc) -> bool {
    let all: Vec<&MI> = mf
        .insts
        .iter()
        .flat_map(|m| match m {
            MI::Multi(v) => v.iter().collect(),
            m => vec![m],
        })
        .collect();
    let wins = frame_window_regs(mf);
    let k = all
        .iter()
        .position(|m| ends_prologue(m))
        .unwrap_or(all.len());
    all[k..].iter().all(|m| keeps_frame(mf, m, &wins)) && prologue_private(mf, &all[..k], &wins)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
/// Registers that hold a frame-based window (crate::window) or applied frame stream
/// (crate::fstream) somewhere in `mf`.
fn frame_window_regs(mf: &MFunc) -> BTreeSet<Reg> {
    let fp = |r: &Reg| matches!(r, Reg::I(6 | 7));
    mf.windows
        .iter()
        .filter(|w| fp(&w.1) && !fp(&w.0))
        .map(|w| w.0)
        .chain(mf.fstreams.iter().filter(|f| f.applied).map(|f| f.index))
        .collect()
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
/// First instruction that ends the straight-line prologue (before any branch or loop target).
fn ends_prologue(mi: &MI) -> bool {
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
    )
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
/// Checks the straight-line prologue tracking which window registers already hold a frame
/// address (before being initialized, a register still holds the caller's value to save).
fn prologue_private(mf: &MFunc, code: &[&MI], wins: &BTreeSet<Reg>) -> bool {
    let mut held = BTreeSet::new();
    for &mi in code {
        let made = match mi {
            MI::Modify(d, s, c)
                if wins.contains(d)
                    && (mf.windows.contains(&(*d, *s, *c)) || stream_set(mf, d, (s, *c))) =>
            {
                Some(*d)
            }
            _ => None,
        };
        if !keeps_frame(mf, mi, &held) {
            return false;
        }
        for r in mi.defs_uses().0 {
            held.remove(&r);
        }
        held.extend(made);
    }
    true
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-334, REQ-TC-463, REQ-TC-643
/// `mi` does not let the frame address escape ([`frame_private`]): an index window or frame
/// stream of the frame (crate::window, crate::fstream) is only an address base, so it may
/// not be copied out or stored once initialized (`held`).
fn keeps_frame(mf: &MFunc, mi: &MI, held: &BTreeSet<Reg>) -> bool {
    match mi {
        MI::Raw(_) | MI::Asm(_) | MI::SlotAddr(..) => false,
        MI::Modify(d, s, c) if is_window_init(mf, (*d, *s, *c)) => true,
        MI::Mov(_, d, s) | MI::Modify(d, s, _) | MI::ModifyM(d, s, _) => keeps_copy(*d, *s, held),
        MI::St(s, ..) | MI::StC(s, ..) => !holds_frame(s, held),
        MI::Ld(..) | MI::LdC(..) => true,
        _ => !mi.defs_uses().1.iter().any(|r| held.contains(r)),
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
fn holds_frame(r: &Reg, held: &BTreeSet<Reg>) -> bool {
    matches!(r, Reg::I(6 | 7)) || held.contains(r)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-643
fn keeps_copy(d: Reg, s: Reg, held: &BTreeSet<Reg>) -> bool {
    !holds_frame(&s, held) || (matches!(s, Reg::I(6 | 7)) && matches!(d, Reg::I(6 | 7)))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-334, REQ-TC-463, REQ-TC-643
fn is_window_init(mf: &MFunc, (d, s, c): (Reg, Reg, i32)) -> bool {
    mf.windows.contains(&(d, s, c)) || stream_set(mf, &d, (&s, c))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-463
/// `d = MODIFY(s, c)` sets the register of an applied frame stream (crate::fstream) to its
/// words: the register only addresses them.
fn stream_set(mf: &MFunc, d: &Reg, (s, c): (&Reg, i32)) -> bool {
    mf.fstreams
        .iter()
        .any(|f| f.applied && f.index == *d && f.at == Some((*s, c)))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-334
/// An address through an index window (crate::window) as the address through its base,
/// when the register serves one window only (else as it is).
fn unwindowed(mf: &MFunc, a: &Addr) -> Addr {
    let Addr::Off(r, o) = a else {
        return a.clone();
    };
    let mut facts = mf.windows.iter().filter(|w| w.0 == *r);
    match (facts.next(), facts.next()) {
        (Some((_, b, c)), None) => Addr::Off(*b, o + c),
        _ => a.clone(),
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-334, REQ-TC-463
/// The address is relative to the frame or stack pointer, or through an index window of
/// one of them.
fn framey(mf: &MFunc, a: &Addr) -> bool {
    let fp = |r: &Reg| matches!(r, Reg::I(6 | 7));
    let window = |r: &Reg| {
        mf.windows.iter().any(|w| w.0 == *r && fp(&w.1))
            || mf.fstreams.iter().any(|f| f.applied && f.index == *r)
    };
    frame_based(a)
        || matches!(a, Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) if window(r))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-660
/// A word (or `width`-word SIMD access) of the current stack frame: at or below the frame
/// pointer (I6), or relative to the stack pointer (I7).
fn frame_word(a: &Addr, width: i32) -> bool {
    matches!(a, Addr::Off(Reg::I(6), o) if *o + width - 1 <= 0)
        || matches!(a, Addr::Off(Reg::I(7), _))
}

// TRLC-LINKS: REQ-TC-332
/// Whether an address is relative to the frame or stack pointer.
fn frame_based(a: &Addr) -> bool {
    matches!(
        a,
        Addr::Off(Reg::I(6 | 7), _)
            | Addr::Post(Reg::I(6 | 7), _)
            | Addr::PostImm(Reg::I(6 | 7), _)
    )
}

// TRLC-LINKS: REQ-TC-332
/// Whether an access addresses a global by its absolute address.
fn global(a: &Acc) -> bool {
    matches!(a.addr, Addr::Abs(..))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-660
/// Two addresses touching `width` consecutive words (`1` scalar, `2` SIMD) certainly do not
/// overlap (same base or global with `|o1 - o2| >= width`, or distinct globals/slots).
fn addr_distinct_w(x: &Addr, y: &Addr, width: i32) -> bool {
    if width <= 1 {
        return crate::peep::addr_distinct(x, y);
    }
    let off = |a: &Addr| match a {
        Addr::Off(r, o) => Some((*r, *o)),
        Addr::Post(r, _) | Addr::PostImm(r, _) => Some((*r, 0)),
        _ => None,
    };
    let far = |o1: i32, o2: i32| (i64::from(o1) - i64::from(o2)).abs() >= i64::from(width);
    match (x, y) {
        (Addr::Abs(s1, o1), Addr::Abs(s2, o2)) => s1 != s2 || far(*o1, *o2),
        (Addr::Slot(s1, w1), Addr::Slot(s2, w2)) => s1 != s2 || far(*w1, *w2),
        _ => {
            matches!((off(x), off(y)), (Some((r1, o1)), Some((r2, o2))) if r1 == r2 && far(o1, o2))
        }
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-463, REQ-TC-517, REQ-TC-660
/// Two accesses (their addresses read with the same base register values) certainly touch
/// different words (`simd`: each access touches two consecutive words, PGR 6-27).
fn distinct((x, y): (&Acc, &Acc), (private, simd): (bool, bool)) -> bool {
    let width = if simd { 2 } else { 1 };
    if priv_table_apart(x, y) || addr_distinct_w(&x.addr, &y.addr, width) {
        return true;
    }
    if stream_apart_either(x, y, width) || frame_apart_either((x, y), (private, width)) {
        return true;
    }
    excl_either(x, y)
}

// TRLC-LINKS: REQ-TC-463, REQ-TC-660
fn stream_apart_either(x: &Acc, y: &Acc, width: i32) -> bool {
    stream_apart(x, y, width) || stream_apart(y, x, width)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-463, REQ-TC-660
fn frame_apart_either((x, y): (&Acc, &Acc), flags: (bool, i32)) -> bool {
    frame_apart((x, y), flags) || frame_apart((y, x), flags)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
fn priv_table_apart(x: &Acc, y: &Acc) -> bool {
    (x.priv_sym.is_some() || y.priv_sym.is_some()) && x.priv_sym != y.priv_sym
}

// TRLC-LINKS: REQ-TC-517
/// One of `x`, `y` is an exclusive word the other cannot touch ([`excl_apart`]).
fn excl_either(x: &Acc, y: &Acc) -> bool {
    excl_apart(x, y) || excl_apart(y, x)
}

// TRLC-LINKS: REQ-TC-517
/// `a` is an exclusive word and `b` an access at another address that does not touch it: a
/// store, or a load where no other access reads the word.
fn excl_apart(a: &Acc, b: &Acc) -> bool {
    a.excl
        .is_some_and(|loads| a.addr != b.addr && (b.store || loads))
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-463, REQ-TC-660
/// `a` is a frame word and `b` a global, or an access through a pointer other than the
/// frame's while the frame is `private`.
fn frame_apart((a, b): (&Acc, &Acc), (private, width): (bool, i32)) -> bool {
    let other = global(b) || private && !b.framey;
    (frame_word(&a.addr, width) || a.region.is_some()) && other
}

// TRLC-LINKS: REQ-TC-331
/// Whether an item accesses DM and whether it accesses PM.
fn buses(i: &Item) -> (bool, bool) {
    let space = |p: &MI| match p {
        MI::Ld(_, pm, _) | MI::St(_, pm, _) => Some(*pm),
        _ => None,
    };
    let spaces: Vec<bool> = i.parts.iter().filter_map(space).collect();
    (spaces.contains(&false), spaces.contains(&true))
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-461
/// Joining `x` and `y` would pair a DM with a PM access that were not paired before.
fn new_pair(x: &Item, y: &Item) -> bool {
    let ((xd, xp), (yd, yp)) = (buses(x), buses(y));
    let x_pm_y_dm = xp && yd;
    x_pm_y_dm || xd && yp
}

/// The memory block class of an access (ADR-TC-PMDATA-BLOCK): three known classes in three
/// different blocks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Block {
    /// The stack (the frame, or an index window of it).
    Stack,
    /// An object of the module in a default data section; `true`: `.pmdata`.
    Data(bool),
    /// Not known.
    Other,
}

// TRLC-LINKS: REQ-TC-461, REQ-TC-469
/// Index registers of `mf` that only ever hold an address inside a default-section object
/// ([`MFunc::data_syms`]) where they address memory, and whether those objects are in
/// `.pmdata`: every write sets one to such a symbol or copies another such register (all
/// of one kind) or steps it (MODIFY, a post-modify); writes in a returning block that no
/// access of the block reads afterwards (the epilogue's restores) do not count. None in a
/// function with assembly.
pub fn data_bases(mf: &MFunc) -> BTreeMap<Reg, bool> {
    if mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Raw(_) | MI::Asm(_)))
    {
        return BTreeMap::new();
    }
    let dead = dead_writes(mf);
    let writes: Vec<(Reg, Vec<&MI>)> = all_index_writes(mf, &dead).into_iter().collect();
    // Copies resolve once their source is known: grow the map to its fixpoint.
    let mut known = BTreeMap::new();
    loop {
        let next: BTreeMap<Reg, bool> = writes
            .iter()
            .filter_map(|(r, w)| data_kind(mf, &known, (*r, w)).map(|pm| (*r, pm)))
            .collect();
        if next == known {
            return known;
        }
        known = next;
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
/// Whether `s` is a compiler-private constant-stream symbol (`<fn>.cs<n><p|d>`).
fn is_cstream_sym(s: &str) -> bool {
    let Some((_, tail)) = s.rsplit_once(".cs") else {
        return false;
    };
    let Some(digits) = tail.strip_suffix('p').or_else(|| tail.strip_suffix('d')) else {
        return false;
    };
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
/// Whether `s` is a compiler-private constant pool or stream table whose address never escapes.
pub(crate) fn is_priv_table_sym(s: &str) -> bool {
    s.ends_with(".cpool") || is_cstream_sym(s)
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
fn priv_table_sym<'m>(writes: &[&'m MI], r: Reg) -> Option<&'m str> {
    let mut syms = BTreeSet::new();
    for m in writes.iter().copied().filter(|m| !steps(m, r)) {
        let MI::Li(d, crate::mir::Imm::Sym(s, _)) = m else {
            return None;
        };
        if *d != r || !is_priv_table_sym(s) {
            return None;
        }
        syms.insert(s.as_str());
    }
    (syms.len() == 1).then(|| *syms.iter().next().unwrap())
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
/// Maps index registers that only ever address one compiler-private constant pool or stream
/// table to a compact symbol ID.
fn priv_table_bases(mf: &MFunc) -> BTreeMap<Reg, usize> {
    if mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Raw(_) | MI::Asm(_)))
    {
        return BTreeMap::new();
    }
    let dead = dead_writes(mf);
    let writes = all_index_writes(mf, &dead);
    let mut ids: BTreeMap<&str, usize> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (&r, w) in &writes {
        if let Some(s) = priv_table_sym(w, r) {
            let next = ids.len();
            let id = *ids.entry(s).or_insert(next);
            out.insert(r, id);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
fn addr_index_reg(a: &Addr) -> Option<Reg> {
    match *a {
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) => Some(r),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
fn mark_item_priv_tables(it: &mut Item, priv_tables: &BTreeMap<Reg, usize>) {
    for a in &mut it.mem {
        a.priv_sym = addr_index_reg(&a.addr).and_then(|r| priv_tables.get(&r).copied());
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-053, REQ-TC-462
fn mark_priv_tables(items: &mut [Item], priv_tables: &BTreeMap<Reg, usize>) {
    if priv_tables.is_empty() {
        return;
    }
    for it in items {
        mark_item_priv_tables(it, priv_tables);
    }
}

// TRLC-LINKS: REQ-TC-461
/// For each index register but I6 and I7, the writes of it in `mf` that count for
/// [`data_bases`] (not in `dead`; a circular buffer set-up included), in program order: one
/// pass over the instructions for all registers.
fn all_index_writes<'m>(
    mf: &'m MFunc,
    dead: &BTreeSet<(usize, Reg)>,
) -> BTreeMap<Reg, Vec<&'m MI>> {
    let regs: Vec<Reg> = (0..16u8)
        .filter(|n| !matches!(n, 6 | 7))
        .map(Reg::I)
        .collect();
    let mut out: BTreeMap<Reg, Vec<&MI>> = regs.iter().map(|&r| (r, Vec::new())).collect();
    let parts = mf
        .insts
        .iter()
        .enumerate()
        .flat_map(|(k, mi)| parts(mi).into_iter().map(move |m| (k, m)));
    for (k, m) in parts {
        let defs = m.defs_uses().0;
        let written = regs.iter().filter(|&&r| {
            (matches!(m, MI::CircSet(i, ..) if *i == r) || defs.contains(&r))
                && !dead.contains(&(k, r))
        });
        for &r in written {
            out.entry(r).or_default().push(m);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-461, REQ-TC-469
/// Whether the index register `r`, written by `writes`, holds addresses of `.pmdata` objects
/// (`true`) or of other default-section objects; None if not known (`known`: the registers
/// known so far, for copies).
fn data_kind(mf: &MFunc, known: &BTreeMap<Reg, bool>, (r, writes): (Reg, &[&MI])) -> Option<bool> {
    let kinds: BTreeSet<Option<bool>> = writes
        .iter()
        .filter(|m| !steps(m, r))
        .map(|m| data_set(mf, m, r).or_else(|| copied(known, m, r)))
        .collect();
    match kinds.into_iter().collect::<Vec<_>>().as_slice() {
        [Some(pm)] => Some(*pm),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-469
/// If `mi` copies a register of `known` into the index register `r`: its kind.
fn copied(known: &BTreeMap<Reg, bool>, mi: &MI, r: Reg) -> Option<bool> {
    match mi {
        MI::Mov(None, d, s) if *d == r => known.get(s).copied(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-469
/// Per instruction of `mf`: whether it pairs a DM-bus with a PM-bus access that address one
/// known memory block ([`Block`], ADR-TC-PMDATA-BLOCK), which costs a cycle more (PGR 4-110).
/// Accesses of unknown blocks count as apart.
pub fn same_block_pairs(mf: &MFunc) -> Vec<bool> {
    let data = data_bases(mf);
    mf.insts
        .iter()
        .map(|mi| {
            let accs: Vec<Acc> = parts(mi)
                .into_iter()
                .filter_map(|m| access(mf, m))
                .collect();
            let side = |pm: bool| {
                let v = accs
                    .iter()
                    .filter(|a| a.pm == pm)
                    .map(|a| block_of(mf, &data, a));
                one_class(v.collect())
            };
            matches!((side(false), side(true)), (Some(d), Some(p)) if d == p)
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-461
/// The one known class of all of `v`, if any.
fn one_class(v: Vec<Block>) -> Option<Block> {
    match v.as_slice() {
        [b, rest @ ..] if *b != Block::Other && rest.iter().all(|x| x == b) => Some(*b),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-461
/// The block class of access `a` (`data`: [`data_bases`]).
fn block_of(mf: &MFunc, data: &BTreeMap<Reg, bool>, a: &Acc) -> Block {
    if a.framey {
        return Block::Stack;
    }
    match &a.addr {
        Addr::Abs(s, _) => mf
            .data_syms
            .get(s)
            .map_or(Block::Other, |pm| Block::Data(*pm)),
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) => {
            data.get(r).map_or(Block::Other, |pm| Block::Data(*pm))
        }
        _ => Block::Other,
    }
}

// TRLC-LINKS: REQ-TC-461
/// The parts of an instruction (a bundle's, or itself).
fn parts(mi: &MI) -> Vec<&MI> {
    match mi {
        MI::Multi(v) => v.iter().collect(),
        m => vec![m],
    }
}

// TRLC-LINKS: REQ-TC-461, REQ-TC-544
/// (instruction, index register) writes in blocks without successors that no later access
/// of the block addresses through (one backward pass per block, collecting the registers the
/// later accesses address through).
fn dead_writes(mf: &MFunc) -> BTreeSet<(usize, Reg)> {
    let g = crate::regalloc::cfg(mf);
    let mut out = BTreeSet::new();
    for (b, (s, e)) in g.blocks.iter().enumerate() {
        if !g.succs[b].is_empty() {
            continue;
        }
        let mut later: BTreeSet<Reg> = BTreeSet::new();
        for k in (*s..*e).rev() {
            let defs = mf.insts[k].defs_uses().0;
            out.extend(
                defs.into_iter()
                    .filter(|r| !later.contains(r))
                    .map(|r| (k, r)),
            );
            later.extend(crate::addr_uses(&mf.insts[k]));
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-461
/// If `mi` sets the index register `r` to a default-section symbol: whether in `.pmdata`.
fn data_set(mf: &MFunc, mi: &MI, r: Reg) -> Option<bool> {
    match mi {
        MI::Li(d, crate::mir::Imm::Sym(s, _)) if *d == r => mf.data_syms.get(s).copied(),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-461
/// `mi` moves the index register `r` within its object: `MODIFY(r, ..)` of itself or a
/// post-modify access through it that does not load `r` itself.
fn steps(mi: &MI, r: Reg) -> bool {
    let post = |a: &Addr| matches!(a, Addr::Post(b, _) | Addr::PostImm(b, _) if *b == r);
    match mi {
        MI::Modify(d, s, _) | MI::ModifyM(d, s, _) => *d == r && *s == r,
        MI::Ld(d, _, a) | MI::LdC(d, _, a) => post(a) && *d != r,
        MI::St(_, _, a) | MI::StC(_, _, a) => post(a),
        _ => false,
    }
}

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-331, REQ-TC-461
    /// Joining `x` and `y` would pair a DM with a PM access that were not paired before and
    /// may address one memory block (PGR 4-110: a cycle more). The accesses of each bus all
    /// of one known class ([`Block`]), the two classes different, lie in two blocks
    /// (ADR-TC-PMDATA-BLOCK, enforced by sharc-ld).
    fn new_dual_bus(&self, x: &Item, y: &Item) -> bool {
        if !new_pair(x, y) {
            return false;
        }
        let both = [x, y].map(|i| {
            i.mem
                .iter()
                .map(|a| (self.block(a), a.pm))
                .collect::<Vec<_>>()
        });
        let side = |pm: bool| -> Vec<Block> {
            both.iter()
                .flatten()
                .filter(|(_, p)| *p == pm)
                .map(|(b, _)| *b)
                .collect()
        };
        let pm_priv = [x, y]
            .iter()
            .flat_map(|i| &i.mem)
            .filter(|a| a.pm)
            .all(|a| a.priv_sym.is_some());
        match (one_class(side(false)), one_class(side(true))) {
            (Some(d), Some(p)) => d == p,
            (None, Some(Block::Data(true))) if pm_priv => false,
            _ => true,
        }
    }

    // TRLC-LINKS: REQ-TC-461
    /// The block class of access `a`.
    fn block(&self, a: &Acc) -> Block {
        block_of(self.mf, self.data, a)
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-660
/// The memory accesses of `x` and `y` may be reordered (or issued in one instruction).
fn mem_independent((x, y): (&[Acc], &[Acc]), flags: (bool, bool)) -> bool {
    if crate::hooks::inject::on("slotfill_ignore_memory") {
        return true;
    }
    x.iter().all(|a| {
        y.iter()
            .all(|b| !(a.store || b.store) || distinct((a, b), flags))
    })
}

impl Item {
    // TRLC-LINKS: REQ-TC-331, REQ-TC-660
    /// The run item of instruction `mi`.
    fn new(mf: &MFunc, mi: &MI, simd: bool) -> Item {
        let (defs, uses) = mi.defs_uses();
        let parts = match mi {
            MI::Multi(v) => v.clone(),
            m => vec![m.clone()],
        };
        let mem = parts.iter().filter_map(|p| access(mf, p)).collect();
        Item {
            guest: guest(mf, mi, simd),
            stub: crate::peep::is_call(mi),
            parts,
            defs,
            uses,
            mem,
            gone: false,
        }
    }

    // TRLC-LINKS: REQ-TC-331
    /// The instruction the item stands for.
    fn mi(&self) -> MI {
        match self.parts.as_slice() {
            [one] => one.clone(),
            v => MI::Multi(v.to_vec()),
        }
    }
}

// TRLC-LINKS: REQ-TC-332, REQ-TC-463
/// The memory access of a single instruction (window addresses as their base's).
fn access(mf: &MFunc, mi: &MI) -> Option<Acc> {
    let (store, pm, addr) = match mi {
        MI::Ld(_, pm, a) | MI::LdIf(_, _, pm, a) | MI::LdC(_, pm, a) => (false, *pm, a),
        MI::St(_, pm, a) | MI::StC(_, pm, a) => (true, *pm, a),
        _ => return None,
    };
    Some(Acc {
        store,
        pm,
        addr: unwindowed(mf, addr),
        framey: framey(mf, addr),
        excl: None,
        region: stream_region(mf, addr),
        priv_sym: None,
    })
}

// TRLC-LINKS: REQ-TC-463
/// The words an address through the register of an applied frame stream reaches
/// (crate::fstream: the loop addresses only the stream's words through it).
fn stream_region(mf: &MFunc, a: &Addr) -> Option<(Reg, i32, i32)> {
    let (Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _)) = a else {
        return None;
    };
    let f = mf.fstreams.iter().find(|f| f.applied && f.index == *r)?;
    let (b, o) = f.at?;
    Some((b, o, f.words as i32))
}

// TRLC-LINKS: REQ-TC-463, REQ-TC-660
/// `a` reaches only a frame stream's words and `b` is a frame-pointer access outside them.
fn stream_apart(a: &Acc, b: &Acc, width: i32) -> bool {
    let (Some((base, lo, n)), Addr::Off(r, o)) = (a.region, &b.addr) else {
        return false;
    };
    *r == base && (*o + width <= lo || lo + n <= *o)
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-462, REQ-TC-660
/// A move-only instruction that may move into a host: an unconditional load, store or
/// register transfer of a data register, or a pair of loads ([`dual_loads`]) (no index,
/// modify or system register is written other than by post-modify addressing, so no address
/// or mode changes with its place). In SIMD mode, only `R = R` register transfers move.
fn guest(mf: &MFunc, mi: &MI, simd: bool) -> bool {
    if let MI::Multi(v) = mi {
        return dual_loads(mf, v, simd);
    }
    bundle::move_kind(mf, mi).is_some() && guest_kind(mi, simd)
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-660
fn guest_kind(mi: &MI, simd: bool) -> bool {
    match mi {
        MI::Ld(Reg::R(_), ..) | MI::St(..) => true,
        MI::Mov(None, Reg::R(_), s) => !simd || matches!(s, Reg::R(_)),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-462, REQ-TC-660
/// A pair of loads into data registers in one instruction (a DM and a PM post-modify read,
/// crate::cstream), which moves into a host as one guest.
fn dual_loads(mf: &MFunc, parts: &[MI], simd: bool) -> bool {
    let refs: Vec<&MI> = parts.iter().collect();
    parts.len() == 2
        && parts
            .iter()
            .all(|p| matches!(p, MI::Ld(Reg::R(_), ..)) && guest(mf, p, simd))
        && bundle::shape_ok(mf, &refs)
}

/// Per-run options for [`fill`].
#[derive(Clone, Copy)]
struct RunOpts<'a> {
    excl: &'a Exclusive,
    live_out: u16,
    simd: bool,
    chains: bool,
}

/// A run being filled: its items.
struct Run<'a> {
    mf: &'a MFunc,
    items: Vec<Item>,
    private: bool,
    /// True when this straight-line run executes inside a `SimdOn..SimdOff` region.
    simd: bool,
    /// Index registers that only ever hold addresses of default-section objects
    /// ([`data_bases`]).
    data: &'a BTreeMap<Reg, bool>,
    /// Index registers that may step through a circular buffer: their steps wrap, so no
    /// constant offset makes up for one ([`Run::may_rebase`]).
    circular: &'a BTreeSet<Reg>,
    /// Writes that end the value of a renamed load's new register (item, register): they
    /// must keep writing it ([`Run::place_renamed`]).
    kills: Vec<(usize, Reg)>,
    /// The instructions just before the run (at most [`crate::dag_window`]): their DAG
    /// register writes stall the run's first instructions too.
    before: Vec<MI>,
    /// Conservative `R0..R15` (and `S0..S15` in SIMD) live-out bitmask at run exit.
    live_out: u16,
    /// `R0..R15` already written by `mf`, safe as exit-dead rename targets without altering
    /// callee-saved or `-fipa-ra` clobber sets.
    allowed_r: u16,
}

// TRLC-LINKS: REQ-TC-096, REQ-TC-537
/// The last [`crate::dag_window`] instructions of `prev` that emit code (labels, line and
/// liveness markers left out), in order.
fn context_before(prev: &[MI]) -> Vec<MI> {
    let w = crate::dag_window();
    let mut out: Vec<MI> = prev
        .iter()
        .rev()
        .filter(|m| !crate::is_marker(m))
        .take(w)
        .cloned()
        .collect();
    out.reverse();
    out
}

/// Direction of a guest's move.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Dir {
    Up,
    Down,
}

/// A renaming of a load's destination: the readers of the loaded value, the old and the new
/// register.
type Renaming<'r> = (&'r [usize], Reg, Reg);

/// One step while scanning forward for readers of a renamed load destination.
enum ReaderStep {
    Continue,
    Stop(usize),
    Abort,
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-517, REQ-TC-641, REQ-TC-660
// ENGMODEL-LINKS: STATE-SF-FILLING
/// The run `old` (after the instructions `before`) with guests in hosts (`ctx`: function
/// facts; `opts`: per-run exclusive homes, live-out mask, SIMD flag, eviction chains), if
/// any moved, and whether a chain was made.
fn fill(
    (mf, ctx): (&MFunc, &FillCtx),
    opts: RunOpts<'_>,
    (before, old): (&[MI], &[MI]),
) -> Option<(Vec<MI>, bool)> {
    let mut items: Vec<Item> = old.iter().map(|m| Item::new(mf, m, opts.simd)).collect();
    mark_exclusive(&mut items, opts.excl);
    mark_priv_tables(&mut items, &ctx.priv_tables);
    let pm_first = pair::on("pmfirst") && items.iter().any(|i| buses(i).1);
    if !opts.simd && !pm_first && !items.iter().any(|i| i.guest) {
        return None;
    }
    let mut r = Run {
        mf,
        items,
        private: ctx.private,
        simd: opts.simd,
        data: &ctx.data,
        circular: &ctx.circular,
        kills: Vec::new(),
        before: before.to_vec(),
        live_out: opts.live_out,
        allowed_r: ctx.allowed_r,
    };
    let (moved, chained) = fill_run(&mut r, (pm_first, opts), &ctx.priv_tables);
    moved.then(|| (r.listing(), chained))
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-660, REQ-TC-661
fn fill_run(
    r: &mut Run<'_>,
    (pm_first, opts): (bool, RunOpts<'_>),
    priv_tables: &BTreeMap<Reg, usize>,
) -> (bool, bool) {
    let mut placed = fill_initial(r, pm_first);
    let chained = opts.chains && r.place_all_evicting();
    let paired = opts.simd && simd_mf::pair_simd_run(r, priv_tables);
    if paired {
        placed |= fill_initial(r, pm_first);
    }
    (placed || chained || paired, chained)
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-660
fn fill_initial(r: &mut Run<'_>, pm_first: bool) -> bool {
    let pm = pm_first && r.pair_pm_reads();
    r.place_guests() || pm
}

// TRLC-LINKS: REQ-TC-331, REQ-TC-539
/// No register (but `skip`) is written by one of `x`, `y` and read or written by the other.
fn regs_apart(x: &Item, y: &Item, skip: Option<Reg>) -> bool {
    !meet(&x.defs, &y.uses, skip) && !meet(&x.uses, &y.defs, skip) && !meet(&x.defs, &y.defs, skip)
}

/// Exclusive home words of a run by (base, offset), with `loads` (crate::spillhome).
type Exclusive = BTreeMap<(Reg, i32), bool>;

// TRLC-LINKS: REQ-TC-517
/// Marks the accesses of `items` to the exclusive words `excl` (crate::spillhome).
fn mark_exclusive(items: &mut [Item], excl: &Exclusive) {
    for a in items.iter_mut().flat_map(|i| i.mem.iter_mut()) {
        a.excl = match a.addr {
            Addr::Off(b, o) => excl.get(&(b, o)).copied(),
            _ => None,
        };
    }
}

// TRLC-LINKS: REQ-TC-331
/// Whether two register lists share a register other than `skip`.
fn meet(a: &[Reg], b: &[Reg], skip: Option<Reg>) -> bool {
    a.iter().any(|r| Some(*r) != skip && b.contains(r))
}

impl Run<'_> {
    // TRLC-LINKS: REQ-TC-331
    /// Places every guest of the run, in order ([`Run::place`]); true if one was placed.
    fn place_guests(&mut self) -> bool {
        let mut placed = false;
        for g in 0..self.items.len() {
            let it = &self.items[g];
            if it.guest && !it.gone {
                placed |= self.place(g);
            }
        }
        placed
    }

    // TRLC-LINKS: REQ-TC-331
    /// The run's instructions.
    fn listing(&self) -> Vec<MI> {
        self.items
            .iter()
            .filter(|i| !i.gone)
            .map(Item::mi)
            .collect()
    }

    // ENGMODEL-LINKS: TR-SF-STAY, EVT-SM-SF-NO-SLOT
    // TRLC-LINKS: REQ-TC-331
    /// Places guest `g` into the nearest host in its preferred direction (loads up, the
    /// rest down), else in the other, else as a renamed load; true if placed.
    fn place(&mut self, g: usize) -> bool {
        let first = if self.items[g].mem.iter().any(|a| !a.store) {
            Dir::Up
        } else {
            Dir::Down
        };
        let other = if first == Dir::Up { Dir::Down } else { Dir::Up };
        [first, other].into_iter().any(|d| self.place_dir(g, d)) || self.place_renamed(g)
    }

    // TRLC-LINKS: REQ-TC-331
    /// The live items from `g` in direction `d`, at most [`WINDOW`] positions away.
    fn walk(&self, g: usize, d: Dir) -> Vec<usize> {
        let ks: Vec<usize> = match d {
            Dir::Up => (g.saturating_sub(WINDOW)..g).rev().collect(),
            Dir::Down => (g + 1..self.items.len().min(g + 1 + WINDOW)).collect(),
        };
        ks.into_iter().filter(|k| !self.items[*k].gone).collect()
    }

    // TRLC-LINKS: REQ-TC-331
    /// Walks from `g` in direction `d` and merges `g` into the first host that takes it
    /// without adding stall cycles, while `g` may pass the instructions on the way.
    fn place_dir(&mut self, g: usize, d: Dir) -> bool {
        let orig = self.items[g].clone();
        let mut log = Vec::new();
        for j in self.walk(g, d) {
            if self.try_host(g, j, d) {
                return true;
            }
            // (also with offsets rebased past a post-modify, its own or the guest's)
            if !self.advance((g, j), (d, None), &mut log) {
                break;
            }
        }
        self.items[g] = orig;
        self.roll_back(log);
        false
    }

    // ENGMODEL-LINKS: TR-SF-PLACE, EVT-SM-SF-HOST-FOUND
    // TRLC-LINKS: REQ-TC-331
    /// Merges guest `g` into host `h` (reached in direction `d`) if it joins and pays.
    fn try_host(&mut self, g: usize, h: usize, d: Dir) -> bool {
        let Some(parts) = self.joins(g, h, d) else {
            return false;
        };
        if !self.merge_pays(g, h, &parts) {
            return false;
        }
        self.merge(g, h, parts);
        true
    }

    // ENGMODEL-LINKS: TR-SF-RENAME, EVT-SM-SF-FREE-REGISTER
    // TRLC-LINKS: REQ-TC-333
    /// Places load `g` upwards with its destination `Rk` renamed: walking up past
    /// instructions that conflict with it only through `Rk`, the first host it joins with
    /// `Rk` renamed to a register free from there to the loaded value's end
    /// ([`Run::free_reg`]) takes it, and the loaded value's reads follow the new name.
    fn place_renamed(&mut self, g: usize) -> bool {
        let Some((rk, readers, end)) = self.renamable(g) else {
            return false;
        };
        let mut log = Vec::new();
        for j in self.walk(g, Dir::Up) {
            let Some((rj, kill)) = self.free_reg(rk, (j, end)) else {
                break;
            };
            if self.try_renamed_host(g, j, (&readers, rk, rj)) {
                self.record_kill(kill, rj);
                return true;
            }
            if !self.advance((g, j), (Dir::Up, Some(rk)), &mut log) {
                break;
            }
        }
        self.roll_back(log);
        false
    }

    // TRLC-LINKS: REQ-TC-333
    /// Load `g`'s data register, the readers of its value and the item that writes the
    /// register next, if its destination may be renamed: a data register load whose write
    /// no earlier renaming relies on ([`Run::kills`]) and whose register is written again in
    /// the run.
    fn renamable(&self, g: usize) -> Option<(Reg, Vec<usize>, usize)> {
        let [MI::Ld(rk @ Reg::R(_), ..)] = self.items[g].parts.as_slice() else {
            return None;
        };
        if self.kills.contains(&(g, *rk)) {
            return None;
        }
        let (readers, end) = self.value_readers(g, *rk)?;
        Some((*rk, readers, end))
    }

    // TRLC-LINKS: REQ-TC-333
    /// Renames load `g` and its value's readers as `ren` says and merges it into host `h`;
    /// undone (false) when `h` does not take it.
    fn try_renamed_host(&mut self, g: usize, h: usize, ren: Renaming) -> bool {
        let Some(undo) = self.rename(g, ren) else {
            return false;
        };
        if self.try_host(g, h, Dir::Up) {
            return true;
        }
        for (k, item) in undo {
            self.items[k] = item;
        }
        false
    }

    // TRLC-LINKS: REQ-TC-333
    /// A data register other than `rk` that no live item in `lo..=end` touches and whose
    /// next access after `end` writes it without reading it (its old value is dead), and
    /// that write's item.
    fn free_reg(&self, rk: Reg, (lo, end): (usize, usize)) -> Option<(Reg, usize)> {
        (0..16)
            .map(Reg::R)
            .filter(|r| *r != rk)
            .find_map(|r| self.free_over(r, (lo, end)).map(|k| (r, k)))
    }

    // TRLC-LINKS: REQ-TC-333
    /// Renames in load `g` (its write) and in the readers (their reads) as `ren` says; `None`
    /// (nothing changed) if an item refuses ([`Run::renamed`]). Returns the changed items'
    /// previous states.
    fn rename(&mut self, g: usize, (readers, rk, rj): Renaming) -> Option<Vec<(usize, Item)>> {
        let mut new = Vec::new();
        for &k in std::iter::once(&g).chain(readers) {
            new.push((k, self.renamed(k, (rk, rj), k == g)?));
        }
        let undo = new
            .into_iter()
            .map(|(k, it)| (k, std::mem::replace(&mut self.items[k], it)))
            .collect();
        Some(undo)
    }

    // TRLC-LINKS: REQ-TC-333, REQ-TC-641
    /// Records an intra-run kill site (`kill != usize::MAX`) for renamed destination `rj`.
    fn record_kill(&mut self, kill: usize, rj: Reg) {
        if kill != usize::MAX {
            self.kills.push((kill, rj));
        }
    }

    // TRLC-LINKS: REQ-TC-641
    /// Whether `r` is provably dead at the end of this straight-line run.
    fn dead_at_exit(&self, r: Reg) -> bool {
        matches!(r, Reg::R(n) if n < 16 && (self.live_out & (1u16 << n)) == 0)
    }

    // TRLC-LINKS: REQ-TC-641
    /// Whether `r` is already written elsewhere in `mf` (safe for exit-dead renaming).
    fn allowed_rename(&self, r: Reg) -> bool {
        matches!(r, Reg::R(n) if n < 16 && (self.allowed_r & (1u16 << n)) != 0)
    }

    // TRLC-LINKS: REQ-TC-660
    /// Whether `it` unconditionally overwrites `r` (and its PEy shadow `S` in SIMD mode).
    fn full_def(&self, it: &Item, r: Reg) -> bool {
        it.parts
            .iter()
            .any(|p| simd_live::part_full_r_def(p, r, self.simd))
    }

    // TRLC-LINKS: REQ-TC-333, REQ-TC-641, REQ-TC-660
    /// The live items after `g` that read the value `g` loads into `rk`, and the item that
    /// writes `rk` next (or its last reader when `rk` is dead at run exit); `None` if `rk`
    /// may stay live after the run, crosses a stub, or hits a non-SIMD-renamable op.
    fn value_readers(&self, g: usize, rk: Reg) -> Option<(Vec<usize>, usize)> {
        let mut readers = Vec::new();
        for k in (g + 1..self.items.len()).filter(|k| !self.items[*k].gone) {
            match self.step_reader(k, rk, &mut readers) {
                ReaderStep::Continue => {}
                ReaderStep::Stop(end) => return Some((readers, end)),
                ReaderStep::Abort => return None,
            }
        }
        let end = readers.last().copied().unwrap_or(g);
        self.dead_at_exit(rk).then_some((readers, end))
    }

    // TRLC-LINKS: REQ-TC-333, REQ-TC-660
    fn step_reader(&self, k: usize, rk: Reg, readers: &mut Vec<usize>) -> ReaderStep {
        let it = &self.items[k];
        if it.stub || !self.simd_use_ok(it, rk) {
            return ReaderStep::Abort;
        }
        if it.uses.contains(&rk) {
            readers.push(k);
        }
        if !it.defs.contains(&rk) {
            return ReaderStep::Continue;
        }
        if self.simd && !self.full_def(it, rk) {
            ReaderStep::Abort
        } else {
            ReaderStep::Stop(k)
        }
    }

    // TRLC-LINKS: REQ-TC-660
    fn simd_use_ok(&self, it: &Item, rk: Reg) -> bool {
        !self.simd || !it.uses.contains(&rk) || it.parts.iter().all(simd_live::simd_renamable_use)
    }

    // TRLC-LINKS: REQ-TC-333, REQ-TC-641, REQ-TC-660
    fn overwrites_cleanly(&self, k: usize, r: Reg) -> bool {
        let it = &self.items[k];
        let simd_ok = !self.simd || self.full_def(it, r);
        !it.stub && !it.uses.contains(&r) && simd_ok
    }

    // TRLC-LINKS: REQ-TC-333, REQ-TC-641, REQ-TC-660
    /// The first live item after `end` touching `r`, if it writes `r` without reading it
    /// (or `usize::MAX` when `r` is untouched to run exit, dead at exit, and allowed), and
    /// no live item in `lo..=end` touches `r` (`r`'s value is dead from `lo` to `end`).
    fn free_over(&self, r: Reg, (lo, end): (usize, usize)) -> Option<usize> {
        let touches = |it: &Item| it.stub || it.defs.contains(&r) || it.uses.contains(&r);
        let live = |k: &usize| !self.items[*k].gone;
        if (lo..=end).filter(live).any(|k| touches(&self.items[k])) {
            return None;
        }
        let next = (end + 1..self.items.len())
            .filter(live)
            .find(|k| touches(&self.items[*k]));
        if crate::hooks::inject::on("slotfill_rename_live") {
            return Some(next.unwrap_or(usize::MAX));
        }
        match next {
            Some(k) => self.overwrites_cleanly(k, r).then_some(k),
            None => (self.dead_at_exit(r) && self.allowed_rename(r)).then_some(usize::MAX),
        }
    }

    // TRLC-LINKS: REQ-TC-333
    /// Item `k` with `rk` renamed to `rj`: in its writes too when `def` (the load), else
    /// in its reads only; `None` if a read of `rk` remains (an implicit one) or the bundle
    /// is no longer encodable.
    fn renamed(&self, k: usize, (rk, rj): (Reg, Reg), def: bool) -> Option<Item> {
        let mut it = self.items[k].clone();
        for p in &mut it.parts {
            p.map_regs(&mut |r, is_def| if r == rk && (def || !is_def) { rj } else { r });
        }
        if it.parts.len() > 1 {
            it.parts = bundle::realize(self.mf, &it.parts)?;
        }
        let (defs, uses) = it.mi().defs_uses();
        if uses.contains(&rk) {
            return None;
        }
        (it.defs, it.uses) = (defs, uses);
        Some(it)
    }

    // TRLC-LINKS: REQ-TC-331, REQ-TC-333
    /// Guest `g` may move past `j` (either way): `j` calls no stub, no register (but
    /// `skip`, a destination about to be renamed) is written by one and read or written by
    /// the other, and their memory accesses are independent.
    fn passes(&self, g: usize, j: usize, skip: Option<Reg>) -> bool {
        self.item_passes(&self.items[g], &self.items[j], skip)
    }

    // TRLC-LINKS: REQ-TC-331, REQ-TC-537, REQ-TC-660
    /// Item `x` may move past item `y` ([`Run::passes`] for items not, or no longer, in the run).
    fn item_passes(&self, x: &Item, y: &Item, skip: Option<Reg>) -> bool {
        !y.stub
            && regs_apart(x, y, skip)
            && mem_independent((&x.mem, &y.mem), (self.private, self.simd))
    }

    // TRLC-LINKS: REQ-TC-331
    /// The encodable bundle of host `h` with guest `g` arriving from direction `d`, if `g`
    /// may join it ([`Run::may_join`]). The parts are listed in a valid sequential reading:
    /// the host first when the guest came up (the host may read what the guest overwrites),
    /// the guest first when it came down.
    fn joins(&self, g: usize, h: usize, d: Dir) -> Option<Vec<MI>> {
        self.item_joins(&self.items[g], &self.items[h], d)
    }

    // TRLC-LINKS: REQ-TC-331, REQ-TC-537
    /// [`Run::joins`] for items not, or no longer, in the run: guest `x` into host `y`.
    fn item_joins(&self, x: &Item, y: &Item, d: Dir) -> Option<Vec<MI>> {
        if !self.may_join(x, y, d) {
            return None;
        }
        let parts: Vec<MI> = match d {
            Dir::Up => y.parts.iter().chain(&x.parts).cloned().collect(),
            Dir::Down => x.parts.iter().chain(&y.parts).cloned().collect(),
        };
        bundle::realize(self.mf, &parts)
    }

    // TRLC-LINKS: REQ-TC-331, REQ-TC-660
    /// Guest `x` may share an instruction with host `y`: the host calls no stub, does not
    /// write what the guest reads (moving up) nor read what the guest writes (moving down),
    /// they write no common register, their memory accesses are independent and no new
    /// DM/PM pair forms in one memory block ([`Run::new_dual_bus`]).
    fn may_join(&self, x: &Item, y: &Item, d: Dir) -> bool {
        let order_ok = match d {
            Dir::Up => !meet(&y.defs, &x.uses, None),
            Dir::Down => !meet(&y.uses, &x.defs, None),
        };
        let regs_ok = order_ok && !y.stub && !meet(&x.defs, &y.defs, None);
        regs_ok
            && mem_independent((&x.mem, &y.mem), (self.private, self.simd))
            && !self.new_dual_bus(x, y)
    }

    // TRLC-LINKS: REQ-TC-331, REQ-TC-096
    /// Merging `g` into `h` (as `parts`) adds fewer stall cycles than the instruction it
    /// saves.
    fn merge_pays(&mut self, g: usize, h: usize, parts: &[MI]) -> bool {
        let (lo, hi) = (g.min(h), g.max(h));
        let before = self.stalls(lo, hi);
        let saved = (self.items[h].parts.clone(), self.items[g].gone);
        self.items[h].parts = parts.to_vec();
        self.items[g].gone = true;
        let after = self.stalls(lo, hi);
        (self.items[h].parts, self.items[g].gone) = saved;
        after < before + 1
    }

    // TRLC-LINKS: REQ-TC-096, REQ-TC-537
    /// DAG write-to-use stall cycles of the live items from [`crate::dag_window`] before
    /// `lo` to `hi` (their uses may lie up to that many live items after `hi`), with the
    /// instructions before the run when the window reaches its start.
    fn stalls(&self, lo: usize, hi: usize) -> u64 {
        let w = crate::dag_window();
        let start = self.live_back(lo, w);
        let end = self.live_fwd(hi, w);
        let live: Vec<usize> = (start..=end).filter(|k| !self.items[*k].gone).collect();
        // From the run's start, the instructions before it write into the window too.
        let lead: &[MI] = if start == 0 { &self.before } else { &[] };
        let mut mis: Vec<MI> = lead.to_vec();
        mis.extend(live.iter().map(|k| self.items[*k].mi()));
        let writers = lead.len() + live.iter().take_while(|k| **k <= hi).count();
        // Every use within the window stalls (as the simulator counts it), not only the first.
        let at = |p: usize, d: usize| {
            mis.get(p + d)
                .map_or(0, |x| crate::dag_stall_at(&mis[p], x, d))
        };
        (0..writers)
            .map(|p| (1..=w).map(|d| at(p, d)).sum::<u64>())
            .sum()
    }

    // TRLC-LINKS: REQ-TC-096
    /// The index `w` live items before `k` (or the run start).
    fn live_back(&self, mut k: usize, w: usize) -> usize {
        let mut c = 0;
        while k > 0 && c < w {
            k -= 1;
            c += usize::from(!self.items[k].gone);
        }
        k
    }

    // TRLC-LINKS: REQ-TC-096
    /// The index `w` live items after `k` (or the run end).
    fn live_fwd(&self, mut k: usize, w: usize) -> usize {
        let mut c = 0;
        while k + 1 < self.items.len() && c < w {
            k += 1;
            c += usize::from(!self.items[k].gone);
        }
        k
    }

    // TRLC-LINKS: REQ-TC-331
    /// Merges guest `g` into host `h` as `parts`.
    fn merge(&mut self, g: usize, h: usize, parts: Vec<MI>) {
        let (gd, gu, gm) = {
            let x = &self.items[g];
            (x.defs.clone(), x.uses.clone(), x.mem.clone())
        };
        let y = &mut self.items[h];
        y.parts = parts;
        y.defs.extend(gd);
        y.uses.extend(gu);
        y.mem.extend(gm);
        y.guest = false;
        self.items[g].gone = true;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Comp, Imm, Op2};

    fn r(n: u8) -> Reg {
        Reg::R(n)
    }
    fn fmul(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FMul, r(d), r(a), r(b)))
    }
    fn fadd(d: u8, a: u8, b: u8) -> MI {
        MI::Comp(None, Comp::Op2(Op2::FAdd, r(d), r(a), r(b)))
    }
    fn li(d: u8, v: u32) -> MI {
        MI::Li(r(d), Imm::Num(v))
    }
    fn frame_load(d: u8, o: i32) -> MI {
        MI::Ld(r(d), false, Addr::Off(Reg::I(6), o))
    }
    fn ptr_store(s: u8) -> MI {
        MI::St(r(s), false, Addr::Off(Reg::I(4), 0))
    }
    fn filled(insts: Vec<MI>) -> Vec<MI> {
        let mut mf = MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        };
        with_slotfill(true, || run(&mut mf));
        mf.insts
    }

    // TRLC-LINKS: REQ-TC-331
    /// A load moves up past an instruction without a move slot into a computation, which
    /// may read the old value of the loaded register; its own instruction disappears.
    #[test]
    fn load_moves_up_into_a_host() {
        let out = filled(vec![
            fmul(3, 8, 4),
            li(12, 5),
            frame_load(8, -2),
            fadd(9, 8, 1),
        ]);
        assert_eq!(
            out,
            vec![
                MI::Multi(vec![fmul(3, 8, 4), frame_load(8, -2)]),
                li(12, 5),
                fadd(9, 8, 1)
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-331
    /// A store moves down to the next computation after its value's producer; the host
    /// may overwrite the stored register (the store reads the old value).
    #[test]
    fn store_moves_down_into_a_host() {
        let st = MI::St(r(3), false, Addr::Off(Reg::I(6), -4));
        let out = filled(vec![fmul(3, 0, 4), st.clone(), li(12, 5), fadd(3, 1, 2)]);
        assert_eq!(
            out,
            vec![fmul(3, 0, 4), li(12, 5), MI::Multi(vec![st, fadd(3, 1, 2)])]
        );
    }

    // TRLC-LINKS: REQ-TC-331
    /// A load does not move above the computation that defines its address register's
    /// value or past a write of its destination's other uses.
    #[test]
    fn dependences_hold() {
        let load = MI::Ld(r(8), false, Addr::Off(Reg::I(4), 1));
        let set_i4 = MI::Mov(None, Reg::I(4), r(2));
        let insts = vec![fmul(3, 0, 4), set_i4, li(12, 5), load, fadd(9, 8, 1)];
        // The only hosts are before the I4 write (up) or read R8 (down).
        assert_eq!(filled(insts.clone()), insts);
    }

    // TRLC-LINKS: REQ-TC-332
    /// A frame load passes a store through a pointer only when the frame is private.
    #[test]
    fn private_frame_separates_pointer_stores() {
        let insts = vec![
            fmul(3, 0, 4),
            ptr_store(9),
            frame_load(8, -2),
            fadd(10, 8, 1),
        ];
        let out = filled(insts.clone());
        assert_eq!(out[0], MI::Multi(vec![fmul(3, 0, 4), frame_load(8, -2)]));
        let mut escaped = insts.clone();
        escaped.insert(0, MI::Mov(None, Reg::I(5), Reg::I(6)));
        let out = filled(escaped.clone());
        assert!(out
            .iter()
            .all(|m| !matches!(m, MI::Multi(v) if v.contains(&frame_load(8, -2)))));
    }

    // TRLC-LINKS: REQ-TC-332
    /// Frame privacy: copies of I6/I7 into other registers or memory, frame addresses and
    /// assembly make the frame public.
    #[test]
    fn frame_privacy() {
        let f = |insts: Vec<MI>| {
            frame_private(&MFunc {
                insts,
                ..Default::default()
            })
        };
        let cases = [
            (
                vec![frame_load(8, -2), MI::Modify(Reg::I(7), Reg::I(7), -3)],
                true,
            ),
            (vec![MI::Modify(Reg::I(4), Reg::I(6), -3)], false),
            (vec![MI::Mov(None, r(2), Reg::I(7))], false),
            (
                vec![MI::St(Reg::I(6), false, Addr::Off(Reg::I(4), 0))],
                false,
            ),
            (vec![MI::SlotAddr(Reg::I(4), 0, 0)], false),
            (vec![MI::Raw("nop;".into())], false),
        ];
        for (insts, private) in cases {
            assert_eq!(f(insts.clone()), private, "{:?}", insts);
        }
    }

    // TRLC-LINKS: REQ-TC-333
    /// A load blocked by a write of its destination moves up with the destination renamed
    /// to a register written next after the loaded value's last read; its reads follow.
    #[test]
    fn renamed_load_passes_a_write() {
        let insts = vec![
            fmul(3, 6, 4),
            fadd(8, 1, 2),
            li(12, 5),
            frame_load(8, -2),
            fadd(9, 8, 1),
            fadd(8, 0, 0),
            li(10, 0),
        ];
        let want = vec![
            fmul(3, 6, 4),
            MI::Multi(vec![fadd(8, 1, 2), frame_load(10, -2)]),
            li(12, 5),
            fadd(9, 10, 1),
            fadd(8, 0, 0),
            li(10, 0),
        ];
        assert_eq!(filled(insts.clone()), want);
        // Without a later write of R8 the loaded value may be live after the run: kept.
        let open = insts[..5].to_vec();
        assert_eq!(filled(open.clone()), open);
    }

    // TRLC-LINKS: REQ-TC-660
    /// Inside a SIMD region, free move slots are packed when register and 2-word memory
    /// dependences allow it; instructions never cross `SimdOn`/`SimdOff`.
    #[test]
    fn simd_region_packs_free_move_slots() {
        let insts = vec![
            MI::SimdOn(vec![], 0),
            fmul(3, 8, 4),
            li(12, 5),
            frame_load(8, -2),
            MI::SimdOff(0),
        ];
        let want = vec![
            MI::SimdOn(vec![], 0),
            MI::Multi(vec![fmul(3, 8, 4), frame_load(8, -2)]),
            li(12, 5),
            MI::SimdOff(0),
        ];
        assert_eq!(filled(insts), want);
    }

    // TRLC-LINKS: REQ-TC-660
    /// In SIMD mode, each memory access touches two consecutive words `(off, off+1)`
    /// (PGR 6-27): `DM(1, I4)` must NOT reorder past `DM(0, I4)`, whereas `DM(2, I4)` may.
    #[test]
    fn simd_2word_aliasing_blocks_adjacent_allows_stride2() {
        let ld = |rn: u8, off: i32| MI::Ld(r(rn), false, Addr::Off(Reg::I(4), off));
        let st = |rn: u8, off: i32| MI::St(r(rn), false, Addr::Off(Reg::I(4), off));
        let adjacent = vec![
            MI::SimdOn(vec![], 0),
            fmul(3, 1, 2),
            fadd(5, 1, 2),
            st(5, 0),
            ld(6, 1),
            MI::SimdOff(0),
        ];
        // `st(5, 0)` reads `R5` written by `fadd` so it cannot move up into `fmul`;
        // `ld(6, 1)` overlaps word 1 of `st(5, 0)` and must NOT pass it.
        let got_adj = filled(adjacent);
        assert!(
            !got_adj
                .iter()
                .any(|m| matches!(m, MI::Multi(p) if p.contains(&ld(6, 1)))),
            "adjacent 2-word SIMD load illegally passed store: {got_adj:?}"
        );
        let stride2 = vec![
            MI::SimdOn(vec![], 0),
            fmul(3, 1, 2),
            fadd(5, 1, 2),
            st(5, 0),
            ld(6, 2),
            MI::SimdOff(0),
        ];
        // `ld(6, 2)` touches words 2..=3, disjoint from `st(5, 0)` words 0..=1 -> packs!
        let got_s2 = filled(stride2);
        assert!(
            got_s2
                .iter()
                .any(|m| matches!(m, MI::Multi(p) if p.contains(&ld(6, 2)))),
            "stride-2 SIMD load should pack into FMul: {got_s2:?}"
        );
    }

    // TRLC-LINKS: REQ-TC-660
    /// Inside a SIMD region, renaming a load into `R10` is forbidden when `S10` is read
    /// after `SimdOff` by `FromS`, even when PEx `R10` is overwritten right after `SimdOff`.
    #[test]
    fn simd_pey_live_out_protects_s_reg_across_simd_off() {
        let ld = |rn: u8, off: i32| MI::Ld(r(rn), false, Addr::Off(Reg::I(4), off));
        let st = |rn: u8, off: i32| MI::St(r(rn), false, Addr::Off(Reg::I(4), off));
        let make = |live_s10: bool| {
            let mut insts = vec![
                li(10, 0),
                MI::SimdOn(vec![(r(1), r(1))], 0),
                fadd(8, 1, 2),
                li(12, 5),
                ld(8, 0),
                fadd(9, 8, 1),
                MI::SimdOff(0),
            ];
            if live_s10 {
                insts.push(MI::FromS(r(0), r(10)));
            }
            insts.push(li(10, 0));
            insts.push(li(8, 0));
            insts.push(st(9, 4));
            insts.push(MI::Ret);
            let mut mf = MFunc {
                name: "f".into(),
                insts,
                ..Default::default()
            };
            run(&mut mf);
            mf.insts
        };
        let protected = make(true);
        assert!(
            !protected
                .iter()
                .any(|m| matches!(m, MI::Multi(p) if p.contains(&ld(10, 0)))),
            "SIMD load renamed into R10 while S10 is live at FromS: {protected:?}"
        );
        let dead = make(false);
        assert!(
            dead.iter()
                .any(|m| matches!(m, MI::Multi(p) if p.contains(&ld(10, 0)))),
            "SIMD load should rename into exit-dead R10/S10: {dead:?}"
        );
    }

    // TRLC-LINKS: REQ-TC-461
    /// An index register set from a default-section symbol and stepped is a data base (with
    /// its section kind); one also set from an argument, or from an object of another
    /// module, is not; an epilogue restore after the last access is ignored.
    #[test]
    fn data_bases_from_symbols() {
        let i = Reg::I;
        let sym = |r: u8, s: &str| MI::Li(i(r), Imm::Sym(s.into(), 0));
        let mf = MFunc {
            name: "f".into(),
            data_syms: [("_tab".to_string(), true), ("_x".to_string(), false)].into(),
            insts: vec![
                sym(8, "_tab"),
                sym(9, "_ext"),
                sym(10, "_tab"),
                sym(0, "_x"),
                MI::Mov(None, i(10), r(4)),
                MI::Ld(r(0), true, Addr::PostImm(i(8), 1)),
                MI::Modify(i(8), i(8), 2),
                MI::Ld(r(1), true, Addr::Off(i(9), 0)),
                MI::Ld(r(2), true, Addr::Off(i(10), 0)),
                MI::Ld(r(3), false, Addr::Off(i(0), 0)),
                MI::Ld(i(8), false, Addr::Off(Reg::I(6), -3)),
                MI::Ret,
            ],
            ..Default::default()
        };
        assert_eq!(data_bases(&mf), [(i(8), true), (i(0), false)].into());
    }

    // TRLC-LINKS: REQ-TC-469
    /// A copy of a data base is one too; a DM/PM pair through two bases of `.data` objects
    /// is a same-block pair, one with a `.pmdata` base or an unknown base is not.
    #[test]
    fn copied_bases_pair_into_one_block() {
        let (i, m) = (Reg::I, Reg::M);
        let pair = |d: u8, p: u8| {
            MI::Multi(vec![
                MI::Ld(r(3), false, Addr::Post(i(d), m(6))),
                MI::Ld(r(12), true, Addr::Post(i(p), m(14))),
            ])
        };
        let mf = MFunc {
            name: "f".into(),
            data_syms: [
                ("_h".to_string(), false),
                ("_x".to_string(), false),
                ("_c".to_string(), true),
            ]
            .into(),
            insts: vec![
                MI::Li(i(12), Imm::Sym("_x".into(), 0)),
                MI::Li(i(5), Imm::Sym("_h".into(), 0)),
                MI::Li(i(8), Imm::Sym("_c".into(), 0)),
                MI::Mov(None, i(3), i(12)),
                MI::Mov(None, i(13), i(5)),
                pair(3, 13),
                pair(3, 8),
                pair(1, 13),
                MI::Ld(r(1), false, Addr::Off(i(12), 0)),
                MI::Ld(r(2), false, Addr::Off(i(5), 0)),
                MI::Ret,
            ],
            ..Default::default()
        };
        let bases = data_bases(&mf);
        assert_eq!(bases.get(&i(3)), Some(&false));
        assert_eq!(bases.get(&i(13)), Some(&false));
        let same = same_block_pairs(&mf);
        assert_eq!(&same[5..8], &[true, false, false]);
    }

    // TRLC-LINKS: REQ-TC-461
    /// A DM load from a `.bss` array moves into the instruction of a PM load from a `.pmdata`
    /// table (type 1, two blocks); with both arrays in `.bss` it does not.
    #[test]
    fn dm_and_pm_objects_pair() {
        let (i, m) = (Reg::I, Reg::M);
        let dm_ld = MI::Ld(r(7), false, Addr::Post(i(0), m(6)));
        let pm_ld = MI::Ld(r(5), true, Addr::Post(i(8), m(14)));
        let insts = vec![
            MI::Li(i(0), Imm::Sym("_x".into(), 0)),
            MI::Li(i(8), Imm::Sym("_c".into(), 0)),
            fmul(3, 1, 2),
            fmul(4, 1, 3),
            pm_ld.clone(),
            li(12, 5),
            dm_ld.clone(),
            fadd(9, 7, 5),
        ];
        let run_on = |c_pm: bool| {
            let mut mf = MFunc {
                name: "f".into(),
                data_syms: [("_x".to_string(), false), ("_c".to_string(), c_pm)].into(),
                insts: insts.clone(),
                ..Default::default()
            };
            with_slotfill(true, || run(&mut mf));
            mf.insts
        };
        let paired = |v: &[MI]| {
            v.iter()
                .any(|x| matches!(x, MI::Multi(p) if p.contains(&dm_ld) && p.contains(&pm_ld)))
        };
        assert!(paired(&run_on(true)), "{:?}", run_on(true));
        assert!(!paired(&run_on(false)));
    }

    // TRLC-LINKS: REQ-TC-643
    /// Copying an active frame window register out makes the frame public, while saving a
    /// callee-saved window register in the prologue before initializing it keeps it private.
    #[test]
    fn frame_privacy_tracks_window_copies() {
        let win = (Reg::I(3), Reg::I(6), -5);
        let base = |extra: Vec<MI>| MFunc {
            windows: vec![win],
            insts: [
                vec![
                    MI::Modify(Reg::I(7), Reg::I(7), -8),
                    MI::Mov(None, r(2), Reg::I(3)),
                    MI::St(r(2), false, Addr::Off(Reg::I(6), -2)),
                    MI::Label(1),
                    MI::Modify(Reg::I(3), Reg::I(6), -5),
                ],
                extra,
                vec![
                    MI::St(r(5), false, Addr::Off(Reg::I(3), 1)),
                    MI::Ld(r(2), false, Addr::Off(Reg::I(6), -2)),
                    MI::Mov(None, Reg::I(3), r(2)),
                    MI::Ret,
                ],
            ]
            .concat(),
            ..Default::default()
        };
        assert!(frame_private(&base(vec![])));
        assert!(!frame_private(&base(vec![MI::Mov(None, r(9), Reg::I(3))])));
        assert!(!frame_private(&base(vec![MI::St(
            Reg::I(3),
            false,
            Addr::Off(Reg::I(4), 0),
        )])));
    }

    // TRLC-LINKS: REQ-TC-641
    /// A load whose destination is overwritten in a later block (dead at run exit) moves up
    /// and renames into an exit-dead allowed register even without a later write in its run.
    #[test]
    fn renamed_load_uses_exit_dead_reg() {
        let out = filled(vec![
            fmul(3, 6, 7),
            fadd(8, 1, 2),
            li(12, 5),
            frame_load(8, -2),
            fadd(0, 8, 1),
            MI::Label(1),
            li(8, 0),
            li(4, 0),
            MI::Ret,
        ]);
        assert!(
            out.iter()
                .any(|m| matches!(m, MI::Multi(v) if v.contains(&frame_load(4, -2)))),
            "{out:?}"
        );
    }

    // TRLC-LINKS: REQ-TC-332, REQ-TC-053
    /// A load from a compiler-private `.cpool` moves up past an unrelated pointer store.
    #[test]
    fn cpool_load_passes_pointer_store() {
        let mut mf = MFunc {
            name: "f".into(),
            insts: vec![
                MI::Li(Reg::I(3), Imm::Sym("f.cpool".into(), 0)),
                MI::Label(1),
                li(12, 5),
                fmul(3, 6, 7),
                MI::St(r(1), false, Addr::Off(Reg::I(0), 2)),
                MI::Ld(r(5), false, Addr::Off(Reg::I(3), 4)),
                fadd(8, 5, 3),
                MI::Ret,
            ],
            ..Default::default()
        };
        let before = mf.insts.len();
        run(&mut mf);
        assert!(
            mf.insts.len() < before && mf.insts.iter().any(|m| matches!(m, MI::Multi(_))),
            "{:?}",
            mf.insts
        );
    }
}
