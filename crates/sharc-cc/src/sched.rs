// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Software pipelining (modulo scheduling) of hardware DO-loop bodies, on virtual registers
//! before allocation (docs/architecture.md, docs/sharc-plus.md).
//!
//! An innermost `LCNTR = n, DO end UNTIL LCE` loop whose body is straight-line code is
//! scheduled with iterative modulo scheduling (Rau, "Iterative Modulo Scheduling", 1994):
//! every operation gets a time `t`; the kernel instruction `c` (0 <= c < II) holds the
//! operations with `t mod II = c`, each from iteration `t div II` stages back. Operations
//! that share an instruction become an [`MI::Multi`] bundle (multifunction instruction,
//! [`crate::bundle`]). The loop becomes
//!
//! ```text
//!     if n < S goto fallback          (S stages)
//!     prologue (stages 0..S-2 of the first iterations)
//!     LCNTR = n - (S - 1), DO kernel  (II instructions)
//!     epilogue (the remaining stages of the last S - 1 iterations)
//!     goto exit
//! fallback:
//!     LCNTR = n, DO original body
//! ```
//!
//! Register dependences are kept exactly (true, anti and output dependences within an
//! iteration and to the next one), so no register renaming is needed: a value's lifetime
//! never exceeds II. Every SHARC operation delivers its result to the next instruction and
//! all parts of one instruction read their operands before any part writes (PGR 3-34, listings
//! 3-4 and 3-5), so latencies are 1 (true and output dependences, memory dependences) or 0
//! (anti dependences: the reader may share the writer's instruction), and only the order of
//! the emitted instructions matters for correctness.

use crate::mir::{Addr, Cc, Comp, MFunc, Op2, Reg, MI};
use sharc_isa::machine::Dep;
use std::collections::{BTreeMap, BTreeSet};

mod alias;
mod deps;
mod emit;
mod entry;
pub(crate) use entry::adjacent_at_entry;
mod flags;
mod graph;
mod ims;
mod postmod;
mod pxrun;
mod pxweb;
mod ring;
mod straight;

pub(crate) use deps::straight_deps;
pub(crate) use emit::const_reg;
pub(crate) use graph::{scope as remembering, TRIED};
pub(crate) use straight::{max_latency, View};

// Re-exports for sibling submodules (`entry`, `flags`, `postmod`, `ring`, `straight`).
use alias::{addr_keys, const_m_step, linear_bounds, norm, AliasPair, MSteps};
use deps::{live_out_flag_deps, ops_of, reg_lat, Edge, Key, Op};

thread_local! {
    /// The loop being scheduled is a SIMD loop: bundles must fit the operand groups.
    pub(crate) static STRICT_GROUPS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The moves of PX stay in the order of the source ([`with_px_in_order`]).
    pub(crate) static PX_IN_ORDER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Loops (end labels) to pipeline with their body as it is ([`set_plain`]).
    static PLAIN: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    /// Loops whose pipelined body was rewritten (coalesced copies, twin pointer).
    static VARIED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    /// Loops processing two source iterations per scheduled body.
    static PAIRED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    /// Loops whose bases into different globals are tested like others ([`set_tested`]).
    static TESTED: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
    /// Loops whose last plan took bases into different globals as independent.
    static APART: std::cell::RefCell<BTreeSet<u32>> = const { std::cell::RefCell::new(BTreeSet::new()) };
}

// TRLC-LINKS: REQ-TC-696
/// Adds `end` to the loop set `set` (`on`) or removes it.
fn mark(
    set: &'static std::thread::LocalKey<std::cell::RefCell<BTreeSet<u32>>>,
    end: u32,
    on: bool,
) {
    set.with(|s| {
        let mut s = s.borrow_mut();
        if on {
            s.insert(end);
        } else {
            s.remove(&end);
        }
    });
}

// TRLC-LINKS: REQ-TC-696
/// Plan the loop ending at `end` with its bases into different globals (a specialised copy's
/// parameters, [`crate::ptr_roots::apart_by_objects`]) tested like other base pairs: the
/// allocation driver's retry when the freer schedule needs more registers (lib.rs).
pub fn set_tested(end: u32, on: bool) {
    mark(&TESTED, end, on);
}

// TRLC-LINKS: REQ-TC-696
/// Whether the last plan of the loop ending at `end` took bases into different globals as
/// independent ([`set_tested`] is its alternative).
pub fn took_apart(end: u32) -> bool {
    APART.with(|v| v.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-052
/// Whether the loop ending at `end` is pipelined with its body as it is ([`set_plain`]).
pub fn is_plain(end: u32) -> bool {
    plain(end)
}

// TRLC-LINKS: REQ-TC-696
fn tested(end: u32) -> bool {
    TESTED.with(|v| v.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-696
fn mark_apart(end: u32, on: bool) {
    mark(&APART, end, on);
}

// TRLC-LINKS: REQ-TC-052
/// Pipeline the loop ending at `end` without rewriting its body (the allocation driver's
/// retry when the rewritten loop is not kept, lib.rs).
pub fn set_plain(end: u32, on: bool) {
    PLAIN.with(|p| {
        let mut p = p.borrow_mut();
        if on {
            p.insert(end);
        } else {
            p.remove(&end);
        }
    });
}

// TRLC-LINKS: REQ-TC-052
/// Whether the last pipelining of the loop ending at `end` has a plainer alternative: its
/// body was rewritten, or it is a SIMD loop of several stages ([`set_plain`] gives one stage).
pub fn varied(end: u32) -> bool {
    VARIED.with(|v| v.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-053
pub(crate) fn paired(end: u32) -> bool {
    PAIRED.with(|v| v.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-052
/// Forgets [`set_plain`] and [`varied`] (the labels belong to one function).
pub fn clear_variants() {
    PLAIN.with(|p| p.borrow_mut().clear());
    VARIED.with(|v| v.borrow_mut().clear());
    PAIRED.with(|v| v.borrow_mut().clear());
    TESTED.with(|v| v.borrow_mut().clear());
    APART.with(|v| v.borrow_mut().clear());
}

// TRLC-LINKS: REQ-TC-052
fn plain(end: u32) -> bool {
    PLAIN.with(|p| p.borrow().contains(&end))
}

// TRLC-LINKS: REQ-TC-052
fn mark_varied(end: u32, on: bool) {
    VARIED.with(|v| {
        let mut v = v.borrow_mut();
        if on {
            v.insert(end);
        } else {
            v.remove(&end);
        }
    });
}

/// Largest number of stages (code growth bound).
const MAX_STAGES: i32 = 6;

/// Largest loop body (operations) the modulo scheduler tries: iterative modulo scheduling
/// is quadratic per candidate II and the search tries every II up to the body length, so a
/// fully unrolled body of a few hundred operations took over 15 minutes. Such a body has
/// enough independent work for the bundler without pipelining.
pub const MAX_PIPELINE_OPS: usize = 96;

thread_local! {
    /// Loops left unpipelined because of [`MAX_PIPELINE_OPS`] (statistics, tests).
    pub(crate) static SKIPPED_LARGE: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

// TRLC-LINKS: REQ-TC-053
/// Number of loop bodies skipped for size on this thread so far.
pub fn skipped_large() -> u64 {
    SKIPPED_LARGE.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-053
/// The work of the searches for a modulo schedule on this thread so far: how many times an
/// instruction was tried for an operation. A count, so a test can bound the compile time of
/// a program whatever the machine.
pub fn slots_tried() -> u64 {
    TRIED.with(|c| c.get())
}

/// ALU flags AZ, AN, AC, AV, AS, AI, AF: written by every ALU operation (PGR A-17..A-18,
/// table A-6), read by EQ, NE, LT, GE, LE, GT, AC and AV (table 4-37, PGR 4-91).
pub(crate) const FLAG_ALU: u8 = 0;
/// Multiplier flags MN, MV, MU, MI: written by multiplier operations only (table A-6).
const FLAG_MUL: u8 = 1;
/// Shifter flags SZ, SV, SS: written by shifter operations only (table 3-8, PGR 3-30..3-31),
/// read by SZ / NOT SZ (table 4-37, PGR 4-92).
pub(crate) const FLAG_SHF: u8 = 2;
pub(crate) const FLAG_ALL: [u8; 3] = [FLAG_ALU, FLAG_MUL, FLAG_SHF];

// TRLC-LINKS: REQ-TC-052, REQ-TC-056, REQ-TC-170
/// The flag groups an instruction may write. A multiplier operation between a compare and
/// its conditional instruction leaves the ALU flags alone, so it may be scheduled there.
pub(crate) fn flags_written(mi: &MI) -> &'static [u8] {
    match mi {
        MI::Comp(_, c) => match c {
            Comp::Op2(Op2::Mul(..) | Op2::FMul, ..)
            | Comp::MrMul(..)
            | Comp::MrMac(..)
            | Comp::MrSat(..)
            | Comp::MrRnd(..)
            | Comp::MrSatTo(..)
            | Comp::MrClear(..)
            | Comp::Dp(crate::dp::DpKind::Mul, _) => &[FLAG_MUL],
            Comp::Op2(Op2::Lshift | Op2::Ashift | Op2::Rot, ..)
            | Comp::Op1(
                crate::mir::Op1::LshiftI(_)
                | crate::mir::Op1::AshiftI(_)
                | crate::mir::Op1::RotI(_)
                | crate::mir::Op1::Fext(..)
                | crate::mir::Op1::Fdep(..)
                | crate::mir::Op1::BsetI(_)
                | crate::mir::Op1::BclrI(_)
                | crate::mir::Op1::Leftz,
                ..,
            )
            | Comp::Btst(..) => &[FLAG_SHF],
            // Moves to and from MR: conservatively every group; a fix-up stub: every group.
            Comp::MrRead(..) | Comp::MrWrite(..) | Comp::Fixup(..) => &FLAG_ALL,
            _ => &[FLAG_ALU],
        },
        _ if mi.sets_flags() => &FLAG_ALL,
        _ => &[],
    }
}

// TRLC-LINKS: REQ-TC-095
/// Whether `r` is a DAG register (I or M), whose load stalls later address generation.
fn dag_reg(mf: &MFunc, r: Reg) -> bool {
    matches!(r, Reg::M(_))
        || matches!(
            mf.class_of(r),
            Some(
                crate::mir::Class::I1
                    | crate::mir::Class::I2
                    | crate::mir::Class::M1
                    | crate::mir::Class::M2
            )
        )
}

// TRLC-LINKS: REQ-TC-095
/// DAG registers `mi` loads: any write of an I or M register other than an access's
/// post-modify update (PGR 4-111; a MODIFY instruction counts, as in sharc-wcet `pipe.rs`).
fn dag_loads(mf: &MFunc, mi: &MI) -> Vec<Reg> {
    match mi {
        MI::Mov(_, d, _)
        | MI::Li(d, _)
        | MI::Ld(d, ..)
        | MI::Modify(d, ..)
        | MI::ModifyM(d, ..)
            if dag_reg(mf, *d) =>
        {
            vec![*d]
        }
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-095
/// Registers `mi` generates an address from (index and modify registers).
fn addr_uses(mi: &MI) -> Vec<Reg> {
    let a = match mi {
        MI::Ld(_, _, a) | MI::St(_, _, a) | MI::LdC(_, _, a) | MI::StC(_, _, a) => a,
        MI::Modify(_, s, _) => return vec![*s],
        MI::ModifyM(_, s, m) => return vec![*s, *m],
        _ => return Vec::new(),
    };
    match a {
        Addr::Off(i, _) | Addr::PostImm(i, _) => vec![*i],
        Addr::Post(i, m) | Addr::PreM(i, m) => vec![*i, *m],
        Addr::Abs(..) | Addr::Slot(..) => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-095
/// Multiplier operands of `mi` (x, y).
fn mul_operands(mi: &MI) -> Option<(Reg, Reg)> {
    match mi {
        MI::Comp(_, Comp::Op2(Op2::Mul(..) | Op2::FMul, _, x, y))
        | MI::Comp(_, Comp::MrMul(_, x, y, ..))
        | MI::Comp(_, Comp::MrMac(_, x, y, ..)) => Some((*x, *y)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-095
/// Latency of a true dependence from `x` to `y` that avoids a pipeline stall (a cost only:
/// stalls delay, they never change results, so the order constraints stay those of the
/// register dependence), from the target's timing model (sharc_isa::machine). On the
/// ADSP-2146x, PGR 4-111..4-113 (table 4-53): an I or M register loaded and then
/// used to generate an address stalls two cycles in the next instruction and one in the
/// one after: 3. PGR 4-111: a multiplier whose two operands were both just written by the
/// ALU or multiplier stalls one cycle: 2.
fn stall_lat(mf: &MFunc, x: &MI, y: &MI) -> i32 {
    let dep = if dag_load_to_addr(mf, x, y) {
        dag_dep(x)
    } else if dp_forward(x, y) {
        Dep::Dp64Forward
    } else if mul_operands_fresh(x, y) {
        Dep::MulOperandsFresh
    } else if two_cycle(x) && matches!(y, MI::Comp(..)) {
        Dep::TwoCycleResult
    } else {
        Dep::True
    };
    crate::target::machine().latency(dep)
}

// TRLC-LINKS: REQ-TC-501
/// Stall cycles of `y` issued `d` instructions after `x` from a computation result of `x` it
/// reads (two-cycle results, fresh multiplier operands, 64-bit forwarding); DAG register
/// hazards are counted apart (crate::dag_stall).
pub(crate) fn result_stall(mf: &MFunc, (x, y): (&MI, &MI), d: i32) -> i32 {
    if !reads_result(x, y) || dag_load_to_addr(mf, x, y) {
        return 0;
    }
    (stall_lat(mf, x, y) - d).max(0)
}

// TRLC-LINKS: REQ-TC-095
/// The dependence of a DAG register write `x` to an address: an immediate (no stall on
/// SHARC+, PRM table 4-38 row 4) or a load or transfer.
fn dag_dep(x: &MI) -> Dep {
    if matches!(x, MI::Li(..)) {
        Dep::DagImmToAddr
    } else {
        Dep::DagLoadToAddr
    }
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-170
/// `y` reads a register of `x` across a 64-bit compute (PRM table 4-37): `x` is one, or `y`
/// is one and `x` a compute or load writing its operand.
fn dp_forward(x: &MI, y: &MI) -> bool {
    let dp = |m: &MI| matches!(m, MI::Comp(_, Comp::Dp(..)));
    let units = if dp(x) {
        matches!(y, MI::Comp(..))
    } else {
        dp(y) && matches!(x, MI::Comp(..) | MI::Ld(..))
    };
    units && reads_result(x, y)
}

// TRLC-LINKS: REQ-TC-095
/// `y` reads a register `x` writes.
fn reads_result(x: &MI, y: &MI) -> bool {
    let (d, _) = x.defs_uses();
    y.defs_uses().1.iter().any(|r| d.contains(r))
}

// TRLC-LINKS: REQ-TC-095
/// `x` loads an I or M register that `y` uses to generate an address.
fn dag_load_to_addr(mf: &MFunc, x: &MI, y: &MI) -> bool {
    let loads = dag_loads(mf, x);
    !loads.is_empty() && addr_uses(y).iter().any(|r| loads.contains(r))
}

// TRLC-LINKS: REQ-TC-095
/// `x` is a computation that writes both operands of the multiplication `y`.
fn mul_operands_fresh(x: &MI, y: &MI) -> bool {
    let (MI::Comp(_, _), Some((a, b))) = (x, mul_operands(y)) else {
        return false;
    };
    let (d, _) = x.defs_uses();
    d.contains(&a) && d.contains(&b)
}

// TRLC-LINKS: REQ-TC-056
/// `mi` computes in a unit whose result takes two cycles on SHARC+: the floating-point ALU
/// or the multiplier (PRM table 4-36 case 1; fixed-point multiply-accumulate chains into MR
/// are excepted, so MR accumulations do not count). On the 2146x the latency is the same as
/// any other (sharc_isa::machine).
fn two_cycle(mi: &MI) -> bool {
    use crate::mir::Op1::*;
    match mi {
        MI::Comp(_, Comp::Op2(o, ..)) => matches!(
            o,
            Op2::FAdd
                | Op2::FSub
                | Op2::FAbsAdd
                | Op2::FAbsSub
                | Op2::FMin
                | Op2::FMax
                | Op2::FCopysign
                | Op2::FClip
                | Op2::FloatBy
                | Op2::FixBy
                | Op2::TruncBy
                | Op2::Scalb
                | Op2::Mul(..)
                | Op2::FMul
        ),
        MI::Comp(_, Comp::Op1(o, ..)) => {
            matches!(
                o,
                FPass | FNeg | FAbs | Float | Fix | Trunc | Rnd | Recips | Rsqrts | Mant | Logb
            )
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-052
/// The flag group an instruction reads (its condition, or the ALU carry).
pub(crate) fn flag_read(mi: &MI) -> Option<u8> {
    match mi {
        MI::Comp(Some(cc), _) | MI::Mov(Some(cc), ..) | MI::LdIf(cc, ..) => Some(match cc {
            Cc::Sz | Cc::NotSz => FLAG_SHF,
            _ => FLAG_ALU,
        }),
        MI::Comp(_, Comp::Op2(Op2::AddCi | Op2::SubCi, ..)) => Some(FLAG_ALU),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
pub(crate) fn reads_flags(mi: &MI) -> bool {
    flag_read(mi).is_some()
}

// TRLC-LINKS: REQ-TC-052
fn has_sys(mi: &MI) -> bool {
    let (d, u) = mi.defs_uses();
    d.iter().chain(&u).any(|r| matches!(r, Reg::Sys(_)))
}

// TRLC-LINKS: REQ-TC-1566
/// Runs `f` with the moves of 40-bit values through PX kept next to each other as
/// instruction selection emits them (`true`): no loop with such a move is pipelined, no run
/// of them scheduled and no transfer dropped before allocation. The second compile of a
/// function whose 40-bit spill code found no place where PX is free
/// (crate::regalloc::PX_SPILLED): spill code between whole moves never meets a held PX.
pub fn with_px_in_order<T>(on: bool, f: impl FnOnce() -> T) -> T {
    let old = PX_IN_ORDER.with(|c| c.replace(on));
    let r = f();
    PX_IN_ORDER.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-1566
/// Whether the moves of PX stay in the order of the source ([`with_px_in_order`]).
pub(crate) fn px_in_order() -> bool {
    PX_IN_ORDER.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-1564
/// Schedules the straight-line runs of the allocated function `mf` that move 40-bit floats
/// through PX ([`pxrun`]): spills, reloads and stack arguments beside the computations.
pub fn px_runs(mf: &mut MFunc) {
    pxrun::schedule_allocated(mf);
}

// TRLC-LINKS: REQ-TC-053
/// Pipelines the eligible innermost hardware loops of the function for which `want(end
/// label)` holds; returns the end labels of the loops it changed.
pub fn pipeline(mf: &mut MFunc, want: &dyn Fn(u32) -> bool) -> Vec<u32> {
    postmod::fold_loops(mf);
    let mut done: BTreeSet<u32> = mf.no_pipeline.clone();
    let mut changed = Vec::new();
    loop {
        let Some((d, e, cnt, end)) = next_loop(mf, &done) else {
            pxrun::schedule_runs(mf);
            crate::listsched::run(mf);
            return changed;
        };
        done.insert(end);
        if !want(end) {
            continue;
        }
        let Some(fb_end) = emit::transform(mf, (d, e), (cnt, end)) else {
            continue;
        };
        changed.push(end);
        done.extend(fb_end);
    }
}

// TRLC-LINKS: REQ-TC-1591
/// The kernel length, in instructions per pass, that [`pipeline`] would give the hardware
/// loop ending at `end` (its plan's, or the body's length where the loop would stay as it
/// is); `None` when the loop has no straight-line body. `mf` is not changed.
pub(crate) fn planned_len(mf: &MFunc, end: u32) -> Option<i32> {
    let mut m = mf.clone();
    postmod::fold_loops(&mut m);
    let d = m
        .insts
        .iter()
        .position(|x| matches!(x, MI::Do(_, l) if *l == end))?;
    let e = m
        .insts
        .iter()
        .position(|x| matches!(x, MI::LoopEnd(l) if *l == end))?;
    let MI::Do(cnt, _) = m.insts[d] else {
        return None;
    };
    emit::planned_ii(&mut m, (d, e), (cnt, end))
}

// TRLC-LINKS: REQ-TC-052
/// The operations [`body_ops`] accepts in a hardware loop body, outside one.
pub(crate) fn straight_op(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Comp(..)
            | MI::Mov(..)
            | MI::Li(..)
            | MI::Ld(..)
            | MI::St(..)
            | MI::LdC(..)
            | MI::StC(..)
            | MI::Swap(..)
            | MI::Modify(..)
            | MI::ModifyM(..)
            | MI::SlotAddr(..)
    ) && !has_sys(mi)
}

// TRLC-LINKS: REQ-TC-1522
/// A move of a 40-bit float through PX (isel `emit_load_f40`, `emit_store_f40`): a memory
/// access of PX or a half of it, or a transfer between PX and a data register, with no other
/// system register. Accepted in the bodies the modulo scheduler pipelines: PX, PX1 and PX2 are
/// physical registers whose dependences [`deps`] keeps (the whole overlaps its halves), so
/// the 40-bit moves of successive iterations take their turns at the one register.
pub(crate) fn px_op(mi: &MI) -> bool {
    let px_only = || {
        let (d, u) = mi.defs_uses();
        let mut sys = d.iter().chain(&u).filter(|r| matches!(r, Reg::Sys(_)));
        sys.all(|r| bundle_is_px(*r))
    };
    match mi {
        MI::Ld(r, ..) | MI::St(r, ..) => bundle_is_px(*r) && px_only(),
        MI::Mov(None, d, s) => (bundle_is_px(*d) != bundle_is_px(*s)) && px_only(),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-1522
fn bundle_is_px(r: Reg) -> bool {
    crate::bundle::is_px(r)
}

// TRLC-LINKS: REQ-TC-053
pub(crate) fn next_loop_pub(mf: &MFunc, done: &BTreeSet<u32>) -> Option<(usize, usize, Reg, u32)> {
    next_loop(mf, done)
}

// TRLC-LINKS: REQ-TC-053
pub(crate) fn body_ops_pub(mf: &MFunc, d: usize, e: usize) -> Option<(Vec<MI>, Vec<MI>)> {
    body_ops(mf, d, e)
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-711
/// [`body_ops`] for SIMD iteration pairing: the 40-bit windows of inline divisions too.
pub(crate) fn body_ops_windows(mf: &MFunc, d: usize, e: usize) -> Option<(Vec<MI>, Vec<MI>)> {
    body_scan(mf, (d, e), true)
}

// TRLC-LINKS: REQ-TC-053
pub(crate) fn fold_post_modify_pub(mf: &MFunc, ops: &mut Vec<MI>) {
    fold_post_modify(mf, ops)
}

// TRLC-LINKS: REQ-TC-053
/// The next innermost DO loop not yet handled: (DO index, LoopEnd index, count, end label).
fn next_loop(mf: &MFunc, done: &BTreeSet<u32>) -> Option<(usize, usize, Reg, u32)> {
    for (d, mi) in mf.insts.iter().enumerate() {
        let MI::Do(cnt, end) = mi else { continue };
        if done.contains(end) {
            continue;
        }
        let e = mf.insts[d + 1..]
            .iter()
            .position(|m| matches!(m, MI::LoopEnd(l) if l == end))?
            + d
            + 1;
        if mf.insts[d + 1..e].iter().any(|m| matches!(m, MI::Do(..))) {
            continue;
        }
        return Some((d, e, *cnt, *end));
    }
    None
}

// TRLC-LINKS: REQ-TC-053
fn label_refs(mf: &MFunc) -> BTreeMap<u32, usize> {
    let mut refs: BTreeMap<u32, usize> = BTreeMap::new();
    for mi in &mf.insts {
        if let MI::Jump(_, l, _) | MI::Do(_, l) | MI::LoopEnd(l) = mi {
            *refs.entry(*l).or_default() += 1;
        }
    }
    refs
}

// TRLC-LINKS: REQ-TC-053
/// Label `l` is among the labels (and `.loc` lines) at the start of `rest`.
fn labels_next(rest: &[MI], l: u32) -> bool {
    let mut hit = false;
    for mi in rest {
        match mi {
            MI::Label(x) => hit |= *x == l,
            MI::Loc(..) => {}
            _ => break,
        }
    }
    hit
}

/// Running state of [`body_ops`] validating a straight-line hardware loop body.
struct BodyScan<'a> {
    mf: &'a MFunc,
    refs: BTreeMap<u32, usize>,
    removed: BTreeMap<u32, usize>,
    ops: Vec<MI>,
    locs: Vec<MI>,
    /// Whether the 40-bit windows of inline divisions are accepted (MI::is_rnd_window_op).
    windows: bool,
}

impl<'a> BodyScan<'a> {
    // TRLC-LINKS: REQ-TC-053
    /// Accepts an unconditional fall-through jump to an immediately following label.
    fn skip_fallthrough(&mut self, (k, e): (usize, usize), l: u32) -> bool {
        if !labels_next(&self.mf.insts[k + 1..e], l) {
            return false;
        }
        *self.removed.entry(l).or_default() += 1;
        true
    }

    // TRLC-LINKS: REQ-TC-053
    /// Validates and records instruction `k` of the loop body ending at `e`.
    fn visit(&mut self, (k, e): (usize, usize)) -> bool {
        let mi = &self.mf.insts[k];
        match mi {
            MI::Label(l) => {
                self.refs.get(l).copied().unwrap_or(0) == self.removed.get(l).copied().unwrap_or(0)
            }
            MI::Loc(..) => {
                self.locs.push(mi.clone());
                true
            }
            MI::Jump(None, l, false) => self.skip_fallthrough((k, e), *l),
            mi if self.accepts(mi) => {
                self.ops.push(mi.clone());
                true
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-1522
    /// Whether `mi` is an operation a pipelined body may hold: a straight one, a move of PX,
    /// or with `windows` an instruction of a 40-bit window.
    fn accepts(&self, mi: &MI) -> bool {
        if self.windows && mi.is_rnd_window_op() {
            return true;
        }
        straight_op(mi) || (px_op(mi) && !px_in_order())
    }
}

// TRLC-LINKS: REQ-TC-053
/// The straight-line operations of a loop body (labels and jumps to the next block dropped,
/// line markers collected), or `None` if the body has control flow or unsupported
/// instructions.
fn body_ops(mf: &MFunc, d: usize, e: usize) -> Option<(Vec<MI>, Vec<MI>)> {
    body_scan(mf, (d, e), false)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-054, REQ-TC-711
/// [`body_ops`], with the 40-bit windows of inline divisions (MI::is_rnd_window_op) also
/// accepted when `windows`.
fn body_scan(mf: &MFunc, (d, e): (usize, usize), windows: bool) -> Option<(Vec<MI>, Vec<MI>)> {
    let mut scan = BodyScan {
        mf,
        refs: label_refs(mf),
        removed: BTreeMap::new(),
        ops: Vec::new(),
        locs: Vec::new(),
        windows,
    };
    for k in d + 1..e {
        if !scan.visit((k, e)) {
            return None;
        }
    }
    Some((scan.ops, scan.locs))
}

// TRLC-LINKS: REQ-TC-053
/// Returns the virtual base register `p` if `mi` is a data-register `DM(0, p)` access.
fn zero_offset_base(mf: &MFunc, mi: &MI) -> Option<Reg> {
    match mi {
        MI::Ld(r, _, Addr::Off(p @ Reg::V(_), 0)) | MI::St(r, _, Addr::Off(p @ Reg::V(_), 0))
            if r != p && mf.class_of(*r) == Some(crate::mir::Class::R) =>
        {
            Some(*p)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether `mi` defines or uses register `p`.
fn touches_reg(mi: &MI, p: Reg) -> bool {
    let (dd, uu) = mi.defs_uses();
    dd.contains(&p) || uu.contains(&p)
}

// TRLC-LINKS: REQ-TC-053
/// Attempts to fold the next reference to the base of `ops[i]` into a post-modify address,
/// returning the index of the folded `MODIFY` to remove.
fn fold_post_at(mf: &MFunc, ops: &mut [MI], i: usize) -> Option<usize> {
    let p = zero_offset_base(mf, &ops[i])?;
    let j = (i + 1..ops.len()).find(|&j| touches_reg(&ops[j], p))?;
    let post = post_form(mf, ops.get(j), p)?;
    if let MI::Ld(_, _, a) | MI::St(_, _, a) = &mut ops[i] {
        *a = post;
    }
    Some(j)
}

// TRLC-LINKS: REQ-TC-053
/// Folds `x = DM(0, p); ...; MODIFY(p, c)` into `x = DM(p, c)` within the body (PGR 9-17,
/// 6-bit post-modify immediate), so the access and the pointer update are one operation.
/// Only data-register transfers: the immediate post-modify forms are type 4, whose data
/// operand is a dreg (PGR 9-17).
fn fold_post_modify(mf: &MFunc, ops: &mut Vec<MI>) {
    let mut i = 0;
    while i < ops.len() {
        if let Some(j) = fold_post_at(mf, ops, i) {
            ops.remove(j);
        }
        i += 1;
    }
}

// TRLC-LINKS: REQ-TC-053
/// The post-modify address through `p` that the update `step` of `p` folds into, if one:
/// `DM(p, c)` for `MODIFY(p, c)` with a 6-bit `c` (PGR 9-17), `DM(p, Mx)` for a circular
/// buffer's run-time step `MODIFY(p, Mx)` (PGR 6-9, type 1/3).
fn post_form(mf: &MFunc, step: Option<&MI>, p: Reg) -> Option<Addr> {
    match step? {
        MI::Modify(a, b, c) if *a == p && *b == p && (-32..=31).contains(c) => {
            Some(Addr::PostImm(p, *c))
        }
        MI::ModifyM(a, b, m) if *a == p && *b == p && mf.is_circ(p) => Some(Addr::Post(p, *m)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mir::{Imm, MFunc, Op1};

    // TRLC-LINKS: REQ-TC-052
    #[test]
    fn stall_latencies() {
        let mf = MFunc::default();
        let (m4, i0, r0, r1, r2) = (Reg::M(4), Reg::I(0), Reg::R(0), Reg::R(1), Reg::R(2));
        // M4 = R0; R1 = DM(M4, I0): DAG register load stall, PGR 4-111 (3 = 1 + 2).
        let load_m = MI::Mov(None, m4, r0);
        let use_m = MI::Ld(r1, false, Addr::PreM(i0, m4));
        assert_eq!(stall_lat(&mf, &load_m, &use_m), 3);
        // I0 = sym; DM(I0, 1): also an I register load.
        let load_i = MI::Li(i0, Imm::Num(0));
        let use_i = MI::Ld(r1, false, Addr::PostImm(i0, 1));
        assert_eq!(stall_lat(&mf, &load_i, &use_i), 3);
        // A data move through R0 has no stall.
        let add = MI::Comp(None, Comp::Op2(Op2::Add, r0, r1, r2));
        assert_eq!(stall_lat(&mf, &add, &use_m), 1);
        // R0 = R1 + R2; F2 = F0 * F0: both multiplier operands just written (PGR 4-111).
        let sq = MI::Comp(None, Comp::Op2(Op2::FMul, r2, r0, r0));
        assert_eq!(stall_lat(&mf, &add, &sq), 2);
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, r2, r0, r1));
        assert_eq!(stall_lat(&mf, &add, &mul), 1);
    }

    // TRLC-LINKS: REQ-TC-622
    /// `R1 = R0; R2 = R0; R0 = R0 + 1; R3 = R0`: R1 and R2 are copies of one value, R3 of another.
    #[test]
    fn copies_of_an_overwritten_register() {
        let r = Reg::R;
        let step = MI::Comp(None, Comp::Op1(Op1::Inc, r(0), r(0)));
        let mov = |d, s| MI::Mov(None, r(d), r(s));
        let mf = MFunc {
            insts: vec![mov(1, 0), mov(2, 0), step, mov(3, 0)],
            ..MFunc::default()
        };
        let origins = alias::entry_copy_origins(&mf, 4);
        let origin = |a| origins.get(&r(a)).copied().unwrap_or(r(a));
        assert_eq!((origin(2), origin(3)), (r(1), r(0)));
        assert_eq!(origin(1), r(1));
    }

    // TRLC-LINKS: REQ-TC-052
    #[test]
    fn flag_groups() {
        let (r0, r1, r2) = (Reg::R(0), Reg::R(1), Reg::R(2));
        let fmul = MI::Comp(None, Comp::Op2(Op2::FMul, r2, r0, r1));
        let add = MI::Comp(None, Comp::Op2(Op2::Add, r2, r0, r1));
        let shift = MI::Comp(None, Comp::Btst(r0, 3));
        assert_eq!(flags_written(&fmul), &[FLAG_MUL]);
        assert_eq!(flags_written(&add), &[FLAG_ALU]);
        assert_eq!(flags_written(&shift), &[FLAG_SHF]);
        assert_eq!(flags_written(&MI::Call("f".into())), &FLAG_ALL);
    }

    // TRLC-LINKS: REQ-TC-052
    #[test]
    fn flag_reads() {
        let (r0, r1, r2) = (Reg::R(0), Reg::R(1), Reg::R(2));
        let fmul = MI::Comp(None, Comp::Op2(Op2::FMul, r2, r0, r1));
        assert_eq!(flag_read(&MI::Mov(Some(Cc::Lt), r0, r1)), Some(FLAG_ALU));
        assert_eq!(flag_read(&MI::Mov(Some(Cc::Sz), r0, r1)), Some(FLAG_SHF));
        assert_eq!(flag_read(&fmul), None);
    }
}

#[cfg(test)]
mod trip_tests {
    use super::alias::{trip_test, versioning_pays, AliasPair};
    use super::*;

    // TRLC-LINKS: REQ-TC-146, REQ-TC-622
    /// SIMD accumulate: one alias pair with one offset difference (8 cycles with the branchless
    /// unsigned check), a kernel one instruction shorter over 12 passes and a run-time count:
    /// the trip-count test (5) makes the versioned pipeline not pay; with a constant count it does.
    #[test]
    fn trip_count_test_counts_against_simd_versioning() {
        let p = AliasPair {
            b1: Reg::I(9),
            b2: Reg::I(10),
            s1: 2,
            s2: 2,
            range1: (0, 1),
            range2: (0, 1),
            cs: vec![0],
            width: 2,
            rings: (None, None),
        };
        assert!(!versioning_pays(
            std::slice::from_ref(&p),
            1,
            (12, trip_test(2, false))
        ));
        assert!(versioning_pays(&[p], 1, (12, trip_test(2, true))));
        assert_eq!(trip_test(1, false), 0);
    }
}
