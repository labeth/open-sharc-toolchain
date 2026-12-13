// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! SIR-level straight-line lane interleaver (`docs/faust.md`, `docs/architecture.md`).
//!
//! Faust and similar multi-channel DSP generators emit all operations of channel 0 (e.g.
//! stereo L, or band 0) followed by all operations of channel 1 (stereo R, or band 1),
//! often separated by 100–300 instructions in one basic block. Pairing them directly in MIR
//! (`sharc-cc::slpblock`) stretches live ranges across hundreds of instructions and blows
//! register spills.
//!
//! This pass performs pure, sound intra-block instruction reordering before `isel`:
//! 1. Builds an exact intra-block dependence DAG ([`deps::BlockDag`]) using SSA edges and
//!    symmetric memory disambiguation (`AddrFacts`, masked index spans, non-escaping
//!    `noalias` objects, enclosing loop assumptions and `private` words).
//! 2. Discovers maximal isomorphic independent lane pairs ([`match_lanes::find_pairs`]) from
//!    `lanes` facts, store/value pairs, reduction operands, and block arguments.
//! 3. Contracts matched pairs (and atomic single-use `cmp`+`select` units) into an acyclic
//!    supernode DAG and schedules them in lockstep with pressure-aware anchor selection
//!    ([`sched::schedule_chains`]).
//!
//! Skipped at `-Os` / `-fno-simd` (`!f.attrs.simd()`). Toggle off with
//! `SIR_NO_LANE_INTERLEAVE=1`; trace with `SIR_LANE_INTERLEAVE_TRACE=1`.

mod deps;
mod laneplan;
mod match_lanes;
mod sched;

use crate::ir::*;
use crate::opt::{apply_subst, Assumed};
use std::cell::Cell;
use std::collections::BTreeMap;

pub(crate) use laneplan::reset as reset_plans;
pub use laneplan::{take_plans, Adapter, BlockPlan, LanePair};

/// Minimum instructions in a block before searching for distant lane pairs.
const MIN_BLOCK_INSTS: usize = 20;
/// Maximum instructions in a block (caps O(n^2) reachability cost on giant synthetic blocks).
const MAX_BLOCK_INSTS: usize = 2500;

thread_local! {
    static WIDE_SIMD: Cell<bool> = const { Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-630
/// Runs `f` with wide whole-channel interleaving enabled (`true` for 1-cycle-float targets
/// whose straight-line SIMD pass pairs large interleaved stereo chains without SISD spills).
pub fn with_wide_simd<R>(wide: bool, f: impl FnOnce() -> R) -> R {
    let prev = WIDE_SIMD.with(|c| c.replace(wide));
    struct Guard(bool);
    impl Drop for Guard {
        // TRLC-LINKS: REQ-TC-630
        fn drop(&mut self) {
            WIDE_SIMD.with(|c| c.set(self.0));
        }
    }
    let _g = Guard(prev);
    f()
}

// TRLC-LINKS: REQ-TC-630
pub(super) fn wide_simd() -> bool {
    WIDE_SIMD.with(Cell::get)
}

// TRLC-LINKS: REQ-TC-630
/// True when `SIR_NO_LANE_INTERLEAVE=1` disables this pass.
pub fn disabled() -> bool {
    std::env::var("SIR_NO_LANE_INTERLEAVE").is_ok_and(|v| v == "1")
}

// TRLC-LINKS: REQ-TC-630
fn trace_on() -> bool {
    std::env::var_os("SIR_LANE_INTERLEAVE_TRACE").is_some()
}

// TRLC-LINKS: REQ-TC-630
/// Interleaves matched isomorphic independent lane chains within eligible basic blocks of `f`.
/// Returns whether any block was reordered.
pub fn interleave_lanes(f: &mut Function) -> bool {
    interleave_lanes_assuming(f, &Assumed::new())
}

// TRLC-LINKS: REQ-TC-630
/// [`interleave_lanes`] using loop versioning assumptions `assume`.
pub(crate) fn interleave_lanes_assuming(f: &mut Function, assume: &Assumed) -> bool {
    if !f.attrs.simd() || disabled() {
        return false;
    }
    let has_candidate_block = f
        .blocks
        .iter()
        .any(|b| (MIN_BLOCK_INSTS..=MAX_BLOCK_INSTS).contains(&b.insts.len()));
    if !has_candidate_block {
        return false;
    }
    laneplan::plan_loops(f, assume);
    let func_mem = deps::FuncMem::new(f);
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    let mut changed = false;
    for bi in 0..f.blocks.len() {
        let len = f.blocks[bi].insts.len();
        if !(MIN_BLOCK_INSTS..=MAX_BLOCK_INSTS).contains(&len) {
            continue;
        }
        changed |= interleave_block((f, bi), (&func_mem, assume), &mut subst);
    }
    if !subst.is_empty() {
        apply_subst(f, &subst);
        crate::opt::dce(f);
    }
    changed
}

// TRLC-LINKS: REQ-TC-630
fn interleave_block(
    (f, bi): (&mut Function, usize),
    (func_mem, assume): (&deps::FuncMem, &Assumed),
    subst: &mut BTreeMap<Value, Value>,
) -> bool {
    let blk_mem = func_mem.for_block(f, bi, assume);
    let dag = deps::BlockDag::build(f, bi, &blk_mem);
    let chains = match_lanes::find_chains((f, bi), &dag, func_mem);
    let Some((perm, pairs)) = sched::schedule_chains((f, bi), &dag, chains) else {
        return false;
    };
    if trace_on() {
        eprintln!(
            "lane_interleave {} bb{}: interleaved {} pairs across {} insts",
            f.name,
            bi,
            pairs.len(),
            dag.n
        );
    }
    crate::pairlayout::note_pairs(
        (f, &f.blocks[bi].insts),
        &|v| func_mem.facts.key_of(v),
        &pairs,
    );
    collect_paired_load_cse((f, &f.blocks[bi].insts, func_mem), &pairs, subst);
    let old = std::mem::take(&mut f.blocks[bi].insts);
    let mut slots: Vec<Option<Inst>> = old.into_iter().map(Some).collect();
    f.blocks[bi].insts = perm
        .into_iter()
        .map(|k| slots[k].take().expect("valid permutation"))
        .collect();
    true
}

// TRLC-LINKS: REQ-TC-630
/// Merges paired non-volatile loads emitted back-to-back from the same `(Root, offset)` and
/// type into a single shared broadcast value without touching any unpaired loads.
fn collect_paired_load_cse(
    (f, insts, func_mem): (&Function, &[Inst], &deps::FuncMem),
    pairs: &[(usize, usize)],
    subst: &mut BTreeMap<Value, Value>,
) {
    for &(a, b) in pairs {
        if let Some((rb, ra)) = mergeable_load_pair((f, func_mem), (&insts[a], &insts[b])) {
            subst.insert(rb, ra);
        }
    }
}

// TRLC-LINKS: REQ-TC-630
fn mergeable_load_pair(
    (f, func_mem): (&Function, &deps::FuncMem),
    (ia, ib): (&Inst, &Inst),
) -> Option<(Value, Value)> {
    let is_plain_load = |i: &Inst| i.op == Opcode::Load && !i.flags.vol;
    if !is_plain_load(ia) || !is_plain_load(ib) || ia.ty != ib.ty {
        return None;
    }
    if !matches!(f.ty(ia.args[0]), Type::Ptr(_)) {
        return None;
    }
    if func_mem.facts.key_of(ia.args[0]) != func_mem.facts.key_of(ib.args[0]) {
        return None;
    }
    Some((ib.result?, ia.result?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interp::{Interp, Val};
    use crate::text::parse_module;
    use crate::verify::verify_module;

    const STEREO_SRC: &str = r#"
func @stereo(ptr.dm noalias 16, ptr.dm noalias 2, ptr.dm noalias 2) export {
bb0(%0: ptr.dm, %1: ptr.dm, %2: ptr.dm):
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 2
  %6: i32 = const 3
  %7: i32 = const 4
  %8: i32 = const 5
  %9: ptr.dm = ptradd %0, %3
  %10: ptr.dm = ptradd %0, %4
  %11: ptr.dm = ptradd %0, %5
  %12: ptr.dm = ptradd %0, %6
  %13: ptr.dm = ptradd %0, %7
  %14: ptr.dm = ptradd %0, %8
  %15: ptr.dm = ptradd %1, %3
  %16: ptr.dm = ptradd %1, %4
  %17: ptr.dm = ptradd %2, %3
  %18: ptr.dm = ptradd %2, %4
  %20: f32 = load %15
  %21: f32 = load %9
  %22: f32 = load %11
  %23: f32 = mul %20, %21
  %24: f32 = add %23, %22
  %25: f32 = mul %24, %21
  %26: f32 = sub %25, %22
  %27: f32 = mul %26, %24
  %28: f32 = add %27, %20
  %29: f32 = mul %28, %21
  %40: f32 = sub %29, %22
  %42: f32 = add %40, %23
  %44: f32 = mul %42, %21
  %46: f32 = sub %44, %20
  store %13, %46
  store %17, %46
  %30: f32 = load %16
  %31: f32 = load %10
  %32: f32 = load %12
  %33: f32 = mul %30, %31
  %34: f32 = add %33, %32
  %35: f32 = mul %34, %31
  %36: f32 = sub %35, %32
  %37: f32 = mul %36, %34
  %38: f32 = add %37, %30
  %39: f32 = mul %38, %31
  %41: f32 = sub %39, %32
  %43: f32 = add %41, %33
  %45: f32 = mul %43, %31
  %47: f32 = sub %45, %30
  store %14, %47
  store %18, %47
  ret
}
"#;

    // TRLC-LINKS: REQ-TC-630
    #[test]
    fn interleaves_separated_stereo_lanes_bit_exact() {
        let orig = parse_module(STEREO_SRC).unwrap();
        verify_module(&orig).unwrap();
        let mut opt = orig.clone();
        assert!(interleave_lanes(&mut opt.funcs[0]));
        verify_module(&opt).unwrap();
        let pos = |v: u32| {
            opt.funcs[0].blocks[0]
                .insts
                .iter()
                .position(|i| i.result == Some(Value(v)))
                .unwrap()
        };
        assert!(pos(23).abs_diff(pos(33)) <= 2);
        assert!(pos(27).abs_diff(pos(37)) <= 2);
        assert_eq!(eval_stereo(&orig), eval_stereo(&opt));
    }

    fn eval_stereo(m: &Module) -> (u32, u32, u32, u32) {
        let mut it = Interp::new(m);
        let (st, inp, out) = (0x1000u32, 0x1100u32, 0x1200u32);
        for (k, f) in [0.5f32, 0.25, 1.5, -0.75].iter().enumerate() {
            it.dm.write(st + k as u32, f.to_bits());
        }
        it.dm.write(inp, 0.75f32.to_bits());
        it.dm.write(inp + 1, (-1.25f32).to_bits());
        it.call("stereo", &[Val::W(st), Val::W(inp), Val::W(out)])
            .unwrap();
        (
            it.dm.read(out),
            it.dm.read(out + 1),
            it.dm.read(st + 4),
            it.dm.read(st + 5),
        )
    }

    // TRLC-LINKS: REQ-TC-630
    #[test]
    fn skips_opt_size_functions() {
        let src = r#"
func @small(ptr.dm noalias 8) export opt_size {
bb0(%0: ptr.dm):
  %1: i32 = const 0
  %2: i32 = const 1
  %3: i32 = const 2
  %4: i32 = const 3
  %5: ptr.dm = ptradd %0, %1
  %6: ptr.dm = ptradd %0, %2
  %7: ptr.dm = ptradd %0, %3
  %8: ptr.dm = ptradd %0, %4
  %10: f32 = load %5
  %11: f32 = add %10, %10
  %12: f32 = mul %11, %10
  %13: f32 = sub %12, %10
  %14: f32 = mul %13, %11
  store %7, %14
  %20: f32 = load %6
  %21: f32 = add %20, %20
  %22: f32 = mul %21, %20
  %23: f32 = sub %22, %20
  %24: f32 = mul %23, %21
  store %8, %24
  ret
}
"#;
        let mut m = parse_module(src).unwrap();
        assert!(!interleave_lanes(&mut m.funcs[0]));
    }
}
