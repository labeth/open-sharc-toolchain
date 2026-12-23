// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! In-SIMD broadcasts for shared pair inputs `(a, a)`:
//!
//! 1. **Shared immediates** (`MI::Li(a, Imm::Num(n))`, single-def in `mf`): rematerialised
//!    inside the SIMD region right before their first consumer (`MI::Li(r, Imm::Num(n))`,
//!    PGR 9-62 writes both PEx and PEy, and `crate::cpool` pools them into doubled `[n, n]`
//!    entries that pack beside computes).
//! 2. **Shared DM loads** (`MI::Ld(a, false, Addr::Off(base, off))` in `run` with 6-bit
//!    offset): absorbed into the region and loaded through `I1` with `MODE1.BDCST1`
//!    (PGR 6-28 broadcasts one DM word to both PEx and PEy).
//!
//! Both eliminate `SimdOn` `Sa = Ra` entry copies and shorten live ranges across the region.

use super::{is_rv, operand_pairs, Pairing, Run};
use crate::mir::{Addr, Class, Imm, MFunc, Reg, BDCST1, MI};
use std::collections::{BTreeMap, BTreeSet};

/// One shared immediate `(a, a)` rematerialised inside the SIMD region.
#[derive(Clone, Copy, Debug)]
pub(super) struct BdcstImm {
    pub(super) reg: Reg,
    pub(super) val: u32,
}

/// One shared DM load `(a, a)` absorbed into the SIMD region via `I1` (`BDCST1`).
#[derive(Clone, Copy, Debug)]
pub(super) struct BdcstLoad {
    pub(super) reg: Reg,
    pub(super) op: usize,
    pub(super) off: i32,
}

/// Broadcast plan for a straight-line SIMD region.
#[derive(Clone, Default, Debug)]
pub(super) struct Plan {
    pub(super) imms: Vec<BdcstImm>,
    pub(super) base: Option<Reg>,
    pub(super) loads: Vec<BdcstLoad>,
}

/// Bound register/value lists produced by [`bind`].
pub(super) type BoundBdcst = (Vec<(Reg, u32)>, Vec<(Reg, i32)>);

/// Scheduled immediate and `BDCST1` load lists for [`emit_at`].
pub(super) type EmitLists<'a> = (
    (&'a [(Reg, u32)], &'a [usize]),
    (&'a [(Reg, i32)], &'a [usize]),
);

type PairSkip<'a> = (&'a BTreeSet<(Reg, Reg)>, &'a BTreeSet<Reg>);

impl Plan {
    // TRLC-LINKS: REQ-TC-175
    /// Pair inputs `(a, a)` handled by this broadcast plan (excluded from `SimdOn` copies).
    pub(super) fn pairs(&self) -> BTreeSet<(Reg, Reg)> {
        self.imms
            .iter()
            .map(|x| (x.reg, x.reg))
            .chain(self.loads.iter().map(|x| (x.reg, x.reg)))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-175
    /// Run indices absorbed into the region by this broadcast plan.
    pub(super) fn absorbed(&self) -> Vec<usize> {
        self.loads.iter().map(|x| x.op).collect()
    }

    // TRLC-LINKS: REQ-TC-175
    /// Extra `MODE1` bits required by this plan (`BDCST1` when `base` is set).
    pub(super) fn mode_bits(&self) -> u32 {
        if self.base.is_some() {
            BDCST1
        } else {
            0
        }
    }

    // TRLC-LINKS: REQ-TC-175
    /// Estimated extra cycle cost of broadcast setup (`I1 = base` when `BDCST1` is used).
    pub(super) fn setup_cost(&self) -> usize {
        usize::from(self.base.is_some())
    }
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598
/// Finds shared-immediate and `BDCST1` shared-DM-load broadcasts for region `c`.
pub(super) fn find(
    run: &Run,
    c: &Pairing,
    (claimed, qpairs): (&BTreeSet<usize>, &BTreeSet<(Reg, Reg)>),
) -> Plan {
    if std::env::var_os("SHARC_CC_NO_SLP_BDCST").is_some() {
        return Plan::default();
    }
    let (imms, imm_regs) = find_imms(run, c, qpairs);
    let (base, loads) = find_loads(run, c, (claimed, qpairs, &imm_regs));
    Plan { imms, base, loads }
}

// TRLC-LINKS: REQ-TC-175
fn find_imms(
    run: &Run,
    c: &Pairing,
    qpairs: &BTreeSet<(Reg, Reg)>,
) -> (Vec<BdcstImm>, BTreeSet<Reg>) {
    if c.inputs.len().saturating_sub(qpairs.len()) <= 4 {
        return (Vec::new(), BTreeSet::new());
    }
    let single = unique_imms(run.mf);
    let imms: Vec<BdcstImm> = c
        .inputs
        .iter()
        .filter(|&&(a, b)| a == b && !qpairs.contains(&(a, b)) && is_rv(run.mf, a))
        .filter_map(|&(a, _)| single.get(&a).map(|&val| BdcstImm { reg: a, val }))
        .collect();
    let regs = imms.iter().map(|x| x.reg).collect();
    (imms, regs)
}

// TRLC-LINKS: REQ-TC-175
/// Virtual registers defined once in `mf` by a plain numeric `MI::Li`.
fn unique_imms(mf: &MFunc) -> BTreeMap<Reg, u32> {
    let mut count: BTreeMap<Reg, usize> = BTreeMap::new();
    for d in mf.insts.iter().flat_map(|mi| mi.defs_uses().0) {
        if d.is_virtual() {
            *count.entry(d).or_insert(0) += 1;
        }
    }
    mf.insts
        .iter()
        .filter_map(|mi| match mi {
            MI::Li(r, Imm::Num(n)) if r.is_virtual() && count.get(r) == Some(&1) => Some((*r, *n)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-175, REQ-TC-598
/// Picks the best single DAG1 base pointer for `BDCST1` shared DM loads in `run`.
fn find_loads(
    run: &Run,
    c: &Pairing,
    (claimed, qpairs, imm_regs): (&BTreeSet<usize>, &BTreeSet<(Reg, Reg)>, &BTreeSet<Reg>),
) -> (Option<Reg>, Vec<BdcstLoad>) {
    if !i1_available(run) {
        return (None, Vec::new());
    }
    let first_store = c
        .role
        .keys()
        .copied()
        .find(|&k| run.mem[k].is_some_and(|a| a.store));
    let anc = ancestors(run, c);
    let mut by_base: BTreeMap<Reg, Vec<BdcstLoad>> = BTreeMap::new();
    for &ab in &c.inputs {
        if !eligible_load_pair((run, c), ab, (qpairs, imm_regs)) {
            continue;
        }
        if let Some((base, ld)) = candidate_load(run, c, (ab.0, claimed, first_store, &anc)) {
            by_base.entry(base).or_default().push(ld);
        }
    }
    let best = by_base
        .into_iter()
        .filter(|(_, ls)| ls.len() >= 4)
        .max_by_key(|(_, ls)| ls.len());
    match best {
        Some((base, loads)) => (Some(base), loads),
        None => (None, Vec::new()),
    }
}

// TRLC-LINKS: REQ-TC-175
fn eligible_load_pair(
    (run, c): (&Run, &Pairing),
    (a, b): (Reg, Reg),
    (qpairs, imm_regs): PairSkip,
) -> bool {
    if a != b || qpairs.contains(&(a, b)) {
        return false;
    }
    !imm_regs.contains(&a) && is_rv(run.mf, a) && exclusive_shared_input(c, a)
}

// TRLC-LINKS: REQ-TC-175
fn i1_available(run: &Run) -> bool {
    let has_asm = run
        .mf
        .insts
        .iter()
        .any(|m| matches!(m, MI::Asm(_) | MI::Raw(_)));
    let uses_i1 = run.ops.iter().any(|m| {
        let (d, u) = m.defs_uses();
        d.contains(&Reg::I(1)) || u.contains(&Reg::I(1))
    });
    !has_asm && !uses_i1
}

// TRLC-LINKS: REQ-TC-175
fn exclusive_shared_input(c: &Pairing, a: Reg) -> bool {
    c.inputs.iter().all(|&(x, y)| {
        let mentions = x == a || y == a;
        !mentions || x == y
    })
}

// TRLC-LINKS: REQ-TC-175
fn candidate_load(
    run: &Run,
    c: &Pairing,
    (a, claimed, first_store, anc): (Reg, &BTreeSet<usize>, Option<usize>, &BTreeSet<usize>),
) -> Option<(Reg, BdcstLoad)> {
    let op = *run.def.get(&a)?;
    if claimed.contains(&op) || c.role.contains_key(&op) {
        return None;
    }
    if first_store.is_some_and(|s| op > s) {
        return None;
    }
    let (base, off) = bdcst_dm_load(run, c, (a, op))?;
    let convex = run.succ[op]
        .iter()
        .all(|s| c.role.contains_key(s) || !anc.contains(s));
    convex.then_some((base, BdcstLoad { reg: a, op, off }))
}

// TRLC-LINKS: REQ-TC-175
fn bdcst_dm_load(run: &Run, c: &Pairing, (a, op): (Reg, usize)) -> Option<(Reg, i32)> {
    let MI::Ld(d, false, Addr::Off(base, off)) = run.ops[op] else {
        return None;
    };
    if d != a || !base.is_virtual() || run.mf.class_of(base) != Some(Class::I1) {
        return None;
    }
    ((-32..=31).contains(&off) && !c_defines(run, c, base)).then_some((base, off))
}

// TRLC-LINKS: REQ-TC-175
fn c_defines(run: &Run, c: &Pairing, r: Reg) -> bool {
    c.role
        .keys()
        .any(|&k| run.ops[k].defs_uses().0.contains(&r))
}

// TRLC-LINKS: REQ-TC-175
fn ancestors(run: &Run, c: &Pairing) -> BTreeSet<usize> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<usize> = c.role.keys().copied().collect();
    while let Some(k) = work.pop() {
        let fresh = run.pred[k]
            .iter()
            .copied()
            .filter(|p| !c.role.contains_key(p) && seen.insert(*p));
        work.extend(fresh);
    }
    seen
}

// TRLC-LINKS: REQ-TC-175
/// Allocates region-local registers for broadcast immediates and `BDCST1` loads.
pub(super) fn bind(
    mf: &mut MFunc,
    (plan, live, iso): (&Plan, &BTreeSet<Reg>, bool),
    (inputs, outs): (&mut super::InputMap, &mut super::OutMap),
) -> BoundBdcst {
    let mut imm_regs = Vec::with_capacity(plan.imms.len());
    for bi in &plan.imms {
        let r = mf.vreg(Class::R);
        inputs.insert((bi.reg, bi.reg), r);
        imm_regs.push((r, bi.val));
    }
    let mut load_regs = Vec::with_capacity(plan.loads.len());
    for bl in &plan.loads {
        let r = if iso && live.contains(&bl.reg) {
            let t = mf.vreg_like(bl.reg);
            outs.insert(bl.reg, t);
            t
        } else {
            bl.reg
        };
        inputs.insert((bl.reg, bl.reg), r);
        load_regs.push((r, bl.off));
    }
    (imm_regs, load_regs)
}

// TRLC-LINKS: REQ-TC-175
/// Computes the `ops` step before which each broadcast immediate and `BDCST1` load is emitted
/// (right before its first consumer; loads never past the first store in `ops`).
pub(super) fn emit_steps(
    (run, c): (&Run, &Pairing),
    (plan, ops): (&Plan, &[(usize, usize)]),
) -> (Vec<usize>, Vec<usize>) {
    let first_store = ops
        .iter()
        .position(|&(x, y)| {
            run.mem[x].is_some_and(|a| a.store) || run.mem[y].is_some_and(|a| a.store)
        })
        .unwrap_or(ops.len());
    let first_use = |reg: Reg, limit: usize| -> usize {
        for (step, &(x, y)) in ops.iter().enumerate().take(limit) {
            if operand_pairs(run, c, (x, y))
                .iter()
                .any(|&(a, b)| a == reg && b == reg)
            {
                return step;
            }
        }
        limit
    };
    let imm_steps = plan
        .imms
        .iter()
        .map(|bi| first_use(bi.reg, ops.len()))
        .collect();
    let load_steps = plan
        .loads
        .iter()
        .map(|bl| first_use(bl.reg, first_store))
        .collect();
    (imm_steps, load_steps)
}

// TRLC-LINKS: REQ-TC-175
/// Emits all broadcast instructions scheduled for steps matching `pred`.
pub(super) fn emit_at(code: &mut Vec<MI>, (imms, loads): EmitLists, pred: impl Fn(usize) -> bool) {
    emit_imms(code, imms, &pred);
    emit_loads(code, loads, &pred);
}

// TRLC-LINKS: REQ-TC-175
fn emit_imms(
    code: &mut Vec<MI>,
    (regs, steps): (&[(Reg, u32)], &[usize]),
    pred: &dyn Fn(usize) -> bool,
) {
    for (&(r, val), &st) in regs.iter().zip(steps) {
        if pred(st) {
            code.push(MI::Li(r, Imm::Num(val)));
        }
    }
}

// TRLC-LINKS: REQ-TC-175
fn emit_loads(
    code: &mut Vec<MI>,
    (regs, steps): (&[(Reg, i32)], &[usize]),
    pred: &dyn Fn(usize) -> bool,
) {
    for (&(r, off), &st) in regs.iter().zip(steps) {
        if pred(st) {
            code.push(MI::Ld(r, false, Addr::Off(Reg::I(1), off)));
        }
    }
}

// TRLC-LINKS: REQ-TC-175
/// Counts broadcast-eliminated inputs (for `split` and `prune` cost estimation).
pub(super) fn count_eliminated(
    run: &Run,
    c: &Pairing,
    (claimed, qpairs): (&BTreeSet<usize>, &BTreeSet<(Reg, Reg)>),
) -> (usize, usize) {
    let plan = find(run, c, (claimed, qpairs));
    (plan.pairs().len(), plan.setup_cost())
}
