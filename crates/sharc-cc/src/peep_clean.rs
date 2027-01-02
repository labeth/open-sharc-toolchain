// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Post-allocation local clean-ups (REQ-TC-600): unsigned zero-trip folding, single-use
//! copy propagation, linear `MODIFY(I, M) -> R + R` stall elimination, dominated decrement
//! bound folding, cold-only immediate sinking, non-dual `PM -> DM` demotion, and
//! compare+branch tail duplication for delay-slot filling.

use crate::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, Sys, MI};
use crate::regs::RegSet;
use std::collections::{BTreeMap, BTreeSet};

type Cfg = crate::regalloc::Cfg;

// TRLC-LINKS: REQ-TC-600
/// Runs all post-allocation local clean-ups before `fold_post_modify` and `fill_delay_slots`.
pub(super) fn run(mf: &mut MFunc) {
    fold_zero_trip(mf);
    if crate::target::five_stage() {
        fold_constant_setup(mf);
        fold_pointer_steps(mf);
    }
    strip_dead_imms(mf);
    prop_dead_copy(mf);
    fold_modify_to_add(mf);
    if !mf.opt_size {
        fold_dom_dec_bound(mf);
        sink_cold_imm(mf);
        demote_nondual_pm(mf);
        if crate::target::five_stage() {
            predicate_indexed_loads(mf);
        }
        tail_dup_cmp_branch(mf);
    }
}

// TRLC-LINKS: REQ-TC-600
/// A spilled linear pointer already lives in a data register on both
/// sides of its step. Avoid the trip through a temporary index register.
fn fold_pointer_steps(mf: &mut MFunc) {
    let mut live = None;
    let mut steps = Vec::new();
    for (i, window) in mf.insts.windows(3).enumerate() {
        let Some((ix, dst, src)) = pointer_step(window) else {
            continue;
        };
        if has_lreg(mf, ix) || crate::cstream::in_simd(mf, i) {
            continue;
        }
        let ((cfg, ins), flags) = live
            .get_or_insert_with(|| (block_liveness(mf), crate::peep_proven::liveness(&mf.insts)));
        if flags[i + 2] & crate::peep_proven::ALU == 0
            && !live_after(mf, (cfg, ins), i + 2).contains(&ix)
        {
            steps.push((i, dst, src));
        }
    }
    for (i, dst, src) in steps.into_iter().rev() {
        mf.insts
            .splice(i..i + 3, [MI::Comp(None, Comp::Op1(Op1::Inc, dst, src))]);
    }
}

// TRLC-LINKS: REQ-TC-600
/// `dst = src + 1` through an index register: that register, `dst` and `src`.
fn pointer_step(code: &[MI]) -> Option<(Reg, Reg, Reg)> {
    match *code {
        [MI::Mov(None, ix @ Reg::I(0..=5), src @ Reg::R(_)), MI::Modify(d, s, 1), MI::Mov(None, dst @ Reg::R(_), from)]
            if [d, s, from] == [ix; 3] =>
        {
            Some((ix, dst, src))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Capture the index before the default can overwrite it. If the modifier
/// is dead at the join, scheduling its write alongside the compare hides
/// DAG latency. The memory read always remains conditional.
fn predicate_indexed_loads(mf: &mut MFunc) {
    let refs = crate::branch::label_ref_counts(&mf.insts);
    let mut liveness = None;
    for k in crate::branch::sisd_jumps(&mf.insts) {
        if let Some(pair) = reload_pair(&mf.insts[k..], &refs) {
            mf.insts.splice(k..k + 7, pair);
            continue;
        }
        let Some((modifier, mut seq)) = indexed_load(&mf.insts[k..], &refs) else {
            continue;
        };
        // Walk backwards: earlier block starts retain their original indices.
        let (cfg, live) = liveness.get_or_insert_with(|| block_liveness(mf));
        let join = cfg.blocks.iter().position(|&(s, _)| s == k + 6);
        let dead = join.is_some_and(|b: usize| !live[b].contains(&modifier));
        if let (true, MI::Mov(cc, ..)) = (dead, &mut seq[0]) {
            *cc = None;
        }
        mf.insts.splice(k..k + 6, seq);
    }
}

// TRLC-LINKS: REQ-TC-600
/// A split skip edge around two reloads, as two guarded loads. Neither read changes ASTAT.
fn reload_pair(code: &[MI], refs: &BTreeMap<u32, usize>) -> Option<[MI; 2]> {
    let [MI::Jump(Some(cc), skip, false), MI::Jump(None, arm, false), MI::Label(s), MI::Jump(None, end, false), MI::Label(l), MI::Ld(a @ Reg::R(_), pa, x @ Addr::Off(Reg::I(_), -32..=31)), MI::Ld(b @ Reg::R(_), pb, y @ Addr::Off(Reg::I(_), -32..=31)), MI::Label(join), ..] =
        code
    else {
        return None;
    };
    let alone = [s, l].iter().all(|l| refs.get(l) == Some(&1));
    (alone && [skip, arm, end] == [s, l, join]).then(|| {
        [
            MI::LdIf(cc.invert(), *a, *pa, x.clone()),
            MI::LdIf(cc.invert(), *b, *pb, y.clone()),
        ]
    })
}

// TRLC-LINKS: REQ-TC-600
/// A load through a modifier register on one arm and a default on the other: the modifier, and
/// its write, the default and the load without branches.
fn indexed_load(code: &[MI], refs: &BTreeMap<u32, usize>) -> Option<(Reg, [MI; 3])> {
    let [MI::Jump(Some(cc), arm, false), fallback @ MI::Mov(None, d @ Reg::R(_), Reg::R(_)), MI::Jump(None, end, false), MI::Label(l), MI::Mov(None, m @ Reg::M(_), index @ Reg::R(_)), MI::Ld(dst, pm, addr @ Addr::PreM(Reg::I(_), modifier)), MI::Label(join), ..] =
        code
    else {
        return None;
    };
    let alone = (arm, end) == (l, join) && refs.get(l) == Some(&1);
    (alone && (m, d) == (modifier, dst)).then(|| {
        let seq = [
            MI::Mov(Some(*cc), *m, *index),
            fallback.clone(),
            MI::LdIf(*cc, *d, *pm, addr.clone()),
        ];
        (*m, seq)
    })
}

// TRLC-LINKS: REQ-TC-600
/// Fold scalar loop setup before scheduling separates the constant and its use.
/// PASS sets AZ exactly when the integer is zero (PGR 3-20). Only discard a
/// never-taken branch, retaining both the PASS result and its flag effects.
fn fold_constant_setup(mf: &mut MFunc) {
    let mut simd = false;
    let mut constants = BTreeMap::new();
    let mut dead = Vec::new();
    for i in 0..mf.insts.len() {
        let never = !simd && never_taken(&mf.insts[i..], &constants);
        dead.extend(never.then_some(i + 1));
        if let Some(mi) = folded_setup(mf, i, &constants).filter(|_| !simd) {
            mf.insts[i] = mi;
        }
        match mf.insts[i] {
            MI::SimdOn(..) | MI::SimdOff(..) => simd = matches!(mf.insts[i], MI::SimdOn(..)),
            MI::Do(..) | MI::Label(_) | MI::LoopEnd(_) | MI::Jump(..) => constants.clear(),
            _ => {}
        }
        step_const(&mf.insts[i], &mut constants);
    }
    for i in dead.into_iter().rev() {
        mf.insts.remove(i);
    }
}

// TRLC-LINKS: REQ-TC-600
/// The instruction at `i` with what is known of its operands folded in.
fn folded_setup(mf: &MFunc, i: usize, constants: &BTreeMap<Reg, u32>) -> Option<MI> {
    match mf.insts[i] {
        // After SIMD hoisting, pipelined inner loops can still reload a
        // constant on every outer iteration. Let strip_dead_imms keep
        // the load if another use or a DAG latency slot needs it.
        MI::Do(r, end) => {
            let n = *constants.get(&r).filter(|n| (1..=65535).contains(*n))?;
            Some(MI::Do(Reg::LoopImm(n as u16), end))
        }
        MI::Comp(None, Comp::Op2(Op2::FMul, dst, a, b)) => {
            let x = canonical_by_one(&mf.insts[..i], (a, b))?;
            flags_dead_after(mf, i + 1).then_some(MI::Mov(None, dst, x))
        }
        MI::Mov(None, dst @ Reg::R(_), r) => Some(MI::Li(dst, Imm::Num(*constants.get(&r)?))),
        MI::Mov(Some(cc), dst @ Reg::R(_), src @ Reg::R(_)) => {
            let bound = held_bound(&mf.insts[..i], src, constants)?;
            Some(MI::Mov(Some(cc), dst, bound))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
/// The other factor of a product by one that `before` ends with the setup of.
/// A completed sqrt/div already flushed subnormals and canonicalized
/// NaNs. Raw loads do not have this property, even at unit scale.
fn canonical_by_one(before: &[MI], (a, b): (Reg, Reg)) -> Option<Reg> {
    let [.., MI::Comp(_, Comp::Fixup(_, x, _)), MI::Li(k, Imm::Num(0x3f80_0000))] = before else {
        return None;
    };
    let product = [(a, b), (b, a)].contains(&(*x, *k));
    (x != k && product).then_some(*x)
}

// TRLC-LINKS: REQ-TC-600
/// A clamp can select the bound still held by its comparison instead of its copy in `src`.
/// Let strip_dead_imms decide whether the second load can go.
fn held_bound(before: &[MI], src: Reg, constants: &BTreeMap<Reg, u32>) -> Option<Reg> {
    match before {
        [.., MI::Comp(None, Comp::FComp(a, b)), MI::Li(r, Imm::Num(v))] if *r == src => [*a, *b]
            .into_iter()
            .find(|x| *x != src && constants.get(x) == Some(v)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether `code` starts with a test of a constant and a jump that it never takes.
fn never_taken(code: &[MI], constants: &BTreeMap<Reg, u32>) -> bool {
    let [MI::Comp(None, Comp::Op1(Op1::Pass, _, r)), MI::Jump(Some(cc), _, false), ..] = code
    else {
        return false;
    };
    let never = |&value: &u32| if value == 0 { Cc::Ne } else { Cc::Eq };
    constants.get(r).map(never) == Some(*cc)
}

// TRLC-LINKS: REQ-TC-600
/// All general-purpose data and DAG index/modify registers (conservatively live at opaque
/// boundaries and function exits).
fn all_gp_dag() -> RegSet {
    RegSet::data_and_dag()
}

// TRLC-LINKS: REQ-TC-600
/// Whether `mi` is an opaque call, return, save/restore, inline-asm, or SIMD mode boundary
/// whose implicit register reads/writes go beyond [`MI::defs_uses`].
fn is_opaque(mi: &MI) -> bool {
    match mi {
        MI::Ret
        | MI::Rti
        | MI::JumpInd(..)
        | MI::Call(..)
        | MI::CallInd(..)
        | MI::SaveRegs(..)
        | MI::SaveIRegs(..)
        | MI::RestoreIRegs(..)
        | MI::RestoreRet(..)
        | MI::Rframe
        | MI::Raw(..)
        | MI::Asm(..)
        | MI::SimdOn(..)
        | MI::SimdOff(..) => true,
        MI::Multi(v) => v.iter().any(is_opaque),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
fn step_live_back(mi: &MI, cur: &mut RegSet) {
    if is_opaque(mi) {
        cur.join(&all_gp_dag());
        return;
    }
    let (defs, uses) = mi.defs_uses();
    for d in defs {
        cur.remove(&d);
    }
    cur.extend(uses);
}

// TRLC-LINKS: REQ-TC-600
fn block_live_out(succs: &[usize], live_in: &[RegSet]) -> RegSet {
    if succs.is_empty() {
        return all_gp_dag();
    }
    let mut out = RegSet::default();
    for s in succs {
        out.join(&live_in[*s]);
    }
    out
}

// TRLC-LINKS: REQ-TC-600
fn block_live_step(mf: &MFunc, (s, e): (usize, usize), out: &RegSet) -> RegSet {
    let mut cur = out.clone();
    for mi in mf.insts[s..e].iter().rev() {
        step_live_back(mi, &mut cur);
    }
    cur
}

// TRLC-LINKS: REQ-TC-600
/// What a block reads before it writes it, and what it writes: a register is live before
/// the block when it is read there, or live after it and not written.
fn block_effect(mf: &MFunc, (s, e): (usize, usize)) -> (RegSet, RegSet) {
    let mut writes = RegSet::default();
    let insts = mf.insts[s..e].iter().filter(|mi| !is_opaque(mi));
    writes.extend(insts.flat_map(|mi| mi.defs_uses().0));
    (block_live_step(mf, (s, e), &RegSet::default()), writes)
}

// TRLC-LINKS: REQ-TC-600
fn sweep_liveness(effects: &[(RegSet, RegSet)], cfg: &Cfg, live_in: &mut [RegSet]) -> bool {
    let mut changed = false;
    for (b, (reads, writes)) in effects.iter().enumerate().rev() {
        let mut cur = block_live_out(&cfg.succs[b], live_in);
        cur.leave(writes);
        cur.join(reads);
        if cur != live_in[b] {
            live_in[b] = cur;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
/// Computes exact `live_in` sets per basic block of `mf`.
fn block_liveness(mf: &MFunc) -> (Cfg, Vec<RegSet>) {
    let cfg = crate::regalloc::cfg(mf);
    let mut live_in = vec![RegSet::default(); cfg.blocks.len()];
    let effects: Vec<_> = cfg.blocks.iter().map(|b| block_effect(mf, *b)).collect();
    while sweep_liveness(&effects, &cfg, &mut live_in) {}
    (cfg, live_in)
}

// TRLC-LINKS: REQ-TC-600
/// The instructions, in order, of which `def` names a register that is not live after
/// them: one walk back through each block.
fn unread(mf: &MFunc, def: impl Fn(usize, &MI) -> Option<Reg>) -> Vec<usize> {
    let (cfg, live_in) = block_liveness(mf);
    let mut found = Vec::new();
    for (succs, &(s, e)) in cfg.succs.iter().zip(&cfg.blocks) {
        let mut live = block_live_out(succs, &live_in);
        let block = mf.insts[s..e].iter().enumerate().rev();
        found.extend(block.filter_map(|(idx, mi)| {
            let dead = def(s + idx, mi).is_some_and(|d| !live.contains(&d));
            step_live_back(mi, &mut live);
            dead.then_some(s + idx)
        }));
    }
    found.sort_unstable();
    found
}

// TRLC-LINKS: REQ-TC-600
/// Registers live immediately after instruction `idx` within its own basic block.
fn live_after(mf: &MFunc, (cfg, live_in): (&Cfg, &[RegSet]), idx: usize) -> RegSet {
    let Some(b) = cfg.blocks.iter().position(|&(s, e)| idx >= s && idx < e) else {
        return all_gp_dag();
    };
    let out = block_live_out(&cfg.succs[b], live_in);
    block_live_step(mf, (idx + 1, cfg.blocks[b].1), &out)
}

// TRLC-LINKS: REQ-TC-600
fn step_zero_multi(parts: &[MI], z: &mut BTreeSet<Reg>) {
    let prev = z.clone();
    for d in parts.iter().flat_map(|p| p.defs_uses().0) {
        z.remove(&d);
    }
    let copied = parts.iter().filter_map(|p| match *p {
        MI::Mov(None, d, s) if prev.contains(&s) => Some(d),
        _ => None,
    });
    z.extend(copied);
}

// TRLC-LINKS: REQ-TC-600
fn step_zero(mi: &MI, z: &mut BTreeSet<Reg>) {
    if is_opaque(mi) {
        z.clear();
        return;
    }
    match mi {
        MI::Li(d, Imm::Num(0)) => {
            z.insert(*d);
        }
        MI::Mov(None, d, s) => {
            if z.contains(s) {
                z.insert(*d);
            } else {
                z.remove(d);
            }
        }
        MI::Multi(v) => step_zero_multi(v, z),
        _ => {
            for d in mi.defs_uses().0 {
                z.remove(&d);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn merge_zero_succs(
    succs: &[usize],
    z: &BTreeSet<Reg>,
    z_in: &mut [Option<BTreeSet<Reg>>],
) -> bool {
    let mut changed = false;
    for &succ in succs {
        let merged = Some(match &z_in[succ] {
            None => z.clone(),
            Some(prev) => prev.intersection(z).copied().collect(),
        });
        if merged != z_in[succ] {
            z_in[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn transfer_zero(mf: &MFunc, (s, e): (usize, usize), mut z: BTreeSet<Reg>) -> BTreeSet<Reg> {
    for mi in &mf.insts[s..e] {
        step_zero(mi, &mut z);
    }
    z
}

// TRLC-LINKS: REQ-TC-600
/// Registers provably holding constant `0` on every path reaching `at`.
fn known_zero_at(mf: &MFunc, at: usize) -> BTreeSet<Reg> {
    let cfg = crate::regalloc::cfg(mf);
    let mut z_in: Vec<Option<BTreeSet<Reg>>> = vec![None; cfg.blocks.len()];
    z_in[0] = Some(BTreeSet::new());
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..cfg.blocks.len() {
            let Some(z0) = z_in[b].clone() else { continue };
            let z = transfer_zero(mf, cfg.blocks[b], z0);
            changed |= merge_zero_succs(&cfg.succs[b], &z, &mut z_in);
        }
    }
    let Some(b) = cfg.blocks.iter().position(|&(s, e)| at >= s && at < e) else {
        return BTreeSet::new();
    };
    z_in[b].clone().map_or_else(BTreeSet::new, |z0| {
        transfer_zero(mf, (cfg.blocks[b].0, at), z0)
    })
}

// TRLC-LINKS: REQ-TC-600
fn flag_effect(mi: &MI) -> Option<bool> {
    match mi {
        MI::Loc(..) => None,
        MI::Jump(Some(_), ..) | MI::Comp(Some(_), ..) | MI::Mov(Some(_), ..) => Some(false),
        MI::Comp(None, _)
        | MI::Jump(None, ..)
        | MI::JumpInd(..)
        | MI::Label(_)
        | MI::Call(_)
        | MI::CallInd(_)
        | MI::Ret => Some(true),
        MI::Multi(v) => flag_effect_multi(v),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn flag_effect_multi(parts: &[MI]) -> Option<bool> {
    if parts
        .iter()
        .any(|p| matches!(p, MI::Comp(Some(_), ..) | MI::Mov(Some(_), ..)))
    {
        return Some(false);
    }
    parts
        .iter()
        .any(|p| matches!(p, MI::Comp(None, _)))
        .then_some(true)
}

// TRLC-LINKS: REQ-TC-600
/// True if no instruction after `start` (before the next flag write or block end) reads ASTAT flags.
fn flags_dead_after(mf: &MFunc, start: usize) -> bool {
    mf.insts[start..]
        .iter()
        .find_map(flag_effect)
        .unwrap_or(true)
}

// TRLC-LINKS: REQ-TC-600
fn extract_compu(mi: &MI) -> Option<(Reg, Reg)> {
    match mi {
        MI::Comp(None, Comp::CompU(z, g)) => Some((*z, *g)),
        MI::Multi(v) => v.iter().find_map(extract_compu),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn extract_sub(mi: &MI) -> Option<(Reg, Reg, Reg)> {
    match mi {
        MI::Comp(None, Comp::Op2(Op2::Sub, d, g, z)) => Some((*d, *g, *z)),
        MI::Multi(v) => v.iter().find_map(extract_sub),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn replace_compu_part(p: &MI, pass: &MI, d: Reg) -> Option<MI> {
    if matches!(p, MI::Comp(None, Comp::CompU(..))) {
        return Some(pass.clone());
    }
    let (pd, pu) = p.defs_uses();
    (!pd.contains(&d) && !pu.contains(&d)).then(|| p.clone())
}

// TRLC-LINKS: REQ-TC-600
fn replace_compu_with_pass(mf: &MFunc, mi: &MI, (d, g): (Reg, Reg)) -> Option<MI> {
    let pass = MI::Comp(None, Comp::Op1(Op1::Pass, d, g));
    match mi {
        MI::Comp(None, Comp::CompU(..)) => Some(pass),
        MI::Multi(v) => {
            let next: Vec<MI> = v
                .iter()
                .map(|p| replace_compu_part(p, &pass, d))
                .collect::<Option<_>>()?;
            crate::bundle::realize(mf, &next).map(MI::Multi)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn strip_sub(mi: &MI) -> Option<MI> {
    match mi {
        MI::Comp(None, Comp::Op2(Op2::Sub, ..)) => None,
        MI::Multi(v) => {
            let rest: Vec<MI> = v
                .iter()
                .filter(|p| !matches!(p, MI::Comp(None, Comp::Op2(Op2::Sub, ..))))
                .cloned()
                .collect();
            match rest.len() {
                0 => None,
                1 => Some(rest[0].clone()),
                _ => Some(MI::Multi(rest)),
            }
        }
        _ => Some(mi.clone()),
    }
}

// TRLC-LINKS: REQ-TC-600
fn next_real(insts: &[MI], mut i: usize) -> Option<usize> {
    while i < insts.len() {
        if !matches!(insts[i], MI::Loc(..)) {
            return Some(i);
        }
        i += 1;
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn writes_flags_or_ctrl(mi: &MI) -> bool {
    match mi {
        MI::Comp(..)
        | MI::Jump(..)
        | MI::JumpInd(..)
        | MI::Call(_)
        | MI::CallInd(_)
        | MI::Ret
        | MI::Label(_)
        | MI::Do(..)
        | MI::LoopEnd(_)
        | MI::SimdOn(..)
        | MI::SimdOff(_) => true,
        MI::Multi(v) => v.iter().any(writes_flags_or_ctrl),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
fn neutral_between(m: &MI, (z, g): (Reg, Reg)) -> bool {
    if writes_flags_or_ctrl(m) {
        return false;
    }
    let (d, u) = m.defs_uses();
    !d.contains(&z) && !u.contains(&z) && !d.contains(&g)
}

// TRLC-LINKS: REQ-TC-600
fn find_ge_jump(insts: &[MI], start: usize, zg: (Reg, Reg)) -> Option<(usize, u32)> {
    for (k, m) in insts.iter().enumerate().skip(start) {
        if matches!(m, MI::Loc(..)) {
            continue;
        }
        if let MI::Jump(Some(Cc::Ge), lbl, false) = *m {
            return Some((k, lbl));
        }
        if !neutral_between(m, zg) {
            return None;
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn try_fold_zero_at(mf: &mut MFunc, i: usize) -> Option<usize> {
    let (z, g) = extract_compu(&mf.insts[i])?;
    let (j_idx, lbl) = find_ge_jump(&mf.insts, i + 1, (z, g))?;
    let s_idx = next_real(&mf.insts, j_idx + 1)?;
    let (d, sg, sz) = extract_sub(&mf.insts[s_idx])?;
    let same_regs = d == z && sg == g && sz == z;
    if !same_regs || !known_zero_at(mf, i).contains(&z) || !flags_dead_after(mf, s_idx + 1) {
        return None;
    }
    mf.insts[i] = replace_compu_with_pass(mf, &mf.insts[i], (d, g))?;
    mf.insts[j_idx] = MI::Jump(Some(Cc::Eq), lbl, false);
    match strip_sub(&mf.insts[s_idx]) {
        Some(rem) => mf.insts[s_idx] = rem,
        None => {
            mf.insts.remove(s_idx);
        }
    }
    Some(j_idx + 1)
}

// TRLC-LINKS: REQ-TC-600
/// Folds `CompU(z, g); [non-flag insns]; Jump(Ge, L); Sub(z, g, z)` (when `z == 0`) into
/// `Pass(z, g); [non-flag insns]; Jump(Eq, L)`, then strips now-dead `Li(z, 0)` / `Mov` defs.
fn fold_zero_trip(mf: &mut MFunc) {
    let mut changed = false;
    let mut i = 0;
    while i < mf.insts.len() {
        if let Some(next) = try_fold_zero_at(mf, i) {
            changed = true;
            i = next;
        } else {
            i += 1;
        }
    }
    if changed {
        strip_dead_zero_defs(mf);
    }
}

// TRLC-LINKS: REQ-TC-600
fn strip_dead_zero_defs(mf: &mut MFunc) {
    let dead = unread(mf, |_, mi| match *mi {
        MI::Li(d @ Reg::R(_), Imm::Num(0)) | MI::Mov(None, d @ Reg::R(_), _) => Some(d),
        _ => None,
    });
    for idx in dead.into_iter().rev() {
        mf.insts.remove(idx);
    }
}

// TRLC-LINKS: REQ-TC-600
/// Removes data-register immediates that nothing reads before they are written again (the
/// trip count of a loop that the pipeliner replaced by its kernel's count).
fn strip_dead_imms(mf: &mut MFunc) {
    let mut dead = unread(mf, |_, mi| match *mi {
        MI::Li(d @ Reg::R(_), Imm::Num(_)) => Some(d),
        _ => None,
    });
    dead.retain(|idx| !spaces_dag_use(&mf.insts, *idx));
    for idx in dead.into_iter().rev() {
        mf.insts.remove(idx);
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether instruction `idx` keeps a DAG register write far enough from its use: without it
/// the instructions around it would stall longer (crate::dagdist).
fn spaces_dag_use(insts: &[MI], idx: usize) -> bool {
    let w = crate::dag_window();
    let (lo, hi) = (idx.saturating_sub(w), (idx + w + 1).min(insts.len()));
    let with = crate::dagdist::stalls(insts[lo..hi].iter());
    let without = crate::dagdist::stalls(
        insts[lo..hi]
            .iter()
            .enumerate()
            .filter(|(k, _)| lo + k != idx)
            .map(|(_, m)| m),
    );
    without > with
}

// TRLC-LINKS: REQ-TC-600
fn prop_dead_copy(mf: &mut MFunc) {
    while prop_dead_copy_step(mf) {}
}

/// A register copy `tmp = src` at index `k`.
#[derive(Clone, Copy)]
struct RegCopy {
    k: usize,
    tmp: Reg,
    src: Reg,
}

impl RegCopy {
    // TRLC-LINKS: REQ-TC-600
    /// Whether the copy may go as far as the schedule is concerned: scalar code, and no DAG
    /// stall appears without it.
    fn removable(self, mf: &MFunc) -> bool {
        crate::target::five_stage()
            && !crate::cstream::in_simd(mf, self.k)
            && !spaces_dag_use(&mf.insts, self.k)
    }
}

// TRLC-LINKS: REQ-TC-600
/// Whether the copy at `k` of the block `s..e` can go, after a change of its source's
/// definition or of its uses. `touched` holds the registers changed in this block so far.
fn try_prop_copy_in_block(
    mf: &mut MFunc,
    (s, k, e): (usize, usize, usize),
    (cfg, live_in, touched): (&Cfg, &[RegSet], &mut BTreeSet<Reg>),
) -> bool {
    let MI::Mov(None, tmp @ Reg::R(_), src @ Reg::R(_)) = mf.insts[k] else {
        return false;
    };
    if tmp == src {
        return true;
    }
    if touched.contains(&tmp) || touched.contains(&src) {
        return false;
    }
    let copy = RegCopy { k, tmp, src };
    let gone = (k > s && define_in_copy(mf, copy, (cfg, live_in)))
        || use_source(mf, (copy, e), (cfg, live_in));
    if gone {
        touched.extend([tmp, src]);
    }
    gone
}

// TRLC-LINKS: REQ-TC-600
/// Write a scalar result directly into the next register group when
/// the copy is the temporary's last use. Keep arithmetic flag effects.
fn define_in_copy(mf: &mut MFunc, copy: RegCopy, (cfg, live_in): (&Cfg, &[RegSet])) -> bool {
    let RegCopy { k, tmp, src } = copy;
    let defines = matches!(mf.insts[k - 1],
        MI::Ld(r, ..) | MI::Comp(None, Comp::Op2(Op2::Add | Op2::Sub, r, ..)) if r == src);
    let last_use = || !live_after(mf, (cfg, live_in), k).contains(&src);
    if !(defines && copy.removable(mf) && last_use()) {
        return false;
    }
    if let MI::Ld(r, ..) | MI::Comp(None, Comp::Op2(_, r, ..)) = &mut mf.insts[k - 1] {
        *r = tmp;
    }
    true
}

// TRLC-LINKS: REQ-TC-600
/// Lets the uses of the copy before index `e` read its source, if they can.
fn use_source(
    mf: &mut MFunc,
    (copy, e): (RegCopy, usize),
    (cfg, live_in): (&Cfg, &[RegSet]),
) -> bool {
    let RegCopy { k, tmp, src } = copy;
    let Some(u) = find_single_copy_use(mf, (k + 1, e), (tmp, src)) else {
        return false;
    };
    let uses = direct_uses(mf, (copy, u..e), (cfg, live_in));
    if uses == 0 || !copy.removable(mf) {
        let dead = !live_after(mf, (cfg, live_in), u).contains(&tmp);
        return rewrite_copy_use(&mut mf.insts[u], (tmp, src), dead);
    }
    for mi in &mut mf.insts[u..u + uses] {
        mi.map_regs(&mut |r, def| if !def && r == tmp { src } else { r });
    }
    true
}

// TRLC-LINKS: REQ-TC-600
/// How many instructions from the first use of the copy on, the start of `code`, can read the
/// source instead, where no bundle constrains them.
fn direct_uses(
    mf: &MFunc,
    (copy, code): (RegCopy, std::ops::Range<usize>),
    (cfg, live_in): (&Cfg, &[RegSet]),
) -> usize {
    let u = code.start;
    match mf.insts[u] {
        // A signedness cast before scaling an index needs no data-register copy.
        MI::Comp(None, Comp::Op2(Op2::Mul(..), dst, ..)) if dst == copy.tmp => 1,
        MI::Comp(None, Comp::Op1(Op1::LshiftI(_), ..)) => {
            let n = shifts(&mf.insts[code], copy);
            let dead = n > 0 && !live_after(mf, (cfg, live_in), u + n - 1).contains(&copy.tmp);
            if dead {
                n
            } else {
                0
            }
        }
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-600
/// How many of `code` are standalone shifts, ORs and moves that change neither register of
/// the copy. A word bitcast can feed several scalar shifts while the original
/// register stays live for a floating comparison. No bundle constraints
/// apply to these standalone reads.
fn shifts(code: &[MI], copy: RegCopy) -> usize {
    let result = |mi: &MI| match mi {
        MI::Comp(None, Comp::Op1(Op1::LshiftI(_) | Op1::Fext(..), d, _))
        | MI::Comp(None, Comp::Op2(Op2::Or, d, ..))
        | MI::Mov(_, d @ Reg::R(_), _) => Some(*d),
        _ => None,
    };
    code.iter()
        .take_while(|mi| result(mi).is_some_and(|d| d != copy.src && d != copy.tmp))
        .count()
}

// TRLC-LINKS: REQ-TC-600
fn prop_dead_copy_block(
    mf: &mut MFunc,
    (s, e): (usize, usize),
    (cfg, live_in, remove): (&Cfg, &[RegSet], &mut Vec<usize>),
) {
    let mut touched = BTreeSet::new();
    for k in s..e {
        if try_prop_copy_in_block(mf, (s, k, e), (cfg, live_in, &mut touched)) {
            remove.push(k);
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn prop_dead_copy_step(mf: &mut MFunc) -> bool {
    let (cfg, live_in) = block_liveness(mf);
    let mut remove = Vec::new();
    for &(s, e) in &cfg.blocks {
        prop_dead_copy_block(mf, (s, e), (&cfg, &live_in, &mut remove));
    }
    let changed = !remove.is_empty();
    for k in remove.into_iter().rev() {
        mf.insts.remove(k);
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn find_single_copy_use(
    mf: &MFunc,
    (lo, hi): (usize, usize),
    (tmp, src): (Reg, Reg),
) -> Option<usize> {
    for k in lo..hi {
        let mi = &mf.insts[k];
        if matches!(mi, MI::Loc(..)) {
            continue;
        }
        if matches!(
            mi,
            MI::SimdOn(..) | MI::SimdOff(_) | MI::Call(_) | MI::CallInd(_)
        ) {
            return None;
        }
        let (defs, uses) = mi.defs_uses();
        if uses.contains(&tmp) {
            return Some(k);
        }
        if defs.contains(&tmp) || defs.contains(&src) {
            return None;
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn rewrite_copy_use(mi: &mut MI, (tmp, src): (Reg, Reg), tmp_dead_after: bool) -> bool {
    match mi {
        MI::Mov(None, dst, s) if *s == tmp && tmp_dead_after && *dst != tmp => {
            *s = src;
            true
        }
        MI::Comp(None, Comp::Op1(op, dst, s)) if *s == tmp && *dst == tmp => {
            *mi = MI::Comp(None, Comp::Op1(*op, tmp, src));
            true
        }
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-600
fn has_lreg(mf: &MFunc, i_reg: Reg) -> bool {
    let Reg::I(n) = i_reg else { return true };
    let l = Reg::Sys(Sys::L(n));
    mf.insts.iter().any(|m| m.defs_uses().0.contains(&l))
}

// TRLC-LINKS: REQ-TC-600
fn stops_back_copy_scan(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Label(_)
            | MI::Jump(None, ..)
            | MI::JumpInd(..)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Do(..)
    )
}

// TRLC-LINKS: REQ-TC-600
fn reg_copy_dest(mi: &MI, i_base: Reg, clobbered: &BTreeSet<Reg>) -> Option<Reg> {
    match *mi {
        MI::Mov(None, r_b @ Reg::R(_), src) if src == i_base && !clobbered.contains(&r_b) => {
            Some(r_b)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn find_reg_copy_of(mf: &MFunc, before: usize, i_base: Reg) -> Option<Reg> {
    let mut clobbered = BTreeSet::new();
    for mi in mf.insts[..before].iter().rev() {
        if stops_back_copy_scan(mi) {
            break;
        }
        if let Some(r_b) = reg_copy_dest(mi, i_base, &clobbered) {
            return Some(r_b);
        }
        let defs = mi.defs_uses().0;
        if defs.contains(&i_base) {
            break;
        }
        clobbered.extend(defs);
    }
    None
}

/// Matched linear `M_x = R_a; ...; I_tmp = MODIFY(I_b, M_x); R_d = I_tmp` candidate.
struct ModToAdd {
    m_idx: usize,
    mod_idx: usize,
    r_dst: Reg,
    i_base: Reg,
    r_off: Reg,
    opt_rb: Option<Reg>,
}

// TRLC-LINKS: REQ-TC-600
/// Folds linear `M_x = R_a; ...; I_tmp = MODIFY(I_b, M_x); R_d = I_tmp` into `R_d = R_b + R_a`
/// (or `R_d = I_b; R_d = R_d + R_a`), eliminating SHARC+ 4-cycle DAG write-to-use stalls.
fn fold_modify_to_add(mf: &mut MFunc) {
    while let Some(h) = find_modify_to_add(mf) {
        mf.insts.remove(h.mod_idx + 1);
        mf.insts.remove(h.mod_idx);
        if let Some(rb) = h.opt_rb {
            mf.insts[h.m_idx] = MI::Comp(None, Comp::Op2(Op2::Add, h.r_dst, rb, h.r_off));
        } else {
            mf.insts.splice(
                h.m_idx..=h.m_idx,
                [
                    MI::Mov(None, h.r_dst, h.i_base),
                    MI::Comp(None, Comp::Op2(Op2::Add, h.r_dst, h.r_dst, h.r_off)),
                ],
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn extract_modify_pair(mf: &MFunc, idx: usize) -> Option<(Reg, Reg, Reg, Reg)> {
    let MI::ModifyM(i_tmp @ Reg::I(_), i_base @ Reg::I(_), m_reg @ Reg::M(_)) = mf.insts[idx]
    else {
        return None;
    };
    let MI::Mov(None, r_dst @ Reg::R(_), src_i) = mf.insts[idx + 1] else {
        return None;
    };
    let ok = i_tmp != i_base && src_i == i_tmp && !has_lreg(mf, i_base);
    ok.then_some((i_tmp, i_base, m_reg, r_dst))
}

// TRLC-LINKS: REQ-TC-600
fn match_modify_at(
    mf: &MFunc,
    (cfg, live_in): (&Cfg, &[RegSet]),
    (blk_s, idx): (usize, usize),
) -> Option<ModToAdd> {
    let (i_tmp, i_base, m_reg, r_dst) = extract_modify_pair(mf, idx)?;
    let live = live_after(mf, (cfg, live_in), idx + 1);
    if live.contains(&i_tmp) || live.contains(&m_reg) {
        return None;
    }
    let (m_idx, r_off) = find_m_def(mf, (blk_s, idx), (m_reg, i_base, r_dst))?;
    let opt_rb = find_reg_copy_of(mf, m_idx, i_base);
    let ok = (opt_rb.is_some() || r_dst != r_off) && flags_dead_after(mf, m_idx);
    ok.then_some(ModToAdd {
        m_idx,
        mod_idx: idx,
        r_dst,
        i_base,
        r_off,
        opt_rb,
    })
}

// TRLC-LINKS: REQ-TC-600
fn find_modify_in_block(
    mf: &MFunc,
    (cfg, live_in): (&Cfg, &[RegSet]),
    (s, e): (usize, usize),
) -> Option<ModToAdd> {
    (s..e.saturating_sub(1)).find_map(|idx| match_modify_at(mf, (cfg, live_in), (s, idx)))
}

// TRLC-LINKS: REQ-TC-600
fn find_modify_to_add(mf: &MFunc) -> Option<ModToAdd> {
    let (cfg, live_in) = block_liveness(mf);
    cfg.blocks
        .iter()
        .find_map(|&(s, e)| find_modify_in_block(mf, (&cfg, &live_in), (s, e)))
}

// TRLC-LINKS: REQ-TC-600
fn interferes_with_m_fold(mi: &MI, (m_reg, i_base, r_dst): (Reg, Reg, Reg)) -> bool {
    let (defs, uses) = mi.defs_uses();
    let bad_def = defs.contains(&m_reg) || defs.contains(&i_base) || defs.contains(&r_dst);
    let bad_use = uses.contains(&r_dst) || uses.contains(&m_reg);
    bad_def || bad_use
}

// TRLC-LINKS: REQ-TC-600
fn m_def_off(mi: &MI, m_reg: Reg) -> Option<Reg> {
    match *mi {
        MI::Mov(None, d, r_off @ Reg::R(_)) if d == m_reg => Some(r_off),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-600
fn find_m_def(
    mf: &MFunc,
    (blk_s, mod_idx): (usize, usize),
    regs: (Reg, Reg, Reg),
) -> Option<(usize, Reg)> {
    let lo = blk_s.max(mod_idx.saturating_sub(5));
    for k in (lo..mod_idx).rev() {
        let mi = &mf.insts[k];
        if let Some(r_off) = m_def_off(mi, regs.0) {
            return Some((k, r_off));
        }
        if interferes_with_m_fold(mi, regs) {
            return None;
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn stores_to_frame(mi: &MI, r: Reg, copied_to: &BTreeSet<Reg>) -> bool {
    let hit = |p: &MI| matches!(p, MI::St(sr, false, Addr::Off(Reg::I(6), _)) if *sr == r || copied_to.contains(sr));
    match mi {
        MI::Multi(v) => v.iter().any(hit),
        m => hit(m),
    }
}

// TRLC-LINKS: REQ-TC-600
fn record_copy_of(mi: &MI, r: Reg, copied_to: &mut BTreeSet<Reg>) {
    if let MI::Mov(None, d, src) = *mi {
        if src == r {
            copied_to.insert(d);
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn dag1_saved_or_caller(mf: &MFunc, r: Reg) -> bool {
    if crate::regalloc::caller_saved(r) {
        return true;
    }
    let Some((s, e)) = crate::regalloc::cfg(mf).blocks.first().copied() else {
        return false;
    };
    let mut copied_to = BTreeSet::new();
    for mi in &mf.insts[s..e] {
        record_copy_of(mi, r, &mut copied_to);
        if stores_to_frame(mi, r, &copied_to) {
            return true;
        }
    }
    false
}

// TRLC-LINKS: REQ-TC-600
fn demote_pm_load(mi: &mut MI, i_pm: Reg, i_free: Reg) {
    if let MI::Ld(r, true, Addr::Off(p, off)) = *mi {
        if p == i_pm {
            *mi = MI::Ld(r, false, Addr::Off(i_free, off));
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn try_demote_with_reg(
    mf: &mut MFunc,
    (cfg, live_in, reach): (&Cfg, &[RegSet], &[bool]),
    (def_idx, b0_e, i_pm, r_src, i_free): (usize, usize, Reg, Reg, Reg),
) -> bool {
    if !dag1_saved_or_caller(mf, i_free) || has_lreg(mf, i_free) {
        return false;
    }
    let Some(ins_after) = find_insert_point(mf, (cfg, live_in), (def_idx, b0_e, r_src, i_free))
    else {
        return false;
    };
    let loads = collect_demotable_loads(mf, (cfg, live_in, reach), (ins_after, i_pm, i_free));
    if loads.len() < 2 {
        return false;
    }
    for l in loads {
        demote_pm_load(&mut mf.insts[l], i_pm, i_free);
    }
    mf.insts.insert(ins_after + 1, MI::Mov(None, i_free, r_src));
    true
}

// TRLC-LINKS: REQ-TC-600
/// Demotes repeated standalone `PM(off, I_pm)` loads initialized from a block-0 `I_pm = R_src`
/// move to `DM(off, I_free)` using an unused DAG1 register.
fn demote_nondual_pm(mf: &mut MFunc) {
    let (cfg, live_in) = block_liveness(mf);
    let Some((b0_s, b0_e)) = cfg.blocks.first().copied() else {
        return;
    };
    let Some((def_idx, i_pm, r_src)) = (b0_s..b0_e).find_map(|k| match mf.insts[k] {
        MI::Mov(None, d @ Reg::I(12..=15), s @ Reg::R(_)) => Some((k, d, s)),
        _ => None,
    }) else {
        return;
    };
    let reach = reaching_single_def(mf, &cfg, (def_idx, i_pm));
    for n in [3u8, 5, 2, 1, 0, 4] {
        if try_demote_with_reg(
            mf,
            (&cfg, &live_in, &reach),
            (def_idx, b0_e, i_pm, r_src, Reg::I(n)),
        ) {
            return;
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn merge_bool_succs(succs: &[usize], ok: bool, state: &mut [Option<bool>]) -> bool {
    let mut changed = false;
    for &succ in succs {
        let merged = Some(state[succ].map_or(ok, |prev| prev && ok));
        if merged != state[succ] {
            state[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn transfer_reach_block(
    mf: &MFunc,
    (s, e): (usize, usize),
    (def_idx, i_pm, mut ok): (usize, Reg, bool),
) -> bool {
    for (k, mi) in mf.insts[s..e].iter().enumerate() {
        if s + k == def_idx {
            ok = true;
        } else if mi.defs_uses().0.contains(&i_pm) {
            ok = false;
        }
    }
    ok
}

// TRLC-LINKS: REQ-TC-600
fn reaching_single_def(mf: &MFunc, cfg: &Cfg, (def_idx, i_pm): (usize, Reg)) -> Vec<bool> {
    let mut in_ok: Vec<Option<bool>> = vec![None; cfg.blocks.len()];
    in_ok[0] = Some(false);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..cfg.blocks.len() {
            let Some(ok0) = in_ok[b] else { continue };
            let ok = transfer_reach_block(mf, cfg.blocks[b], (def_idx, i_pm, ok0));
            changed |= merge_bool_succs(&cfg.succs[b], ok, &mut in_ok);
        }
    }
    in_ok.into_iter().map(|x| x.unwrap_or(false)).collect()
}

// TRLC-LINKS: REQ-TC-600
fn find_insert_point(
    mf: &MFunc,
    (cfg, live_in): (&Cfg, &[RegSet]),
    (def_idx, b0_e, r_src, i_free): (usize, usize, Reg, Reg),
) -> Option<usize> {
    for k in def_idx..b0_e {
        if k > def_idx && mf.insts[k].defs_uses().0.contains(&r_src) {
            return None;
        }
        if !live_after(mf, (cfg, live_in), k).contains(&i_free) {
            return Some(k);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn breaks_demote(mi: &MI, (i_free, i_pm): (Reg, Reg)) -> bool {
    if matches!(mi, MI::Call(_) | MI::CallInd(_)) {
        return true;
    }
    let (defs, uses) = mi.defs_uses();
    defs.contains(&i_free) || uses.contains(&i_free) || defs.contains(&i_pm)
}

// TRLC-LINKS: REQ-TC-600
fn transfer_clean_block(
    mf: &MFunc,
    (b, s, e): (usize, usize, usize),
    (ins_after, i_pm, i_free, mut ok): (usize, Reg, Reg, bool),
) -> bool {
    for (k, mi) in mf.insts[s..e].iter().enumerate() {
        if b == 0 && s + k == ins_after {
            ok = true;
        } else if ok && breaks_demote(mi, (i_free, i_pm)) {
            ok = false;
        }
    }
    ok
}

// TRLC-LINKS: REQ-TC-600
fn propagate_clean_succs(
    (succs, live_in): (&[usize], &[RegSet]),
    (ok, i_free): (bool, Reg),
    clean: &mut [Option<bool>],
) -> bool {
    let mut changed = false;
    for &succ in succs {
        let next_ok = ok && !live_in[succ].contains(&i_free);
        let merged = Some(clean[succ].map_or(next_ok, |prev| prev && next_ok));
        if merged != clean[succ] {
            clean[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn compute_clean_blocks(
    mf: &MFunc,
    (cfg, live_in): (&Cfg, &[RegSet]),
    (ins_after, i_pm, i_free): (usize, Reg, Reg),
) -> Vec<bool> {
    let mut clean: Vec<Option<bool>> = vec![None; cfg.blocks.len()];
    clean[0] = Some(false);
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..cfg.blocks.len() {
            let Some(ok0) = clean[b] else { continue };
            let (s, e) = cfg.blocks[b];
            let ok = transfer_clean_block(mf, (b, s, e), (ins_after, i_pm, i_free, ok0));
            changed |= propagate_clean_succs((&cfg.succs[b], live_in), (ok, i_free), &mut clean);
        }
    }
    clean.into_iter().map(|x| x.unwrap_or(false)).collect()
}

// TRLC-LINKS: REQ-TC-600
fn collect_block_loads(
    mf: &MFunc,
    (b, s, e, start_ok): (usize, usize, usize, bool),
    (ins_after, i_pm, i_free, loads): (usize, Reg, Reg, &mut Vec<usize>),
) {
    let mut ok = start_ok;
    for (k, mi) in mf.insts[s..e].iter().enumerate() {
        let idx = s + k;
        if b == 0 && idx == ins_after {
            ok = true;
            continue;
        }
        if !ok {
            continue;
        }
        if matches!(mi, MI::Ld(Reg::R(_), true, Addr::Off(p, _)) if *p == i_pm) {
            loads.push(idx);
        }
        if breaks_demote(mi, (i_free, i_pm)) {
            ok = false;
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn collect_demotable_loads(
    mf: &MFunc,
    (cfg, live_in, reach): (&Cfg, &[RegSet], &[bool]),
    (ins_after, i_pm, i_free): (usize, Reg, Reg),
) -> Vec<usize> {
    let clean = compute_clean_blocks(mf, (cfg, live_in), (ins_after, i_pm, i_free));
    let mut loads = Vec::new();
    for (b, &(s, e)) in cfg.blocks.iter().enumerate() {
        let start_ok = b != 0 && reach[b] && clean[b];
        collect_block_loads(
            mf,
            (b, s, e, start_ok),
            (ins_after, i_pm, i_free, &mut loads),
        );
    }
    loads
}

// TRLC-LINKS: REQ-TC-600
fn next_code(insts: &[MI], mut i: usize) -> Option<usize> {
    while i < insts.len() {
        if !matches!(insts[i], MI::Loc(..) | MI::Label(_)) {
            return Some(i);
        }
        i += 1;
    }
    None
}

// TRLC-LINKS: REQ-TC-600
fn is_flag_cmp(m: &MI) -> bool {
    matches!(
        m,
        MI::Comp(None, Comp::Comp(..) | Comp::CompU(..) | Comp::Btst(..))
    )
}

// TRLC-LINKS: REQ-TC-600
fn match_cmp_branch_head(mf: &MFunc, t_lbl: usize) -> Option<(Vec<MI>, Cc, u32, usize)> {
    let i1 = next_code(&mf.insts, t_lbl + 1)?;
    let i2 = next_real(&mf.insts, i1 + 1)?;
    if is_flag_cmp(&mf.insts[i1]) {
        if let MI::Jump(Some(cc), br_tgt, false) = mf.insts[i2] {
            return Some((vec![mf.insts[i1].clone()], cc, br_tgt, i2 + 1));
        }
        return None;
    }
    if !matches!(mf.insts[i1], MI::Comp(None, _)) || !is_flag_cmp(&mf.insts[i2]) {
        return None;
    }
    let i3 = next_real(&mf.insts, i2 + 1)?;
    let MI::Jump(Some(cc), br_tgt, false) = mf.insts[i3] else {
        return None;
    };
    Some((
        vec![mf.insts[i1].clone(), mf.insts[i2].clone()],
        cc,
        br_tgt,
        i3 + 1,
    ))
}

// TRLC-LINKS: REQ-TC-600
fn label_positions(mf: &MFunc) -> BTreeMap<u32, usize> {
    mf.insts
        .iter()
        .enumerate()
        .filter_map(|(idx, mi)| match *mi {
            MI::Label(l) => Some((l, idx)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-600
fn ensure_fall_label(
    mf: &mut MFunc,
    after_idx: usize,
    (j, sink): (&mut usize, &mut [usize]),
) -> u32 {
    if let MI::Label(l) = mf.insts[after_idx] {
        return l;
    }
    let l = mf.new_label();
    mf.insts.insert(after_idx, MI::Label(l));
    for idx in sink.iter_mut() {
        if *idx >= after_idx {
            *idx += 1;
        }
    }
    if *j >= after_idx {
        *j += 1;
    }
    l
}

// TRLC-LINKS: REQ-TC-600
fn try_tail_dup_at(mf: &mut MFunc, j: usize, lbl_pos: &BTreeMap<u32, usize>) -> Option<usize> {
    let MI::Jump(None, tgt, false) = mf.insts[j] else {
        return None;
    };
    let &t_lbl = lbl_pos.get(&tgt)?;
    let (prefix, cc, br_tgt, after_idx) = match_cmp_branch_head(mf, t_lbl)?;
    if after_idx >= mf.insts.len() || (t_lbl <= j && j <= after_idx) {
        return None;
    }
    let mut sink = find_sinkable_slots(mf, j, &prefix);
    if sink.is_empty() {
        return None;
    }
    let mut j_cur = j;
    let fall_lbl = ensure_fall_label(mf, after_idx, (&mut j_cur, &mut sink));
    let mut moved: Vec<MI> = sink
        .iter()
        .rev()
        .map(|&idx| {
            if idx < j_cur {
                j_cur -= 1;
            }
            mf.insts.remove(idx)
        })
        .collect();
    moved.reverse();
    let mut repl = Vec::with_capacity(prefix.len() + moved.len() + 2);
    repl.extend(prefix);
    repl.extend(moved);
    repl.push(MI::Jump(Some(cc), br_tgt, false));
    repl.push(MI::Jump(None, fall_lbl, false));
    let adv = repl.len();
    mf.insts.splice(j_cur..=j_cur, repl);
    Some(j_cur + adv)
}

// TRLC-LINKS: REQ-TC-600
/// Tail-duplicates a 2- or 3-instruction `[Comp;] Cmp; CondJump` target into an
/// unconditional `Jump(tgt)` when preceded by 1-2 `slot_ok(..., true)` instructions.
fn tail_dup_cmp_branch(mf: &mut MFunc) {
    let mut lbl_pos = label_positions(mf);
    let mut j = 0;
    while j < mf.insts.len() {
        if let Some(next) = try_tail_dup_at(mf, j, &lbl_pos) {
            lbl_pos = label_positions(mf);
            j = next;
        } else {
            j += 1;
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn stops_sink_scan(mi: &MI) -> bool {
    matches!(
        mi,
        MI::Label(_)
            | MI::Jump(..)
            | MI::JumpInd(..)
            | MI::Call(_)
            | MI::CallInd(_)
            | MI::Do(..)
            | MI::LoopEnd(_)
            | MI::SimdOn(..)
            | MI::SimdOff(_)
    )
}

// TRLC-LINKS: REQ-TC-600
fn slot_is_sinkable(
    mi: &MI,
    (defs, uses): (&[Reg], &[Reg]),
    (b_defs, b_uses): (&BTreeSet<Reg>, &BTreeSet<Reg>),
) -> bool {
    let ok_kind = super::slot_ok(mi, true) && !matches!(mi, MI::Ld(..) | MI::St(..));
    let defs_ok = defs
        .iter()
        .all(|r| !b_uses.contains(r) && !b_defs.contains(r));
    let uses_ok = uses.iter().all(|r| !b_defs.contains(r));
    ok_kind && defs_ok && uses_ok
}

// TRLC-LINKS: REQ-TC-600
/// The instructions before the jump at `j` that may run after `prefix` instead: they write
/// nothing that it reads or writes, and read nothing that it writes.
fn find_sinkable_slots(mf: &MFunc, j: usize, prefix: &[MI]) -> Vec<usize> {
    let lo = j.saturating_sub(3);
    let mut picked = Vec::new();
    let mut blocked_defs = BTreeSet::new();
    let mut blocked_uses = BTreeSet::new();
    for mi in prefix {
        let (defs, uses) = mi.defs_uses();
        blocked_defs.extend(defs);
        blocked_uses.extend(uses);
    }
    for k in (lo..j).rev() {
        let mi = &mf.insts[k];
        if stops_sink_scan(mi) {
            break;
        }
        let (defs, uses) = mi.defs_uses();
        if picked.len() < 2 && slot_is_sinkable(mi, (&defs, &uses), (&blocked_defs, &blocked_uses))
        {
            picked.push(k);
        } else {
            blocked_defs.extend(defs);
            blocked_uses.extend(uses);
        }
    }
    picked.reverse();
    picked
}

// TRLC-LINKS: REQ-TC-600
fn step_const(mi: &MI, cur: &mut BTreeMap<Reg, u32>) {
    if is_opaque(mi) {
        cur.clear();
        return;
    }
    match *mi {
        MI::Li(r @ Reg::R(_), Imm::Num(v)) => {
            cur.insert(r, v);
        }
        MI::Mov(None, d @ Reg::R(_), s @ Reg::R(_)) => {
            if let Some(&v) = cur.get(&s) {
                cur.insert(d, v);
            } else {
                cur.remove(&d);
            }
        }
        _ => {
            for d in mi.defs_uses().0 {
                cur.remove(&d);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn merge_const_succs(
    succs: &[usize],
    cur: &BTreeMap<Reg, u32>,
    c_in: &mut [Option<BTreeMap<Reg, u32>>],
) -> bool {
    let mut changed = false;
    for &succ in succs {
        let merged = Some(match &c_in[succ] {
            None => cur.clone(),
            Some(prev) => prev
                .iter()
                .filter(|(k, v)| cur.get(k) == Some(*v))
                .map(|(&k, &v)| (k, v))
                .collect(),
        });
        if merged != c_in[succ] {
            c_in[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn sweep_consts(mf: &MFunc, cfg: &Cfg, c_in: &mut [Option<BTreeMap<Reg, u32>>]) -> bool {
    let mut changed = false;
    for b in 0..cfg.blocks.len() {
        let Some(mut cur) = c_in[b].clone() else {
            continue;
        };
        let (s, e) = cfg.blocks[b];
        mf.insts[s..e]
            .iter()
            .for_each(|mi| step_const(mi, &mut cur));
        changed |= merge_const_succs(&cfg.succs[b], &cur, c_in);
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn block_consts(mf: &MFunc, cfg: &Cfg) -> Vec<BTreeMap<Reg, u32>> {
    let mut c_in: Vec<Option<BTreeMap<Reg, u32>>> = vec![None; cfg.blocks.len()];
    c_in[0] = Some(BTreeMap::new());
    while sweep_consts(mf, cfg, &mut c_in) {}
    c_in.into_iter().map(Option::unwrap_or_default).collect()
}

// TRLC-LINKS: REQ-TC-600
fn kill_bounds_defs(mi: &MI, bm: &mut BTreeMap<Reg, u32>, last_cmp: &mut Option<(Reg, u32)>) {
    if is_opaque(mi) {
        bm.clear();
        *last_cmp = None;
        return;
    }
    for d in mi.defs_uses().0 {
        bm.remove(&d);
        if last_cmp.is_some_and(|(r, _)| r == d) {
            *last_cmp = None;
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn transfer_bounds_block(
    mf: &MFunc,
    (s, e): (usize, usize),
    (mut bm, mut cm): (BTreeMap<Reg, u32>, BTreeMap<Reg, u32>),
) -> (BTreeMap<Reg, u32>, Option<(Reg, u32)>) {
    let mut last_cmp: Option<(Reg, u32)> = None;
    let mut fall_fact: Option<(Reg, u32)> = None;
    for mi in &mf.insts[s..e] {
        if let Some((r, k)) = extract_compu(mi) {
            last_cmp = cm
                .get(&k)
                .copied()
                .filter(|&v| v <= 0x7FFF_FFFF)
                .map(|v| (r, v));
        } else if matches!(mi, MI::Jump(Some(Cc::Ge), _, false)) {
            fall_fact = last_cmp;
        } else if writes_flags_or_ctrl(mi) {
            last_cmp = None;
        }
        kill_bounds_defs(mi, &mut bm, &mut last_cmp);
        step_const(mi, &mut cm);
    }
    (bm, fall_fact)
}

// TRLC-LINKS: REQ-TC-600
fn apply_fall_fact(edge: &mut BTreeMap<Reg, u32>, is_fall: bool, fall_fact: Option<(Reg, u32)>) {
    if !is_fall {
        return;
    }
    if let Some((r, v)) = fall_fact {
        edge.entry(r).and_modify(|p| *p = (*p).min(v)).or_insert(v);
    }
}

// TRLC-LINKS: REQ-TC-600
fn merge_bounds_succs(
    (succs, fall_blk, fall_fact): (&[usize], Option<usize>, Option<(Reg, u32)>),
    cur: &BTreeMap<Reg, u32>,
    b_in: &mut [Option<BTreeMap<Reg, u32>>],
) -> bool {
    let mut changed = false;
    for &succ in succs {
        let mut edge = cur.clone();
        apply_fall_fact(&mut edge, Some(succ) == fall_blk, fall_fact);
        let merged = Some(match &b_in[succ] {
            None => edge,
            Some(prev) => prev
                .iter()
                .filter_map(|(&k, &pv)| edge.get(&k).map(|&ev| (k, pv.max(ev))))
                .collect(),
        });
        if merged != b_in[succ] {
            b_in[succ] = merged;
            changed = true;
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-600
fn block_upper_bounds(
    mf: &MFunc,
    cfg: &Cfg,
    c_in: &[BTreeMap<Reg, u32>],
) -> Vec<BTreeMap<Reg, u32>> {
    let mut b_in: Vec<Option<BTreeMap<Reg, u32>>> = vec![None; cfg.blocks.len()];
    b_in[0] = Some(BTreeMap::new());
    let mut changed = true;
    while changed {
        changed = false;
        for b in 0..cfg.blocks.len() {
            let Some(bm0) = b_in[b].clone() else { continue };
            let (s, e) = cfg.blocks[b];
            let (bm, fall_fact) = transfer_bounds_block(mf, (s, e), (bm0, c_in[b].clone()));
            let fall_blk = cfg.blocks.iter().position(|&(bs, _)| bs == e);
            changed |= merge_bounds_succs((&cfg.succs[b], fall_blk, fall_fact), &bm, &mut b_in);
        }
    }
    b_in.into_iter().map(Option::unwrap_or_default).collect()
}

// TRLC-LINKS: REQ-TC-600
fn match_dom_dec_at(
    mf: &MFunc,
    (k, e): (usize, usize),
    (bm, cm): (&BTreeMap<Reg, u32>, &BTreeMap<Reg, u32>),
) -> Option<(usize, usize)> {
    let MI::Comp(None, Comp::Op1(Op1::Dec, d, r)) = mf.insts[k] else {
        return None;
    };
    let &ub = bm.get(&r)?;
    let c_idx = next_real(&mf.insts, k + 1).filter(|&i| i < e)?;
    let MI::Comp(None, Comp::CompU(cd, ck)) = mf.insts[c_idx] else {
        return None;
    };
    if cd != d || cm.get(&ck).is_none_or(|&v| v < ub) {
        return None;
    }
    let j_idx = next_real(&mf.insts, c_idx + 1).filter(|&i| i < e)?;
    matches!(mf.insts[j_idx], MI::Jump(Some(Cc::Ge), _, false)).then_some((c_idx, j_idx))
}

// TRLC-LINKS: REQ-TC-600
fn collect_dom_dec_block(
    mf: &MFunc,
    (s, e): (usize, usize),
    (mut cm, mut bm): (BTreeMap<Reg, u32>, BTreeMap<Reg, u32>),
) -> Vec<(usize, usize)> {
    let mut hits = Vec::new();
    for k in s..e {
        if let Some(hit) = match_dom_dec_at(mf, (k, e), (&bm, &cm)) {
            hits.push(hit);
        }
        mf.insts[k].defs_uses().0.iter().for_each(|d| {
            bm.remove(d);
        });
        step_const(&mf.insts[k], &mut cm);
    }
    hits
}

// TRLC-LINKS: REQ-TC-600
fn apply_dom_dec_hits(mf: &mut MFunc, hits: Vec<(usize, usize)>) {
    for &(_, j) in &hits {
        if let MI::Jump(Some(Cc::Ge), lbl, false) = mf.insts[j] {
            mf.insts[j] = MI::Jump(Some(Cc::Lt), lbl, false);
        }
    }
    for (c, _) in hits.into_iter().rev() {
        mf.insts.remove(c);
    }
}

// TRLC-LINKS: REQ-TC-600
/// When `r <u C` (`C <= 0x7FFF_FFFF`) is proven on entry, folds `d = r - 1; CompU(d, C);
/// Jump(Ge, L)` into `d = r - 1; Jump(Lt, L)`.
fn fold_dom_dec_bound(mf: &mut MFunc) {
    let cfg = crate::regalloc::cfg(mf);
    let c_in = block_consts(mf, &cfg);
    let b_in = block_upper_bounds(mf, &cfg, &c_in);
    let mut hits = Vec::new();
    for (b, &(s, e)) in cfg.blocks.iter().enumerate() {
        hits.extend(collect_dom_dec_block(
            mf,
            (s, e),
            (c_in[b].clone(), b_in[b].clone()),
        ));
    }
    apply_dom_dec_hits(mf, hits);
}

// TRLC-LINKS: REQ-TC-600
fn sink_cold_imm(mf: &mut MFunc) {
    let cold_lbls: BTreeSet<u32> = crate::wcet::fallback_labels(mf).collect();
    if cold_lbls.is_empty() {
        return;
    }
    for _ in 0..8 {
        if !sink_cold_imm_step(mf, &cold_lbls) {
            break;
        }
    }
}

// TRLC-LINKS: REQ-TC-600
fn try_sink_one_imm(mf: &mut MFunc, cs: usize, (r, v): (Reg, u32)) -> bool {
    let mut trial = mf.clone();
    trial.insts.insert(cs + 1, MI::Li(r, Imm::Num(v)));
    let again = MI::Li(r, Imm::Num(v));
    let dead = unread(&trial, |idx, mi| {
        (idx != cs + 1 && *mi == again).then_some(r)
    });
    if dead.is_empty() {
        return false;
    }
    for idx in dead.into_iter().rev() {
        trial.insts.remove(idx);
    }
    *mf = trial;
    true
}

// TRLC-LINKS: REQ-TC-600
fn sink_cold_imm_step(mf: &mut MFunc, cold_lbls: &BTreeSet<u32>) -> bool {
    let (cfg, live_in) = block_liveness(mf);
    let c_in = block_consts(mf, &cfg);
    for (cb, &(cs, _)) in cfg.blocks.iter().enumerate() {
        let is_cold = matches!(mf.insts.get(cs), Some(MI::Label(l)) if cold_lbls.contains(l));
        if !is_cold {
            continue;
        }
        let mut cands = c_in[cb]
            .iter()
            .filter(|(&r, _)| live_in[cb].contains(&r))
            .map(|(&r, &v)| (r, v));
        if cands.any(|rv| try_sink_one_imm(mf, cs, rv)) {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn linear_step_needs_dead_index_and_flags() {
        let (ix, src, dst) = (Reg::I(1), Reg::R(2), Reg::R(3));
        for (next, fold) in [
            (MI::Mov(None, src, dst), true),
            (MI::Mov(None, src, ix), false),
            (MI::Mov(Some(Cc::Eq), src, dst), false),
        ] {
            let mut mf = MFunc {
                insts: vec![
                    MI::Mov(None, ix, src),
                    MI::Modify(ix, ix, 1),
                    MI::Mov(None, dst, ix),
                    next,
                    MI::Comp(None, Comp::Op1(Op1::Inc, dst, dst)),
                    MI::Mov(None, ix, dst),
                ],
                ..Default::default()
            };
            fold_pointer_steps(&mut mf);
            assert_eq!(
                mf.insts[0] == MI::Comp(None, Comp::Op1(Op1::Inc, dst, src)),
                fold
            );
        }
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn split_skip_guards_both_reloads_on_the_opposite_condition() {
        use Reg::{I, R};
        let mut mf = MFunc {
            insts: vec![
                MI::Jump(Some(Cc::Ne), 1, false),
                MI::Jump(None, 2, false),
                MI::Label(1),
                MI::Jump(None, 3, false),
                MI::Label(2),
                MI::Ld(R(0), false, Addr::Off(I(0), 31)),
                MI::Ld(R(5), false, Addr::Off(I(6), -32)),
                MI::Label(3),
                MI::Ret,
            ],
            ..Default::default()
        };
        predicate_indexed_loads(&mut mf);
        assert_eq!(
            mf.insts[..2],
            [
                MI::LdIf(Cc::Eq, R(0), false, Addr::Off(I(0), 31)),
                MI::LdIf(Cc::Eq, R(5), false, Addr::Off(I(6), -32)),
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn guarded_index_is_captured_before_the_default_overwrites_it() {
        use Reg::{I, M, R};
        let addr = Addr::PreM(I(3), M(4));
        let mut mf = MFunc {
            insts: vec![
                MI::Jump(Some(Cc::Ge), 1, false),
                MI::Mov(None, R(9), R(2)),
                MI::Jump(None, 2, false),
                MI::Label(1),
                MI::Mov(None, M(4), R(9)),
                MI::Ld(R(9), false, addr.clone()),
                MI::Label(2),
                MI::Ret,
            ],
            ..Default::default()
        };
        let mut overwritten = mf.clone();
        overwritten.insts.insert(7, MI::Mov(None, M(4), R(1)));
        predicate_indexed_loads(&mut overwritten);
        assert_eq!(overwritten.insts[0], MI::Mov(None, M(4), R(9)));
        assert_eq!(
            overwritten.insts[2],
            MI::LdIf(Cc::Ge, R(9), false, addr.clone())
        );
        predicate_indexed_loads(&mut mf);
        assert_eq!(
            mf.insts[..3],
            [
                MI::Mov(Some(Cc::Ge), M(4), R(9)),
                MI::Mov(None, R(9), R(2)),
                MI::LdIf(Cc::Ge, R(9), false, addr),
            ]
        );
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn unit_scale_requires_a_canonical_float() {
        let (x, k, dst) = (Reg::R(1), Reg::R(2), Reg::R(3));
        let mul = MI::Comp(None, Comp::Op2(Op2::FMul, dst, k, x));
        for canonical in [true, false] {
            let producer = if canonical {
                MI::Comp(
                    Some(Cc::Gt),
                    Comp::Fixup(crate::mir::Fixup::Sqrt, x, vec![dst]),
                )
            } else {
                MI::Ld(x, false, Addr::Off(Reg::I(0), 0))
            };
            let mut mf = MFunc {
                insts: vec![producer, MI::Li(k, Imm::Num(0x3f80_0000)), mul.clone()],
                ..Default::default()
            };
            fold_constant_setup(&mut mf);
            assert_eq!(
                mf.insts[2],
                if canonical {
                    MI::Mov(None, dst, x)
                } else {
                    mul.clone()
                }
            );
        }
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn scaled_index_reads_the_original_word_until_overwritten() {
        crate::target::with(sharc_isa::target::Cpu::Adsp21489, || {
            let (src, tmp, stride) = (Reg::R(1), Reg::R(8), Reg::R(3));
            let mul = |x| {
                MI::Comp(
                    None,
                    Comp::Op2(Op2::Mul(sir::arith::MulFmt::SSI, false), tmp, x, stride),
                )
            };
            for overwrite in [false, true] {
                let mut mf = MFunc {
                    insts: vec![
                        MI::Mov(None, tmp, src),
                        MI::Li(if overwrite { src } else { stride }, Imm::Num(8)),
                        mul(tmp),
                    ],
                    ..Default::default()
                };
                prop_dead_copy(&mut mf);
                assert_eq!(
                    mf.insts.last(),
                    Some(&mul(if overwrite { tmp } else { src }))
                );
            }
        });
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn shift_copy_cannot_cross_a_source_overwrite() {
        crate::target::with(sharc_isa::target::Cpu::Adsp21489, || {
            let (src, tmp, out) = (Reg::R(1), Reg::R(8), Reg::R(3));
            for overwrite in [false, true] {
                let mut mf = MFunc {
                    insts: vec![
                        MI::Mov(None, tmp, src),
                        MI::Comp(
                            None,
                            Comp::Op1(Op1::LshiftI(-1), if overwrite { src } else { out }, tmp),
                        ),
                        MI::Mov(Some(Cc::Sz), out, tmp),
                        MI::Li(tmp, Imm::Num(0)),
                    ],
                    ..Default::default()
                };
                prop_dead_copy(&mut mf);
                assert_eq!(mf.insts.len(), if overwrite { 4 } else { 3 });
                assert_eq!(
                    mf.insts[mf.insts.len() - 2],
                    MI::Mov(Some(Cc::Sz), out, if overwrite { tmp } else { src })
                );
            }
        });
    }

    // TRLC-LINKS: REQ-TC-600
    #[test]
    fn producer_copy_needs_a_dead_source_on_every_path() {
        crate::target::with(sharc_isa::target::Cpu::Adsp21489, || {
            let (src, dst) = (Reg::R(1), Reg::R(14));
            for (live, add) in [(true, false), (false, false), (true, true), (false, true)] {
                let producer = |r| {
                    if add {
                        MI::Comp(None, Comp::Op2(Op2::Add, r, Reg::R(2), dst))
                    } else {
                        MI::Ld(r, false, Addr::Off(Reg::I(0), 0))
                    }
                };
                let mut mf = MFunc {
                    insts: vec![
                        producer(src),
                        MI::Mov(None, dst, src),
                        MI::Jump(Some(Cc::Eq), 1, false),
                        MI::Li(src, Imm::Num(3)),
                        MI::Label(1),
                        MI::Comp(None, Comp::CompU(dst, if live { src } else { Reg::R(2) })),
                        MI::Li(src, Imm::Num(4)),
                    ],
                    ..Default::default()
                };
                prop_dead_copy(&mut mf);
                let expected = if live { src } else { dst };
                assert_eq!(mf.insts[0], producer(expected));
            }
        });
    }

    // TRLC-LINKS: REQ-TC-600
    /// Regression: folding a zero-trip guard must keep a return-value move `R0 = R4` right
    /// before an indirect return jump (`JUMP (M14, I12) (DB); RFRAME`).
    #[test]
    fn fold_zero_trip_preserves_return_value_copy() {
        let mut mf = MFunc {
            name: "_f".into(),
            insts: vec![
                MI::Li(Reg::R(1), Imm::Num(0)),
                MI::Comp(None, Comp::CompU(Reg::R(1), Reg::R(12))),
                MI::Jump(Some(Cc::Ge), 2, false),
                MI::Comp(None, Comp::Op2(Op2::Sub, Reg::R(1), Reg::R(12), Reg::R(1))),
                MI::Do(Reg::R(1), 1),
                MI::Comp(None, Comp::Op2(Op2::FAdd, Reg::R(4), Reg::R(4), Reg::R(8))),
                MI::LoopEnd(1),
                MI::Label(2),
                MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
                MI::Mov(None, Reg::R(0), Reg::R(4)),
                MI::JumpInd(Reg::M(14), Reg::I(12), true),
                MI::Nop,
                MI::Rframe,
            ],
            ..Default::default()
        };
        fold_zero_trip(&mut mf);
        assert!(
            mf.insts
                .iter()
                .any(|m| matches!(m, MI::Mov(None, Reg::R(0), Reg::R(4)))),
            "return-value move R0 = R4 was stripped:\n{}",
            mf.listing()
        );
    }
}
