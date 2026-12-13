// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Conditional select groups inside straight-line SIMD regions: recognizes the 3-instruction
//! select idiom (`dst = init; COMP/PASS/BTST; IF cc dst = alt_or_comp`) so two lanes'
//! conditional operations (such as `fmaxf` and crossing bookkeeping in Faust pitch trackers)
//! run in PEx and PEy using each PE's own `ASTATx`/`ASTATy` flags (PGR 3-41, table 4-50).

use super::{commutes, is_rv};
use crate::mir::{Cc, Comp, MFunc, Op1, Op2, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

/// The flag-setting operation of a select group (`k_cond - 1`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum FlagKind {
    Comp,
    CompU,
    FComp,
    Pass,
    Btst(u8),
}

/// The conditional update shape of a select group (`k_cond`), recording which operands alias
/// `dst` itself (e.g. `IF GE dst = dst XOR dst`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum UpdateKind {
    Mov,
    Op1(Op1, bool),
    Op2(Op2, bool, bool),
}

/// Shape key that two select groups must share to pair.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct SelectKey {
    flag: FlagKind,
    cc: Cc,
    update: UpdateKind,
}

/// A 3-instruction atomic select group `[k - 2, k - 1, k]` defining `dst`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Select {
    pub(super) dst: Reg,
    pub(super) key: SelectKey,
    pub(super) init_src: Reg,
    /// Operands of the flag-setter (`k - 1`): 1 or 2 virtual data registers.
    pub(super) flag_ops: [Option<Reg>; 2],
    /// Non-self operands of the conditional update (`k`): 0, 1, or 2 virtual data registers.
    pub(super) upd_ops: [Option<Reg>; 2],
    /// Whether the conditional update's two non-self operands commute.
    pub(super) upd_comm: bool,
}

impl Select {
    // TRLC-LINKS: REQ-TC-597
    /// All external data-register inputs read by the select group (for `iso_size` and pairing).
    pub(super) fn all_inputs(&self) -> Vec<Reg> {
        let mut out = vec![self.init_src];
        out.extend(self.flag_ops.into_iter().flatten());
        out.extend(self.upd_ops.into_iter().flatten());
        out
    }
}

struct MatchCtx<'a> {
    mf: &'a MFunc,
    ops: &'a [MI],
    defs: BTreeMap<Reg, Vec<usize>>,
    first_read: BTreeMap<Reg, usize>,
    mf_uses: BTreeSet<Reg>,
}

// TRLC-LINKS: REQ-TC-597
/// Finds every valid 3-instruction select group `[k - 2, k - 1, k]` in `ops` whose
/// destination `dst` is defined only at `k - 2` and `k`, never read before `k`, and whose
/// flag-setter temp (if `PASS`) is never read anywhere in `mf`.
pub(super) fn find_selects(mf: &MFunc, ops: &[MI]) -> BTreeMap<usize, Select> {
    let (defs, first_read) = collect_defs_reads(ops);
    let ctx = MatchCtx {
        mf,
        ops,
        defs,
        first_read,
        mf_uses: all_uses(mf),
    };
    (2..ops.len())
        .filter_map(|k| match_triple(&ctx, k).map(|sel| (k, sel)))
        .collect()
}

// TRLC-LINKS: REQ-TC-597
fn collect_defs_reads(ops: &[MI]) -> (BTreeMap<Reg, Vec<usize>>, BTreeMap<Reg, usize>) {
    let mut defs: BTreeMap<Reg, Vec<usize>> = BTreeMap::new();
    let mut first_read: BTreeMap<Reg, usize> = BTreeMap::new();
    for (k, mi) in ops.iter().enumerate() {
        let (d, u) = mi.defs_uses();
        u.into_iter().for_each(|r| {
            first_read.entry(r).or_insert(k);
        });
        d.into_iter()
            .for_each(|r| defs.entry(r).or_default().push(k));
    }
    (defs, first_read)
}

// TRLC-LINKS: REQ-TC-597
fn all_uses(mf: &MFunc) -> BTreeSet<Reg> {
    let mut u = BTreeSet::new();
    for mi in &mf.insts {
        u.extend(mi.defs_uses().1);
    }
    u
}

// TRLC-LINKS: REQ-TC-597
fn match_triple(ctx: &MatchCtx, k: usize) -> Option<Select> {
    let MI::Mov(None, dst, init_src) = ctx.ops[k - 2] else {
        return None;
    };
    if !valid_select_dst(ctx, k, (dst, init_src)) {
        return None;
    }
    let (flag, flag_ops) = match_flag(ctx, &ctx.ops[k - 1], dst)?;
    let (cc, update, upd_ops, upd_comm) = match_update(ctx.mf, &ctx.ops[k], dst)?;
    Some(Select {
        dst,
        key: SelectKey { flag, cc, update },
        init_src,
        flag_ops,
        upd_ops,
        upd_comm,
    })
}

// TRLC-LINKS: REQ-TC-597
fn valid_select_dst(ctx: &MatchCtx, k: usize, (dst, init_src): (Reg, Reg)) -> bool {
    let regs_ok = is_rv(ctx.mf, dst) && is_rv(ctx.mf, init_src);
    let defs_ok = dst != init_src && ctx.defs.get(&dst).map(Vec::as_slice) == Some(&[k - 2, k]);
    let reads_ok = ctx.first_read.get(&dst).is_none_or(|&r| r >= k);
    regs_ok && defs_ok && reads_ok
}

// TRLC-LINKS: REQ-TC-597
fn match_flag(ctx: &MatchCtx, mi: &MI, dst: Reg) -> Option<(FlagKind, [Option<Reg>; 2])> {
    let MI::Comp(None, comp) = mi else {
        return None;
    };
    match comp {
        Comp::Comp(a, b) => flag_pair(ctx.mf, dst, (FlagKind::Comp, *a, *b)),
        Comp::CompU(a, b) => flag_pair(ctx.mf, dst, (FlagKind::CompU, *a, *b)),
        Comp::FComp(a, b) => flag_pair(ctx.mf, dst, (FlagKind::FComp, *a, *b)),
        Comp::Btst(a, imm) => flag_single(ctx.mf, dst, (FlagKind::Btst(*imm), *a)),
        Comp::Op1(Op1::Pass, t, a) => flag_pass(ctx, dst, (*t, *a)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-597
fn flag_pair(
    mf: &MFunc,
    dst: Reg,
    (kind, a, b): (FlagKind, Reg, Reg),
) -> Option<(FlagKind, [Option<Reg>; 2])> {
    let ok = is_rv(mf, a) && is_rv(mf, b);
    (ok && a != dst && b != dst).then_some((kind, [Some(a), Some(b)]))
}

// TRLC-LINKS: REQ-TC-597
fn flag_single(
    mf: &MFunc,
    dst: Reg,
    (kind, a): (FlagKind, Reg),
) -> Option<(FlagKind, [Option<Reg>; 2])> {
    (is_rv(mf, a) && a != dst).then_some((kind, [Some(a), None]))
}

// TRLC-LINKS: REQ-TC-597
fn flag_pass(ctx: &MatchCtx, dst: Reg, (t, a): (Reg, Reg)) -> Option<(FlagKind, [Option<Reg>; 2])> {
    let ok = is_rv(ctx.mf, t) && is_rv(ctx.mf, a);
    let unused = t != dst && a != dst && !ctx.mf_uses.contains(&t);
    (ok && unused).then_some((FlagKind::Pass, [Some(a), None]))
}

// TRLC-LINKS: REQ-TC-597
fn match_update(mf: &MFunc, mi: &MI, dst: Reg) -> Option<(Cc, UpdateKind, [Option<Reg>; 2], bool)> {
    match mi {
        MI::Mov(Some(cc), d, s) => match_upd_mov(mf, dst, (*cc, *d, *s)),
        MI::Comp(Some(cc), Comp::Op1(op, d, a)) => match_upd_op1(mf, dst, (*cc, *op, *d, *a)),
        MI::Comp(Some(cc), Comp::Op2(op, d, a, b)) => {
            match_upd_op2(mf, dst, (*cc, *op, *d, *a, *b))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-597
fn match_upd_mov(
    mf: &MFunc,
    dst: Reg,
    (cc, d, s): (Cc, Reg, Reg),
) -> Option<(Cc, UpdateKind, [Option<Reg>; 2], bool)> {
    (d == dst && is_rv(mf, s) && s != dst).then_some((cc, UpdateKind::Mov, [Some(s), None], false))
}

// TRLC-LINKS: REQ-TC-597
fn match_upd_op1(
    mf: &MFunc,
    dst: Reg,
    (cc, op, d, a): (Cc, Op1, Reg, Reg),
) -> Option<(Cc, UpdateKind, [Option<Reg>; 2], bool)> {
    if d != dst || !is_rv(mf, a) {
        return None;
    }
    let sa = a == dst;
    let ops = if sa { [None, None] } else { [Some(a), None] };
    Some((cc, UpdateKind::Op1(op, sa), ops, false))
}

// TRLC-LINKS: REQ-TC-597
fn match_upd_op2(
    mf: &MFunc,
    dst: Reg,
    (cc, op, d, a, b): (Cc, Op2, Reg, Reg, Reg),
) -> Option<(Cc, UpdateKind, [Option<Reg>; 2], bool)> {
    if d != dst || matches!(op, Op2::AddCi | Op2::SubCi) {
        return None;
    }
    if !is_rv(mf, a) || !is_rv(mf, b) {
        return None;
    }
    let (sa, sb) = (a == dst, b == dst);
    let ops = [(!sa).then_some(a), (!sb).then_some(b)];
    let comm = !sa && !sb && commutes(&op);
    Some((cc, UpdateKind::Op2(op, sa, sb), ops, comm))
}

// TRLC-LINKS: REQ-TC-597
/// Whether `k` is one of the first two instructions (`k_init` or `k_flag`) of a select group
/// in `selects`.
pub(super) fn is_select_prefix(selects: &BTreeMap<usize, Select>, k: usize) -> bool {
    selects.contains_key(&(k + 1)) || selects.contains_key(&(k + 2))
}
