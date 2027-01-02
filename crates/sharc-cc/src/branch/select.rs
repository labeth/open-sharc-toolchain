// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Small diamonds without a taken jump: loads and default moves under a condition instead of
//! a branch around them.

use super::{is_plain_arm, label_ref_counts};
use crate::mir::{Addr, Cc, Comp, MFunc, Op1, Reg, MI};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-133
/// The plain conditional jumps outside SIMD regions, last first.
pub(crate) fn sisd_jumps(insts: &[MI]) -> Vec<usize> {
    let mut simd = false;
    let mut jumps = Vec::new();
    for (k, mi) in insts.iter().enumerate().rev() {
        match mi {
            MI::SimdOff(_) => simd = true,
            MI::SimdOn(..) => simd = false,
            MI::Jump(Some(_), _, false) if !simd => jumps.push(k),
            _ => {}
        }
    }
    jumps
}

// TRLC-LINKS: REQ-TC-133
/// A guarded calculation that ends in a jump over a single default move
/// can fall through instead. Keep the default conditional: the calculation
/// may use the old destination value before overwriting it.
pub(super) fn fold_skip_defaults(mf: &mut MFunc) {
    let refs = label_ref_counts(&mf.insts);
    for k in sisd_jumps(&mf.insts) {
        let Some((n, default, jump)) = skipped_default(&mf.insts[k..], &refs) else {
            continue;
        };
        mf.insts[k] = jump;
        mf.insts.drain(k + n..k + n + 3);
        mf.insts.insert(k, default);
    }
}

// TRLC-LINKS: REQ-TC-133
/// For code that starts with a jump to a default move: how far the jump over that move is,
/// and the conditional move and jump that do the same.
fn skipped_default(code: &[MI], refs: &BTreeMap<u32, usize>) -> Option<(usize, MI, MI)> {
    let MI::Jump(Some(cc), arm, false) = code[0] else {
        return None;
    };
    if refs.get(&arm) != Some(&1) {
        return None;
    }
    let n = code[1..]
        .iter()
        .take(32)
        .position(|mi| *mi == MI::Label(arm))?;
    let [MI::Jump(None, exit, false), _, MI::Mov(None, d @ Reg::R(_), src @ Reg::R(_)), MI::Label(join), ..] =
        &code[n..]
    else {
        return None;
    };
    let calculation = &code[1..n];
    let loads = calculation.iter().any(|mi| matches!(mi, MI::Ld(..)));
    let mode_or_loop = |mi: &MI| {
        matches!(
            mi,
            MI::Do(..) | MI::LoopEnd(_) | MI::SimdOn(..) | MI::SimdOff(_)
        )
    };
    (exit == join && loads && !calculation.iter().any(mode_or_loop)).then_some((
        n,
        MI::Mov(Some(cc), *d, *src),
        MI::Jump(Some(cc), *exit, false),
    ))
}

/// A rewrite: how many instructions it replaces, and by what.
type Rewrite = (usize, Vec<MI>);

// TRLC-LINKS: REQ-TC-133
/// Select between a register or memory and a load without speculative reads.
/// The default move preserves ASTAT and cannot change the address (PGR 9-22).
pub(super) fn predicate_loads(mf: &mut MFunc) {
    let refs = label_ref_counts(&mf.insts);
    for k in sisd_jumps(&mf.insts) {
        if let Some((len, code)) = predicated(&mf.insts[k..], &refs) {
            mf.insts.splice(k..k + len, code);
        }
    }
}

// TRLC-LINKS: REQ-TC-133
/// The load `mi` under the condition `cc`, if a predicated load can name its address.
fn load_if(cc: Cc, mi: &MI) -> Option<MI> {
    match mi {
        MI::Ld(d @ Reg::R(_), pm, addr @ Addr::Off(Reg::I(_), -32..=31)) => {
            Some(MI::LdIf(cc, *d, *pm, addr.clone()))
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// The rewrite of the diamond that the conditional jump at the start of `code` opens.
fn predicated(code: &[MI], refs: &BTreeMap<u32, usize>) -> Option<Rewrite> {
    let MI::Jump(Some(cc), arm, false) = &code[0] else {
        return None;
    };
    let alone = refs.get(arm) == Some(&1);
    match &code[1..] {
        [load, MI::Ld(..) | MI::Comp(..), ..] if alone && load_if(*cc, load).is_some() => {
            shared_suffix(code, (*cc, *arm))
        }
        [load, MI::Label(l), ..] if arm == l => Some((2, vec![load_if(cc.invert(), load)?])),
        arms if alone => two_arms(arms, (*cc, *arm)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// The rewrite of a diamond with code on both arms; the one at label `arm` runs where `cc`
/// holds.
fn two_arms(arms: &[MI], (cc, arm): (Cc, u32)) -> Option<Rewrite> {
    match arms {
        [_, MI::Comp(..), MI::Jump(..), MI::Label(l), ..] if arm == *l => sign_only(arms, cc),
        [a, MI::Jump(None, exit, false), MI::Label(l), b, MI::Label(join), ..]
            if (arm, exit) == (*l, join) =>
        {
            either(a, b, cc)
        }
        [MI::Mov(None, Reg::R(_), Reg::R(_)), MI::Jump(None, _, false), MI::Label(l), ..]
            if arm == *l =>
        {
            default_first(arms, cc.invert())
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// Both arms choose a load and then execute the same straight-line
/// suffix. Keep the suffix once, after both complementary guards.
fn shared_suffix(code: &[MI], (cc, arm): (Cc, u32)) -> Option<Rewrite> {
    let (load, rest) = (&code[1], &code[2..]);
    (1..=3).find_map(|n| {
        let (suffix, other_arm) = rest.split_at_checked(n)?;
        let [MI::Jump(None, exit, false), MI::Label(l), other, tail @ ..] = other_arm else {
            return None;
        };
        let loads = [load_if(cc.invert(), load)?, load_if(cc, other)?];
        let same_target = arm == *l && other.defs_uses().0 == load.defs_uses().0;
        let same_suffix = tail.get(n) == Some(&MI::Label(*exit))
            && *suffix == tail[..n]
            && suffix
                .iter()
                .all(|m| matches!(m, MI::Ld(..) | MI::Comp(..)));
        (same_target && same_suffix).then(|| (5 + n, loads.to_vec()))
    })
}

// TRLC-LINKS: REQ-TC-133
/// Both arms read the same word. Only its sign depends on the test.
fn sign_only(arms: &[MI], cc: Cc) -> Option<Rewrite> {
    let [a @ MI::Ld(d @ Reg::R(_), _, Addr::Off(..)), MI::Comp(None, neg @ Comp::Op1(Op1::FNeg, dst, src)), MI::Jump(None, exit, false), MI::Label(_), b, MI::Label(join), ..] =
        arms
    else {
        return None;
    };
    let in_place = (d, d) == (dst, src);
    (exit == join && a == b && in_place).then(|| {
        let flip = MI::Comp(Some(cc.invert()), neg.clone());
        (6, vec![a.clone(), flip])
    })
}

// TRLC-LINKS: REQ-TC-133
/// One instruction on each arm, `b` where `cc` holds: a load and a default or two loads.
fn either(a: &MI, b: &MI, cc: Cc) -> Option<Rewrite> {
    let (load, default, pred) = if matches!(a, MI::Ld(..)) {
        (a, b, cc.invert())
    } else {
        (b, a, cc)
    };
    let selected = load_if(pred, load)?;
    let MI::Ld(dst, ..) = load else { return None };
    match default {
        // Neither transfer writes ASTAT, so exactly one address is read.
        MI::Ld(d, ..) if dst == d => Some((5, vec![selected, load_if(pred.invert(), default)?])),
        MI::Mov(None, d, Reg::R(_)) if dst == d => Some((5, vec![default.clone(), selected])),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-133
/// A longer load arm falls through behind a default move; `skip` is the condition of the
/// arm with the move.
fn default_first(arms: &[MI], skip: Cc) -> Option<Rewrite> {
    let [mov @ MI::Mov(None, d, src), MI::Jump(None, exit, false), MI::Label(_), rest @ ..] = arms
    else {
        return None;
    };
    let branch = MI::Jump(Some(skip), *exit, false);
    // The first instruction overwrites the default before any use. Keep the load guarded.
    if matches!(rest.first(), Some(MI::Ld(dst, _, Addr::Off(Reg::I(_), _))) if dst == d) {
        return Some((4, vec![mov.clone(), branch]));
    }
    // The address calculation may still need the old destination.
    // Predicate the default on the skip edge; MOV preserves the flags
    // for the following branch and no load becomes speculative.
    let n = rest
        .iter()
        .take(10)
        .position(|i| matches!(i, MI::Ld(dst, ..) if dst == d))?;
    is_plain_arm(&rest[..n]).then(|| (4, vec![MI::Mov(Some(skip), *d, *src), branch]))
}
