// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The terms the simulator charges that the plain cost model (crate::ordered_cost) leaves out,
//! with `SHARC_CC_COST_SIM` (on by default; `0` gives the plain model): the words a sequence issues (a SIMD toggle's
//! NOP, the S copies before it, a SHARC+ call), mode-write cycles, the stall of a conditional
//! branch right behind a compute, and the cycles taken branches lose. Every constant comes
//! from the target's timing model (sharc_isa::machine), which the simulator charges too.
//! Design: docs/perf.md, "Cost model against the simulator".

use crate::mir::{Comp, MFunc, Op1, Op2, Reg, Sys, MI};
use sharc_isa::machine::{Extra, Flow, Hazard};
use std::collections::BTreeMap;

thread_local! {
    pub(crate) static FORCED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

// TRLC-LINKS: REQ-TC-1310
/// Whether [`with_forced`] has the terms counted whatever the setting.
pub(crate) fn forced() -> bool {
    FORCED.with(|f| f.get())
}

// TRLC-LINKS: REQ-TC-1310
/// `f` with the terms counted whatever the setting (the estimate dump, crate::costdump).
pub(crate) fn with_forced<T>(f: impl FnOnce() -> T) -> T {
    let old = FORCED.with(|c| c.replace(true));
    let out = f();
    FORCED.with(|c| c.set(old));
    out
}

// TRLC-LINKS: REQ-TC-1312
/// The instruction words of an instruction's assembly text `text`: its statements (a
/// sequence joins them with `;`).
pub(crate) fn words(text: &str) -> u32 {
    (text.split(';').filter(|s| !s.trim().is_empty()).count() as u32).max(1)
}

// TRLC-LINKS: REQ-TC-1313
/// Cycles `m` costs beyond its issue cycles: a SIMD toggle or other mode write, a status
/// stack operation (sharc_isa::machine::Extra), and the stall of a conditional branch behind
/// the compute `prev` (the instruction before it), which sets its condition
/// ([`Hazard::CondBranchAfterCompute`]).
pub(crate) fn extra(m: &MI, prev: Option<&MI>) -> u64 {
    u64::from(mode_extra(m) + branch_stall(m, prev) + fixed_stall(m, prev))
}

// TRLC-LINKS: REQ-TC-1313
/// The cycles of `m`'s mode writes and status stack operations (sharc_isa::machine::Extra).
fn mode_extra(m: &MI) -> u32 {
    let mach = crate::target::machine();
    crate::mi_parts(m)
        .iter()
        .map(|p| match p {
            MI::SimdOn(..) | MI::SimdOff(_) => mach.extra(Extra::SimdModeToggle),
            MI::Bit(_, Sys::Mode1, mask) if *mask == crate::mir::PEYEN => {
                mach.extra(Extra::SimdModeToggle)
            }
            MI::Bit(_, Sys::Mode1 | Sys::Mode2, _) => mach.extra(Extra::ModeWrite),
            MI::PushSts | MI::PopSts => mach.extra(Extra::StatusStackOp),
            _ => 0,
        })
        .sum()
}

// TRLC-LINKS: REQ-TC-1313
/// The stall of a conditional jump `m` right after the compute `prev`
/// ([`Hazard::CondBranchAfterCompute`]).
fn branch_stall(m: &MI, prev: Option<&MI>) -> u32 {
    let cond = crate::mi_parts(m).iter().any(|p| {
        matches!(p, MI::Jump(Some(_), ..))
            || (fixup_calls() && matches!(p, MI::Comp(_, Comp::Fixup(..))))
    });
    let after_compute = prev.is_some_and(|x| computes(x).next().is_some());
    if cond && after_compute {
        crate::target::machine().stall(Hazard::CondBranchAfterCompute, 1)
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-1352
/// Whether a division or square-root fix-up's conditional call (`IF cc CALL`, Comp::Fixup)
/// counts as the conditional branch it is (`SHARC_CC_COST_FIXUP=1`): behind a compute it
/// stalls like a conditional jump (PGR 4-115).
fn fixup_calls() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_COST_FIXUP")
}

// TRLC-LINKS: REQ-TC-1313
/// The stall of a fixed-point compute `m` right after the float multiply `prev`
/// ([`Hazard::FmulToFixed`]).
fn fixed_stall(m: &MI, prev: Option<&MI>) -> u32 {
    if prev.is_some_and(float_mul) && reads_fixed(m) {
        crate::target::machine().stall(Hazard::FmulToFixed, 1)
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-1313
/// The computes of an instruction (the parts of a bundle).
fn computes(m: &MI) -> impl Iterator<Item = &Comp> {
    crate::mi_parts(m).iter().filter_map(|p| match p {
        MI::Comp(_, c) => Some(c),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-1313
/// Whether `m` multiplies floating-point numbers.
fn float_mul(m: &MI) -> bool {
    computes(m).any(|c| matches!(c, Comp::Op2(Op2::FMul, ..)))
}

// TRLC-LINKS: REQ-TC-1313
/// Whether a compute of `m` reads a fixed-point operand (PGR 4-118): a fixed-point ALU,
/// shifter or multiplier operation, or a conversion from fixed point.
fn reads_fixed(m: &MI) -> bool {
    computes(m).any(|c| match c {
        Comp::Op2(o, ..) => !matches!(
            o,
            Op2::FAdd
                | Op2::FSub
                | Op2::FMin
                | Op2::FMax
                | Op2::FCopysign
                | Op2::FClip
                | Op2::FixBy
                | Op2::TruncBy
                | Op2::Scalb
                | Op2::FMul
        ),
        Comp::Op1(o, ..) => !matches!(
            o,
            Op1::FPass
                | Op1::FNeg
                | Op1::FAbs
                | Op1::Fix
                | Op1::Trunc
                | Op1::Rnd
                | Op1::Recips
                | Op1::Rsqrts
                | Op1::Mant
                | Op1::Logb
        ),
        Comp::FComp(..) | Comp::Dp(..) | Comp::Fixup(..) => false,
        _ => true,
    })
}

// TRLC-LINKS: REQ-TC-1313
/// The registers the computes of `m` write (ALU and multiplier results; PGR 4-111 counts a
/// whole multifunction instruction).
fn compute_dsts(m: &MI) -> Vec<Reg> {
    computes(m)
        .flat_map(|c| match c {
            Comp::Op2(_, d, ..) | Comp::Op1(_, d, _) | Comp::MrRead(d, ..) => vec![*d],
            Comp::MrSatTo(d, ..) => vec![*d],
            _ => vec![],
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-1313
/// The multiplier operands of `m`, if it multiplies.
fn mul_operands(m: &MI) -> Option<(Reg, Reg)> {
    computes(m).find_map(|c| match c {
        Comp::Op2(Op2::Mul(..) | Op2::FMul, _, x, y)
        | Comp::MrMul(_, x, y, ..)
        | Comp::MrMac(_, x, y, ..) => Some((*x, *y)),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-1313
/// The stall of `m` whose multiplier operands were both written by the computes of one
/// instruction `d` before it (`prev`, the nearest last; [`Hazard::MulOperandsFresh`]): the
/// computes of a multifunction instruction count together, as on the machine (PGR 4-111).
pub(crate) fn mul_fresh(prev: &[&MI], m: &MI) -> u64 {
    prev.iter()
        .rev()
        .enumerate()
        .map(|(d, p)| mul_fresh_at(p, m, d + 1))
        .max()
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-1313, REQ-TC-1333
/// The stall of `m` issued `d` instructions after `p` when the computes of `p` wrote both
/// of its multiplier operands ([`Hazard::MulOperandsFresh`]; none on a target without it).
pub(crate) fn mul_fresh_at(p: &MI, m: &MI, d: usize) -> u64 {
    let Some((x, y)) = mul_operands(m) else {
        return 0;
    };
    let dst = compute_dsts(p);
    if !(dst.contains(&x) && dst.contains(&y)) {
        return 0;
    }
    u64::from(crate::target::machine().stall(Hazard::MulOperandsFresh, d as u32))
}

// TRLC-LINKS: REQ-TC-1314
/// Per jump of `mf` (index): the cycles taken branches lose, weighted by their estimated
/// taken executions (`freq`, regalloc::frequencies). An unconditional jump is always taken; a
/// conditional one backwards (a loop's back edge) is counted taken, one forwards half the
/// time, as nothing tells the two ways apart. With a branch predictor (SHARC+,
/// sharc_isa::machine `predictor`) a jump inside a loop is predicted after its first passes
/// and costs nothing.
pub(crate) fn flow_costs(mf: &MFunc, freq: &[u64]) -> BTreeMap<usize, u64> {
    let mach = crate::target::machine();
    let in_loop = if mach.predictor().is_some() {
        loop_insts(mf)
    } else {
        Default::default()
    };
    let labels: BTreeMap<u32, usize> = mf
        .insts
        .iter()
        .enumerate()
        .filter_map(|(k, m)| match m {
            MI::Label(l) => Some((*l, k)),
            _ => None,
        })
        .collect();
    let mut out = BTreeMap::new();
    for (k, m) in mf.insts.iter().enumerate() {
        let Some((cc, l, db)) = jump_of(m) else {
            continue;
        };
        if in_loop.contains(&k) {
            continue;
        }
        let lost = u64::from(mach.flow_cost(Flow::Branch {
            delayed: db,
            conditional: cc,
        }));
        let back = labels.get(&l).is_some_and(|t| *t <= k);
        let taken = if !cc || back { freq[k] } else { freq[k] / 2 };
        out.insert(k, lost * taken);
    }
    out
}

// TRLC-LINKS: REQ-TC-1314
/// The jump of `m`, if it has one: (conditional, target label, delayed).
fn jump_of(m: &MI) -> Option<(bool, u32, bool)> {
    crate::mi_parts(m).iter().find_map(|p| match p {
        MI::Jump(cc, l, db) => Some((cc.is_some(), *l, *db)),
        _ => None,
    })
}

// TRLC-LINKS: REQ-TC-1314
/// The instructions (indices) of `mf` inside a natural loop.
fn loop_insts(mf: &MFunc) -> std::collections::BTreeSet<usize> {
    let g = crate::regalloc::cfg(mf);
    crate::regalloc::natural_loops(&g)
        .iter()
        .flat_map(|(_, b)| b.iter().copied().collect::<Vec<_>>())
        .flat_map(|x| g.blocks[x].0..g.blocks[x].1)
        .collect()
}

// TRLC-LINKS: REQ-TC-1315
/// The word addresses (offsets in the function, `at`) of the loop made of the instructions
/// `range` (in order) as the core fetches them round and round, when the loop is one
/// contiguous run of code (only markers between its instructions), as a hardware loop is;
/// None otherwise.
pub(crate) fn loop_words(mf: &MFunc, range: &[usize], at: &[u32]) -> Option<Vec<u32>> {
    let (first, last) = (*range.first()?, *range.last()?);
    let inside: std::collections::BTreeSet<usize> = range.iter().copied().collect();
    let contiguous = (first..=last).all(|k| inside.contains(&k) || crate::is_marker(&mf.insts[k]));
    if !contiguous {
        return None;
    }
    let end = at.get(last + 1).copied().unwrap_or(at[last] + 1);
    Some((at[first]..end).collect())
}

// TRLC-LINKS: REQ-TC-1315
/// The address fetched `distance` words after the word at `addr` in the loop whose words, in
/// fetch order, are `words` (the loop back taken; PRM 4-48: the SHARC+ conflicting fetch
/// follows the executed path).
pub(crate) fn fetch_after(words: &[u32], addr: u32, distance: u32) -> u32 {
    match words.iter().position(|w| *w == addr) {
        Some(p) => words[(p + distance as usize) % words.len()],
        None => addr + distance,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-1313
    /// A float multiply then a fixed-point ALU operation stalls on the 2146x; a multiply
    /// whose operands a multifunction instruction just wrote stalls although no single
    /// compute of it wrote both.
    #[test]
    fn hazards_of_whole_instructions() {
        use crate::mir::Reg::R;
        crate::target::with(sharc_isa::target::Cpu::Adsp2146x, || {
            let fmul = MI::Comp(None, Comp::Op2(Op2::FMul, R(1), R(2), R(3)));
            let and = MI::Comp(None, Comp::Op2(Op2::And, R(4), R(5), R(6)));
            let fadd = MI::Comp(None, Comp::Op2(Op2::FAdd, R(4), R(5), R(6)));
            assert_eq!(extra(&and, Some(&fmul)), 1);
            assert_eq!(extra(&fadd, Some(&fmul)), 0);
            let multi = MI::Multi(vec![
                MI::Comp(None, Comp::Op2(Op2::FMul, R(2), R(1), R(5))),
                MI::Comp(None, Comp::Op2(Op2::FSub, R(0), R(9), R(13))),
            ]);
            let next = MI::Comp(None, Comp::Op2(Op2::FMul, R(10), R(0), R(2)));
            assert_eq!(mul_fresh(&[&multi], &next), 1);
            assert_eq!(mul_fresh(&[&multi, &fadd], &next), 0);
        });
    }

    // TRLC-LINKS: REQ-TC-1352
    /// A division fix-up's conditional call right after a compute stalls like a conditional
    /// jump, with `SHARC_CC_COST_FIXUP=1`.
    #[test]
    fn a_fixup_call_after_a_compute_stalls() {
        use crate::mir::{Cc, Fixup, Reg::R};
        crate::target::with(sharc_isa::target::Cpu::Adsp2146x, || {
            let and = MI::Comp(None, Comp::Op2(Op2::And, R(4), R(5), R(6)));
            let call = MI::Comp(
                Some(Cc::Ge),
                Comp::Fixup(Fixup::Div, R(7), vec![R(10), R(11), R(6)]),
            );
            let jump = MI::Jump(Some(Cc::Ge), 1, false);
            let stall = extra(&jump, Some(&and));
            assert!(stall > 0);
            sir::clock::settings::with("SHARC_CC_COST_FIXUP", "0", || {
                assert_eq!(extra(&call, Some(&and)), 0);
            });
            sir::clock::settings::with("SHARC_CC_COST_FIXUP", "1", || {
                assert_eq!(extra(&call, Some(&and)), stall);
            });
        });
    }

    // TRLC-LINKS: REQ-TC-1315
    /// Near a loop's end the conflicting fetch is at the loop's top.
    #[test]
    fn fetch_wraps_to_the_loop_top() {
        let words: Vec<u32> = (100..120).collect();
        assert_eq!(fetch_after(&words, 105, 5), 110);
        assert_eq!(fetch_after(&words, 117, 5), 102);
        assert_eq!(fetch_after(&words, 300, 5), 305);
    }

    // TRLC-LINKS: REQ-TC-1312
    /// A SIMD toggle with its NOP is two words, a lone instruction one, a SHARC+ call three.
    #[test]
    fn words_count_statements() {
        assert_eq!(words("BIT SET MODE1 0x200000;\n    NOP"), 2);
        assert_eq!(words("R0 = R1 + R2"), 1);
        assert_eq!(words("R2 = I6;\n    I6 = I7;\n    JUMP _f (DB)"), 3);
        assert_eq!(words(""), 1);
    }
}
