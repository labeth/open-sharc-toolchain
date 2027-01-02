// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Local machine-code clean-ups.

use crate::mir::{Addr, MFunc, Reg, MI};
use std::collections::{BTreeMap, BTreeSet};

#[path = "peep_clean.rs"]
mod clean;
#[path = "peep_flags.rs"]
mod flags;
#[path = "peep_simd.rs"]
mod simd_hoist;

// TRLC-LINKS: REQ-TC-052
/// The virtual destination of a side-effect-free instruction that [`dce`] may remove if unread.
fn dce_pure_def(mi: &MI) -> Option<Reg> {
    match mi {
        // The program asked for the read of a system register.
        MI::Mov(None, _, Reg::Sys(s)) if s.index().is_some() => None,
        MI::Li(d, _) | MI::Mov(None, d, _) | MI::SlotAddr(d, ..) => Some(*d),
        MI::Modify(d, s, _) if d != s => Some(*d),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-052
/// One pass of [`dce`]; returns true if at least one instruction was removed.
fn dce_step(mf: &mut MFunc) -> bool {
    let uses: BTreeSet<Reg> = mf.insts.iter().flat_map(|mi| mi.defs_uses().1).collect();
    let before = mf.insts.len();
    mf.insts
        .retain(|mi| dce_pure_def(mi).is_none_or(|d| !d.is_virtual() || uses.contains(&d)));
    mf.insts.len() != before
}

// TRLC-LINKS: REQ-TC-052
/// Removes side-effect-free instructions whose virtual results are never read: immediate
/// loads, register moves, slot addresses and MODIFY into a new register. Computations are
/// kept because they also set status flags that a later conditional instruction may test.
pub fn dce(mf: &mut MFunc) {
    while dce_step(mf) {}
}

// TRLC-LINKS: REQ-TC-496, REQ-TC-600
/// Removes labels that no jump, hardware loop, or WCET fallback references.
fn strip_unused_labels(mf: &mut MFunc) {
    let mut used: BTreeSet<u32> = crate::wcet::fallback_labels(mf).collect();
    for mi in &mf.insts {
        match mi {
            MI::Jump(_, l, _) | MI::Do(_, l) | MI::LoopEnd(l) => {
                used.insert(*l);
            }
            _ => {}
        }
    }
    mf.insts
        .retain(|mi| !matches!(mi, MI::Label(l) if !used.contains(l)));
}

// TRLC-LINKS: REQ-TC-496, REQ-TC-600
/// Post-allocation clean-ups: jumps to the next instruction, outer-loop SIMD hoisting,
/// local clean-ups, and labels nothing refers to.
pub fn run(mf: &mut MFunc) {
    jumps_to_next(mf);
    simd_hoist::hoist_outer_simd(mf);
    jumps_to_next(mf);
    strip_unused_labels(mf);
    clean::run(mf);
    flags::run(mf);
    jumps_to_next(mf);
    strip_unused_labels(mf);
}

// TRLC-LINKS: REQ-TC-052
/// Whether `target` appears among the leading labels of `rest` before any real instruction.
fn falls_through_to(rest: &[MI], target: u32) -> bool {
    rest.iter()
        .take_while(|mi| matches!(mi, MI::Label(_)))
        .any(|mi| matches!(mi, MI::Label(x) if *x == target))
}

// TRLC-LINKS: REQ-TC-052
/// Whether `insts[i]` is a non-delayed unconditional jump to a label that immediately follows.
fn is_fallthrough_jump(insts: &[MI], i: usize) -> bool {
    matches!(insts[i], MI::Jump(None, l, false) if falls_through_to(&insts[i + 1..], l))
}

// TRLC-LINKS: REQ-TC-052
fn jumps_to_next(mf: &mut MFunc) {
    let insts = &mf.insts;
    mf.insts = (0..insts.len())
        .filter(|&i| !is_fallthrough_jump(insts, i))
        .map(|i| insts[i].clone())
        .collect();
}

/// True if `mi` may execute in a delay slot after a branch instead of before it (PGR 4-23):
/// no control flow, no mode or stack changes, and (for conditional branches) no status
/// flag update, since the condition is tested by the branch.
pub(crate) fn slot_ok(mi: &MI, cond: bool) -> bool {
    let plain = match mi {
        MI::Ld(..) | MI::St(..) | MI::Li(..) | MI::Modify(..) | MI::ModifyM(..) => !matches!(
            mi,
            MI::Li(Reg::Sys(_), _) | MI::Ld(Reg::Sys(_), ..) | MI::St(Reg::Sys(_), ..)
        ),
        MI::Mov(None, d, s) => !matches!(d, Reg::Sys(_)) && !matches!(s, Reg::Sys(_)),
        MI::Comp(None, _) => !cond,
        MI::Multi(v) => v.iter().all(|m| slot_ok(m, cond)),
        _ => false,
    };
    plain && crate::silicon::slot_ok(mi)
}

thread_local! {
    pub(crate) static RET_FILL: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Whether the return's first delay slot is filled: by default; `-fno-fill-return-slot`,
/// or `SHARC_CC_FILL_RET_SLOT=0` for the library entry points, turn it off. fv-tv's MIR
/// check proves the moves (890 changed functions of the benchmarks, runtime and firmware,
/// sharc-cc-tv 4ee3570).
pub fn ret_fill() -> bool {
    RET_FILL.with(|c| c.get())
}

/// The setting `SHARC_CC_FILL_RET_SLOT` asks for (on unless it is `0`).
pub fn ret_fill_from_env() -> bool {
    std::env::var_os("SHARC_CC_FILL_RET_SLOT").is_none_or(|v| v != "0")
}

/// Runs `f` with the return-slot fill on or off.
pub fn with_ret_fill<R>(on: bool, f: impl FnOnce() -> R) -> R {
    let old = RET_FILL.with(|c| c.replace(on));
    let r = f();
    RET_FILL.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-171
/// Whether `mi` writes the word the return address is loaded from (`DM(-1, I6)`).
pub(crate) fn stores_return_word(mi: &MI) -> bool {
    match mi {
        MI::St(_, _, Addr::Off(Reg::I(6), -1)) => true,
        MI::Multi(v) => v.iter().any(stores_return_word),
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-171
/// Registers touched by the return jump and `RFRAME` sequence.
fn is_frame_reg(r: &Reg) -> bool {
    matches!(r, Reg::I(12) | Reg::M(14) | Reg::I(6) | Reg::I(7))
}

// TRLC-LINKS: REQ-TC-171
/// A frame-pointer register restore other than `I12`.
fn is_restore_load(mi: &MI) -> bool {
    matches!(mi, MI::Ld(r, false, Addr::Off(Reg::I(6), _)) if *r != Reg::I(12))
}

// TRLC-LINKS: REQ-TC-171
/// Any instruction before the `I12` load that may sit in the return delay slot and leaves
/// `I12`, `M14`, `I6`, `I7` and the return address word alone (PGR 4-21; `RFRAME` in the
/// second slot still sees the `I6` it reads).
fn safe_in_return_slot(mi: &MI) -> bool {
    if !slot_ok(mi, false) || stores_return_word(mi) {
        return false;
    }
    let (d, u) = mi.defs_uses();
    !d.iter().any(is_frame_reg) && !u.contains(&Reg::I(12))
}

/// State of [`fill_delay_slots`] as it streams instructions into `out`.
struct DelaySlotFiller {
    out: Vec<MI>,
    /// Indices (in `out`) that are delay slots of an earlier branch, and must stay put.
    pinned_until: usize,
    /// `pinned_until` before the last indirect jump (its delay slots pin what follows, but
    /// the instructions before it may still move into them).
    pinned_before_jump: usize,
}

impl DelaySlotFiller {
    // TRLC-LINKS: REQ-TC-052
    fn new(cap: usize) -> Self {
        Self {
            out: Vec::with_capacity(cap),
            pinned_until: 0,
            pinned_before_jump: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-171
    fn push(&mut self, mi: MI) {
        match &mi {
            MI::Jump(_, _, false) => self.fill_jump(mi),
            MI::Call(_) | MI::JumpInd(..) => self.push_call_or_ind(mi),
            MI::Label(_) => {
                self.out.push(mi);
                self.pinned_until = self.out.len();
            }
            MI::Nop if self.after_delayed_ind_jump() => self.fill_return_slot(mi),
            _ => self.out.push(mi),
        }
    }

    // TRLC-LINKS: REQ-TC-052
    fn push_call_or_ind(&mut self, mi: MI) {
        self.pinned_before_jump = self.pinned_until;
        self.out.push(mi);
        self.pinned_until = self.out.len() + 2;
    }

    // TRLC-LINKS: REQ-TC-171
    fn after_delayed_ind_jump(&self) -> bool {
        self.out.len() >= 2 && matches!(self.out.last(), Some(MI::JumpInd(_, _, true)))
    }

    // TRLC-LINKS: REQ-TC-052
    fn pop_slot_cand(&mut self, c: Option<crate::mir::Cc>) -> Option<MI> {
        use crate::mir::{Cc, Comp, Op2};
        if self.out.len() <= self.pinned_until {
            return None;
        }
        // EQ and NE read AZ. A standalone floating multiply updates only
        // multiplier flags (PGR 3-13..3-20), so the branch can sample AZ first.
        let ok = self.out.last().is_some_and(|last| {
            let mul = matches!(c, Some(Cc::Eq | Cc::Ne))
                && matches!(last, MI::Comp(None, Comp::Op2(Op2::FMul, ..)))
                && crate::target::five_stage();
            slot_ok(last, c.is_some() && !mul)
        });
        ok.then(|| self.out.pop().unwrap())
    }

    // TRLC-LINKS: REQ-TC-052
    fn fill_jump(&mut self, orig: MI) {
        let MI::Jump(c, l, false) = orig else {
            unreachable!()
        };
        let mut moved = Vec::new();
        while moved.len() < 2 {
            let Some(cand) = self.pop_slot_cand(c) else {
                break;
            };
            moved.push(cand);
        }
        moved.reverse();
        if c.is_some() && self.latency_filler(moved.len()) {
            let n = self.out.len();
            self.out.swap(n - 2, n - 1);
        }
        if moved.is_empty() {
            self.out.push(orig);
            return;
        }
        let pad = 2 - moved.len();
        self.out.push(MI::Jump(c, l, true));
        if pad == 1 && self.stall_at(&moved[0], 2) < self.stall_at(&moved[0], 1) {
            self.out.push(MI::Nop);
            self.out.push(moved.pop().unwrap());
        } else {
            self.out.extend(moved);
            self.out.extend((0..pad).map(|_| MI::Nop));
        }
        self.pinned_until = self.out.len();
    }

    // TRLC-LINKS: REQ-TC-052
    /// Whether the last but one instruction should stand in the flag latency between the test
    /// after it and a conditional jump with `filled` slots.
    fn latency_filler(&self, filled: usize) -> bool {
        use crate::mir::{Comp, Op1};
        let free = self.out.get(self.pinned_until..).unwrap_or_default();
        let Some([setup, test]) = free.last_chunk() else {
            return false;
        };
        match filled {
            // PGR 4-115: a zero-trip guard often pairs PASS with one
            // pointer setup. Put a second independent setup in the flag
            // latency slot rather than adding a padded delayed branch.
            0 if crate::target::five_stage() => {
                let pass = |m: &MI| matches!(m, MI::Comp(None, Comp::Op1(Op1::Pass, _, _)));
                matches!(setup, MI::Mov(None, Reg::I(0..=5 | 8..=15), Reg::R(_)))
                    && matches!(test, MI::Multi(parts) if parts.iter().any(pass))
                    && independent_setup(setup, test)
            }
            // PGR 4-115: leave an independent pointer step between COMP and
            // a conditional branch. Both delay slots are already occupied,
            // so the step cannot instead save a word by filling one of them.
            2 => {
                matches!(setup, MI::Modify(Reg::I(_), Reg::I(_), _))
                    && matches!(
                        test,
                        MI::Comp(
                            None,
                            Comp::Comp(Reg::R(_), Reg::R(_)) | Comp::CompU(Reg::R(_), Reg::R(_))
                        )
                    )
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-600
    /// Total DAG write-to-use stall cycles if `mi` executes `slot_dist` cycles after the
    /// jump at the end of `self.out`.
    fn stall_at(&self, mi: &MI, slot_dist: usize) -> u64 {
        let mut s = 0u64;
        let mut d = 0usize;
        let window = crate::dag_window();
        for prev in self.out[..self.out.len() - 1].iter().rev() {
            if matches!(prev, MI::Label(_) | MI::LoopEnd(_) | MI::Loc(..)) {
                continue;
            }
            d += 1;
            s += crate::dag_stall_at(prev, mi, d + slot_dist);
            if d >= window {
                break;
            }
        }
        s
    }

    // TRLC-LINKS: REQ-TC-171
    /// Return: `JUMP (M14, I12) (DB); <slot>; RFRAME`. Before the jump: the `I12` load,
    /// and before that possibly a restore or slot-safe instruction that can fill the slot.
    fn can_move_into_return_slot(&self) -> bool {
        let k = self.out.len();
        if k < 3 || k - 3 < self.pinned_before_jump {
            return false;
        }
        if !matches!(self.out[k - 2], MI::Ld(Reg::I(12), ..)) {
            return false;
        }
        let cand = &self.out[k - 3];
        is_restore_load(cand) || safe_in_return_slot(cand)
    }

    // TRLC-LINKS: REQ-TC-171
    fn fill_return_slot(&mut self, mi: MI) {
        if ret_fill() && self.can_move_into_return_slot() {
            let k = self.out.len();
            let r = self.out.remove(k - 3);
            self.out.push(r);
        } else {
            self.out.push(mi);
        }
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-171
/// Delayed-branch filling: up to two instructions that precede a jump in the same block
/// move into its delay slots and the jump becomes `(DB)` (PGR 4-21). The return sequence's
/// slot before `RFRAME` takes the last register restore.
pub fn fill_delay_slots(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    let mut filler = DelaySlotFiller::new(old.len());
    for mi in old {
        filler.push(mi);
    }
    mf.insts = filler.out;
    if crate::target::five_stage() && !mf.opt_size {
        fill_float_guards(mf);
    }
}

// TRLC-LINKS: REQ-TC-052
/// Whether `setup` may move behind the simple instruction `test`.
fn independent_setup(setup: &MI, test: &MI) -> bool {
    crate::dagdist::simple(test) && !crate::dagdist::dependent(setup, test)
}

// TRLC-LINKS: REQ-TC-052
/// Both successors must overwrite the ALU flags before using them.
fn overwrites_alu(path: &[MI]) -> bool {
    path.iter()
        .map(replaces_alu)
        .find(|replaced| *replaced != Some(false))
        .flatten()
        .is_some()
}

// TRLC-LINKS: REQ-TC-052
/// Whether `m` overwrites all ALU flags; `None` if it may read them. A bundle
/// reads its inputs before any part writes, so all its reads count.
fn replaces_alu(m: &MI) -> Option<bool> {
    use crate::peep_proven::{effect, ALU};
    let mut kill = 0;
    for p in crate::mi_parts(m) {
        let (reads, writes) = effect(p)?;
        if reads & ALU != 0 {
            return None;
        }
        kill |= writes;
    }
    Some(kill & ALU == ALU)
}

// TRLC-LINKS: REQ-TC-052
/// Sink a product and sum past an independent magnitude test into both
/// branch slots. When the test overwrites a multiplier input, save its old
/// value in the product destination in parallel with the subtract.
fn fill_float_guards(mf: &mut MFunc) {
    for i in 5..mf.insts.len() {
        if let Some(code) = delayed_guard(mf, i) {
            mf.insts[i - 5..=i].clone_from_slice(&code);
        }
    }
}

// TRLC-LINKS: REQ-TC-052
/// The product, sum and magnitude test before the jump at `i` with the product and sum in its
/// slots.
fn delayed_guard(mf: &MFunc, i: usize) -> Option<[MI; 6]> {
    let MI::Jump(Some(cc), target, false) = mf.insts[i] else {
        return None;
    };
    let code: &[MI; 5] = mf.insts[..i].last_chunk()?;
    let (tmp, diff) = sinkable_product(code)?;
    let in_slots = mf.insts[..i - 5]
        .iter()
        .rev()
        .filter(|m| !crate::is_marker(m))
        .take(2)
        .any(|m| {
            matches!(
                m,
                MI::Jump(_, _, true) | MI::JumpInd(..) | MI::Call(..) | MI::CallInd(..)
            )
        });
    if in_slots || crate::cstream::in_simd(mf, i) || !overwrites_alu(&mf.insts[i + 1..]) {
        return None;
    }
    let t = mf
        .insts
        .iter()
        .position(|m| matches!(m, MI::Label(l) if *l == target))?;
    if !overwrites_alu(&mf.insts[t + 1..]) {
        return None;
    }
    let [mul, add, abs, sub, cmp] = code;
    let parts = crate::bundle::realize(mf, &[sub.clone(), MI::Mov(None, tmp, diff)])?;
    let mut product = mul.clone();
    product.map_regs(&mut |r, _| if r == diff { tmp } else { r });
    Some([
        abs.clone(),
        MI::Multi(parts),
        cmp.clone(),
        MI::Jump(Some(cc), target, true),
        product,
        add.clone(),
    ])
}

// TRLC-LINKS: REQ-TC-052
/// The product register and the difference of `tmp = x * y; dst = a +- b; mag = |input|;
/// diff = mag - limit; compare`, if the product is a term of the sum, the difference replaces
/// a factor and the test needs neither product nor sum.
fn sinkable_product([mul, add, abs, sub, cmp]: &[MI; 5]) -> Option<(Reg, Reg)> {
    use crate::mir::{Comp, Op1, Op2};
    let (
        MI::Comp(None, Comp::Op2(Op2::FMul, tmp, x, y)),
        MI::Comp(None, Comp::Op2(Op2::FAdd | Op2::FSub, dst, a, b)),
        MI::Comp(None, Comp::Op1(Op1::FAbs, mag, _)),
        MI::Comp(None, Comp::Op2(Op2::FSub, diff, _, _)),
        MI::Comp(None, Comp::FComp(..)),
    ) = (mul, add, abs, sub, cmp)
    else {
        return None;
    };
    let linked = [x, y].contains(&diff) && [a, b].contains(&tmp) && ![x, y].contains(&tmp);
    let mag_apart = ![tmp, dst, x, y, a, b].contains(&mag);
    let diff_apart = ![tmp, dst, a, b].contains(&diff);
    let sunk = |r: &Reg| [tmp, dst].contains(&r);
    let test_reads = [abs, sub, cmp]
        .iter()
        .any(|m| m.defs_uses().1.iter().any(sunk));
    let apart = mag_apart && diff_apart && !test_reads;
    (linked && apart).then_some((*tmp, *diff))
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-056
/// Whether the post-modify scan stops at `mi`: a branch (but not the call of a fix-up stub,
/// which returns here and touches no index register), a label, raw assembly or a pseudo.
fn ends_post_modify_scan(mi: &MI) -> bool {
    let fixup = matches!(mi, MI::Comp(_, crate::mir::Comp::Fixup(..)));
    (mi.is_branch() && !fixup) || matches!(mi, MI::Label(_) | MI::Raw(_) | MI::Use(_) | MI::Def(_))
}

// TRLC-LINKS: REQ-TC-053
/// The index register of a zero-offset `Rn = DM/PM(0, Ix)` load or store.
fn zero_offset_index(mi: &MI) -> Option<Reg> {
    match mi {
        MI::Ld(Reg::R(_), _, Addr::Off(ix @ Reg::I(_), 0))
        | MI::St(Reg::R(_), _, Addr::Off(ix @ Reg::I(_), 0)) => Some(*ix),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// The 6-bit step of `MODIFY(ix, c)` if `mi` steps `ix` in place within `-32..=31`.
fn post_modify_step(mi: &MI, ix: Reg) -> Option<i32> {
    match mi {
        MI::Modify(d, s, c) if *d == ix && *s == ix => (-32..=31).contains(c).then_some(*c),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
fn touches_reg(mi: &MI, ix: Reg) -> bool {
    let (d, u) = mi.defs_uses();
    d.contains(&ix) || u.contains(&ix)
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-1281
/// Finds the first live `MODIFY` after `start` before anything else stops the scan or touches
/// `ix` (with [`past_other_modifies`], the first that steps `ix`), returning `(index, step)`
/// when it folds into a post-modify of `ix`. Fields of the same pointer in between may follow
/// the step ([`field_of`], [`rebased_offset`]), unless it is one of `rings`.
fn find_post_modify(
    insts: &[MI],
    kill: &[bool],
    (start, ix, rings): (usize, Reg, &BTreeSet<Reg>),
) -> Option<(usize, i32)> {
    let past = past_other_modifies();
    let mut fields = Vec::new();
    let field = |mi: &MI| field_of(mi, ix).filter(|_| !rings.contains(&ix));
    for (j, mi) in insts
        .iter()
        .enumerate()
        .skip(start)
        .filter(|(j, _)| !kill[*j])
    {
        let step = matches!(mi, MI::Modify(..)).then(|| post_modify_step(mi, ix));
        match step {
            Some(Some(c)) => {
                let follow = fields.iter().all(|&f| rebased_offset(f, c).is_some());
                return follow.then_some((j, c));
            }
            Some(None) if !past => return None,
            None if field(mi).is_some() => fields.extend(field(mi)),
            _ if ends_post_modify_scan(mi) || touches_reg(mi, ix) => return None,
            _ => {}
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-053
/// The offset of an access through `ix` whose data is in a data register; none of the frame,
/// whose pointers only the linkage steps (docs/abi.md).
fn field_of(mi: &MI, ix: Reg) -> Option<i32> {
    match mi {
        _ if matches!(ix, Reg::I(6 | 7)) => None,
        MI::Ld(Reg::R(_), _, Addr::Off(p, off)) | MI::St(Reg::R(_), _, Addr::Off(p, off)) => {
            (*p == ix).then_some(*off)
        }
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-053
/// The access that takes the step `MODIFY(ix, c)` at `k`: the next one through `ix`, when it is
/// at `-c`, the place before the step. Returns (index, `ix`, `c`). The step of one of `rings`
/// may wrap, and then `-c` is another place.
fn access_after_step(
    insts: &[MI],
    kill: &[bool],
    (k, rings): (usize, &BTreeSet<Reg>),
) -> Option<(usize, Reg, i32)> {
    let MI::Modify(ix, _, _) = &insts[k] else {
        return None;
    };
    if rings.contains(ix) {
        return None;
    }
    let c = post_modify_step(&insts[k], *ix).filter(|_| !kill[k])?;
    let later = insts.iter().enumerate().skip(k + 1);
    for (j, mi) in later.filter(|(j, _)| !kill[*j]) {
        if ends_post_modify_scan(mi) || touches_reg(mi, *ix) {
            return (field_of(mi, *ix) == c.checked_neg()).then_some((j, *ix, c));
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-1281, REQ-TC-1335
/// Whether the post-modify scan goes on past a `MODIFY` of another index register
/// (`SHARC_CC_POSTMOD_PAST`; on by default, REQ-TC-1335): a loop's pointer steps are often
/// adjacent (`MODIFY(I8, 1); MODIFY(I9, 1); MODIFY(I10, 1)`), and each touches only its own
/// registers, which [`touches_reg`] still checks.
fn past_other_modifies() -> bool {
    sir::clock::settings::switch_on("SHARC_CC_POSTMOD_PAST")
}

// TRLC-LINKS: REQ-TC-053
fn set_post_imm(mi: &mut MI, ix: Reg, c: i32) {
    if let MI::Ld(_, _, a) | MI::St(_, _, a) = mi {
        *a = Addr::PostImm(ix, c);
    }
}

// TRLC-LINKS: REQ-TC-053
/// The offset `off` after its index register has stepped by `c`. None when it leaves the 6-bit
/// range of the forms that go beside a compute (PGR 9-17): the 32-bit offset form would cost a
/// slot for the one the step saves. An offset already beyond the range may stay there.
fn rebased_offset(off: i32, c: i32) -> Option<i32> {
    let short = |n: i32| (-32..=31).contains(&n);
    off.checked_sub(c).filter(|&n| short(n) || !short(off))
}

// TRLC-LINKS: REQ-TC-053
/// Step on an unconditional read, rebasing subsequent fields in the same
/// stream; marks the step in `kill`. Predicated taps (`predicated`) have no branch to rejoin
/// after the read. `refs` counts the references to each label.
fn fold_guarded_step(
    body: &mut [MI],
    kill: &mut [bool],
    (refs, predicated): (&BTreeMap<u32, usize>, bool),
) -> Option<()> {
    // A neighbouring field may already have been fetched before the index.
    let start = match body {
        [MI::Ld(_, _, Addr::Off(a, n)), MI::Ld(_, _, Addr::Off(b, 0)), ..] if a == b && *n != 0 => {
            1
        }
        _ => 0,
    };
    let (first, rest) = body[start..].split_first_mut()?;
    let MI::Ld(Reg::R(_), _, Addr::Off(ix @ Reg::I(_), 0)) = *first else {
        return None;
    };
    let (step, c) = rest
        .iter()
        .enumerate()
        .find_map(|(k, mi)| Some((k, post_modify_step(mi, ix)?)))?;
    let killed = &mut kill[start + step + 1];
    let rest = &mut rest[..step];
    if *killed || !rejoins(rest, (ix, c), (refs, predicated)) {
        return None;
    }
    *killed = true;
    set_post_imm(first, ix, c);
    rebase_fields(rest, ix, c);
    Some(())
}

// TRLC-LINKS: REQ-TC-053
/// The fields of `ix` in `code` keep their places after `ix` has taken a step by `c`.
fn rebase_fields(code: &mut [MI], ix: Reg, c: i32) {
    for mi in code {
        match mi {
            MI::Ld(_, _, Addr::Off(p, off)) | MI::St(_, _, Addr::Off(p, off)) if *p == ix => {
                *off -= c;
            }
            _ => {}
        }
    }
}

// TRLC-LINKS: REQ-TC-053
/// Whether `code` is straight, or a branch over a part of it that nothing else enters, and
/// touches `ix` only for fields whose offsets can take a step by `c`.
fn rejoins(
    code: &[MI],
    (ix, c): (Reg, i32),
    (refs, predicated): (&BTreeMap<u32, usize>, bool),
) -> bool {
    let mut target = None;
    let mut joined = predicated;
    for mi in code {
        match mi {
            MI::Jump(Some(_), l, false) if target.is_none() && refs.get(l) == Some(&1) => {
                target = Some(l);
                joined = false;
            }
            MI::Label(l) if Some(l) == target => joined = true,
            _ if passes_step(mi, ix, c) => {}
            _ => return false,
        }
    }
    joined
}

// TRLC-LINKS: REQ-TC-053
/// Whether the step of `ix` by `c` can move before `mi`.
fn passes_step(mi: &MI, ix: Reg, c: i32) -> bool {
    match mi {
        MI::Ld(Reg::R(_), _, Addr::Off(p, off)) | MI::St(Reg::R(_), _, Addr::Off(p, off))
            if *p == ix && rebased_offset(*off, c).is_some() =>
        {
            true
        }
        _ => !ends_post_modify_scan(mi) && !touches_reg(mi, ix),
    }
}

// TRLC-LINKS: REQ-TC-053
/// Post-modify folding: `Rn = DM(0, Ix); ...; MODIFY(Ix, c)` becomes `Rn = DM(Ix, c)` when
/// nothing in between touches Ix and `c` fits the 6-bit immediate of the type 4 form
/// (PGR 9-17); likewise for stores. Other fields of Ix in between keep their place by a smaller
/// offset, and `MODIFY(Ix, c); ...; Rn = DM(-c, Ix)` becomes the same.
pub fn fold_post_modify(mf: &mut MFunc) {
    let n = mf.insts.len();
    let mut kill = vec![false; n];
    let rings = possible_rings(mf);
    if folds_guarded_steps(mf) {
        fold_loop_steps(mf, &mut kill);
    }
    for i in 0..n {
        fold_later_step(&mut mf.insts, &mut kill, (i, &rings));
    }
    for k in 0..n {
        if let Some((j, ix, c)) = access_after_step(&mf.insts, &kill, (k, &rings)) {
            set_post_imm(&mut mf.insts[j], ix, c);
            kill[k] = true;
        }
    }
    let mut killed = kill.into_iter();
    mf.insts.retain(|_| killed.next() == Some(false));
}

// TRLC-LINKS: REQ-TC-053
/// Folds the next step of the index of the access at `i` into that access; marks the step in
/// `kill`.
fn fold_later_step(
    insts: &mut [MI],
    kill: &mut [bool],
    (i, rings): (usize, &BTreeSet<Reg>),
) -> Option<()> {
    let ix = zero_offset_index(&insts[i])?;
    let (j, c) = find_post_modify(insts, kill, (i + 1, ix, rings))?;
    set_post_imm(&mut insts[i], ix, c);
    kill[j] = true;
    rebase_fields(&mut insts[i + 1..j], ix, c);
    Some(())
}

// TRLC-LINKS: REQ-TC-053
/// Whether `mf` has guarded code or predicated taps and nothing with an effect on the DAGs
/// that the instructions do not show.
fn folds_guarded_steps(mf: &MFunc) -> bool {
    let guarded = |m: &MI| {
        matches!(
            m,
            MI::Jump(Some(_), _, false) | MI::LdIf(_, _, _, Addr::PreM(..))
        )
    };
    mf.insts.iter().any(guarded) && possible_rings(mf).is_empty()
}

// TRLC-LINKS: REQ-TC-053
/// The index registers that may point into a circular buffer: those whose base or length the
/// function writes, and all when it has assembly that may write them unseen.
fn possible_rings(mf: &MFunc) -> BTreeSet<Reg> {
    let opaque = |m: &MI| match m {
        MI::Raw(_) => true,
        // The scalar estimate instructions cannot change DAG state.
        MI::Asm(a) => !matches!(
            a.template.as_str(),
            "%F0 = RECIPS %F1;" | "%F0 = RSQRTS %F1;"
        ),
        _ => false,
    };
    if mf.insts.iter().any(opaque) {
        return (0..16).map(Reg::I).collect();
    }
    crate::window::circular_regs(mf)
}

// TRLC-LINKS: REQ-TC-053
/// The bodies of the innermost hardware loops.
fn innermost_loops(insts: &[MI]) -> Vec<std::ops::Range<usize>> {
    let mut open = None;
    let mut loops = Vec::new();
    for (k, mi) in insts.iter().enumerate() {
        match mi {
            MI::Do(_, label) => open = Some((k + 1, label)),
            MI::LoopEnd(label) => {
                let body = open.take().filter(|(_, l)| *l == label);
                loops.extend(body.map(|(start, _)| start..k));
            }
            _ => {}
        }
    }
    loops
}

// TRLC-LINKS: REQ-TC-053
/// [`fold_guarded_step`] on the first read of each innermost loop, on every one in a loop with
/// predicated taps.
fn fold_loop_steps(mf: &mut MFunc, kill: &mut [bool]) {
    let refs = crate::branch::label_ref_counts(&mf.insts);
    for body in innermost_loops(&mf.insts) {
        let (i, k) = (body.start, body.end);
        let predicated = mf.insts[body]
            .iter()
            .any(|m| matches!(m, MI::LdIf(_, _, _, Addr::PreM(..))));
        let last = if predicated { k } else { i + 1 };
        for j in i..last {
            fold_guarded_step(&mut mf.insts[j..k], &mut kill[j..k], (&refs, predicated));
        }
    }
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Pseudos that occupy no instruction word in the loop body.
fn is_pseudo(m: &MI) -> bool {
    matches!(m, MI::Label(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..))
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Whether the current end of `out` can legally hold the end label of loop `l`.
fn loop_end_ready(out: &[MI], ends: &BTreeSet<u32>, (l, plus): (u32, bool)) -> bool {
    let k = out.iter().rposition(|m| !is_pseudo(m)).unwrap();
    let empty = matches!(out[k], MI::Do(_, x) if x == l);
    let shared = out[..k]
        .iter()
        .rev()
        .take_while(|m| is_pseudo(m))
        .any(|m| matches!(m, MI::Label(x) if ends.contains(x)));
    // A label after the last instruction (the latch, emptied by coalescing) is
    // still inside the body: a branch to it must reach the loop end, so the end
    // instruction goes after it (PGR 4-45: the loop ends at the instruction at
    // the end address).
    let trailing_label = out[k + 1..].iter().any(|m| matches!(m, MI::Label(_)))
        && !crate::hooks::inject::on("finish_loops_trailing_label");
    // SimdOn/SimdOff are two instructions (the MODE1 write and its effect-latency
    // NOP, PGR 3-41): the end label would go on the MODE1 write, leaving the NOP
    // outside the body.
    let multi = matches!(out[k], MI::SimdOn(..) | MI::SimdOff(_));
    let blocked = [empty, shared, trailing_label, multi];
    blocked.iter().all(|b| !b) && tail_ok(out, l, plus)
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Pads `out` with NOPs until `loop_end_ready`, then places loop `l`'s end label on the last
/// real instruction.
fn close_loop(out: &mut Vec<MI>, ends: &mut BTreeSet<u32>, (l, plus): (u32, bool)) {
    while !loop_end_ready(out, ends, (l, plus)) {
        out.push(MI::Nop);
    }
    let k = out.iter().rposition(|m| !is_pseudo(m)).unwrap();
    out.insert(k, MI::Label(l));
    ends.insert(l);
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-601
/// In external memory (`.exttext*`, PGR Table A-11), MODE1 effect latency is 2 instructions
/// rather than 1. `SimdOn` and `SimdOff` emit one trailing `NOP`, so add a second `MI::Nop`
/// after each in external code to prevent compute/move hazards at step +2.
fn pad_external_mode1(mf: &mut MFunc) {
    if !mf.external_code {
        return;
    }
    let mut out = Vec::with_capacity(mf.insts.len() + 8);
    for (k, mi) in mf.insts.iter().enumerate() {
        let needs_pad = matches!(mi, MI::SimdOn(..) | MI::SimdOff(_));
        out.push(mi.clone());
        if needs_pad && !matches!(mf.insts.get(k + 1), Some(MI::Nop)) {
            out.push(MI::Nop);
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-697
/// Replaces each empty SIMD region, a `SimdOn` with its `SimdOff` right after it, by the
/// start's copies alone ([`MI::ToS`]): the copies run in SISD mode before the MODE1 write
/// (PGR 2-6), and the region runs nothing, so its two MODE1 writes and their two NOPs
/// (PGR 3-41) do nothing. S-register homes (crate::regalloc shome, shloop) make such
/// regions for the copies they move out of loops and to the writes of a value.
pub fn drop_empty_simd(mf: &mut MFunc) {
    let old = std::mem::take(&mut mf.insts);
    let mut out = Vec::with_capacity(old.len());
    let mut it = old.into_iter().peekable();
    while let Some(mi) = it.next() {
        let empty =
            matches!((&mi, it.peek()), (MI::SimdOn(_, on), Some(MI::SimdOff(off))) if on == off);
        if !empty {
            out.push(mi);
            continue;
        }
        it.next();
        match mi {
            MI::SimdOn(copies, _) if !copies.is_empty() => out.push(MI::ToS(copies)),
            _ => {}
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Resolves `LoopEnd` pseudos: makes sure none of the last three instructions of a DO body
/// is a branch (PGR 4-55; NOPs are inserted; bodies of one to three instructions are
/// allowed, the DO instruction itself is not part of the body) and puts the DO end label on
/// the body's last instruction (never on a SimdOn or SimdOff: a NOP follows them then). Nested
/// loops never end on the same instruction (PGR 4-70): an outer loop whose body would end on
/// an inner loop's last instruction gets a NOP. On SHARC+ no call (of a fix-up stub) is among
/// the last five instructions either (PRM 4-41: its RTS would be treated as RTS (LR)); see
/// [`tail_ok`].
pub fn finish_loops(mf: &mut MFunc) {
    pad_external_mode1(mf);
    let plus = crate::target::cpu().core() == sharc_isa::target::Core::SharcPlus;
    let mut out: Vec<MI> = Vec::with_capacity(mf.insts.len() + 8);
    let mut ends: BTreeSet<u32> = BTreeSet::new();
    for mi in std::mem::take(&mut mf.insts) {
        if let MI::LoopEnd(l) = mi {
            close_loop(&mut out, &mut ends, (l, plus));
        } else {
            out.push(mi);
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Whether the body of loop `l` (the end of `out`, back to its DO) may end here: none of its
/// last three instructions is a branch (PGR 4-55), and on SHARC+ (`plus`) none of its last
/// five is a call (PRM 4-41; the only calls in compiled bodies are fix-up stub calls, which
/// are branches too). Pseudos are not instructions.
fn tail_ok(out: &[MI], l: u32, plus: bool) -> bool {
    let body = out
        .iter()
        .rev()
        .take_while(|m| !matches!(m, MI::Do(_, x) if *x == l))
        .filter(|m| !is_pseudo(m));
    let last = if plus { 5 } else { 3 };
    body.take(last)
        .enumerate()
        .all(|(k, m)| tail_allows(k, m, plus))
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// Whether `m` may be the `k`-th last instruction of a loop body (0 = the last): no branch in
/// the last three, no call in the last five on SHARC+ (`plus`).
fn tail_allows(k: usize, m: &MI, plus: bool) -> bool {
    if k < 3 && m.is_branch() {
        return false;
    }
    !(plus && is_call(m))
}

// TRLC-LINKS: REQ-TC-162
/// A call, also inside a multifunction instruction (the call of a fix-up stub included).
pub(crate) fn is_call(m: &MI) -> bool {
    match m {
        MI::Multi(v) => v.iter().any(is_call),
        MI::Call(_) | MI::CallInd(_) | MI::Comp(_, crate::mir::Comp::Fixup(..)) => true,
        _ => false,
    }
}

/// Known objects of pointer registers before an instruction: register to global symbol.
pub(crate) type Objs = BTreeMap<Reg, String>;

/// What [`pack`] knows about addresses: the objects before each instruction and the
/// exclusive home words (crate::spillhome).
type PackFacts = (Vec<Objs>, crate::spillhome::ExclusiveIndex);

// TRLC-LINKS: REQ-TC-242, REQ-TC-517
/// The [`PackFacts`] of `mf`.
fn pack_facts(mf: &MFunc) -> PackFacts {
    (
        pointer_objects(mf),
        crate::spillhome::ExclusiveIndex::of(mf),
    )
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-517
/// True if `b` may join an instruction that also performs `a` (listed before it): no RAW and
/// no WAW between registers (a WAR pair is fine: all parts read the registers before any
/// writes one), and no two accesses of memory that may meet, one of them a store. Accesses
/// through pointers into different globals never meet (`objs` before the group; C11 6.5.6p8:
/// pointer arithmetic stays inside its object); an exclusive home word (`homes` at
/// instruction `at`, crate::spillhome) never meets an access at another address that cannot
/// touch it.
fn independent_objs(a: &MI, b: &MI, (facts, at): (&PackFacts, usize)) -> bool {
    let (objs, homes) = (&facts.0[at], &facts.1);
    let (da, _) = a.defs_uses();
    let (db, ub) = b.defs_uses();
    if da.iter().any(|r| ub.contains(r) || db.contains(r)) {
        return false;
    }
    // Memory: an instruction completes its DM access before its PM access (PGR 7-20), not the
    // earlier one before the later one. Pack two accesses of which one stores only if the
    // addresses certainly differ (docs/known-problems.md, 23: `DM(I4, M6) = R8,
    // R0 = PM(I13, M14)` with I4 = I13 loads R8, also when the load came first).
    let (ma, mb) = (mem_accesses(a), mem_accesses(b));
    let excl = |x: &Addr, (ys, y): (bool, &Addr), xs: bool| {
        homes.apart(at, (x, y), ys) || homes.apart(at, (y, x), xs)
    };
    ma.iter().all(|(xs, x)| {
        mb.iter().filter(|(ys, _)| *xs || *ys).all(|(ys, y)| {
            addr_distinct(x, y) || objects_differ(x, y, objs) || excl(x, (*ys, y), *xs)
        })
    })
}

/// The global an address certainly points into, if known.
pub(crate) fn object_of<'a>(a: &'a Addr, objs: &'a Objs) -> Option<&'a str> {
    match a {
        Addr::Abs(s, _) => Some(s),
        Addr::Off(r, _) | Addr::Post(r, _) | Addr::PostImm(r, _) | Addr::PreM(r, _) => {
            objs.get(r).map(|s| s.as_str())
        }
        Addr::Slot(..) => None,
    }
}

fn objects_differ(x: &Addr, y: &Addr, objs: &Objs) -> bool {
    matches!((object_of(x, objs), object_of(y, objs)), (Some(p), Some(q)) if p != q)
}

// TRLC-LINKS: REQ-TC-242
/// Copies the known object of `s0` in `pre` to `d` in `st`, or forgets `d`.
fn copy_object(st: &mut Objs, pre: &Objs, (d, s0): (Reg, Reg)) {
    match pre.get(&s0) {
        Some(o) => {
            st.insert(d, o.clone());
        }
        None => {
            st.remove(&d);
        }
    }
}

// TRLC-LINKS: REQ-TC-242
/// Forgets every defined register of `m` except a store's post-modified base register.
fn forget_non_post_defs(st: &mut Objs, m: &MI) {
    let post_base = match m {
        MI::St(_, _, Addr::Post(r, _) | Addr::PostImm(r, _)) => Some(*r),
        _ => None,
    };
    for d in m.defs_uses().0 {
        if Some(d) != post_base {
            st.remove(&d);
        }
    }
}

// TRLC-LINKS: REQ-TC-242
/// Transfers known pointer objects across one instruction part, reading sources from `pre`.
fn step_object_part(st: &mut Objs, pre: &Objs, mi: &MI) {
    use crate::mir::Imm;
    match mi {
        MI::Li(r, Imm::Sym(sym, _)) => {
            st.insert(*r, sym.clone());
        }
        MI::Mov(None, d, s0) | MI::Modify(d, s0, _) | MI::ModifyM(d, s0, _) => {
            copy_object(st, pre, (*d, *s0));
        }
        MI::Ld(d, _, _) | MI::LdC(d, _, _) => {
            // A post-modify keeps the base's object; the loaded register is unknown.
            st.remove(d);
        }
        MI::Call(_) | MI::CallInd(_) => {
            st.retain(|r, _| !crate::regalloc::caller_saved(*r));
        }
        m => forget_non_post_defs(st, m),
    }
}

// TRLC-LINKS: REQ-TC-242
fn step_objects(st: &mut Objs, mi: &MI) {
    match mi {
        MI::Multi(v) => {
            let pre = st.clone();
            v.iter().for_each(|p| step_object_part(st, &pre, p));
        }
        m => {
            // Only the source of a copy is read.
            let source = match m {
                MI::Mov(None, _, s) | MI::Modify(_, s, _) | MI::ModifyM(_, s, _) => Some(s),
                _ => None,
            };
            let known = source.and_then(|s| st.get_key_value(s));
            let pre: Objs = known.map(|(r, o)| (*r, o.clone())).into_iter().collect();
            step_object_part(st, &pre, m);
        }
    }
}

// TRLC-LINKS: REQ-TC-242
/// Intersects `incoming` into `dst`; returns true when `dst` changed.
fn meet_objects(dst: &mut Option<Objs>, incoming: &Objs) -> bool {
    let new = match dst {
        None => incoming.clone(),
        Some(old) => old
            .iter()
            .filter(|(r, o)| incoming.get(r) == Some(o))
            .map(|(r, o)| (*r, o.clone()))
            .collect(),
    };
    if dst.as_ref() == Some(&new) {
        return false;
    }
    *dst = Some(new);
    true
}

// TRLC-LINKS: REQ-TC-242
/// Propagates known pointer objects across block `b` to its successors; returns true if any changed.
fn propagate_block_objects(
    mf: &MFunc,
    cfg: &crate::regalloc::Cfg,
    (b, inn): (usize, &mut [Option<Objs>]),
) -> bool {
    let Some(mut st) = inn[b].clone() else {
        return false;
    };
    let (s0, e) = cfg.blocks[b];
    for mi in &mf.insts[s0..e] {
        step_objects(&mut st, mi);
    }
    let mut changed = false;
    for &t in &cfg.succs[b] {
        changed |= meet_objects(&mut inn[t], &st);
    }
    changed
}

// TRLC-LINKS: REQ-TC-242
/// One fixpoint sweep over all CFG blocks; returns true if any block entry state changed.
fn propagate_objects(mf: &MFunc, cfg: &crate::regalloc::Cfg, inn: &mut [Option<Objs>]) -> bool {
    let mut changed = false;
    for b in 0..cfg.blocks.len() {
        changed |= propagate_block_objects(mf, cfg, (b, inn));
    }
    changed
}

// TRLC-LINKS: REQ-TC-242
/// Records the known pointer objects before each instruction of block `b`.
fn record_block_objects(mf: &MFunc, (s0, e): (usize, usize), (st, at): (&mut Objs, &mut [Objs])) {
    for (slot, mi) in at[s0..e].iter_mut().zip(&mf.insts[s0..e]) {
        *slot = st.clone();
        step_objects(st, mi);
    }
}

// TRLC-LINKS: REQ-TC-242
/// For each instruction, the registers known (on every path) to point into one global:
/// set by `I = sym` and kept through moves, MODIFY and post-modify; anything else that
/// writes a register, and calls (caller-saved registers), forget it.
pub(crate) fn pointer_objects(mf: &MFunc) -> Vec<Objs> {
    let n = mf.insts.len();
    let mut at: Vec<Objs> = vec![Objs::new(); n];
    if n == 0 {
        return at;
    }
    let cfg = crate::regalloc::cfg(mf);
    let mut inn: Vec<Option<Objs>> = vec![None; cfg.blocks.len()];
    inn[0] = Some(Objs::new());
    while propagate_objects(mf, &cfg, &mut inn) {}
    for (b, &span) in cfg.blocks.iter().enumerate() {
        let mut st = inn[b].clone().unwrap_or_default();
        record_block_objects(mf, span, (&mut st, &mut at));
    }
    at
}

/// The memory accesses of an instruction: (store, address).
fn mem_accesses(mi: &MI) -> Vec<(bool, Addr)> {
    match mi {
        // A long-word move of PX: both words (an address without a constant offset form
        // gives the first only, and such forms are never certainly distinct from another).
        MI::Ld(_, _, a) | MI::St(_, _, a) if mi.is_lw() => {
            let st = matches!(mi, MI::St(..));
            let second = match a {
                Addr::Off(r, o) => Some(Addr::Off(*r, o + 1)),
                Addr::Abs(s, o) => Some(Addr::Abs(s.clone(), o + 1)),
                _ => None,
            };
            std::iter::once(a.clone())
                .chain(second)
                .map(|x| (st, x))
                .collect()
        }
        MI::Ld(_, _, a) | MI::LdIf(_, _, _, a) | MI::LdC(_, _, a) => vec![(false, a.clone())],
        MI::St(_, _, a) | MI::StC(_, _, a) => vec![(true, a.clone())],
        MI::Multi(v) => v.iter().flat_map(mem_accesses).collect(),
        _ => Vec::new(),
    }
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-332
/// Whether two addresses, read at the start of one instruction, certainly name different
/// words: one base register with different offsets, or different words of globals.
pub(crate) fn addr_distinct(x: &Addr, y: &Addr) -> bool {
    let off = |a: &Addr| match a {
        Addr::Off(r, o) => Some((*r, *o)),
        Addr::Post(r, _) | Addr::PostImm(r, _) => Some((*r, 0)),
        _ => None,
    };
    match (x, y) {
        (Addr::Abs(s1, o1), Addr::Abs(s2, o2)) => s1 != s2 || o1 != o2,
        (Addr::Slot(s1, w1), Addr::Slot(s2, w2)) => s1 != s2 || w1 != w2,
        _ => matches!((off(x), off(y)), (Some((r1, o1)), Some((r2, o2))) if r1 == r2 && o1 != o2),
    }
}

/// Read-only context for [`pack`].
struct PackCtx<'a> {
    mf: &'a MFunc,
    facts: &'a PackFacts,
    old: &'a [MI],
}

impl PackCtx<'_> {
    // TRLC-LINKS: REQ-TC-242, REQ-TC-517
    /// Tries to append `old[j]` to `group` starting at `i`, returning `(trial, realized)`.
    fn try_extend(&self, group: &[MI], (i, j): (usize, usize)) -> Option<(Vec<MI>, Vec<MI>)> {
        let b = &self.old[j];
        let more = pack_parts(self.mf, b)?;
        if !group
            .iter()
            .all(|g| independent_objs(g, b, (self.facts, i)))
        {
            return None;
        }
        let mut trial = group.to_vec();
        trial.extend(more);
        // Dual add/subtract pairs come from the scheduler only: their status
        // (from both results) differs from the sequential pair's.
        if crate::bundle::has_dual(&trial) {
            return None;
        }
        let realized = crate::bundle::realize(self.mf, &trial)?;
        Some((trial, realized))
    }

    // TRLC-LINKS: REQ-TC-242, REQ-TC-517
    /// Greedily packs a multifunction group starting at `i`, returning `(parts, next_index)`.
    fn pack_from(&self, i: usize) -> Option<(Vec<MI>, usize)> {
        let mut group = pack_parts(self.mf, &self.old[i])?;
        let mut best: Option<Vec<MI>> = None;
        let mut j = i + 1;
        while j < self.old.len() && group.len() < 4 {
            let Some((trial, realized)) = self.try_extend(&group, (i, j)) else {
                break;
            };
            best = Some(realized);
            group = trial;
            j += 1;
        }
        best.map(|b| (b, j))
    }
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-517
/// Compute + data-move packing (multifunction instructions, PGR 9-4..9-22): adjacent
/// independent instructions in straight-line code become one instruction, either
/// `compute, move`, `compute, DM(..) move, PM(..) move` (type 1), `DM move, PM move`, or a
/// multiplier/ALU pair (with moves) when the registers fit (PGR 11-92).
pub fn pack(mf: &mut MFunc) {
    let facts = pack_facts(mf);
    let old = std::mem::take(&mut mf.insts);
    let ctx = PackCtx {
        mf,
        facts: &facts,
        old: &old,
    };
    let mut out: Vec<MI> = Vec::with_capacity(old.len());
    let mut i = 0;
    while i < old.len() {
        match ctx.pack_from(i) {
            Some((b, next)) => {
                // Kept in original order: a valid sequential reading (no RAW/WAW inside the
                // group); the printer orders the parts as the syntax requires.
                out.push(MI::Multi(b));
                i = next;
            }
            None => {
                out.push(old[i].clone());
                i += 1;
            }
        }
    }
    mf.insts = out;
}

// TRLC-LINKS: REQ-TC-242, REQ-TC-343
/// The parts an instruction brings into a packed group: itself if it can be part of a
/// bundle, or the parts of a bundle the scheduler formed (a multiplier/ALU pair of
/// crate::mfpair, which still has room for moves; never a dual add/subtract, whose status
/// would then come from a different instruction; ADSP-2146x only, crate::mfpair::for_target),
/// else `None`.
fn pack_parts(mf: &MFunc, m: &MI) -> Option<Vec<MI>> {
    use crate::bundle;
    let candidate = |m: &MI| bundle::packable_comp(m) || bundle::move_kind(mf, m).is_some();
    match m {
        MI::Multi(v)
            if crate::mfpair::for_target() && !bundle::has_dual(v) && v.iter().all(candidate) =>
        {
            Some(v.clone())
        }
        m if candidate(m) => Some(vec![m.clone()]),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-170
/// True if the instruction may compute in floating point (RND32 matters, PGR 3-37).
fn float_comp(mi: &MI) -> bool {
    use crate::mir::{Comp, Op1, Op2};
    match mi {
        MI::Comp(_, c) => match c {
            Comp::Op2(op, ..) => !matches!(
                op,
                Op2::Add
                    | Op2::Sub
                    | Op2::AddCi
                    | Op2::SubCi
                    | Op2::And
                    | Op2::Or
                    | Op2::Xor
                    | Op2::Min
                    | Op2::Max
                    | Op2::Clip
                    | Op2::Lshift
                    | Op2::Ashift
                    | Op2::Rot
                    | Op2::Mul(..)
            ),
            Comp::Op1(op, ..) => !matches!(
                op,
                Op1::Pass
                    | Op1::Neg
                    | Op1::Abs
                    | Op1::Not
                    | Op1::Inc
                    | Op1::Dec
                    | Op1::Leftz
                    | Op1::LshiftI(_)
                    | Op1::AshiftI(_)
                    | Op1::RotI(_)
                    | Op1::Fext(..)
                    | Op1::Fdep(..)
                    | Op1::BsetI(_)
                    | Op1::BclrI(_)
            ),
            Comp::Comp(..) | Comp::CompU(..) | Comp::Btst(..) => false,
            Comp::FComp(..) | Comp::Dp(..) => true,
            // Multiplier fixed-point operations.
            _ => false,
        },
        MI::Multi(v) => v.iter().any(float_comp),
        _ => false,
    }
}

const RND32: u32 = 1 << 16;

// TRLC-LINKS: REQ-TC-170
/// Whether `insts[idx..idx + 2]` is `BIT <op> MODE1 RND32; NOP`.
fn is_rnd32_pair(insts: &[MI], idx: usize, op: &str) -> bool {
    let Some([first, MI::Nop]) = insts.get(idx..idx + 2) else {
        return false;
    };
    matches!(first, MI::Bit(o, crate::mir::Sys::Mode1, m) if *o == op && *m == RND32)
}

// TRLC-LINKS: REQ-TC-170
/// Whether `mi` terminates a scan between `BIT SET MODE1 RND32; NOP` and its matching `CLR`.
fn stops_rnd40_merge(mi: &MI) -> bool {
    if float_comp(mi) || mi.is_branch() {
        return true;
    }
    matches!(mi, MI::Label(_) | MI::Bit(..) | MI::Raw(_) | MI::Asm(_))
}

// TRLC-LINKS: REQ-TC-170
/// Index of the matching `BIT CLR MODE1 RND32; NOP` starting at `start`, if nothing
/// float-sensitive or control-flow-changing intervenes.
fn find_rnd40_clr(insts: &[MI], start: usize) -> Option<usize> {
    let j = start + insts[start..].iter().position(stops_rnd40_merge)?;
    is_rnd32_pair(insts, j, "CLR").then_some(j)
}

// TRLC-LINKS: REQ-TC-170
/// Joins adjacent RND32-clear regions of f40 code (isel `with_rnd40`): `BIT SET MODE1 RND32;
/// NOP; <no float computation, no label or branch>; BIT CLR MODE1 RND32; NOP` keeps only the
/// instructions in between (RND32 affects floating-point operations only, PGR 3-37).
pub fn merge_rnd40(mf: &mut MFunc) {
    let mut k = 0;
    while k + 1 < mf.insts.len() {
        if !is_rnd32_pair(&mf.insts, k, "SET") {
            k += 1;
            continue;
        }
        match find_rnd40_clr(&mf.insts, k + 2) {
            Some(j) => {
                mf.insts.drain(j..j + 2);
                mf.insts.drain(k..k + 2);
            }
            None => k += 1,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-052
    #[test]
    fn zero_branch_can_precede_multiply_but_not_add() {
        use crate::mir::{Cc, Comp, Op2, Reg::R};
        let cases = [Cc::Eq, Cc::Ne].map(|cc| [(cc, Op2::FMul), (cc, Op2::FAdd)]);
        for (cc, op) in cases.into_iter().flatten() {
            let branch = MI::Jump(Some(cc), 1, true);
            let store = MI::St(R(0), false, Addr::Off(Reg::I(2), 7));
            let compute = MI::Comp(None, Comp::Op2(op, R(0), R(1), R(4)));
            let mut mf = MFunc {
                insts: vec![compute.clone(), store.clone(), MI::Jump(Some(cc), 1, false)],
                ..Default::default()
            };
            crate::target::with(sharc_isa::target::Cpu::Adsp2137x, || {
                fill_delay_slots(&mut mf)
            });
            let expected = if op == Op2::FMul {
                vec![branch, compute, store]
            } else {
                vec![compute, branch, store, MI::Nop]
            };
            assert_eq!(mf.insts, expected);
        }
    }

    // TRLC-LINKS: REQ-TC-053
    #[test]
    fn predicated_tap_rebases_fields_once() {
        use crate::mir::Cc;
        use Reg::{I, M, R};
        let mut mf = MFunc {
            insts: vec![
                MI::Do(Reg::LoopImm(8), 1),
                MI::Ld(R(2), false, Addr::Off(I(0), 0)),
                MI::LdIf(Cc::Ge, R(3), false, Addr::PreM(I(1), M(4))),
                MI::Ld(R(4), false, Addr::Off(I(0), 1)),
                MI::St(R(3), false, Addr::Off(I(0), 7)),
                MI::Modify(I(0), I(0), 1),
                MI::LoopEnd(1),
            ],
            ..Default::default()
        };
        fold_post_modify(&mut mf);
        assert_eq!(mf.insts[1], MI::Ld(R(2), false, Addr::PostImm(I(0), 1)));
        assert_eq!(mf.insts[3], MI::Ld(R(4), false, Addr::Off(I(0), 0)));
        assert_eq!(mf.insts[4], MI::St(R(3), false, Addr::Off(I(0), 6)));
        assert_eq!(mf.insts[5], MI::LoopEnd(1));
    }

    // TRLC-LINKS: REQ-TC-053
    /// Two streams through one pointer: the first access takes the step, the field follows it;
    /// and an access at the place before the step takes it from there.
    #[test]
    fn a_step_folds_past_a_field_and_into_a_later_access() {
        use Reg::{I, R};
        let off = |o| MI::St(R(2), false, Addr::Off(I(4), o));
        let post = |c| MI::St(R(2), false, Addr::PostImm(I(4), c));
        let step = |c| MI::Modify(I(4), I(4), c);
        let cases = [
            (vec![off(0), off(736), step(2)], vec![post(2), off(734)]),
            (vec![off(0), off(8), step(2)], vec![post(2), off(6)]),
            (vec![off(735), step(1), off(-1)], vec![off(735), post(1)]),
            (vec![step(1), off(-2)], vec![step(1), off(-2)]),
            // the field would need the long form
            (
                vec![off(0), off(-31), step(2)],
                vec![off(0), off(-31), step(2)],
            ),
            // the pointer itself is read or stored in between
            (
                vec![step(1), MI::Mov(None, R(1), I(4)), off(-1)],
                vec![step(1), MI::Mov(None, R(1), I(4)), off(-1)],
            ),
            // the stack pointer
            (
                vec![
                    MI::Modify(I(7), I(7), -2),
                    MI::St(R(2), false, Addr::Off(I(7), 2)),
                ],
                vec![
                    MI::Modify(I(7), I(7), -2),
                    MI::St(R(2), false, Addr::Off(I(7), 2)),
                ],
            ),
            (
                vec![step(1), MI::Label(3), off(-1)],
                vec![step(1), MI::Label(3), off(-1)],
            ),
        ];
        for (insts, want) in cases {
            let mut mf = MFunc {
                insts,
                ..Default::default()
            };
            fold_post_modify(&mut mf);
            assert_eq!(mf.insts, want);
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// The step of a circular buffer may wrap, and the place before it is then not at `-c`.
    #[test]
    fn a_step_of_a_ring_passes_no_field() {
        use crate::mir::Sys;
        use Reg::{I, R};
        let off = |o| MI::St(R(2), false, Addr::Off(I(4), o));
        let step = MI::Modify(I(4), I(4), 1);
        let length = MI::Mov(None, Reg::Sys(Sys::L(4)), R(1));
        let hidden = MI::Raw("L4 = R1;".into());
        for code in [
            vec![length.clone(), off(0), off(8), step.clone()],
            vec![length, step.clone(), off(-1)],
            vec![hidden, step, off(-1)],
        ] {
            let mut mf = MFunc {
                insts: code.clone(),
                ..Default::default()
            };
            fold_post_modify(&mut mf);
            assert_eq!(mf.insts, code);
        }
    }

    // TRLC-LINKS: REQ-TC-053
    /// A field keeps its short offset form: the step folds only when every rebased offset
    /// stays within six bits (PGR 9-17).
    #[test]
    fn a_guarded_step_keeps_short_offsets() {
        use crate::mir::Cc;
        use Reg::{I, R};
        let cases = [
            (-4, 28, true),
            (-4, 29, false),
            (30, -1, true),
            (30, -2, false),
            (40, 1, true),
            (i32::MIN, 1, false),
        ];
        for (off, step, folds) in cases {
            let mut mf = MFunc {
                insts: vec![
                    MI::Do(Reg::LoopImm(8), 1),
                    MI::Ld(R(2), false, Addr::Off(I(0), 0)),
                    MI::Jump(Some(Cc::Ge), 2, false),
                    MI::Ld(R(4), false, Addr::Off(I(0), off)),
                    MI::Label(2),
                    MI::Modify(I(0), I(0), step),
                    MI::LoopEnd(1),
                ],
                ..Default::default()
            };
            fold_post_modify(&mut mf);
            let (first, field) = if folds {
                (Addr::PostImm(I(0), step), off - step)
            } else {
                (Addr::Off(I(0), 0), off)
            };
            assert_eq!(mf.insts[1], MI::Ld(R(2), false, first), "{off} {step}");
            let field = MI::Ld(R(4), false, Addr::Off(I(0), field));
            assert_eq!(mf.insts[3], field, "{off} {step}");
        }
    }

    // TRLC-LINKS: REQ-TC-052
    #[test]
    fn delayed_guard_preserves_the_pre_subtract_multiplier_operand() {
        use crate::mir::{Cc, Comp, Imm, Op1, Op2, Reg::R};
        use crate::mirsim::Sim;
        let load = |r, x: f32| MI::Li(R(r), Imm::Num(x.to_bits()));
        let op = |code, [d, x, y]: [u8; 3]| MI::Comp(None, Comp::Op2(code, R(d), R(x), R(y)));
        for (input, expected) in [(-0.5, 6.0f32), (-4.0, 9.0)] {
            let mut mf = MFunc {
                name: "guard".into(),
                insts: vec![
                    load(3, 2.0),
                    load(4, 0.0),
                    load(11, input),
                    load(12, 1.0),
                    load(13, 3.0),
                    load(15, 1.0),
                    op(Op2::FMul, [14, 3, 13]),
                    op(Op2::FAdd, [12, 12, 14]),
                    MI::Comp(None, Comp::Op1(Op1::FAbs, R(6), R(11))),
                    op(Op2::FSub, [3, 6, 15]),
                    MI::Comp(None, Comp::FComp(R(4), R(3))),
                    MI::Jump(Some(Cc::Ge), 1, false),
                    op(Op2::FAdd, [12, 12, 3]),
                    MI::Label(1),
                    op(Op2::FSub, [0, 12, 15]),
                    MI::Mov(None, R(1), R(0)),
                    MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
                    MI::JumpInd(Reg::M(14), Reg::I(12), true),
                    MI::Nop,
                    MI::Rframe,
                ],
                ..Default::default()
            };
            crate::target::with(sharc_isa::target::Cpu::Adsp21489, || {
                fill_delay_slots(&mut mf)
            });
            assert!(mf
                .insts
                .iter()
                .any(|m| matches!(m, MI::Jump(Some(_), _, true))));
            let module = sir::Module::default();
            let mut sim = Sim::new(&module, &[mf]);
            assert_eq!(sim.call("guard", &[], &[]).unwrap().0, expected.to_bits());
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-697
    /// An empty SIMD region leaves its copies (none: nothing); a region with an instruction,
    /// or whose end clears other MODE1 bits, stays.
    #[test]
    fn empty_simd_regions_keep_only_their_copies() {
        let (r0, r2) = (Reg::R(0), Reg::R(2));
        let run = |insts: Vec<MI>| {
            let mut mf = MFunc {
                name: "f".into(),
                insts,
                ..Default::default()
            };
            drop_empty_simd(&mut mf);
            mf.insts
        };
        let copy = vec![(r2, r0)];
        let empty = run(vec![MI::SimdOn(copy.clone(), 0), MI::SimdOff(0), MI::Ret]);
        assert_eq!(empty, vec![MI::ToS(copy.clone()), MI::Ret]);
        assert_eq!(run(vec![MI::SimdOn(Vec::new(), 0), MI::SimdOff(0)]), vec![]);
        let full = vec![MI::SimdOn(copy.clone(), 0), MI::Nop, MI::SimdOff(0)];
        assert_eq!(run(full.clone()), full);
        let other = vec![MI::SimdOn(copy, 0), MI::SimdOff(crate::mir::BDCST1)];
        assert_eq!(run(other.clone()), other);
    }
}
