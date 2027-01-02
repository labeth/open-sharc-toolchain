// ENGMODEL-OWNER-UNIT: FU-TC-CC-FINISH
//! Final check of the hardware loops of a finished function (after `peep::finish_loops`):
//! compilation fails if a `LCNTR = n, DO end UNTIL LCE` loop breaks one of the sequencer's
//! rules (PGR 4-45..4-70):
//!
//! - every branch inside a loop body targets an instruction inside the body, up to and
//!   including the end instruction (a jump past the end leaves the loop without popping the
//!   loop stack, and the loop runs once); no jump from outside enters a body;
//! - no return, call, indirect jump or `IDLE` inside a body (docs/abi.md: loop bodies have no
//!   calls, except the conditional call of a fix-up stub, `mir::Comp::Fixup`, a leaf of the
//!   same function that returns into the body);
//! - none of the last three instructions of a body is a branch (fix-up calls included), a
//!   `DO` or `IDLE` (PGR 4-55);
//! - nested loops do not end at the same instruction (PGR 4-70).
//!
//! The same rules, as the assembler sees them, are sharc-as's L1-L8 (docs/assembler.md);
//! this check is stricter where compiled code never needs more (no `JUMP (LA)` exits, no
//! `IDLE` anywhere in a body) and runs on every compiled function, so a violation is a
//! compiler error naming the function rather than an assembler error. Compiled code only
//! makes counter (`LCE`) loops, so L4 (arithmetic outer loops) does not arise; it never
//! writes CURLCNTR, LADDR or the loop stack (L6, L8); inline `asm()` is left to sharc-as.
//!
//! SHARC+ (`-mcpu=adsp-2156x`) adds sharc-as rules P1-P5 and F (SHARC+ Core Programming
//! Reference 4-13, 4-37..4-42, 4-70). The rules above already exclude most of what P2-P4
//! forbid in compiled code: there are no arithmetic loops (P2, RINSEQI) and no `IF NOT LCE`
//! (P4); compiled code is ISA, not VISA (P1, P5). The one call a body may hold, a fix-up
//! stub's, must not be among its last five instructions on SHARC+ (P3, PRM 4-41: its RTS
//! would be treated as RTS (LR)); `peep::finish_loops` pads with NOPs where needed and this
//! check rejects the rest. The F1-active mode `(F)` is chosen by sharc-as from the assembled
//! body (rule F; `-mno-f1-loops` keeps every loop E2-active), and sharc-ld ends every SHARC+
//! code section with the twelve instructions the branch predictor needs after a branch.
//! sharc-as runs these checks on every compiled object (SHARC+ output carries
//! `.strict_loop_tails`, so P3 and P4 are errors there), so a SHARC+ violation still fails
//! the compilation.
//!
//! Positions count instructions as the assembler emits them: labels, `.loc` and the `Use`/
//! `Def` pseudos are not instructions; a multifunction instruction is one.

use crate::mir::{MFunc, Reg, Sys, MI};
use std::collections::BTreeMap;

// TRLC-LINKS: REQ-TC-222
fn pseudo(m: &MI) -> bool {
    matches!(
        m,
        MI::Label(_) | MI::Use(_) | MI::Def(_) | MI::Loc(..) | MI::LoopEnd(_)
    )
}

/// A hardware loop: its DO index, end instruction index and end label.
#[derive(Clone, Copy)]
struct Loop {
    d: usize,
    e: usize,
    l: u32,
}

impl Loop {
    /// Index `x` is in the body (after the DO, up to and including the end instruction).
    // TRLC-LINKS: REQ-TC-222
    fn inside(&self, x: usize) -> bool {
        x > self.d && x <= self.e
    }
}

/// Instruction index of each label: the next real instruction at or after it.
// TRLC-LINKS: REQ-TC-222
fn label_positions(mf: &MFunc) -> BTreeMap<u32, usize> {
    let n = mf.insts.len();
    let mut label_at: BTreeMap<u32, usize> = BTreeMap::new();
    for (k, mi) in mf.insts.iter().enumerate() {
        if let MI::Label(l) = mi {
            let t = (k..n).find(|j| !pseudo(&mf.insts[*j])).unwrap_or(n);
            label_at.insert(*l, t);
        }
    }
    label_at
}

/// A function under the loop check, with the instruction index of each label.
struct LoopCheck<'a> {
    mf: &'a MFunc,
    label_at: BTreeMap<u32, usize>,
}

impl LoopCheck<'_> {
    /// The error of loop `l` breaking a rule.
    // TRLC-LINKS: REQ-TC-222
    fn err(&self, l: u32, what: &str) -> String {
        format!("{}: hardware loop {}: {}", self.mf.name, l, what)
    }

    /// The instruction index a branch to label `t` reaches (past the end if unknown).
    // TRLC-LINKS: REQ-TC-222
    fn target(&self, t: &u32) -> usize {
        self.label_at.get(t).copied().unwrap_or(self.mf.insts.len())
    }

    /// The loop that the DO at index `k` with end label `l` makes.
    // TRLC-LINKS: REQ-TC-222
    fn loop_of(&self, k: usize, l: u32) -> Result<Loop, String> {
        let name = &self.mf.name;
        let Some(&e) = self.label_at.get(&l) else {
            return Err(format!("{name}: DO without its end label {l}"));
        };
        if e >= self.mf.insts.len() || e <= k {
            return Err(format!("{name}: loop {l} has no end instruction"));
        }
        Ok(Loop { d: k, e, l })
    }

    /// The loops of the function, in the order of their DOs.
    // TRLC-LINKS: REQ-TC-222
    fn loops(&self) -> Result<Vec<Loop>, String> {
        let dos = self
            .mf
            .insts
            .iter()
            .enumerate()
            .filter_map(|(k, mi)| match mi {
                MI::Do(_, l) => Some((k, *l)),
                _ => None,
            });
        dos.map(|(k, l)| self.loop_of(k, l)).collect()
    }

    /// The rule instruction `mi` of the body of `lp` breaks, if any: a branch out of the body,
    /// a return, call or indirect jump, or IDLE.
    // TRLC-LINKS: REQ-TC-222
    fn body_inst(&self, lp: &Loop, mi: &MI) -> Result<(), String> {
        match mi {
            MI::Jump(_, t, _) if !lp.inside(self.target(t)) => Err(self.err(
                lp.l,
                "a branch inside the body leaves it (target outside DO..end)",
            )),
            MI::Ret | MI::Rti | MI::Call(_) | MI::CallInd(_) | MI::JumpInd(..) => {
                Err(self.err(lp.l, "return, call or indirect jump inside the body"))
            }
            MI::Idle => Err(self.err(lp.l, "IDLE inside the body (PGR 4-56)")),
            _ => Ok(()),
        }
    }

    /// The body rules of loop `lp`, then the rules of its last instructions.
    // TRLC-LINKS: REQ-TC-162, REQ-TC-222
    fn body(&self, lp: &Loop) -> Result<(), String> {
        let insts = &self.mf.insts[lp.d + 1..=lp.e];
        insts.iter().try_for_each(|mi| self.body_inst(lp, mi))?;
        match tail_error(insts) {
            Some(why) => Err(self.err(lp.l, why)),
            None => Ok(()),
        }
    }

    /// Nested loops do not end at the same instruction (PGR 4-70).
    // TRLC-LINKS: REQ-TC-222
    fn shared_ends(&self, loops: &[Loop]) -> Result<(), String> {
        for (i, a) in loops.iter().enumerate() {
            if loops[i + 1..].iter().any(|b| a.e == b.e) {
                return Err(self.err(a.l, "nested loops share the end instruction (PGR 4-70)"));
            }
        }
        Ok(())
    }

    /// No jump from outside a body enters it.
    // TRLC-LINKS: REQ-TC-222
    fn entries(&self, loops: &[Loop]) -> Result<(), String> {
        for (k, mi) in self.mf.insts.iter().enumerate() {
            let MI::Jump(_, t, _) = mi else { continue };
            let ta = self.target(t);
            if let Some(lp) = loops.iter().find(|lp| lp.inside(ta) && !lp.inside(k)) {
                return Err(self.err(lp.l, "a branch from outside enters the body"));
            }
        }
        Ok(())
    }
}

/// A write to MODE1 or MODE2 (bit instruction, register move, load, PUSH/POP STS).
// TRLC-LINKS: REQ-TC-222
fn writes_mode(m: &MI) -> bool {
    matches!(
        m,
        MI::Bit(_, Sys::Mode1 | Sys::Mode2, _)
            | MI::PushSts
            | MI::PopSts
            | MI::Mov(_, Reg::Sys(Sys::Mode1 | Sys::Mode2), _)
            | MI::Li(Reg::Sys(Sys::Mode1 | Sys::Mode2), _)
            | MI::Ld(Reg::Sys(Sys::Mode1 | Sys::Mode2), ..)
    )
}

/// Effect latency of MODE1/MODE2 writes (PGR A-31..A-34, tables A-10/A-11; sharc-as
/// rules H1-H8): the instruction after a write to MODE1 or MODE2 (bit instruction,
/// register move, load, PUSH/POP STS) still runs with the old modes, so compiled code
/// normally puts a NOP there. A rounding-only change also allows a mode-free load. Another bit
/// instruction on the same register may follow directly (it reads the register, whose
/// read latency is 0), and so may a return.
// TRLC-LINKS: REQ-TC-222
fn check_mode_latency(mf: &MFunc) -> Result<(), String> {
    let safe = |m: &&MI| {
        matches!(
            m,
            MI::Nop | MI::Bit(_, Sys::Mode1 | Sys::Mode2, _) | MI::Rti | MI::Ret
        )
    };
    for k in 0..mf.insts.len() {
        filled_slot(mf, k)?;
        if !writes_mode(&mf.insts[k]) {
            continue;
        }
        let rounding = matches!(
            mf.insts[k],
            MI::Bit("SET" | "CLR", Sys::Mode1, crate::modefill::RND32)
        );
        let fills = |m: &&MI| {
            rounding && !mf.external_code && crate::modefill::mode_free(m, crate::modefill::RND32)
        };
        let next = mf.insts[k + 1..].iter().find(|m| !pseudo(m));
        if let Some(m) = next.filter(|m| !safe(m) && !fills(m)) {
            return Err(format!(
                "{}: `{}` directly after a MODE1/MODE2 change (effect latency, PGR A-31)",
                mf.name,
                m.asm(&mf.name)
            ));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-1280, REQ-TC-1331
/// A SIMD toggle without its NOP (crate::modefill::FILLED) must be followed by an
/// instruction that behaves the same in either mode (crate::modefill::mode_free), and must
/// not end a hardware loop.
fn filled_slot(mf: &MFunc, k: usize) -> Result<(), String> {
    let bits = match &mf.insts[k] {
        MI::SimdOn(_, e) | MI::SimdOff(e) if e & crate::modefill::FILLED != 0 => {
            crate::mir::PEYEN | (e & !crate::modefill::FILLED)
        }
        _ => return Ok(()),
    };
    if crate::modefill::ends_loop(mf, k) {
        return Err(format!(
            "{}: a filled SIMD toggle ends a hardware loop: the loop's first instruction would \
             run in its slot (PGR A-31)",
            mf.name
        ));
    }
    let next = mf.insts[k + 1..].iter().find(|m| !pseudo(m));
    match next {
        Some(m) if crate::modefill::mode_free(m, bits) && !mf.external_code => Ok(()),
        m => Err(format!(
            "{}: `{}` fills the effect-latency slot of a SIMD toggle but depends on the mode (PGR A-31)",
            mf.name,
            m.map_or("the end".to_string(), |m| m.asm(&mf.name))
        )),
    }
}

// TRLC-LINKS: REQ-TC-222
/// Checks the hardware loops of `mf`; the error names the function, loop and rule.
pub fn check(mf: &MFunc) -> Result<(), String> {
    let ck = LoopCheck {
        mf,
        label_at: label_positions(mf),
    };
    let loops = ck.loops()?;
    loops.iter().try_for_each(|lp| ck.body(lp))?;
    ck.shared_ends(&loops)?;
    check_mode_latency(mf)?;
    ck.entries(&loops)
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-162
/// The rule a loop body's end breaks, if any: a branch, DO or IDLE among the last three
/// instructions (PGR 4-55); on SHARC+ also a call (of a fix-up stub) among the last five
/// (PRM 4-41: its RTS would be treated as RTS (LR); sharc-as rule P3, an error in compiler
/// output).
fn tail_error(body: &[MI]) -> Option<&'static str> {
    let plus = crate::target::cpu().core() == sharc_isa::target::Core::SharcPlus;
    let last: Vec<&MI> = body.iter().rev().filter(|m| !pseudo(m)).take(5).collect();
    if last
        .iter()
        .take(3)
        .any(|m| m.is_branch() || matches!(m, MI::Idle | MI::Do(..)))
    {
        return Some("a branch, DO or IDLE among the last three instructions (PGR 4-55)");
    }
    let call = last.iter().any(|m| crate::peep::is_call(m));
    (plus && call).then_some("a call among the last five instructions (SHARC+, PRM 4-41)")
}

/// The ABI facts the translation validator (sharc-cc-tv, docs/translation-validation.md)
/// assumes, checked on every finished function, so its proofs do not rest on an unchecked
/// premise (docs/abi.md):
///
/// 1. M5-M7 and M13-M15 keep their constants 0, 1, -1: no instruction writes them.
/// 2. I6 and I7 change only by the frame discipline: `MODIFY(I7, ..)`, pushes
///    `DM(I7, M7) = ..`, `I6 = I7` (indirect calls), `I6 = MODIFY(I7, 1)` (interrupt
///    entry), `RFRAME` and the shared restore-and-return. So frame accesses through I6/I7
///    never reach a global.
/// 4. Circular buffering stays inside the function's own loops (docs/abi.md: all L = 0 at
///    every function boundary): no instruction writes L6, L7, B6 or B7, and no L register may
///    be non-zero at a call, a return or an indirect jump ([`check_lengths`]). Interrupt
///    handlers, whose frame saves, clears and restores the L registers, are exempt.
/// 3. The linkage words `DM(0, I6)` (caller's I6) and `DM(-1, I6)` (return address) are
///    reached only through I6 and never written in the body; no pointer is made from I6
///    to them (`MODIFY(Ix, I6, c)` with c = 0 or -1), and a copy of I6 into another
///    register is only the indirect call's `R2 = I6; I6 = I7`, or an interrupt entry's
///    `R2 = I6; DM(I7, M7) = R2`.
// TRLC-LINKS: REQ-TC-222
pub fn check_abi(mf: &MFunc) -> Result<(), String> {
    for (k, mi) in mf.insts.iter().enumerate() {
        for m in parts(mi) {
            abi_inst(mf, k, m)?;
        }
    }
    check_lengths(mf)
}

/// The instructions of a multifunction instruction, or the instruction itself.
// TRLC-LINKS: REQ-TC-222
fn parts(mi: &MI) -> Vec<&MI> {
    match mi {
        MI::Multi(v) => v.iter().collect(),
        m => vec![m],
    }
}

/// M5-M7 and M13-M15, which keep their constants 0, 1, -1.
// TRLC-LINKS: REQ-TC-222
fn constant_m(r: &Reg) -> bool {
    matches!(r, Reg::M(5 | 6 | 7 | 13 | 14 | 15))
}

/// I6 or I7, the frame registers.
// TRLC-LINKS: REQ-TC-222
fn frame_reg(r: &Reg) -> bool {
    matches!(r, Reg::I(6 | 7))
}

/// The error of `m` breaking the ABI rule `why`.
// TRLC-LINKS: REQ-TC-222
fn abi_err(mf: &MFunc, m: &MI, why: &str) -> String {
    format!(
        "{}: `{}` breaks the ABI's {} (docs/abi.md; sharc-cc-tv relies on it)",
        mf.name,
        m.asm(&mf.name),
        why
    )
}

/// A write of I6 or I7 by `m` (which defines `d`) that the frame discipline allows.
// TRLC-LINKS: REQ-TC-222
fn frame_write_ok(m: &MI, d: &[Reg]) -> bool {
    use crate::mir::Addr;
    match m {
        MI::Modify(Reg::I(7), Reg::I(7), _)
        | MI::Modify(Reg::I(6), Reg::I(7), 1)
        | MI::Mov(None, Reg::I(6), Reg::I(7))
        | MI::Rframe
        | MI::RestoreRet(_) => true,
        MI::St(_, _, Addr::Post(Reg::I(7), Reg::M(7)))
        | MI::Ld(_, _, Addr::Post(Reg::I(7), Reg::M(7))) => !d.contains(&Reg::I(6)),
        _ => false,
    }
}

/// `I6 = I7; MODIFY(I6, 1)`, an interrupt entry's `I6 = MODIFY(I7, 1)` on a processor that
/// only modifies in place: whether `m` at `k` is its second instruction.
// TRLC-LINKS: REQ-TC-222
fn frame_set_up_in_place(mf: &MFunc, k: usize, m: &MI) -> bool {
    // The scheduler may put other instructions between the two; none of them names I6.
    let names = |x: &&MI| {
        let (d, u) = x.defs_uses();
        d.contains(&Reg::I(6)) || u.contains(&Reg::I(6))
    };
    let before = mf.insts[..k].iter().rev().flat_map(parts).find(names);
    matches!(m, MI::Modify(Reg::I(6), Reg::I(6), 1))
        && matches!(before, Some(MI::Mov(None, Reg::I(6), Reg::I(7))))
}

/// Every MODIFY is in place on a processor without the form that writes another register
/// (PGR table 1-2 "Enhanced Modify", 6-12).
// TRLC-LINKS: REQ-TC-091, REQ-TC-222
pub fn check_modifies(mf: &MFunc) -> Result<(), String> {
    if crate::target::cpu().has_modify_to() {
        return Ok(());
    }
    let to = |p: &&MI| matches!(p, MI::Modify(d, s, _) | MI::ModifyM(d, s, _) if d != s);
    match mf.insts.iter().flat_map(parts).find(to) {
        Some(m) => Err(abi_err(mf, m, "MODIFY into another register")),
        None => Ok(()),
    }
}

/// Rules 1 and 2 of [`check_abi`] for one instruction `m` (part of instruction `k`), then
/// the access rules.
// TRLC-LINKS: REQ-TC-222
fn abi_inst(mf: &MFunc, k: usize, m: &MI) -> Result<(), String> {
    let (d, _) = m.defs_uses();
    if d.iter().any(constant_m) {
        return Err(abi_err(mf, m, "constant M registers (M5-M7, M13-M15)"));
    }
    if d.iter().any(frame_reg) && !frame_write_ok(m, &d) && !frame_set_up_in_place(mf, k, m) {
        return Err(abi_err(mf, m, "frame discipline for I6/I7"));
    }
    abi_access(mf, k, m)
}

/// The same-DAG rule applies to this access: every store, every post-modify load, and
/// pre-modify loads unless they are permitted ([`crate::dagsplit::strict_loads`]).
// TRLC-LINKS: REQ-TC-222
fn dag_rule_applies(m: &MI, a: &crate::mir::Addr) -> bool {
    use crate::mir::Addr;
    crate::dagsplit::strict_loads()
        || matches!(m, MI::St(..) | MI::StC(..))
        || matches!(a, Addr::Post(..) | Addr::PostImm(..))
}

/// A copy of I6 into `dst` is the indirect call's `R2 = I6; I6 = I7` or an interrupt entry's
/// `R2 = I6; DM(I7, M7) = R2` (`rest`: the instructions after the copy), or the first half of
/// a pointer into the frame, `Ix = I6; MODIFY(Ix, k)`, on a processor that only modifies in
/// place ([`check_modifies`]).
// TRLC-LINKS: REQ-TC-222
fn i6_copy_ok(dst: Reg, rest: &[MI]) -> bool {
    use crate::mir::Addr;
    let into_frame = |x: &MI| match x {
        MI::Modify(d, s, k) => *d == dst && *s == dst && !matches!(k, -1 | 0),
        _ => false,
    };
    // The scheduler may put other instructions between the two; none of them reads `dst`.
    let touches = |x: &&MI| {
        let (d, u) = x.defs_uses();
        d.contains(&dst) || u.contains(&dst)
    };
    if !crate::target::cpu().has_modify_to() && matches!(dst, Reg::I(_)) {
        let m = rest.iter().flat_map(parts).find(touches);
        return m.is_some_and(into_frame);
    }
    let next = rest.iter().find(|x| !pseudo(x)).is_some_and(|x| {
        matches!(x, MI::Mov(None, Reg::I(6), Reg::I(7)))
                // an interrupt entry pushes the caller's I6 through R2
                || matches!(
                    x,
                    MI::St(Reg::R(2), false, Addr::Post(Reg::I(7), Reg::M(7)))
                )
    });
    dst == Reg::R(2) && next
}

/// The DAG rule and rule 3 of [`check_abi`] for one instruction `m` (part of instruction
/// `k`).
// TRLC-LINKS: REQ-TC-222
fn abi_access(mf: &MFunc, k: usize, m: &MI) -> Result<(), String> {
    use crate::mir::Addr;
    match m {
        MI::Ld(r, _, a) | MI::St(r, _, a) | MI::LdC(r, _, a) | MI::StC(r, _, a)
            if crate::dagsplit::same_dag(*r, a) && dag_rule_applies(m, a) =>
        {
            Err(abi_err(
                mf,
                m,
                "DAG rule: a DAG register is not the data of an access through its own DAG (PGR 9-13, 9-56, 6-15)",
            ))
        }
        MI::St(_, _, Addr::Off(Reg::I(6), -1 | 0)) => Err(abi_err(
            mf,
            m,
            "linkage words (DM(0, I6), DM(-1, I6) are not written)",
        )),
        MI::Modify(dst, Reg::I(6), -1 | 0) | MI::ModifyM(dst, Reg::I(6), _) if !frame_reg(dst) => {
            Err(abi_err(mf, m, "linkage words (no pointer to them from I6)"))
        }
        MI::Mov(_, dst, Reg::I(6)) if !frame_reg(dst) && !i6_copy_ok(*dst, &mf.insts[k + 1..]) => {
            Err(abi_err(
                mf,
                m,
                "linkage words (I6 is copied only for an indirect call)",
            ))
        }
        _ => Ok(()),
    }
}

/// The L registers an instruction leaves non-zero (bit n: Ln), given those before: an
/// `Ln = 0` clears, any other write of Ln sets.
// TRLC-LINKS: REQ-TC-222
fn lengths_after(m: &MI, before: u16) -> u16 {
    parts(m).iter().fold(before, |acc, p| {
        let (d, _) = p.defs_uses();
        d.iter().fold(acc, |acc, r| match (r, p) {
            (Reg::Sys(Sys::L(n)), MI::Li(_, crate::mir::Imm::Num(0))) => acc & !(1 << n),
            (Reg::Sys(Sys::L(n)), _) => acc | 1 << n,
            _ => acc,
        })
    })
}

/// Successor instructions of instruction `k` (DO loops close back to their body).
// TRLC-LINKS: REQ-TC-222
fn successors(mf: &MFunc, labels: &BTreeMap<u32, usize>, k: usize) -> Vec<usize> {
    let next = (k + 1 < mf.insts.len()).then_some(k + 1);
    match &mf.insts[k] {
        MI::Jump(c, l, db) => {
            let mut v: Vec<usize> = labels.get(l).copied().into_iter().collect();
            if c.is_some() || *db {
                v.extend(next);
            }
            v
        }
        MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(..) => Vec::new(),
        MI::LoopEnd(l) => {
            let body = mf
                .insts
                .iter()
                .position(|m| matches!(m, MI::Do(_, x) if x == l))
                .map(|d| d + 1);
            body.into_iter().chain(next).collect()
        }
        _ => next.into_iter().collect(),
    }
}

/// The L registers that may be non-zero before each instruction (bit n: Ln), forward from
/// the entry with every L zero.
// TRLC-LINKS: REQ-TC-222
fn lengths_in(mf: &MFunc) -> Vec<u16> {
    let labels: BTreeMap<u32, usize> = mf
        .insts
        .iter()
        .enumerate()
        .filter_map(|(k, m)| match m {
            MI::Label(l) => Some((*l, k)),
            _ => None,
        })
        .collect();
    let mut flow = Lengths {
        set_in: vec![0u16; mf.insts.len()],
        reached: vec![false; mf.insts.len()],
    };
    flow.reached[0] = true;
    let mut work = vec![0usize];
    while let Some(k) = work.pop() {
        let out = lengths_after(&mf.insts[k], flow.set_in[k]);
        work.extend(
            successors(mf, &labels, k)
                .into_iter()
                .filter(|s| flow.join(*s, out)),
        );
    }
    flow.set_in
}

/// The state of [`lengths_in`]: the L registers possibly non-zero before each instruction,
/// and the instructions reached.
struct Lengths {
    set_in: Vec<u16>,
    reached: Vec<bool>,
}

impl Lengths {
    /// Adds `out` to what may reach instruction `s`; whether that changed anything.
    // TRLC-LINKS: REQ-TC-222
    fn join(&mut self, s: usize, out: u16) -> bool {
        let changed = !self.reached[s] || self.set_in[s] | out != self.set_in[s];
        if changed {
            self.reached[s] = true;
            self.set_in[s] |= out;
        }
        changed
    }
}

/// A call, return or indirect jump: the function boundary of docs/abi.md.
// TRLC-LINKS: REQ-TC-222
fn leaves(m: &MI) -> bool {
    matches!(
        m,
        MI::Call(_) | MI::CallInd(_) | MI::Ret | MI::Rti | MI::RestoreRet(_) | MI::JumpInd(..)
    )
}

/// The first instruction that writes B6, B7, L6 or L7 (the frame DAG).
// TRLC-LINKS: REQ-TC-222
fn frame_dag_write(mf: &MFunc) -> Option<&MI> {
    let reserved = |r: &Reg| matches!(r, Reg::Sys(Sys::L(6 | 7) | Sys::B(6 | 7)));
    mf.insts
        .iter()
        .find(|m| m.defs_uses().0.iter().any(reserved))
}

/// Instruction `k` leaves the function, or ends it, with an L register possibly non-zero
/// (`set_in`: [`lengths_in`]).
// TRLC-LINKS: REQ-TC-222
fn length_escapes(mf: &MFunc, set_in: &[u16], k: usize) -> bool {
    let m = &mf.insts[k];
    if leaves(m) && set_in[k] != 0 {
        return true;
    }
    k + 1 == mf.insts.len() && lengths_after(m, set_in[k]) != 0
}

/// Rule 4 of [`check_abi`]: no write of a frame DAG's B or L, and no L register possibly
/// non-zero at a call, return, indirect jump or the end of the function.
// TRLC-LINKS: REQ-TC-222
fn check_lengths(mf: &MFunc) -> Result<(), String> {
    let err = |m: &MI, why: &str| Err(format!("{}: `{}` {}", mf.name, m.asm(&mf.name), why));
    if let Some(m) = frame_dag_write(mf) {
        return err(m, "writes a frame DAG's B or L register (docs/abi.md)");
    }
    if mf.interrupt || mf.fast_interrupt || mf.insts.is_empty() {
        return Ok(());
    }
    let set_in = lengths_in(mf);
    match (0..mf.insts.len()).find(|k| length_escapes(mf, &set_in, *k)) {
        Some(k) => err(
            &mf.insts[k],
            "with a circular buffer length register possibly non-zero (docs/abi.md: all L = 0 \
             at every call and return)",
        ),
        None => Ok(()),
    }
}

#[cfg(test)]
mod length_tests {
    use super::*;
    use crate::mir::Imm;

    // TRLC-LINKS: REQ-TC-222
    fn func(insts: Vec<MI>) -> MFunc {
        MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-052, REQ-TC-222
    #[test]
    fn length_must_be_cleared_before_leaving() {
        let l0 = Reg::Sys(Sys::L(0));
        let set = MI::Li(l0, Imm::Num(16));
        let clear = MI::Li(l0, Imm::Num(0));
        assert!(check_lengths(&func(vec![set.clone(), MI::Ret])).is_err());
        assert!(check_lengths(&func(vec![
            set.clone(),
            MI::Call("g".into()),
            clear.clone(),
            MI::Ret
        ]))
        .is_err());
        assert!(check_lengths(&func(vec![set.clone(), clear.clone(), MI::Ret])).is_ok());
        // Set on one path, cleared on the other: still possibly non-zero at the join.
        let path = vec![
            MI::Jump(Some(crate::mir::Cc::Eq), 1, false),
            set,
            MI::Label(1),
            MI::Ret,
        ];
        assert!(check_lengths(&func(path)).is_err());
        assert!(check_lengths(&func(vec![
            MI::Li(Reg::Sys(Sys::L(6)), Imm::Num(0)),
            MI::Ret
        ]))
        .is_err());
        let mut isr = func(vec![MI::Li(l0, Imm::Num(4)), MI::Rti]);
        isr.interrupt = true;
        assert!(check_lengths(&isr).is_ok());
    }
}

#[cfg(test)]
mod tail_tests {
    use super::*;
    use crate::mir::{Cc, Comp, Fixup};
    use sharc_isa::target::Cpu;

    /// A loop whose body is a fix-up call followed by `after` NOPs (as `peep::finish_loops`
    /// leaves it: the end label before the last instruction).
    // TRLC-LINKS: REQ-TC-222
    fn body(after: usize) -> MFunc {
        let call = MI::Comp(
            Some(Cc::Ge),
            Comp::Fixup(Fixup::Sqrt, Reg::R(0), vec![Reg::R(1)]),
        );
        let mut insts = vec![MI::Do(Reg::R(2), 9), MI::Nop, call];
        insts.extend(std::iter::repeat_n(MI::Nop, after));
        insts.insert(insts.len() - 1, MI::Label(9));
        insts.push(MI::Ret);
        MFunc {
            name: "f".into(),
            insts,
            ..Default::default()
        }
    }

    // TRLC-LINKS: REQ-TC-162, REQ-TC-222
    /// A fix-up call among the last three instructions is an error for every target, among
    /// the last five only for SHARC+ (PRM 4-41).
    #[test]
    fn sharc_plus_call_in_last_five() {
        let on = |cpu: Cpu, after: usize| crate::target::with(cpu, || check(&body(after)));
        assert!(on(Cpu::Adsp2146x, 2).is_err());
        assert!(on(Cpu::Adsp2146x, 3).is_ok());
        let e = on(Cpu::Adsp2156x, 3).unwrap_err();
        assert!(e.contains("last five"), "{e}");
        assert!(on(Cpu::Adsp2156x, 4).is_err());
        assert!(on(Cpu::Adsp2156x, 5).is_ok());
    }

    // TRLC-LINKS: REQ-TC-162
    /// `peep::finish_loops` pads a body ending in a fix-up call and one instruction with two
    /// NOPs for the 2146x (last three) and four for SHARC+ (last five); both then pass.
    #[test]
    fn finish_loops_pads_to_the_target_rule() {
        let call = MI::Comp(
            Some(Cc::Ge),
            Comp::Fixup(Fixup::Sqrt, Reg::R(0), vec![Reg::R(1)]),
        );
        let raw = vec![
            MI::Do(Reg::R(2), 9),
            MI::Nop,
            call,
            MI::Mov(None, Reg::R(3), Reg::R(0)),
            MI::LoopEnd(9),
            MI::Ret,
        ];
        let nops = |cpu: Cpu| {
            crate::target::with(cpu, || {
                let mut f = MFunc {
                    name: "f".into(),
                    insts: raw.clone(),
                    ..Default::default()
                };
                crate::peep::finish_loops(&mut f);
                check(&f).unwrap();
                f.insts.iter().filter(|m| matches!(m, MI::Nop)).count() - 1
            })
        };
        assert_eq!(nops(Cpu::Adsp2146x), 2);
        assert_eq!(nops(Cpu::Adsp2156x), 4);
    }
}
