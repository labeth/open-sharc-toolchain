// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Hardware-loop restrictions (PGR "Restrictions on Ending Loops" 4-55..4-56, "VISA-Related
//! Restrictions on Hardware Loops" 4-54, "Restrictions on Ending Nested Loops" 4-70..4-71,
//! "Loop Abort Restrictions" 4-74), checked over a sequence of decoded instructions.
//!
//! Used by sharc-as on every code section (errors fail the assembly) and by
//! `sharc-objdump --check-loops` on linked executables. The same rule list is shared with the
//! compiler's final verifier.
//!
//! For each `DO end UNTIL term` (types 12, 13) the body is the instructions after the DO up to
//! and including the one at `end`:
//!
//! - L1 a JUMP inside the body that leaves [body start, end] must be a loop abort `JUMP (LA)`;
//!   returns (RTS/RTI without LR) inside a body leave it too. CALL/CJUMP come back and are fine.
//!   Indirect targets cannot be checked: warning.
//! - L2 no JUMP (also `(LA)`), CJUMP, CALL (DB), RTS or RTI as one of the last three
//!   instructions (4-55); a CALL without (DB) there is allowed only with a matching RTS (LR)
//!   (4-74): warning; never in a one-instruction loop.
//! - L3 nested loops must not share an end address and must nest properly (4-70).
//! - L4 an arithmetic outer loop ends at least two instructions after the inner end (4-70); a
//!   JUMP (LA) out of the inner loop must not go to the outer loop's last instruction (4-71).
//! - L5 no IDLE/EMUIDLE in counter loops of 1-3 instructions, as the 4th of a 4-instruction
//!   counter loop, at e-4 of a longer counter loop, or in the last three of an arithmetic loop
//!   (4-56).
//! - L6 counter loops: no CURLCNTR load from memory at e-4; no `IF NOT LCE` right after a write
//!   of CURLCNTR (4-56).
//! - L7 VISA code: the last four instructions (all, for shorter bodies) are 48-bit (4-54).
//! - L8 warnings: writes to PCSTK, LADDR, CURLCNTR and loop/PC stack PUSH/POP inside a body
//!   (4-56, 4-75).
//!
//! SHARC+ (`-mcpu=adsp-2156x`, [`check_cpu`]) keeps L1-L8 and adds the rules of its 11-stage
//! pipeline (SHARC+ Core Programming Reference, "PRM"):
//!
//! - P1 VISA code: the last eleven instructions of a loop (all, for shorter bodies) are 48-bit
//!   (PRM 4-42; replaces L7's four).
//! - P2 RINSEQI (PRM 4-70): no delayed branch (`JUMP`/`CALL (DB)`, `RTS`/`RTI (DB)`, CJUMP)
//!   among the last five instructions of an arithmetic loop; an arithmetic outer loop whose
//!   counter inner loop ends two instructions before it: the inner end is not a branch.
//! - P3 a CALL among the last five instructions: its RTS is treated as RTS (LR) (PRM 4-41;
//!   warning, replaces L2's last-three warning).
//! - P4 `IF NOT LCE` among the last eleven instructions of a counter loop: its value depends on
//!   the loop mode (PRM 4-40; warning).
//! - P3 and P4 are errors in compiler output ([`Rules::strict_tails`], the `.strict_loop_tails`
//!   directive sharc-cc writes into its SHARC+ assembly): the compiler never needs them, and
//!   hand-written code keeps the warnings.
//! - P5 VISA code: no two branches in one 48-bit window (PRM 4-13, branch predictor).
//! - F the F1-active mode `DO .. UNTIL LCE (F)` (PRM 4-31..4-37): legal for a counter loop
//!   whose last eleven instructions (all, for shorter bodies) hold no change of flow (JUMP,
//!   CALL, CJUMP, RTS, RTI), IDLE/EMUIDLE, DO or inner loop end, no `IF NOT LCE` and no change
//!   of the loop resources, and that no branch of the body enters; an explicit `(F)` that
//!   breaks this is an error, and [`f1_loops`] gives the loops the assembler marks itself
//!   ("The assembler identifies loops which are safe to execute in F1-active mode", PRM 4-37).

use sharc_isa::target::Cpu;
use sharc_isa::{Cond, Insn, Kind, MoveReg, Target, Ureg};

/// Where a branch goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dest {
    /// Not a branch.
    None,
    /// An address in the same address space as the instructions.
    Addr(u32),
    /// Known to be outside this code (another section, an external symbol).
    Outside,
    /// Not known statically (indirect, or an absolute constant in an object).
    Unknown,
}

#[derive(Clone, Debug)]
pub struct LInsn {
    pub addr: u32,
    /// Size in address units (1 for ISA, 1-3 parcels for VISA).
    pub size: u32,
    pub insn: Insn,
    /// Branch destination ([`Dest::None`] if not a branch).
    pub dest: Dest,
    /// Loop end of a DO: `Some(Some(addr))`, `Some(None)` if not known statically.
    pub loop_end: Option<Option<u32>>,
    /// A DO with the SHARC+ F1-active mode bit `(F)`.
    pub f1: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    pub addr: u32,
    pub error: bool,
    pub msg: String,
}

// TRLC-LINKS: REQ-TC-033
/// Decoded-instruction view (`dest`/`loop_end` from the instruction itself, absolute).
pub fn from_insn(addr: u32, size: u32, insn: Insn) -> LInsn {
    let dest = match insn.kind {
        Kind::Branch {
            target: Target::Indirect { .. },
            ..
        } => Dest::Unknown,
        Kind::Branch { .. } | Kind::Cjump(_) => insn
            .branch_target(addr)
            .map(Dest::Addr)
            .unwrap_or(Dest::Unknown),
        _ => Dest::None,
    };
    let loop_end = matches!(insn.kind, Kind::Do { .. }).then(|| insn.loop_end(addr));
    LInsn {
        addr,
        size,
        insn,
        dest,
        loop_end,
        f1: false,
    }
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-131
/// [`from_insn`] for an instruction of a target (the SHARC+ loop mode bit).
pub fn from_tinsn(addr: u32, size: u32, t: &sharc_isa::target::TInsn) -> LInsn {
    LInsn {
        f1: t.ext.op == sharc_isa::target::PlusOp::F1Loop,
        ..from_insn(addr, size, t.insn)
    }
}

// TRLC-LINKS: REQ-TC-033
fn writes(i: &Insn, u: Ureg) -> bool {
    let mv =
        i.mv.iter()
            .flatten()
            .any(|m| !m.write && m.reg == MoveReg::Reg(u));
    let k = match i.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => dst == u,
        _ => false,
    };
    mv || k
}

// TRLC-LINKS: REQ-TC-033
fn loads_from_memory(i: &Insn, u: Ureg) -> bool {
    i.mv.iter()
        .flatten()
        .any(|m| !m.write && m.reg == MoveReg::Reg(u))
}

const CURLCNTR: Ureg = Ureg(0x67);
const LADDR: Ureg = Ureg(0x66);
const PCSTK: Ureg = Ureg(0x64);

struct Lp {
    d: usize,
    first: usize,
    k: usize,
    end: u32,
    counter: bool,
    /// The DO is `(F)` (SHARC+).
    f1: bool,
}

/// Errors and warnings in the order they are found (errors first after sorting, see
/// [`Out::finish`]).
#[derive(Default)]
struct Out {
    errs: Vec<Finding>,
    warns: Vec<Finding>,
}

impl Out {
    // TRLC-LINKS: REQ-TC-033
    fn err(&mut self, addr: u32, msg: String) {
        self.errs.push(Finding {
            addr,
            error: true,
            msg,
        })
    }
    // TRLC-LINKS: REQ-TC-033
    fn warn(&mut self, addr: u32, msg: String) {
        self.warns.push(Finding {
            addr,
            error: false,
            msg,
        })
    }
    // TRLC-LINKS: REQ-TC-033
    fn finish(self) -> Vec<Finding> {
        let mut out = self.errs;
        out.extend(self.warns);
        out.sort_by_key(|f| (f.addr, !f.error));
        out
    }
}

// TRLC-LINKS: REQ-TC-033
/// The loop of the DO at index `d`, or `None` (with a finding when it cannot be checked).
fn loop_of(code: &[LInsn], d: usize, o: &mut Out) -> Option<Lp> {
    let di = &code[d];
    let le = di.loop_end?;
    let Kind::Do { count, term, .. } = di.insn.kind else {
        return None;
    };
    let Some(end) = le else {
        o.warn(di.addr, "loop end not known statically: not checked".into());
        return None;
    };
    if end <= di.addr {
        // the FINAL_INIT self-modifying sequence (loader manual listing 5-3) sets the loop
        // end before the DO on purpose
        o.warn(
            di.addr,
            format!("loop end {end:#x} is not after the DO: not checked"),
        );
        return None;
    }
    let Some(k) = code.iter().position(|x| x.addr == end) else {
        o.err(
            di.addr,
            format!("loop end {end:#x} is not the address of an instruction"),
        );
        return None;
    };
    // LCE with or without an LCNTR load is a counter loop (PGR 4-46)
    let counter = term == Cond::LCE || count.is_some();
    Some(Lp {
        d,
        first: d + 1,
        k,
        end,
        counter,
        f1: di.f1,
    })
}

/// One loop body being checked (rules L1, L2, L5-L8; on SHARC+ P1-P4 and F).
struct Body<'a> {
    code: &'a [LInsn],
    lp: &'a Lp,
    visa: bool,
    /// SHARC+ rules.
    plus: bool,
    /// Every loop of the code (inner loop ends for rule F).
    loops: &'a [Lp],
    /// P3 and P4 are errors (compiler output, [`Rules::strict_tails`]).
    strict: bool,
}

impl Body<'_> {
    // TRLC-LINKS: REQ-TC-033
    fn n(&self) -> usize {
        self.lp.k - self.lp.first + 1
    }
    // TRLC-LINKS: REQ-TC-033
    fn do_addr(&self) -> u32 {
        self.code[self.lp.d].addr
    }
    // TRLC-LINKS: REQ-TC-033, REQ-TC-010
    fn check(&self, o: &mut Out) {
        for j in self.lp.first..=self.lp.k {
            self.insn(j, o);
        }
        if self.plus {
            self.f1_mode(o);
        }
    }
    // TRLC-LINKS: REQ-TC-130, REQ-TC-131
    /// Rule F for an explicit `(F)`.
    fn f1_mode(&self, o: &mut Out) {
        if !self.lp.f1 {
            return;
        }
        let why = if self.lp.counter {
            f1_violation(self.code, self.lp, self.loops)
        } else {
            Some((
                self.do_addr(),
                "it is an arithmetic loop (only counter loops have the F1-active mode)".into(),
            ))
        };
        if let Some((at, why)) = why {
            o.err(
                self.do_addr(),
                format!(
                    "DO (F): the loop (end {:#x}) cannot be F1-active: {why} at {at:#x} (PRM 4-37)",
                    self.lp.end
                ),
            );
        }
    }
    // TRLC-LINKS: REQ-TC-033, REQ-TC-130
    fn insn(&self, j: usize, o: &mut Out) {
        let x = &self.code[j];
        let from_end = self.lp.k - j; // 0 = last instruction
        self.l1(x, o);
        if from_end < 3 {
            self.l2(x, o);
        }
        if matches!(x.insn.kind, Kind::Idle | Kind::EmuIdle) {
            self.l5(x, from_end, o);
        }
        self.l6(j, from_end, o);
        if self.visa && x.size != 3 {
            self.visa_end(x, from_end, o);
        }
        if self.plus {
            self.plus_insn(x, from_end, o);
        }
        l8(x, o);
    }
    // TRLC-LINKS: REQ-TC-130
    /// P2-P4 at `from_end` instructions before the end.
    fn plus_insn(&self, x: &LInsn, from_end: usize, o: &mut Out) {
        if (3..5).contains(&from_end) {
            self.p3(x, o);
        }
        if !self.lp.counter && from_end < 5 {
            p2_delayed(x, o);
        }
        self.p4(x, from_end, o);
    }
    // TRLC-LINKS: REQ-TC-130
    /// P4: `IF NOT LCE` among the last eleven instructions of an E2-active counter loop (an
    /// F1-active one is rule F's error).
    fn p4(&self, x: &LInsn, from_end: usize, o: &mut Out) {
        if !self.lp.counter || self.lp.f1 {
            return;
        }
        if from_end < 11 && x.insn.cond == Cond(15) {
            self.tail(
                x.addr,
                "IF NOT LCE among the last eleven instructions of a counter loop: its value depends on the loop mode (PRM 4-40)",
                o,
            );
        }
    }
    // TRLC-LINKS: REQ-TC-130, REQ-TC-163
    /// A P3/P4 finding: an error in compiler output, a warning in hand-written code.
    fn tail(&self, addr: u32, msg: &str, o: &mut Out) {
        if self.strict {
            o.err(addr, format!("{msg} (compiler output)"));
        } else {
            o.warn(addr, msg.into());
        }
    }
    // TRLC-LINKS: REQ-TC-033, REQ-TC-130
    /// L7 / P1: VISA loop ends are 48-bit.
    fn visa_end(&self, x: &LInsn, from_end: usize, o: &mut Out) {
        if self.plus && from_end < 11 {
            o.err(
                x.addr,
                "VISA: the last eleven instructions of a loop must be 48-bit (PRM 4-42)".into(),
            );
        } else if !self.plus && from_end < 4 {
            o.err(
                x.addr,
                "VISA: the last four instructions of a loop must be 48-bit (PGR 4-54)".into(),
            );
        }
    }
    // TRLC-LINKS: REQ-TC-130
    /// P3: a CALL as the 4th or 5th last instruction (the last three are L2).
    fn p3(&self, x: &LInsn, o: &mut Out) {
        if matches!(x.insn.kind, Kind::Branch { call: true, .. }) {
            self.tail(
                x.addr,
                "CALL among the last five instructions of a loop: its RTS is treated as RTS (LR) (PRM 4-41)",
                o,
            );
        }
    }
    // TRLC-LINKS: REQ-TC-033
    /// L1: jumps out of the body need (LA); returns leave it.
    fn l1(&self, x: &LInsn, o: &mut Out) {
        match x.insn.kind {
            Kind::Branch {
                call: false, la, ..
            } => self.l1_jump(x, la, o),
            Kind::Return { lr: false, .. } => o.err(
                x.addr,
                format!(
                    "RTS/RTI inside the loop body (DO at {:#x}) leaves the loop without popping it",
                    self.do_addr()
                ),
            ),
            _ => {}
        }
    }
    // TRLC-LINKS: REQ-TC-033
    fn l1_jump(&self, x: &LInsn, la: bool, o: &mut Out) {
        let start = self.code[self.lp.first].addr;
        let inside = matches!(x.dest, Dest::Addr(t) if (start..=self.lp.end).contains(&t));
        if inside || (la && matches!(x.dest, Dest::Addr(_) | Dest::Outside)) {
            return;
        }
        match x.dest {
            Dest::Addr(t) => o.err(
                x.addr,
                format!(
                    "JUMP to {t:#x} leaves the loop body {start:#x}..{:#x} (DO at {:#x}); use JUMP (LA) to leave a loop (PGR 4-74)",
                    self.lp.end, self.do_addr()
                ),
            ),
            Dest::Outside => o.err(
                x.addr,
                format!("JUMP out of the loop body (DO at {:#x}) without (LA) (PGR 4-74)", self.do_addr()),
            ),
            Dest::Unknown => o.warn(
                x.addr,
                format!("indirect JUMP inside the loop body (DO at {:#x}): target not checked", self.do_addr()),
            ),
            Dest::None => {}
        }
    }
    // TRLC-LINKS: REQ-TC-033, REQ-TC-130
    /// L2: no branch as one of the last three instructions.
    fn l2(&self, x: &LInsn, o: &mut Out) {
        if let Some(b) = last_three_branch(&x.insn, self.n()) {
            o.err(
                x.addr,
                format!(
                    "{b} as one of the last three instructions of a loop (end {:#x}, PGR 4-55)",
                    self.lp.end
                ),
            );
        } else if matches!(x.insn.kind, Kind::Branch { call: true, .. }) && self.plus {
            self.p3(x, o);
        } else if matches!(x.insn.kind, Kind::Branch { call: true, .. }) {
            o.warn(
                x.addr,
                "CALL in the last three instructions of a loop: the subroutine must return with RTS (LR) (PGR 4-74)".into(),
            );
        }
    }
    // TRLC-LINKS: REQ-TC-033
    /// L5: IDLE/EMUIDLE positions.
    fn l5(&self, x: &LInsn, from_end: usize, o: &mut Out) {
        let n = self.n();
        if idle_forbidden(self.lp.counter, n, from_end) {
            let what = if self.lp.counter {
                "counter"
            } else {
                "arithmetic"
            };
            o.err(
                x.addr,
                format!(
                    "IDLE/EMUIDLE at this position of a {what} loop of {n} instructions (PGR 4-56)"
                ),
            );
        }
    }
    // TRLC-LINKS: REQ-TC-033
    /// L6: CURLCNTR loads at e-4 and `IF NOT LCE` right after a CURLCNTR write.
    fn l6(&self, j: usize, from_end: usize, o: &mut Out) {
        let x = &self.code[j];
        if self.lp.counter && self.n() > 4 && from_end == 4 {
            self.l6_load(x, o);
        }
        if j > self.lp.first {
            self.l6_lce(j, o);
        }
    }
    // TRLC-LINKS: REQ-TC-033
    fn l6_load(&self, x: &LInsn, o: &mut Out) {
        if loads_from_memory(&x.insn, CURLCNTR) {
            o.err(
                x.addr,
                "CURLCNTR loaded from memory at e-4 of a counter loop (PGR 4-56)".into(),
            );
        }
    }
    // TRLC-LINKS: REQ-TC-033
    fn l6_lce(&self, j: usize, o: &mut Out) {
        let x = &self.code[j];
        if writes(&self.code[j - 1].insn, CURLCNTR) && x.insn.cond == Cond(15) {
            o.err(
                x.addr,
                "IF NOT LCE right after a write of CURLCNTR (PGR 4-56)".into(),
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-033
/// L5: whether IDLE/EMUIDLE may not be `from_end` instructions before the end of a loop of `n`.
fn idle_forbidden(counter: bool, n: usize, from_end: usize) -> bool {
    if !counter {
        return from_end < 3;
    }
    match n {
        0..=3 => true,
        4 => from_end == 0,
        _ => from_end == 4,
    }
}

// TRLC-LINKS: REQ-TC-033
/// The branch kind of L2 that may not be one of the last three instructions of a loop of `n`.
fn last_three_branch(i: &Insn, n: usize) -> Option<&'static str> {
    match i.kind {
        Kind::Branch { call: false, .. } | Kind::Cjump(_) => Some("JUMP"),
        Kind::Branch {
            call: true,
            db: true,
            ..
        } => Some("CALL (DB)"),
        Kind::Return { .. } => Some("RTS/RTI"),
        Kind::Branch {
            call: true,
            db: false,
            ..
        } if n == 1 => Some("CALL in a one-instruction loop"),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-033
/// L8: loop resources changed inside a body (warning).
fn l8(x: &LInsn, o: &mut Out) {
    let i = &x.insn;
    let stack =
        matches!(i.kind, Kind::Stack(s) if s.push_loop || s.pop_loop || s.push_pc || s.pop_pc);
    let regs = [PCSTK, LADDR, CURLCNTR].iter().any(|&u| writes(i, u));
    if stack || regs {
        o.warn(
            x.addr,
            "loop resources (PC/loop stack, LADDR, CURLCNTR) changed inside a loop (PGR 4-56, 4-75)".into(),
        );
    }
}

// TRLC-LINKS: REQ-TC-033
/// L3, L4: loop `b` against an outer loop `a` (pairs where `b`'s DO is in `a`'s body).
fn nesting(code: &[LInsn], (a, b): (&Lp, &Lp), o: &mut Out) {
    if std::ptr::eq(a, b) || !(a.first..=a.k).contains(&b.d) {
        return;
    }
    if let Some(msg) = nest_error(a, b) {
        o.err(code[b.d].addr, msg);
    }
    if !a.counter {
        la_to_outer_end(code, (a, b), o);
    }
}

// TRLC-LINKS: REQ-TC-130
/// P2 over every pair of loops.
fn rinseqi(code: &[LInsn], loops: &[Lp], o: &mut Out) {
    for a in loops {
        for b in loops {
            rinseqi_inner_end(code, (a, b), o);
        }
    }
}

// TRLC-LINKS: REQ-TC-130
/// P2: inner counter loop `b` ending two instructions before arithmetic outer loop `a`
/// ends at a branch.
fn rinseqi_inner_end(code: &[LInsn], (a, b): (&Lp, &Lp), o: &mut Out) {
    let shape = match (a.counter, b.counter) {
        (false, true) => b.k + 2 == a.k && b.d > a.d,
        _ => false,
    };
    if shape && is_branch(&code[b.k].insn) {
        o.err(
            code[b.k].addr,
            "RINSEQI: the end of a counter loop two instructions before the end of its arithmetic outer loop is a branch (PRM 4-70)".into(),
        );
    }
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// A change of flow: JUMP, CALL, CJUMP, RTS, RTI.
fn is_branch(i: &Insn) -> bool {
    matches!(
        i.kind,
        Kind::Branch { .. } | Kind::Cjump(_) | Kind::Return { .. }
    )
}

// TRLC-LINKS: REQ-TC-130
/// P2: a delayed branch among the last five instructions of an arithmetic loop.
fn p2_delayed(x: &LInsn, o: &mut Out) {
    let delayed = match x.insn.kind {
        Kind::Branch { db, .. } | Kind::Return { db, .. } => db,
        Kind::Cjump(_) => true,
        _ => false,
    };
    if delayed {
        o.err(
            x.addr,
            "RINSEQI: a delayed branch among the last five instructions of an arithmetic loop (PRM 4-70)".into(),
        );
    }
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// Rule F: why loop `lp` cannot run F1-active (the address and the reason), or `None`.
fn f1_violation(code: &[LInsn], lp: &Lp, loops: &[Lp]) -> Option<(u32, String)> {
    let w0 = lp.k.saturating_sub(10).max(lp.first);
    f1_window_breaker(&code[w0..=lp.k])
        .or_else(|| branch_into(&code[lp.first..=lp.k], code[w0].addr..=lp.end))
        .or_else(|| inner_end_in(lp, loops, w0))
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// Rule F: the first instruction of the window that keeps the loop E2-active.
fn f1_window_breaker(window: &[LInsn]) -> Option<(u32, String)> {
    window
        .iter()
        .find_map(|x| f1_breaker(&x.insn).map(|why| (x.addr, why.to_string())))
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// Rule F: a branch of `body` into the address range `window`.
fn branch_into(body: &[LInsn], window: std::ops::RangeInclusive<u32>) -> Option<(u32, String)> {
    body.iter()
        .find(|x| matches!(x.dest, Dest::Addr(t) if window.contains(&t)))
        .map(|x| {
            (
                x.addr,
                "a branch into its last eleven instructions".to_string(),
            )
        })
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// Rule F: an inner loop of `lp` ending at instruction index `w0` or later.
fn inner_end_in(lp: &Lp, loops: &[Lp], w0: usize) -> Option<(u32, String)> {
    loops
        .iter()
        .find(|i| (lp.d + 1..=lp.k).contains(&i.d) && (w0..=lp.k).contains(&i.k))
        .map(|i| {
            (
                i.end,
                "an inner loop ends in its last eleven instructions".to_string(),
            )
        })
}

// TRLC-LINKS: REQ-TC-130, REQ-TC-131
/// Rule F: what keeps an instruction out of the last eleven of an F1-active loop.
fn f1_breaker(i: &Insn) -> Option<&'static str> {
    let stack =
        matches!(i.kind, Kind::Stack(s) if s.push_loop || s.pop_loop || s.push_pc || s.pop_pc);
    let regs = [PCSTK, LADDR, CURLCNTR].iter().any(|&u| writes(i, u));
    if is_branch(i) {
        Some("a change of flow in its last eleven instructions")
    } else if matches!(i.kind, Kind::Idle | Kind::EmuIdle) {
        Some("IDLE in its last eleven instructions")
    } else if matches!(i.kind, Kind::Do { .. }) {
        Some("a DO in its last eleven instructions")
    } else if i.cond == Cond(15) {
        Some("IF NOT LCE in its last eleven instructions")
    } else if stack || regs {
        Some("a change of the loop resources in its last eleven instructions")
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-131
/// Rule F: the indices of the DOs of counter loops without `(F)` that may run F1-active, for
/// the assembler to mark. The loops must have a known end after the DO.
pub fn f1_loops(code: &[LInsn]) -> Vec<usize> {
    let mut quiet = Out::default();
    let loops: Vec<Lp> = (0..code.len())
        .filter_map(|d| loop_of(code, d, &mut quiet))
        .collect();
    loops
        .iter()
        .filter(|lp| lp.counter && !lp.f1 && f1_violation(code, lp, &loops).is_none())
        .map(|lp| lp.d)
        .collect()
}

// TRLC-LINKS: REQ-TC-130
/// P5: two branches in one 48-bit window of VISA code (PRM 4-13).
fn visa_branch_pairs(code: &[LInsn], o: &mut Out) {
    let branches: Vec<&LInsn> = code.iter().filter(|x| is_branch(&x.insn)).collect();
    for w in branches.windows(2) {
        let (a, b) = (w[0], w[1]);
        if b.addr <= a.addr + a.size + 1 {
            o.err(
                b.addr,
                "VISA: two branches in one 48-bit window (PRM 4-13, branch predictor)".into(),
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-033
/// L3, L4: the error of inner loop `b` in outer loop `a`, if any.
fn nest_error(a: &Lp, b: &Lp) -> Option<String> {
    if b.end == a.end {
        Some(format!(
            "nested loops share the end address {:#x} (PGR 4-70)",
            a.end
        ))
    } else if b.k > a.k {
        Some(format!(
            "loop ending at {:#x} is not nested inside the loop ending at {:#x}",
            b.end, a.end
        ))
    } else if !a.counter && a.k < b.k + 2 {
        Some(format!("arithmetic outer loop must end at least two instructions after the inner end {:#x} (PGR 4-70)", b.end))
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-033
/// L4: a JUMP (LA) out of inner loop `b` must not go to the last instruction of `a`.
fn la_to_outer_end(code: &[LInsn], (a, b): (&Lp, &Lp), o: &mut Out) {
    for x in &code[b.first..=b.k] {
        let la = matches!(
            x.insn.kind,
            Kind::Branch {
                call: false,
                la: true,
                ..
            }
        );
        if la && x.dest == Dest::Addr(a.end) {
            o.err(
                x.addr,
                "JUMP (LA) to the last instruction of an arithmetic outer loop (PGR 4-71)".into(),
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-010
/// Check every hardware loop in `code` (instructions in address order) for the ADSP-2146x.
/// `visa`: the code is VISA (short-word) code, where rule L7 applies.
pub fn check(code: &[LInsn], visa: bool) -> Vec<Finding> {
    check_cpu(code, visa, Cpu::Adsp2146x)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-033, REQ-TC-130
/// [`check`] for the processor `cpu`: on SHARC+ also rules P1-P5 and F.
pub fn check_cpu(code: &[LInsn], visa: bool, cpu: Cpu) -> Vec<Finding> {
    check_rules(
        code,
        Rules {
            visa,
            cpu,
            strict_tails: false,
        },
    )
}

/// Which rule set [`check_rules`] applies.
#[derive(Clone, Copy, Debug)]
pub struct Rules {
    /// The code is VISA (short-word) code (rules L7, P1, P5).
    pub visa: bool,
    /// The target processor (SHARC+: rules P1-P5 and F).
    pub cpu: Cpu,
    /// The code is compiler output: the SHARC+ loop-tail warnings P3 and P4 are errors.
    pub strict_tails: bool,
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-033, REQ-TC-130, REQ-TC-163
/// [`check_cpu`] with the rule set `r`.
pub fn check_rules(code: &[LInsn], r: Rules) -> Vec<Finding> {
    let Rules { visa, cpu, .. } = r;
    let plus = cpu.core() == sharc_isa::target::Core::SharcPlus;
    let mut o = Out::default();
    let loops: Vec<Lp> = (0..code.len())
        .filter_map(|d| loop_of(code, d, &mut o))
        .collect();
    for lp in &loops {
        Body {
            code,
            lp,
            visa,
            plus,
            loops: &loops,
            strict: r.strict_tails,
        }
        .check(&mut o);
    }
    for a in &loops {
        for b in &loops {
            nesting(code, (a, b), &mut o);
        }
    }
    if plus {
        rinseqi(code, &loops, &mut o);
    }
    if plus && visa {
        visa_branch_pairs(code, &mut o);
    }
    o.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{Env, Val};
    use crate::lex::tokenize;
    use crate::parse::{assemble, Ctx};

    struct NoSyms;
    impl Env for NoSyms {
        fn lookup(&self, _: &str) -> Option<Val> {
            None
        }
    }

    /// Assemble constant-only lines at addresses 0.. and check.
    fn run(lines: &[&str]) -> Vec<Finding> {
        let code: Vec<LInsn> = lines
            .iter()
            .enumerate()
            .map(|(k, l)| {
                let cx = Ctx::isa(&NoSyms, (0, k as i64), false);
                let a = assemble(&tokenize(l).unwrap(), &cx).unwrap_or_else(|e| panic!("{l}: {e}"));
                from_insn(k as u32, 1, a.insn)
            })
            .collect();
        check(&code, false)
    }
    /// [`run`] for SHARC+ (its syntax, the `(F)` bit and rules P1-P4, F).
    fn plus_code(lines: &[&str]) -> Vec<LInsn> {
        lines
            .iter()
            .enumerate()
            .map(|(k, l)| {
                let mut cx = Ctx::isa(&NoSyms, (0, k as i64), false);
                cx.cpu = Cpu::Adsp2156x;
                let a = assemble(&tokenize(l).unwrap(), &cx).unwrap_or_else(|e| panic!("{l}: {e}"));
                LInsn {
                    f1: a.ext.op == sharc_isa::target::PlusOp::F1Loop,
                    ..from_insn(k as u32, 1, a.insn)
                }
            })
            .collect()
    }
    fn run_plus(lines: &[&str]) -> Vec<Finding> {
        check_cpu(&plus_code(lines), false, Cpu::Adsp2156x)
    }
    fn warnings(f: &[Finding]) -> Vec<String> {
        f.iter()
            .filter(|x| !x.error)
            .map(|x| format!("{}: {}", x.addr, x.msg))
            .collect()
    }
    /// A counter loop of `n` body instructions `R0 = R0 + 1` with `at` (index from the body
    /// start) replaced by `what`, then one instruction after the loop.
    fn body(n: usize, at: &[(usize, &'static str)], do_text: &str) -> Vec<String> {
        let mut v = vec![format!("{do_text} DO (PC, {n}) UNTIL LCE")];
        for k in 0..n {
            let x = at.iter().find(|e| e.0 == k).map_or("R0 = R0 + 1", |e| e.1);
            v.push(x.to_string());
        }
        v.push("NOP".into());
        v
    }
    fn refs(v: &[String]) -> Vec<&str> {
        v.iter().map(String::as_str).collect()
    }

    fn errors(f: &[Finding]) -> Vec<String> {
        f.iter()
            .filter(|x| x.error)
            .map(|x| format!("{}: {}", x.addr, x.msg))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-033
    #[test]
    fn jump_out_of_loop() {
        // the sharc-cc bug: a branch from the body to the label after the loop end
        let f = run(&[
            "LCNTR = 4, DO (PC, 4) UNTIL LCE",
            "R0 = R0 + 1",
            "IF EQ JUMP (PC, 4)",
            "R1 = R1 + 1",
            "R2 = R2 + 1",
            "NOP",
            "NOP",
        ]);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.starts_with("2: JUMP to 0x6 leaves")),
            "{f:?}"
        );
        // the same with (LA) is a loop abort
        let f = run(&[
            "LCNTR = 4, DO (PC, 5) UNTIL LCE",
            "R0 = R0 + 1",
            "IF EQ JUMP (PC, 5) (LA)",
            "R1 = R1 + 1",
            "R2 = R2 + 1",
            "R3 = R3 + 1",
            "NOP",
        ]);
        assert!(errors(&f).is_empty(), "{f:?}");
        // jumps inside the body are fine
        let f = run(&[
            "LCNTR = 4, DO (PC, 5) UNTIL LCE",
            "IF EQ JUMP (PC, 2)",
            "R1 = R1 + 1",
            "R2 = R2 + 1",
            "R3 = R3 + 1",
            "R4 = R4 + 1",
            "NOP",
        ]);
        assert!(errors(&f).is_empty(), "{f:?}");
    }

    // TRLC-LINKS: REQ-TC-033
    #[test]
    fn end_of_loop_branches() {
        let f = run(&[
            "LCNTR = 4, DO (PC, 4) UNTIL LCE",
            "R0 = R0 + 1",
            "R0 = R0 + 1",
            "JUMP (PC, 1)",
            "R1 = R1 + 1",
        ]);
        assert!(errors(&f).iter().any(|e| e.contains("last three")), "{f:?}");
        let f = run(&[
            "LCNTR = 4, DO (PC, 4) UNTIL LCE",
            "R0 = R0 + 1",
            "CALL 0x100",
            "R2 = R2 + 1",
            "R1 = R1 + 1",
        ]);
        assert!(
            errors(&f).is_empty() && f.iter().any(|x| x.msg.contains("RTS (LR)")),
            "{f:?}"
        );
        let f = run(&["LCNTR = 4, DO (PC, 1) UNTIL LCE", "CALL 0x100"]);
        assert!(
            errors(&f).iter().any(|e| e.contains("one-instruction")),
            "{f:?}"
        );
    }

    // TRLC-LINKS: REQ-TC-033
    #[test]
    fn nesting_and_idle() {
        let f = run(&[
            "LCNTR = 4, DO (PC, 3) UNTIL LCE",
            "LCNTR = 2, DO (PC, 2) UNTIL LCE",
            "R0 = R0 + 1",
            "R1 = R1 + 1",
        ]);
        assert!(
            errors(&f).iter().any(|e| e.contains("share the end")),
            "{f:?}"
        );
        let f = run(&[
            "DO (PC, 4) UNTIL EQ",
            "LCNTR = 2, DO (PC, 2) UNTIL LCE",
            "R0 = R0 + 1",
            "R1 = R1 + 1",
            "R2 = R2 - 1",
        ]);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.contains("two instructions after")),
            "{f:?}"
        );
        let f = run(&["LCNTR = 4, DO (PC, 2) UNTIL LCE", "IDLE", "R1 = R1 + 1"]);
        assert!(errors(&f).iter().any(|e| e.contains("IDLE")), "{f:?}");
        let f = run(&[
            "LCNTR = 4, DO (PC, 6) UNTIL LCE",
            "NOP",
            "IDLE",
            "NOP",
            "NOP",
            "NOP",
            "NOP",
        ]);
        assert!(errors(&f).iter().any(|e| e.starts_with("2: IDLE")), "{f:?}");
        let f = run(&[
            "LCNTR = 4, DO (PC, 6) UNTIL LCE",
            "IDLE",
            "NOP",
            "NOP",
            "NOP",
            "NOP",
            "NOP",
        ]);
        assert!(errors(&f).is_empty(), "{f:?}");
    }

    // TRLC-LINKS: REQ-TC-033
    #[test]
    fn curlcntr_rules() {
        let f = run(&[
            "LCNTR = 4, DO (PC, 6) UNTIL LCE",
            "NOP",
            "CURLCNTR = DM(I0, M0)",
            "NOP",
            "NOP",
            "NOP",
            "NOP",
        ]);
        assert!(errors(&f).iter().any(|e| e.contains("e-4")), "{f:?}");
        let f = run(&[
            "LCNTR = 4, DO (PC, 6) UNTIL LCE",
            "CURLCNTR = R0",
            "IF NOT LCE R1 = R1 + 1",
            "NOP",
            "NOP",
            "NOP",
            "NOP",
        ]);
        assert!(errors(&f).iter().any(|e| e.contains("NOT LCE")), "{f:?}");
    }

    // TRLC-LINKS: REQ-TC-130
    /// P1: VISA loop ends are 48-bit over the last eleven instructions on SHARC+, four on the
    /// 2146x.
    #[test]
    fn plus_visa_last_eleven() {
        // DO at 0 (3 parcels), 12 body instructions of 3 parcels, one 16-bit at from_end 7
        let mut code = vec![from_insn(
            0,
            3,
            plus_code(&["LCNTR = 4, DO (PC, 1) UNTIL LCE"])[0].insn,
        )];
        let nop = plus_code(&["R0 = R0 + 1"])[0].insn;
        let mut addr = 3;
        for k in 0..12 {
            let size = if k == 4 { 1 } else { 3 };
            code.push(from_insn(addr, size, nop));
            addr += size;
        }
        let end = code.last().unwrap().addr;
        code[0].loop_end = Some(Some(end));
        let short = code[5].addr;
        let plus = errors(&check_cpu(&code, true, Cpu::Adsp2156x));
        assert!(
            plus.iter()
                .any(|e| e.starts_with(&format!("{short}: VISA: the last eleven"))),
            "{plus:?}"
        );
        assert!(errors(&check(&code, true)).is_empty());
    }

    // TRLC-LINKS: REQ-TC-130
    /// P2: RINSEQI rules of arithmetic loops.
    #[test]
    fn plus_rinseqi() {
        // CALL (DB) as the fifth last instruction of an arithmetic loop
        let lines = [
            "DO (PC, 6) UNTIL EQ",
            "NOP",
            "CALL (PC, 0x40) (DB)",
            "NOP",
            "NOP",
            "NOP",
            "R0 = R0 - 1",
            "NOP",
        ];
        let f = run_plus(&lines);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.starts_with("2: RINSEQI: a delayed")),
            "{f:?}"
        );
        assert!(errors(&run(&lines)).is_empty());
        // the same in a counter loop is fine
        let mut c = lines;
        c[0] = "LCNTR = 4, DO (PC, 6) UNTIL LCE";
        assert!(errors(&run_plus(&c)).is_empty(), "{:?}", run_plus(&c));
        // arithmetic outer loop, counter inner loop ending two before it with a branch
        let lines = [
            "DO (PC, 6) UNTIL EQ",
            "LCNTR = 4, DO (PC, 3) UNTIL LCE",
            "NOP",
            "NOP",
            "JUMP (PC, 1)",
            "NOP",
            "R0 = R0 - 1",
            "NOP",
        ];
        let f = run_plus(&lines);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.starts_with("4: RINSEQI: the end")),
            "{f:?}"
        );
        assert!(!errors(&run(&lines)).iter().any(|e| e.contains("RINSEQI")));
    }

    // TRLC-LINKS: REQ-TC-130
    /// P3, P4: a CALL among the last five, `IF NOT LCE` among the last eleven (warnings).
    #[test]
    fn plus_call_and_not_lce() {
        let v = body(8, &[(3, "CALL (PC, 0x40)")], "LCNTR = 4,");
        let f = run_plus(&refs(&v));
        assert!(errors(&f).is_empty(), "{f:?}");
        assert!(
            warnings(&f)
                .iter()
                .any(|w| w.starts_with("4: CALL among the last five")),
            "{f:?}"
        );
        assert!(run(&refs(&v)).is_empty());
        let v = body(12, &[(5, "IF NOT LCE R1 = R1 + 1")], "LCNTR = 4,");
        let f = run_plus(&refs(&v));
        assert!(
            warnings(&f).iter().any(|w| w.starts_with("6: IF NOT LCE")),
            "{f:?}"
        );
        assert!(run(&refs(&v)).is_empty());
        // before the last eleven: no warning
        let v = body(12, &[(0, "IF NOT LCE R1 = R1 + 1")], "LCNTR = 4,");
        assert!(run_plus(&refs(&v)).is_empty());
    }

    // TRLC-LINKS: REQ-TC-163
    /// P3, P4 in compiler output ([`Rules::strict_tails`]): errors, not warnings; the
    /// ADSP-2146x rules are unchanged.
    #[test]
    fn plus_strict_tails_are_errors() {
        let strict = |v: &[String], cpu| {
            let code = plus_code(&refs(v));
            check_rules(
                &code,
                Rules {
                    visa: false,
                    cpu,
                    strict_tails: true,
                },
            )
        };
        let v = body(8, &[(3, "CALL (PC, 0x40)")], "LCNTR = 4,");
        let f = strict(&v, Cpu::Adsp2156x);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.starts_with("4: CALL among the last five")),
            "{f:?}"
        );
        assert!(strict(&v, Cpu::Adsp2146x).is_empty());
        let v = body(12, &[(5, "IF NOT LCE R1 = R1 + 1")], "LCNTR = 4,");
        let f = strict(&v, Cpu::Adsp2156x);
        assert!(
            errors(&f).iter().any(|e| e.starts_with("6: IF NOT LCE")),
            "{f:?}"
        );
        // a CALL before the last five stays legal
        let v = body(8, &[(2, "CALL (PC, 0x40)")], "LCNTR = 4,");
        assert!(errors(&strict(&v, Cpu::Adsp2156x)).is_empty());
    }

    // TRLC-LINKS: REQ-TC-130
    /// P5: two VISA branches in one 48-bit window.
    #[test]
    fn plus_visa_branch_window() {
        let j = plus_code(&["JUMP (PC, 0x10)"])[0].insn;
        let r = plus_code(&["RTS"])[0].insn;
        let nop = plus_code(&["NOP"])[0].insn;
        let code = vec![from_insn(0, 3, j), from_insn(3, 1, nop), from_insn(4, 1, r)];
        let f = check_cpu(&code, true, Cpu::Adsp2156x);
        assert!(
            errors(&f)
                .iter()
                .any(|e| e.starts_with("4: VISA: two branches")),
            "{f:?}"
        );
        assert!(check(&code, true).is_empty());
        let code = vec![from_insn(0, 3, j), from_insn(3, 3, nop), from_insn(6, 1, r)];
        assert!(check_cpu(&code, true, Cpu::Adsp2156x).is_empty());
    }

    // TRLC-LINKS: REQ-TC-130, REQ-TC-131
    /// Rule F: which counter loops may run F1-active; an explicit (F) that breaks it is an error.
    #[test]
    fn plus_f1_rule() {
        let index = |v: &[String]| f1_loops(&plus_code(&refs(v)));
        // legal: straight-line bodies, short or long
        assert_eq!(index(&body(1, &[], "LCNTR = 40,")), vec![0]);
        assert_eq!(index(&body(20, &[], "LCNTR = 40,")), vec![0]);
        // a change of flow, IDLE, NOT LCE or a loop-resource write in the last eleven
        let breakers: [(&str, &str); 6] = [
            ("IF EQ JUMP (PC, 1)", "change of flow"),
            ("CALL (PC, 0x40)", "change of flow"),
            ("IDLE", "IDLE"),
            ("IF NOT LCE R1 = R1 + 1", "NOT LCE"),
            ("CURLCNTR = R0", "loop resources"),
            ("PUSH LOOP", "loop resources"),
        ];
        for (x, why) in breakers {
            let v = body(16, &[(8, x)], "LCNTR = 40,");
            assert!(index(&v).is_empty(), "{x}");
            // fine before the last eleven (IDLE stays out of e-4, rule L5)
            let v = body(16, &[(2, x)], "LCNTR = 40,");
            if !x.contains("JUMP") {
                assert_eq!(index(&v), vec![0], "{x}");
            }
            // explicit (F): an error naming the reason
            let v = body(16, &[(8, x)], "LCNTR = 40,");
            let mut v = v;
            v[0] += " (F)";
            let f = run_plus(&refs(&v));
            assert!(
                errors(&f)
                    .iter()
                    .any(|e| e.starts_with("0: DO (F)") && e.contains(why)),
                "{x}: {f:?}"
            );
        }
        // a branch early in the body into the last eleven
        let v = body(16, &[(1, "IF EQ JUMP (PC, 10)")], "LCNTR = 40,");
        assert!(index(&v).is_empty());
        // a branch early in the body that stays before the last eleven
        let v = body(16, &[(1, "IF EQ JUMP (PC, 2)")], "LCNTR = 40,");
        assert_eq!(index(&v), vec![0]);
        // an inner loop ending in the outer loop's last eleven: the inner one only
        let mut v = body(16, &[(2, "LCNTR = 3, DO (PC, 3) UNTIL LCE")], "LCNTR = 40,");
        assert_eq!(index(&v), vec![3]);
        v[0] += " (F)";
        assert!(errors(&run_plus(&refs(&v)))
            .iter()
            .any(|e| e.contains("inner loop ends")));
        // arithmetic loops have no F1 mode
        let v = ["DO (PC, 2) UNTIL EQ (F)", "R0 = R0 - 1", "NOP", "NOP"];
        assert!(errors(&run_plus(&v))
            .iter()
            .any(|e| e.contains("arithmetic")));
        assert!(f1_loops(&plus_code(&["DO (PC, 2) UNTIL EQ", "R0 = R0 - 1", "NOP"])).is_empty());
        // a legal explicit (F)
        let mut v = body(4, &[], "LCNTR = 40,");
        v[0] += " (F)";
        assert!(run_plus(&refs(&v)).is_empty());
        assert!(f1_loops(&plus_code(&refs(&v))).is_empty(), "already marked");
    }
}
