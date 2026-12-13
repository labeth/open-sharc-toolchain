// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Register and operand combinations the PGR does not allow, checked on every assembled
//! code section (docs/assembler.md, "Instruction restrictions"). These are encoding-level
//! rules, so they apply even when the hardware-loop check is switched off.
//!
//! - R1 (same-DAG transfer): "the Ureg may not be from the same DAG (that is, DAG1 or DAG2) as
//!   Ia/Mb or Ic/Md" (PGR 9-13, type 3; 9-56, type 15), "transfers to the same DAG registers
//!   are not allowed and the assembler returns an error" (6-15, `DM(M2,I1) = I0`).
//!   - A store of a DAG register (I, M, L, B) through an index register of its own DAG is an
//!     error.
//!   - A load whose destination is the post-modified index register itself is an error (the
//!     load and the update both write it).
//!   - Any other same-DAG load is a warning. The vendor's own compiled code has such loads
//!     (`I6 = DM(0, I6)` in every C epilogue) but no such stores; with `strict_dag` set they
//!     are errors.

//! - R2 (parser): a 32-bit data or address field holds -2^31 .. 2^32-1 (PGR 2-11).
//! - R3: CALL takes no (LA) or (CI); JUMP not both (PGR 9-32, 9-35 syntax lists).
//! - R4: the two instructions after a delayed branch (`(DB)`, CJUMP) contain no branch,
//!   return or CJUMP (except one under the complementary condition), no PC-stack push or
//!   pop and no write to PCSTK/PCSTKP (PGR 4-23..4-25); IDLE there is a warning.
//! - R5: a type 20 instruction does not combine a push with a pop (PGR 9-70).
//! - R6: ELSE needs an IF condition (PGR 9-37, 9-40, 9-45).
//! - R7 (parser): MR registers are not universal registers (PGR 10-30).
//! - R8: PC, FADDR and DADDR are read-only (PGR 2-3) (error); EMUCLK/EMUCLK2 are read-only
//!   outside emulation space (A-31) (warning).
//! - R9: BITEXT/BITDEP immediate lengths above 32 (PGR 11-91).
//! - R10: JUMP (LA) leaves exactly one loop: more than one level is an error ("cannot be
//!   used to jump more than one level of loop nesting", 4-71); with no enclosing loop, or a
//!   target inside the innermost body, a warning (9-32, 9-36).
//! - R11: no program-memory data access right after a cache enable or disable (MODE2 CADIS,
//!   PGR 4-89; EXTCADIS or a whole MODE2 write: warning).
//! - R12: a FLAGS bit operation does not set a pin's output select and its value together
//!   (PGR 4-90, A-13).

use crate::loops::Dest;
use crate::loops::{Finding, LInsn};
use sharc_isa::compute::{ShiftImm, ShiftOp};
use sharc_isa::insn::BitOp;
use sharc_isa::{Addr, Insn, Kind, MoveReg, Op, Ureg};

const MODE2: Ureg = Ureg(0x74);
const FLAGS: Ureg = Ureg(0x75);
const CADIS: u32 = 1 << 4;
const EXTCADIS: u32 = 1 << 6;

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R11: whether an instruction changes the cache mode (Some(true): CADIS by a bit
/// operation, certain; Some(false): EXTCADIS or a whole-register MODE2 write).
fn cache_change(i: &Insn) -> Option<bool> {
    match i.kind {
        Kind::Bit { op, sreg, data } if sreg == MODE2 && op != BitOp::Tst => {
            if data & CADIS != 0 {
                Some(true)
            } else if data & EXTCADIS != 0 {
                Some(false)
            } else {
                None
            }
        }
        _ if written(i).contains(&MODE2) => Some(false),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-033
/// R10: the DO loops (start, end) of a section whose end is known.
fn loops_of(code: &[LInsn]) -> Vec<(u32, u32)> {
    code.iter()
        .filter_map(|x| match x.loop_end {
            Some(Some(e)) if e > x.addr => Some((x.addr, e)),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// MR register names (PGR 10-30: not universal registers).
pub fn is_mr_name(n: &str) -> bool {
    matches!(
        n.to_ascii_uppercase().as_str(),
        "MRF" | "MRB" | "MR0F" | "MR1F" | "MR2F" | "MR0B" | "MR1B" | "MR2B"
    )
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Registers an instruction writes through moves, transfers and immediate loads.
fn written(i: &Insn) -> Vec<Ureg> {
    let mut w: Vec<Ureg> =
        i.mv.iter()
            .flatten()
            .filter(|m| !m.write)
            .filter_map(|m| match m.reg {
                MoveReg::Reg(u) => Some(u),
                MoveReg::Imm(_) => None,
            })
            .collect();
    match i.kind {
        Kind::UregMove { dst, .. } | Kind::LoadImm { dst, .. } => w.push(dst),
        _ => {}
    }
    w
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// A delayed control transfer (its next two instructions execute first).
fn delayed(i: &Insn) -> bool {
    matches!(
        i.kind,
        Kind::Branch { db: true, .. } | Kind::Return { db: true, .. } | Kind::Cjump(_)
    )
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
fn transfers(i: &Insn) -> bool {
    matches!(
        i.kind,
        Kind::Branch { .. } | Kind::Return { .. } | Kind::Cjump(_)
    )
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R3: CALL modifiers.
fn r3(i: &Insn) -> Option<(bool, String)> {
    match i.kind {
        Kind::Branch {
            call: true, la, ci, ..
        } if la || ci => Some((
            true,
            "CALL takes no (LA) or (CI) modifier (R3; PGR 9-32, 9-35)".to_string(),
        )),
        Kind::Branch {
            la: true, ci: true, ..
        } => Some((
            true,
            "(LA) and (CI) cannot be combined (R3; PGR 9-32)".to_string(),
        )),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R5: a push with a pop.
fn r5(i: &Insn) -> Option<(bool, String)> {
    let Kind::Stack(s) = i.kind else { return None };
    let push = s.push_loop || s.push_sts || s.push_pc;
    let pop = s.pop_loop || s.pop_sts || s.pop_pc;
    (push && pop).then(|| {
        (
            true,
            "a push may not be combined with a pop (R5; PGR 9-70)".to_string(),
        )
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R6: ELSE without IF.
fn r6(i: &Insn) -> Option<(bool, String)> {
    let els = matches!(
        i.kind,
        Kind::Branch { els: true, .. } | Kind::Return { els: true, .. }
    );
    (els && i.cond.is_true()).then(|| {
        (
            true,
            "ELSE needs an IF condition; without one the ELSE part never runs (R6; PGR 9-37, 9-40, 9-45)"
                .to_string(),
        )
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R8: writes of read-only registers.
fn r8(i: &Insn) -> Vec<(bool, String)> {
    let mut out = Vec::new();
    for u in written(i) {
        match u.0 {
            0x60 | 0x61 | 0x63 => {
                out.push((true, format!("{u} is read-only (R8; PGR 2-3)")));
            }
            0x69 | 0x6A => out.push((
                false,
                format!("{u} is read-only outside emulation space (R8; PGR A-31)"),
            )),
            _ => {}
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R9: BITEXT/BITDEP lengths.
fn r9(i: &Insn) -> Option<(bool, String)> {
    let Op::ShiftImm(ShiftImm::Op { op, data12, .. }) = i.op else {
        return None;
    };
    let bitlen = matches!(op, ShiftOp::Bitext | ShiftOp::BitextNu | ShiftOp::Bitdep);
    (bitlen && data12 > 32).then(|| {
        (
            true,
            format!("a bit length of {data12} is more than 32 (R9; PGR 11-91)"),
        )
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R3-R9 on one instruction: (error, message) pairs.
fn single(i: &Insn) -> Vec<(bool, String)> {
    let mut out: Vec<(bool, String)> = r3(i).into_iter().collect();
    out.extend(r5(i));
    out.extend(r6(i));
    out.extend(r8(i));
    out.extend(r9(i));
    out
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The DAG (0 or 1) of an I, M, L or B register.
pub fn ureg_dag(u: Ureg) -> Option<u8> {
    matches!(u.0 >> 4, 1..=4).then_some((u.0 & 15) / 8)
}

/// A same-DAG transfer of one data move.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SameDag {
    pub reg: Ureg,
    pub ireg: u8,
    pub store: bool,
    /// A load into the index register that the access post-modifies.
    pub into_updated: bool,
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The same-DAG transfers of one instruction (rule R1).
pub fn same_dag_moves(i: &Insn) -> Vec<SameDag> {
    i.mv.iter()
        .flatten()
        .filter_map(|m| match (m.reg, m.addr.ireg()) {
            (MoveReg::Reg(u), Some(ia)) if ureg_dag(u) == Some(ia / 8) => Some(SameDag {
                reg: u,
                ireg: ia,
                store: m.write,
                into_updated: !m.write
                    && u == Ureg(0x10 | ia)
                    && matches!(m.addr, Addr::Post { .. } | Addr::PostImm { .. }),
            }),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// True if this transfer is an error (`strict`: same-DAG loads too).
pub fn same_dag_is_error(t: &SameDag, strict: bool) -> bool {
    t.store || t.into_updated || strict
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// True if a finding's message is rule R1's (for tools that make it strict afterwards).
pub fn is_r1(msg: &str) -> bool {
    msg.contains("(R1;")
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-011
/// R10: the finding of a JUMP (LA) to `t` at `x` within the loops `lp`.
fn r10(x: &LInsn, lp: &[(u32, u32)]) -> Option<Finding> {
    let (
        Kind::Branch {
            call: false,
            la: true,
            ..
        },
        Dest::Addr(t),
    ) = (x.insn.kind, x.dest)
    else {
        return None;
    };
    let inside = |a: u32, &(d, e): &(u32, u32)| d < a && a <= e;
    let around: Vec<(u32, u32)> = lp.iter().copied().filter(|l| inside(x.addr, l)).collect();
    let left = around.iter().filter(|l| !inside(t, l)).count();
    let (error, what) = la_levels(around.len(), left);
    Some(Finding {
        addr: x.addr,
        error,
        msg: format!("{} (R10; PGR 4-71, 9-32, 9-36)", what?),
    })
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-011
/// R10: (error, what) of a JUMP (LA) inside `around` loops that leaves `left` of them.
fn la_levels(around: usize, left: usize) -> (bool, Option<String>) {
    match (around, left) {
        (0, _) => (false, Some("JUMP (LA) outside a loop".to_string())),
        (_, 0) => (
            false,
            Some("JUMP (LA) to a target inside its own loop".to_string()),
        ),
        (_, 1) => (false, None),
        (_, n) => (true, Some(format!("JUMP (LA) leaves {n} loop levels"))),
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R11: no PM data access right after a cache-mode change at `k`.
fn r11(code: &[LInsn], k: usize) -> Option<Finding> {
    let certain = cache_change(&code[k].insn)?;
    let y = code.get(k + 1)?;
    y.insn.mv.iter().flatten().any(|m| m.pm).then(|| Finding {
        addr: y.addr,
        error: certain,
        msg:
            "a program-memory data access directly after a cache enable or disable (R11; PGR 4-89)"
                .to_string(),
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R12: FLAGS output select and value in one bit operation.
fn r12(x: &LInsn) -> Option<Finding> {
    let Kind::Bit { op, sreg, data } = x.insn.kind else {
        return None;
    };
    let both = data & (data >> 1) & 0x5555_5555 != 0;
    (sreg == FLAGS && op != BitOp::Tst && both).then(|| Finding {
        addr: x.addr,
        error: true,
        msg: "a FLAGS bit operation changes a pin's output select and its value together; use two instructions (R12; PGR 4-90, A-13)".to_string(),
    })
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Whether condition `b` is the complement of `a` (neither TRUE nor a LCE test).
fn complementary(a: sharc_isa::Cond, b: sharc_isa::Cond) -> bool {
    if a.is_true() || b.is_true() {
        return false;
    }
    a.0 ^ 0x10 == b.0 && a.0 & 15 != 15
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R4: what instruction `i` in a delay slot of `x` may not be.
fn delay_slot_conflict(x: &Insn, i: &Insn) -> Option<&'static str> {
    if transfers(i) {
        (!complementary(x.cond, i.cond)).then_some("a branch, return or CJUMP")
    } else if matches!(i.kind, Kind::Stack(s) if s.push_pc || s.pop_pc) {
        Some("a PC-stack push or pop")
    } else if written(i).iter().any(|u| matches!(u.0, 0x64 | 0x65)) {
        Some("a write to PCSTK or PCSTKP")
    } else if matches!(i.kind, Kind::Idle | Kind::EmuIdle) {
        Some("IDLE")
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R4: the delay slots (the next two instructions of the section) of a delayed branch at `k`.
fn r4(code: &[LInsn], k: usize, out: &mut Vec<Finding>) {
    let x = &code[k];
    for y in code[k + 1..].iter().take(2) {
        let Some(what) = delay_slot_conflict(&x.insn, &y.insn) else {
            continue;
        };
        out.push(Finding {
            addr: y.addr,
            // IDLE there is a warning: the PGR says the core stays idle (4-23),
            // yet the loader's FINAL_INIT kernel idiom `JUMP (DB); IDLE;` relies on
            // the DMA interrupt ending it (sharc-ldr's spi_slave.s, loader manual).
            error: what != "IDLE",
            msg: format!(
                "{what} in the delay slot of the branch at {:#x} (R4; PGR 4-23..4-25)",
                x.addr
            ),
        });
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// R1: the same-DAG transfers of `x`.
fn r1(x: &LInsn, strict_dag: bool, out: &mut Vec<Finding>) {
    for t in same_dag_moves(&x.insn) {
        let what = if t.store {
            format!("stores {} through I{}", t.reg, t.ireg)
        } else if t.into_updated {
            format!("loads I{} through itself with a post-modify", t.ireg)
        } else {
            format!("loads {} through I{}", t.reg, t.ireg)
        };
        out.push(Finding {
            addr: x.addr,
            error: same_dag_is_error(&t, strict_dag),
            msg: format!(
                "{what}, a register of the same DAG: not allowed (R1; PGR 9-13, 9-56, 6-15)"
            ),
        });
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The restriction findings of one code section.
pub fn check(code: &[LInsn], strict_dag: bool) -> Vec<Finding> {
    let mut out = Vec::new();
    let lp = loops_of(code);
    for (k, x) in code.iter().enumerate() {
        out.extend(single(&x.insn).into_iter().map(|(error, msg)| Finding {
            addr: x.addr,
            error,
            msg,
        }));
        out.extend(r10(x, &lp));
        out.extend(r11(code, k));
        out.extend(r12(x));
        if delayed(&x.insn) {
            r4(code, k, &mut out);
        }
        r1(x, strict_dag, &mut out);
    }
    out
}
