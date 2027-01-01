// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! ABI facts over decoded machine code, checked on every image `sharc-build` links and by
//! `sharc-loopcheck`. These are the premises of sharc-cc-tv's machine-code proofs
//! (docs/translation-validation.md); sharc-cc checks its own output the same way
//! (`loopcheck::check_abi`). Hand-written assembly, such as libsharc-rt's `__sharc_fdiv`
//! and the firmware's `.s` files, is linked with compiled code, so it is checked too
//! (docs/abi.md):
//!
//! - `mconst`: no write to M5-M7 or M13-M15. These hold 0, 1 and -1.
//! - `frame`: I6/I7, and their B and L registers, change only by the frame discipline:
//!   `MODIFY(I7, ..)`, pushes and pops `DM(I7, M7)`, `I6 = I7`, `I6 = MODIFY(I7, 1)`,
//!   `CJUMP` and `RFRAME`.
//!   On a processor whose MODIFY only works in place (ADSP-2137x, PGR 6-12), the frame is set
//!   up by `I6 = I7; MODIFY(I6, 1)`.
//! - `linkage`: no store to `DM(0, I6)` or `DM(-1, I6)` (the caller's I6 and the return
//!   address), no pointer made to them (`MODIFY(Ix, I6, 0|-1)`), and no copy of I6 into
//!   another index or base register, except as the first half of a pointer into the frame,
//!   `Ix = I6; MODIFY(Ix, k)`, on a processor whose MODIFY only works in place.
//!
//! - `dag` (never waived): sharc-as rule R1 again over the image. No DAG register (I, M, L,
//!   B) is stored through an index register of its own DAG, nor loaded into the index
//!   register a post-modify updates (errors); other same-DAG loads are warnings. "The Ureg
//!   may not be from the same DAG (that is, DAG1 or DAG2) as Ia/Mb or Ic/Md" (PGR 9-13, type
//!   3; 9-56, type 15; 6-15). The hardware result is not defined, so no `.abi_exempt` range
//!   covers it.
//!
//! Code that has to break a rule, such as crt0 setting up the stack or an interrupt entry
//! stub, says so next to the instructions:
//!
//! ```text
//!     .abi_exempt frame, "crt0: initial stack"
//!     I7 = __stack_top; B7 = ...; L7 = 0;
//!     .abi_exempt_end
//! ```
//!
//! sharc-as records each range in the non-allocated section `.abi_exempt`, three words per
//! range: start, end (exclusive) and rule (1 `mconst`, 2 `frame`, 4 `linkage`, 7 `all`).
//! The exception therefore travels with the code and shows up in review.

use sharc_as::loops::{Finding, LInsn};
use sharc_isa::target::Cpu;
use sharc_isa::{Addr, Insn, Kind, MoveReg, Ureg};
use sharc_obj::*;

pub const RULE_MCONST: u32 = 1;
pub const RULE_FRAME: u32 = 2;
pub const RULE_LINKAGE: u32 = 4;
pub const RULE_ALL: u32 = 7;

/// Rule code of an `.abi_exempt` rule name.
pub fn rule_code(name: &str) -> Option<u32> {
    Some(match name {
        "mconst" => RULE_MCONST,
        "frame" => RULE_FRAME,
        "linkage" => RULE_LINKAGE,
        "all" => RULE_ALL,
        _ => return None,
    })
}

fn group(u: Ureg) -> u8 {
    u.0 >> 4
}
fn index(u: Ureg) -> u8 {
    u.0 & 15
}
fn is_const_m(u: Ureg) -> bool {
    group(u) == 2 && matches!(index(u), 5 | 6 | 7 | 13 | 14 | 15)
}
/// I6, I7 and their B and L registers (writing B also loads I, PGR 6-3).
fn is_frame(u: Ureg) -> bool {
    matches!(group(u), 1 | 3 | 4) && matches!(index(u), 6 | 7)
}
fn is_ptr(u: Ureg) -> bool {
    matches!(group(u), 1 | 4)
}

/// Exempt ranges of an object: (code section index or None for absolute, start, end, rule).
pub fn exemptions(o: &Object) -> Vec<(Option<usize>, u32, u32, u32)> {
    let Some(si) = o.section_index(".abi_exempt") else {
        return Vec::new();
    };
    let s = &o.sections[si];
    let word = |k: usize| -> (Option<usize>, u32) {
        let v = s.data.get(k).copied().unwrap_or(0) as u32;
        match s.relocs.iter().find(|r| r.offset as usize == k) {
            Some(r) => {
                let sym = &o.symbols[r.sym];
                match sym.section {
                    SymSection::Sec(c) => (Some(c), (sym.value as i64 + r.addend) as u32),
                    _ => (None, v),
                }
            }
            None => (None, v),
        }
    };
    (0..s.data.len() / 3)
        .map(|e| {
            let (sa, a) = word(3 * e);
            let (_, b) = word(3 * e + 1);
            let rule = s.data[3 * e + 2] as u32;
            (sa, a, b, rule)
        })
        .collect()
}

pub use sharc_as::restrict::{same_dag_moves, ureg_dag};

/// Registers an instruction loads from memory.
fn loaded(i: &Insn) -> Vec<Ureg> {
    i.mv.iter()
        .flatten()
        .filter(|m| !m.write)
        .filter_map(|m| match m.reg {
            MoveReg::Reg(u) => Some(u),
            MoveReg::Imm(_) => None,
        })
        .collect()
}

/// `MODIFY` into I6/I7 by the frame discipline: `MODIFY(I7, ..)`, `I6 = MODIFY(I7, 1)`.
fn frame_modify((id, is): (u8, u8), m: Option<u8>, imm: i32) -> bool {
    match (id, is, m) {
        (7, 7, _) => true,
        (6, 7, None) => imm == 1,
        _ => false,
    }
}

/// The instruction reads or writes index register `n`.
fn names_index(x: &Insn, n: u8) -> bool {
    let reg = Ureg(0x10 | n);
    let by_kind = match x.kind {
        Kind::UregMove { dst, src } => [dst, src].contains(&reg),
        Kind::LoadImm { dst, .. } => dst == reg,
        Kind::Modify { is, id, .. } => [is, id].contains(&n),
        _ => false,
    };
    let by_move = |m: &sharc_isa::Move| m.addr.ireg() == Some(n) || m.reg == MoveReg::Reg(reg);
    by_kind || x.mv.iter().flatten().any(by_move)
}

/// The instruction may continue elsewhere than at the next address, or start a loop.
fn leaves(x: &Insn) -> bool {
    matches!(
        x.kind,
        Kind::Branch { .. } | Kind::Return { .. } | Kind::Do { .. } | Kind::Cjump(_)
    )
}

/// The two instructions after a delayed branch run whether or not it is taken (PGR 4-19).
fn delay_slots(x: &Insn) -> usize {
    match x.kind {
        Kind::Branch { db: true, .. } | Kind::Return { db: true, .. } | Kind::Cjump(_) => 2,
        _ => 0,
    }
}

/// The instructions of `code` that always run after its start: up to a branch or loop, with
/// the delay slots of the branch.
fn always_run(code: &[LInsn]) -> &[LInsn] {
    let end = code.iter().position(|x| leaves(&x.insn));
    let len = end.map_or(code.len(), |e| e + delay_slots(&code[e].insn) + 1);
    &code[..len.min(code.len())]
}

/// The instructions right before the end of `code` in straight-line code, last first.
fn straight_before(code: &[LInsn]) -> impl Iterator<Item = &LInsn> {
    code.iter().rev().take_while(|x| !leaves(&x.insn))
}

/// The two-instruction forms that replace `Ia = MODIFY(Ib, k)` where MODIFY only works in
/// place (PGR 6-12): what instruction `k` of `code` is a half of.
struct InPlace {
    /// `Ix = I6`, followed by `MODIFY(Ix, k)` that leaves the linkage words.
    frame_pointer: bool,
    /// `MODIFY(I6, 1)` after `I6 = I7`.
    frame_set_up: bool,
}

impl InPlace {
    fn of(code: &[LInsn], k: usize, cpu: Cpu) -> InPlace {
        let mut f = InPlace {
            frame_pointer: false,
            frame_set_up: false,
        };
        if cpu.has_modify_to() {
            return f;
        }
        match code[k].insn.kind {
            Kind::UregMove { dst, src } if src == Ureg(0x16) && group(dst) == 1 => {
                let n = index(dst);
                let next = always_run(&code[k + 1..])
                    .iter()
                    .find(|x| names_index(&x.insn, n));
                f.frame_pointer = next.is_some_and(|x| {
                    matches!(x.insn.kind, Kind::Modify { is, id, m, imm, bitrev: false }
                        if is == n && id == n && (m.is_some() || !matches!(imm, 0 | -1)))
                });
            }
            Kind::Modify {
                is: 6,
                id: 6,
                m: None,
                imm: 1,
                bitrev: false,
            } => {
                f.frame_set_up = straight_before(&code[..k])
                    .find(|x| names_index(&x.insn, 6))
                    .is_some_and(|x| {
                        let copy = Kind::UregMove {
                            dst: Ureg(0x16),
                            src: Ureg(0x17),
                        };
                        x.insn.kind == copy
                    });
            }
            _ => {}
        }
        f
    }
}

/// The ABI check of one instruction.
struct Abi<'a> {
    x: &'a LInsn,
    in_place: InPlace,
    exempt: &'a [(u32, u32, u32)],
    out: &'a mut Vec<Finding>,
}

impl Abi<'_> {
    fn exempted(&self, rule: u32) -> bool {
        let addr = self.x.addr;
        self.exempt
            .iter()
            .any(|&(a, b, r)| a <= addr && addr < b && r & rule != 0)
    }

    fn bad(&mut self, rule: u32, msg: String) {
        if !self.exempted(rule) {
            self.out.push(Finding {
                addr: self.x.addr,
                error: true,
                msg: format!("{msg} (ABI; docs/abi.md, .abi_exempt to waive)"),
            });
        }
    }

    /// Registers written by moves, register transfers and immediate loads.
    fn writes(&mut self) {
        let i = &self.x.insn;
        let mut written = loaded(i);
        match i.kind {
            Kind::UregMove { dst, src } => {
                written.push(dst);
                self.transfer((dst, src), &mut written);
            }
            Kind::LoadImm { dst, .. } => written.push(dst),
            _ => {}
        }
        for u in written {
            self.written(u);
        }
    }

    /// `dst = src`: a copy of the frame pointer; `I6 = I7` (an indirect call's frame switch)
    /// is part of the discipline.
    fn transfer(&mut self, (dst, src): (Ureg, Ureg), written: &mut Vec<Ureg>) {
        let copies = src == Ureg(0x16) && is_ptr(dst) && !is_frame(dst);
        if copies && !self.in_place.frame_pointer {
            self.bad(
                RULE_LINKAGE,
                format!("`{dst} = I6` copies the frame pointer"),
            );
        }
        if dst == Ureg(0x16) && src == Ureg(0x17) {
            written.pop();
        }
    }

    fn written(&mut self, u: Ureg) {
        if is_const_m(u) {
            self.bad(
                RULE_MCONST,
                format!("writes {u}, one of the constant M registers"),
            );
        }
        if is_frame(u) {
            self.bad(
                RULE_FRAME,
                format!("writes {u} outside the frame discipline"),
            );
        }
    }

    /// MODIFY updates of I6/I7, and pointers to linkage words.
    fn modify(&mut self) {
        let Kind::Modify { is, id, m, imm, .. } = self.x.insn.kind else {
            return;
        };
        if matches!(id, 6 | 7) {
            let allowed = frame_modify((id, is), m, imm) || self.in_place.frame_set_up;
            if !allowed {
                self.bad(
                    RULE_FRAME,
                    format!("MODIFY into I{id} outside the frame discipline"),
                );
            }
        } else if matches!((is, m, imm), (6, None, 0 | -1)) {
            self.bad(
                RULE_LINKAGE,
                format!("I{id} = MODIFY(I6, {imm}) points at a linkage word"),
            );
        }
    }

    /// Post-modify updates of I6/I7 and stores to linkage words.
    fn move_addr(&mut self, m: &sharc_isa::Move) {
        match m.addr {
            Addr::Post { i: 7, m: 7 } | Addr::PostImm { i: 7, .. } => {}
            Addr::Post { i: 6 | 7, .. } | Addr::PostImm { i: 6, .. } => {
                self.bad(
                    RULE_FRAME,
                    "post-modify of I6/I7 outside the frame discipline".into(),
                );
            }
            Addr::PreImm { i: 6, imm: 0 | -1 } if m.write => {
                self.bad(RULE_LINKAGE, "stores to a linkage word DM(0|-1, I6)".into());
            }
            Addr::Pre {
                i: 6,
                m: 5 | 7 | 13 | 15,
            } if m.write => {
                self.bad(RULE_LINKAGE, "stores to a linkage word DM(M, I6)".into());
            }
            _ => {}
        }
    }
}

/// The ABI findings of one code section (`exempt`: absolute ranges with their rules).
pub fn check(code: &[LInsn], exempt: &[(u32, u32, u32)], cpu: Cpu) -> Vec<Finding> {
    let mut out = Vec::new();
    for (k, x) in code.iter().enumerate() {
        // Rule R1 of sharc-as (crate sharc_as::restrict), again over the linked image.
        out.extend(sharc_as::restrict::check(std::slice::from_ref(x), false));
        let mut a = Abi {
            x,
            in_place: InPlace::of(code, k, cpu),
            exempt,
            out: &mut out,
        };
        a.writes();
        a.modify();
        for m in x.insn.mv.iter().flatten() {
            a.move_addr(m);
        }
    }
    out
}
