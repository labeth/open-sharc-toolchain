// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Disassembly in the PGR ch. 9 syntax. The text is also what [`crate::asm`] accepts.

use crate::insn::{Addr, Insn, Kind, LoopCount, Move, MoveReg, Op, StackOps, Target};
use core::fmt;

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
fn imm_text(v: i32) -> String {
    if (-4096..4096).contains(&v) {
        v.to_string()
    } else {
        format!("{:#X}", v as u32)
    }
}

impl Move {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// The memory operand: `DM(I1, M2)`, `PM(M2, I9)`, `DM(I1, 4)`, `DM(4, I1)` or `DM(0x...)`.
    fn addr_text(&self) -> String {
        let bus = if self.pm { "PM" } else { "DM" };
        match self.addr {
            Addr::Post { i, m } => format!("{bus}(I{i}, M{m})"),
            Addr::Pre { i, m } => format!("{bus}(M{m}, I{i})"),
            Addr::PostImm { i, imm } => format!("{bus}(I{i}, {})", imm_text(imm)),
            Addr::PreImm { i, imm } => format!("{bus}({}, I{i})", imm_text(imm)),
            Addr::Abs(a) => format!("{bus}({a:#X})"),
        }
    }
}

impl fmt::Display for Move {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let a = self.addr_text();
        match self.reg {
            MoveReg::Imm(d) => write!(f, "{a} = {d:#X}")?,
            MoveReg::Reg(r) if self.write => write!(f, "{a} = {r}")?,
            MoveReg::Reg(r) => write!(f, "{r} = {a}")?,
        }
        if self.lw {
            f.write_str(" (LW)")?;
        }
        Ok(())
    }
}

impl fmt::Display for Op {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Op::None => Ok(()),
            Op::Compute(c) => write!(f, "{c}"),
            Op::Short(s) => write!(f, "{s}"),
            Op::ShiftImm(s) => write!(f, "{s}"),
        }
    }
}

impl fmt::Display for Target {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Target::Abs(a) => write!(f, "{a:#X}"),
            Target::Rel(r) => write!(f, "(PC, {r})"),
            Target::Indirect { i, m } => write!(f, "(M{m}, I{i})"),
        }
    }
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
fn mods(f: &mut fmt::Formatter<'_>, list: &[(bool, &str)]) -> fmt::Result {
    let v: Vec<&str> = list.iter().filter(|e| e.0).map(|e| e.1).collect();
    if !v.is_empty() {
        write!(f, " ({})", v.join(", "))?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-003
impl fmt::Display for Insn {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.cond.is_true() {
            write!(f, "IF {} ", self.cond)?;
        }
        match self.kind {
            Kind::Plain => self.plain_text(f),
            Kind::UregMove { .. } | Kind::Swap { .. } | Kind::Modify { .. } => {
                if self.op != Op::None {
                    write!(f, "{}, ", self.op)?;
                }
                self.register_text(f)
            }
            Kind::Branch { .. } => self.branch_text(f),
            Kind::Return { .. } => self.return_text(f),
            _ => self.other_text(f),
        }
    }
}

impl Insn {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Compute and data moves only: `compute, move, move` (or NOP).
    fn plain_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts = Vec::new();
        if self.op != Op::None {
            parts.push(self.op.to_string());
        }
        parts.extend(self.mv.iter().flatten().map(|m| m.to_string()));
        if parts.is_empty() {
            parts.push("NOP".into());
        }
        f.write_str(&parts.join(", "))
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Type 5 register transfer and swap, type 7/19 MODIFY and BITREV (after the compute).
    fn register_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            Kind::UregMove { dst, src } => write!(f, "{dst} = {src}"),
            Kind::Swap { dreg, cdreg } => write!(f, "R{dreg} <-> S{cdreg}"),
            Kind::Modify {
                is,
                id,
                m,
                imm,
                bitrev,
            } => {
                if id != is {
                    write!(f, "I{id} = ")?;
                }
                let name = if bitrev { "BITREV" } else { "MODIFY" };
                match m {
                    Some(m) => write!(f, "{name}(I{is}, M{m})"),
                    None => write!(f, "{name}(I{is}, {})", imm_text(imm)),
                }
            }
            _ => Ok(()),
        }
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Types 8-10: `JUMP|CALL target (mods), [ELSE] compute, move`.
    fn branch_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Kind::Branch {
            call,
            la,
            db,
            ci,
            els,
            target,
        } = self.kind
        else {
            return Ok(());
        };
        write!(f, "{} {target}", if call { "CALL" } else { "JUMP" })?;
        mods(f, &[(db, "DB"), (la, "LA"), (ci, "CI")])?;
        let op = (self.op != Op::None).then(|| self.op.to_string());
        let mut tail: Vec<String> = op
            .into_iter()
            .chain(self.mv[0].map(|m| m.to_string()))
            .collect();
        if els {
            match tail.first_mut() {
                Some(t) => t.insert_str(0, "ELSE "),
                None => tail.push("ELSE ".into()),
            }
        }
        tail_text(f, &tail)
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Type 11: `RTS|RTI (mods), [ELSE] compute`.
    fn return_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Kind::Return { rti, db, lr, els } = self.kind else {
            return Ok(());
        };
        f.write_str(if rti { "RTI" } else { "RTS" })?;
        mods(f, &[(db, "DB"), (lr, "LR")])?;
        if self.op == Op::None {
            return Ok(());
        }
        let els = if els { "ELSE " } else { "" };
        tail_text(f, &[format!("{els}{}", self.op)])
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// The kinds without compute: loops, immediate loads, BIT, stack operations, NOP, IDLE,
    /// CJUMP, RFRAME.
    fn other_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            Kind::Do { .. } => self.do_text(f),
            Kind::LoadImm { dst, data } => write!(f, "{dst} = {data:#X}"),
            Kind::Bit { op, sreg, data } => write!(f, "BIT {} {sreg} {data:#X}", op.name()),
            Kind::Stack(s) => stack_text(f, s),
            Kind::Cjump(t) => write!(f, "CJUMP {t} (DB)"),
            k => f.write_str(keyword(k)),
        }
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Types 12 and 13: `[LCNTR = count, ]DO (PC, rel) UNTIL term`.
    fn do_text(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Kind::Do { count, term, rel } = self.kind else {
            return Ok(());
        };
        match count {
            Some(LoopCount::Imm(n)) => write!(f, "LCNTR = {n}, ")?,
            Some(LoopCount::Ureg(u)) => write!(f, "LCNTR = {u}, ")?,
            None => {}
        }
        write!(f, "DO (PC, {rel}) UNTIL {}", term.term_name())
    }
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
/// The parts after the main operation, each after a comma.
fn tail_text(f: &mut fmt::Formatter<'_>, tail: &[String]) -> fmt::Result {
    for t in tail {
        write!(f, ", {}", t.trim_end())?;
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
/// The one-word instructions.
fn keyword(k: Kind) -> &'static str {
    match k {
        Kind::Nop => "NOP",
        Kind::Idle => "IDLE",
        Kind::EmuIdle => "EMUIDLE",
        Kind::Rframe => "RFRAME",
        _ => "",
    }
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-003
/// Type 20: the stack operations, comma separated (NOP if none).
fn stack_text(f: &mut fmt::Formatter<'_>, s: StackOps) -> fmt::Result {
    let v: Vec<&str> = [
        (s.push_loop, "PUSH LOOP"),
        (s.pop_loop, "POP LOOP"),
        (s.push_sts, "PUSH STS"),
        (s.pop_sts, "POP STS"),
        (s.push_pc, "PUSH PCSTK"),
        (s.pop_pc, "POP PCSTK"),
        (s.flush_cache, "FLUSH CACHE"),
    ]
    .iter()
    .filter(|e| e.0)
    .map(|e| e.1)
    .collect();
    f.write_str(if v.is_empty() { "NOP" } else { "" })
        .and_then(|_| f.write_str(&v.join(", ")))
}

#[cfg(test)]
mod tests {
    use crate::insn::{decode, Space};

    fn dis(w: u64, sp: Space) -> (String, u8) {
        let i = decode(w, sp).expect("defined");
        (i.to_string(), i.size())
    }

    // TRLC-LINKS: REQ-TC-002
    /// Encodings published in the ADI manuals (the C prototype's checks), plus PGR ch. 10 forms.
    #[test]
    fn manual_encodings() {
        use Space::*;
        let cases: &[(u64, Space, &str, u8)] = &[
            // loader manual listing 5-3 (FINAL_INIT)
            (
                0x39732D802000,
                Isa,
                "R0 = R0 - R0, DM(I4, M5) = R9, PM(I12, M13) = R11",
                3,
            ),
            (0x0B3E00000000, Isa, "RTI", 3),
            (0xB16B00000000, Isa, "PM(0, I8) = PX", 3),
            // VISA short forms (PGR 10-6, 10-26, 10-27, 10-29)
            (0xC02300000000, Visa, "R2 = R2 + R3", 1),
            (0xC12300000000, Visa, "R2 = R2 - R3", 1),
            (0x000100000000, Visa, "NOP", 1),
            (0x008100000000, Visa, "IDLE", 1),
            (0x190100000000, Visa, "RFRAME", 1),
            (0x190000000000, Isa, "RFRAME", 3),
            // type 8
            (0x063E0008C034, Isa, "JUMP 0x8C034", 3),
            (0x06BE0408C091, Isa, "CALL 0x8C091 (DB)", 3),
            (0x073E00FFFFFF, Isa, "JUMP (PC, -1)", 3),
            // types 17, 14, 18, 12, 13
            (0x0F7B00000000, Isa, "IMASK = 0x0", 3),
            (0x100B00030024, Isa, "R11 = DM(0x30024)", 3),
            (0x140200001000, Isa, "BIT SET MODE1 0x1000", 3),
            (0x0C0010000001, Isa, "LCNTR = 16, DO (PC, 1) UNTIL LCE", 3),
            (0x0E0000FFFF81, Isa, "DO (PC, -127) UNTIL EQ", 3),
            // type 6 without data move
            (0x023E7800FF22, Isa, "R2 = LSHIFT R2 BY -1", 3),
            (0x170200000000, Isa, "FLUSH CACHE", 3),
            (0x180400012345, Isa, "CJUMP 0x12345 (DB)", 3),
        ];
        for &(w, sp, want, size) in cases {
            assert_eq!(dis(w, sp), (want.to_string(), size), "{w:012X}");
        }
    }
}
