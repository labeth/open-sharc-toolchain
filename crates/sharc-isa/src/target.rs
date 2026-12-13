// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Targets (`-mcpu=`) and the instruction set of each.
//!
//! [`Cpu`] names a processor the toolchain builds for: the ADSP-2146x (the default, our
//! production target, SHARC Processor Programming Reference rev 2.4, "PGR") or the ADSP-2156x
//! (SHARC+ core, SHARC+ Core Programming Reference rev 1.5, "PRM"). The SHARC+ instruction set
//! is a superset of the 214xx one (PRM tables 1-5..1-7 pp. 1-10..1-12): the form table
//! ([`crate::insn::FORMS`]) marks every form with the [`Cores`] that have it, and
//! [`decode`] / [`TInsn::encode`] use the forms of the target's core.
//!
//! The 2146x interface ([`crate::decode`], [`Insn`]) is unchanged; a SHARC+ instruction is a
//! [`TInsn`]: the [`Insn`] (form, condition, compute, moves, kind) plus the SHARC+ parts the
//! 2146x types have no place for ([`Ext`]): sub-word and exclusive access modifiers of a move,
//! SYNC, B2W/W2B and MODIFY address scaling. 64-bit float computes stay
//! [`Compute::Invalid`](crate::Compute::Invalid) in the [`Insn`] (their opcodes are undefined
//! on the 2146x) and are named by [`crate::dp::DpOp`].
//!
//! Not yet modelled (docs/open-questions.md, SHARC+ section): the multifunction 64-bit
//! computes, MODIFY (SW)/(NW) of type 7a/7b (the PRM drawing of 7a is the 7d one), the L1
//! cache maintenance bits of type 20a, register-pair long-word moves.

use crate::dp::DpOp;
use crate::insn::{Cores, EncodeError, Insn, Kind, Move, Op, Space, Undefined, FORMS};
use crate::Compute;
use core::fmt;

/// A processor the toolchain generates code for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Cpu {
    /// ADSP-21467/21469 (214xx core). The default.
    #[default]
    Adsp2146x,
    /// ADSP-21562/3/5/6/7/9 (SHARC+ core with 64-bit floating point, DS-2156x rev D p. 1).
    Adsp2156x,
}

/// The processor core generation of a [`Cpu`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Core {
    /// 5-stage 214xx core (PGR).
    Sharc214xx,
    /// 11-stage SHARC+ core (PRM).
    SharcPlus,
}

impl Core {
    // TRLC-LINKS: REQ-TC-091
    /// The form-table core bit.
    pub fn cores(self) -> Cores {
        match self {
            Core::Sharc214xx => Cores::C214XX,
            Core::SharcPlus => Cores::PLUS,
        }
    }
}

impl Cpu {
    pub const ALL: [Cpu; 2] = [Cpu::Adsp2146x, Cpu::Adsp2156x];

    // TRLC-LINKS: REQ-TC-091, REQ-TC-092
    /// The `-mcpu=` name.
    pub fn name(self) -> &'static str {
        match self {
            Cpu::Adsp2146x => "adsp-2146x",
            Cpu::Adsp2156x => "adsp-2156x",
        }
    }

    // TRLC-LINKS: REQ-TC-091, REQ-TC-092
    /// Parse a `-mcpu=` value: the family name or a part number of it.
    pub fn parse(s: &str) -> Option<Cpu> {
        match s.to_ascii_lowercase().as_str() {
            "adsp-2146x" | "adsp-21467" | "adsp-21469" => Some(Cpu::Adsp2146x),
            "adsp-2156x" | "adsp-21562" | "adsp-21563" | "adsp-21565" | "adsp-21566"
            | "adsp-21567" | "adsp-21569" => Some(Cpu::Adsp2156x),
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-091
    pub fn core(self) -> Core {
        match self {
            Cpu::Adsp2146x => Core::Sharc214xx,
            Cpu::Adsp2156x => Core::SharcPlus,
        }
    }

    // TRLC-LINKS: REQ-TC-091
    /// The core has 64-bit floating-point compute (PRM 3-23; DS-2156x p. 1).
    pub fn has_dp(self) -> bool {
        self.core() == Core::SharcPlus
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-091
    /// The processor-family value of the ELF `e_flags` low byte (sharc-obj).
    pub fn elf_family(self) -> u32 {
        match self {
            Cpu::Adsp2146x => 1,
            Cpu::Adsp2156x => 2,
        }
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-091
    /// The target of an ELF `e_flags` value.
    pub fn from_elf_flags(flags: u32) -> Option<Cpu> {
        Cpu::ALL
            .into_iter()
            .find(|c| c.elf_family() == flags & 0xFF)
    }

    // TRLC-LINKS: REQ-TC-095, REQ-TC-110
    /// The timing model of the target (crate::machine).
    pub fn machine(self) -> &'static dyn crate::machine::Machine {
        match self {
            Cpu::Adsp2146x => &crate::machine::Adsp2146x,
            Cpu::Adsp2156x => &crate::machine::SharcPlus,
        }
    }
}

impl fmt::Display for Cpu {
    // TRLC-LINKS: REQ-TC-091, REQ-TC-092
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Access size of a sub-word move (PRM 13-3: `(bw)`, `(sw)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SubWord {
    Byte,
    Short,
}

/// SHARC+ modifiers of the instruction's data move (`mv[0]`); `lw` stays in [`Move`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct MemMod {
    /// `(BW)` / `(SW)`; byte-space addresses only (PRM 14-16).
    pub sub: Option<SubWord>,
    /// Sign extension of a sub-word load (`(BWSE)`, `(SWSE)`).
    pub se: bool,
    /// Exclusive access `(EX)` (PRM 14-22).
    pub ex: bool,
}

/// Scaled address arithmetic of MODIFY (PRM 17-5 "BH (Type 19a - modify)", 14-46..14-47).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scale {
    /// `(SW)`: the modifier counts short words.
    Short,
    /// `(NW)`: the modifier counts normal words.
    Normal,
}

/// SHARC+ operations without a place in [`Kind`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PlusOp {
    #[default]
    None,
    /// `SYNC` (type 26a, PRM 17-19).
    Sync,
    /// `dst = B2W(src)` / `W2B` of I (or B, `breg`) registers, absolute numbers 0-15 (type
    /// 7d, PRM 14-50..14-52).
    Conv {
        breg: bool,
        to_byte: bool,
        src: u8,
        dst: u8,
    },
    /// MODIFY with `(SW)` / `(NW)` ([`Kind::Modify`] holds the operands; type 19a).
    Scale(Scale),
    /// `DO .. UNTIL .. (F)`: the mode bit (bit 23) of types 12a/13a set, an F1-active loop that
    /// tests its counter when the end address is in F1 and so leaves without the eleven-cycle
    /// flush of the default E2-active loop (PRM 4-31..4-37, 15-23..15-25).
    F1Loop,
}

/// The SHARC+ parts of an instruction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ext {
    pub mem: MemMod,
    pub op: PlusOp,
}

/// An instruction of a target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TInsn {
    pub cpu: Cpu,
    pub insn: Insn,
    pub ext: Ext,
}

impl TInsn {
    // TRLC-LINKS: REQ-TC-091
    /// A 2146x-compatible instruction on `cpu`.
    pub fn new(cpu: Cpu, insn: Insn) -> TInsn {
        TInsn {
            cpu,
            insn,
            ext: Ext::default(),
        }
    }

    // TRLC-LINKS: REQ-TC-091
    /// Size in 16-bit parcels.
    pub fn size(&self) -> u8 {
        self.insn.size()
    }

    // TRLC-LINKS: REQ-TC-091
    /// The 64-bit float operation of the compute part (SHARC+ only).
    pub fn dp(&self) -> Option<DpOp> {
        match self.insn.op {
            Op::Compute(Compute::Invalid(c)) if self.cpu.has_dp() => DpOp::decode(c),
            _ => None,
        }
    }

    /// Encode into the MSB-aligned 48-bit frame (as [`Insn::encode`]).
    // ENGMODEL-LINKS: IF-TC-ISA-API
    // TRLC-LINKS: REQ-TC-091, REQ-TC-131
    pub fn encode(&self) -> Result<u64, EncodeError> {
        let f = self.insn.form();
        if !f.cores.has(self.cpu.core().cores()) {
            return Err(EncodeError::Invalid("form not available on this processor"));
        }
        if !f.cores.has(Cores::C214XX) {
            let v = codec::fields(self)?;
            return Ok(f.pack(&v)? | (self.insn.reserved & f.reserved_mask()));
        }
        if self.cpu.core() == Core::SharcPlus {
            if let Kind::Do { rel, .. } = self.insn.kind {
                return self.encode_plus_do(rel);
            }
        }
        if self.ext != Ext::default() {
            return Err(EncodeError::Invalid(
                "SHARC+ modifiers are not available in this form",
            ));
        }
        self.insn.encode()
    }
}

/// Bit 23 of a DO UNTIL (types 12a/13a): the loop mode on SHARC+ (PRM 15-23..15-25); the
/// PC-relative end offset is the 23 bits below it.
const DO_MODE_BIT: u64 = 1 << 23;

impl TInsn {
    // TRLC-LINKS: REQ-TC-091, REQ-TC-131
    /// A SHARC+ DO UNTIL: the 2146x encoding with a 23-bit offset and the mode bit.
    fn encode_plus_do(&self, rel: i32) -> Result<u64, EncodeError> {
        if !(-(1 << 22)..(1 << 22)).contains(&rel) {
            return Err(EncodeError::FieldRange(crate::insn::F::Rel24));
        }
        let f1 = match self.ext {
            e if e == Ext::default() => false,
            Ext {
                op: PlusOp::F1Loop,
                mem,
            } if mem == MemMod::default() => true,
            _ => {
                return Err(EncodeError::Invalid(
                    "SHARC+ modifiers are not available in this form",
                ))
            }
        };
        let w = self.insn.encode()? & !DO_MODE_BIT;
        Ok(if f1 { w | DO_MODE_BIT } else { w })
    }
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// A SHARC+ DO UNTIL decoded with the 2146x rule: the offset from the low 23 bits, the mode
/// bit as [`PlusOp::F1Loop`].
fn plus_do(w: u64, mut t: TInsn) -> TInsn {
    if let Kind::Do { ref mut rel, .. } = t.insn.kind {
        *rel = ((((w & (DO_MODE_BIT - 1)) as u32) << 9) as i32) >> 9;
        if w & DO_MODE_BIT != 0 {
            t.ext.op = PlusOp::F1Loop;
        }
    }
    t
}

/// Decode the instruction at the top of the 48-bit frame `w` for `cpu`. For the ADSP-2146x
/// this is [`crate::decode`].
// ENGMODEL-LINKS: IF-TC-ISA-API
// TRLC-LINKS: REQ-TC-091, REQ-TC-131
pub fn decode(w: u64, space: Space, cpu: Cpu) -> Result<TInsn, Undefined> {
    if cpu.core() == Core::Sharc214xx {
        return crate::insn::decode(w, space).map(|i| TInsn::new(cpu, i));
    }
    let w = w & 0xFFFF_FFFF_FFFF;
    let on = cpu.core().cores();
    for f in FORMS {
        if !f.matches_on(w, space, on) {
            continue;
        }
        let v = f.extract(w);
        let reserved = w & f.reserved_mask();
        let t = if f.cores.has(Cores::C214XX) {
            crate::insn::build(f, &v, reserved).map(|i| plus_do(w, TInsn::new(cpu, i)))
        } else {
            codec::build(f, &v, reserved).map(|(insn, ext)| TInsn { cpu, insn, ext })
        };
        if let Some(t) = t {
            return Ok(t);
        }
    }
    Err(Undefined { word: w, space })
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-040
fn move_text(m: &Move, mm: MemMod) -> String {
    let plain = Move { lw: false, ..*m };
    let sub = match mm.sub {
        Some(SubWord::Byte) => ["BW", "BWSE"][mm.se as usize],
        Some(SubWord::Short) => ["SW", "SWSE"][mm.se as usize],
        None => "",
    };
    let mods: Vec<&str> = [(m.lw, "LW"), (!sub.is_empty(), sub), (mm.ex, "EX")]
        .iter()
        .filter(|e| e.0)
        .map(|e| e.1)
        .collect();
    if mods.is_empty() {
        plain.to_string()
    } else {
        format!("{plain} ({})", mods.join(", "))
    }
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-040
/// Names that differ on SHARC+: code 0x7D is MODE1STK, LIRPTL is gone (PRM 27-14, 4-73).
fn plus_names(s: String) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    let mut rest = s.as_str();
    while let Some(k) = rest.find("LIRPTL") {
        let before_ok = !rest[..k]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        let after_ok = !rest[k + 6..]
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
        out.push_str(&rest[..k]);
        out.push_str(if before_ok && after_ok {
            "MODE1STK"
        } else {
            "LIRPTL"
        });
        rest = &rest[k + 6..];
    }
    out.push_str(rest);
    out
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// The text of a SHARC+ instruction: the 2146x text of its [`Insn`] with the 64-bit compute
/// and the move modifiers put in, or the SHARC+ operation.
fn plus_text(t: &TInsn) -> String {
    let i = &t.insn;
    let mut s = i.to_string();
    if let Some(d) = t.dp() {
        s = s.replacen(&i.op.to_string(), &d.to_string(), 1);
    }
    if let (Some(m), true) = (i.mv[0], t.ext.mem != MemMod::default()) {
        s = s.replacen(&m.to_string(), &move_text(&m, t.ext.mem), 1);
    }
    match t.ext.op {
        PlusOp::None => s,
        PlusOp::Sync => "SYNC".into(),
        PlusOp::Conv { .. } => conv_text(t),
        op => s + op_suffix(op),
    }
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-131
/// The trailing modifier of a SHARC+ operation written after the 2146x text.
fn op_suffix(op: PlusOp) -> &'static str {
    match op {
        PlusOp::Scale(Scale::Short) => " (SW)",
        PlusOp::Scale(Scale::Normal) => " (NW)",
        PlusOp::F1Loop => " (F)",
        _ => "",
    }
}

// TRLC-LINKS: REQ-TC-091, REQ-TC-040
/// `[IF cond] [compute, ] Id = B2W(Is)` (type 7d).
fn conv_text(t: &TInsn) -> String {
    let PlusOp::Conv {
        breg,
        to_byte,
        src,
        dst,
    } = t.ext.op
    else {
        return String::new();
    };
    let mut s = String::new();
    if !t.insn.cond.is_true() {
        s += &format!("IF {} ", t.insn.cond);
    }
    let op = TInsn {
        ext: Ext::default(),
        ..*t
    };
    if let Some(d) = op.dp() {
        s += &format!("{d}, ");
    } else if t.insn.op != Op::None {
        s += &format!("{}, ", t.insn.op);
    }
    let r = if breg { 'B' } else { 'I' };
    let fun = if to_byte { "W2B" } else { "B2W" };
    s + &format!("{r}{dst} = {fun}({r}{src})")
}

// TRLC-LINKS: REQ-TC-091
impl fmt::Display for TInsn {
    // TRLC-LINKS: REQ-TC-091, REQ-TC-092
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.cpu.core() == Core::Sharc214xx {
            return self.insn.fmt(f);
        }
        f.write_str(&plus_names(plus_text(self)))
    }
}

// Kept out of a `target/` directory: repo-policy treats any `target` path segment as a
// cargo build directory.
#[path = "target_codec.rs"]
mod codec;
#[cfg(test)]
#[path = "target_tests.rs"]
mod tests;
