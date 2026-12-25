// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Instruction parser: PGR ch. 9 syntax -> `sharc_isa::Insn`, then form selection.
//!
//! The parser builds the typed instruction (condition, compute, data moves, kind). The form
//! (PGR instruction type) is then chosen by trying every ISA form in table order and keeping
//! the first whose encoding decodes back to the same instruction, so the decoder is the
//! referee of every encoding.

use crate::cpat::{self, Skel};
use crate::expr::{eval, Env, Val};
use crate::lex::{paren_delta, split_commas, Tok};
use sharc_isa::compute::{ShiftImm, ShiftImmKind, ShortCompute};
use sharc_isa::insn::{form, BitOp, Cores, LoopCount, Spaces, StackOps, F, FORMS};
use sharc_isa::target::{self, Cpu, Ext, TInsn};
use sharc_isa::{Addr, Compute, Cond, Insn, Kind, Move, MoveReg, Op, Space, Target, Ureg};

/// Which operand of an instruction is symbolic (needs a relocation or a PC-relative fix).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// Branch target (absolute or PC-relative per the written syntax).
    Target { pcrel: bool },
    /// 32-bit data / address immediate.
    Data,
    /// DO UNTIL loop end (always PC-relative).
    LoopEnd,
    /// LCNTR immediate.
    LoopCount,
}

/// A symbolic operand: its slot and value (label in another section, external symbol, or a
/// label of this section used absolutely).
#[derive(Clone, Debug, PartialEq)]
pub struct Fixup {
    pub slot: Slot,
    pub val: Val,
}

/// Result of assembling one instruction.
#[derive(Clone, Debug)]
pub struct Assembled {
    /// MSB-aligned 48-bit frame (PGR 10-1); `size` parcels of 16 bits are used.
    pub word: u64,
    /// Size in 16-bit parcels (3 for ISA).
    pub size: u8,
    pub insn: Insn,
    /// SHARC+ parts of the instruction (sharc_isa::target).
    pub ext: Ext,
    /// Relocation needed: field (lsb, width), pc-relative flag, value.
    pub reloc: Option<(u8, u8, bool, Val)>,
}

/// Context: symbol environment and the instruction's own location.
pub struct Ctx<'a> {
    pub env: &'a dyn Env,
    /// Section index and word offset of this instruction.
    pub sec: usize,
    pub off: i64,
    /// Unknown symbols are fine: where the instruction can take a relocation they are external.
    pub allow_undef: bool,
    /// Only the size matters (VISA relaxation): a constant without a value counts as 0.
    pub layout: bool,
    /// Code space: ISA (48-bit only) or VISA (shortest of 16/32/48-bit, PGR 10-1).
    pub space: Space,
    /// VISA: use only 48-bit forms (the "force ISA encodings" option).
    pub long_only: bool,
    /// Target processor: its forms and syntax (crate::plus).
    pub cpu: Cpu,
}

impl<'a> Ctx<'a> {
    // TRLC-LINKS: REQ-TC-010
    /// ISA code at word offset `off` of section `sec`.
    pub fn isa(env: &'a dyn Env, (sec, off): (usize, i64), allow_undef: bool) -> Ctx<'a> {
        Ctx {
            env,
            sec,
            off,
            allow_undef,
            layout: false,
            space: Space::Isa,
            long_only: false,
            cpu: Cpu::default(),
        }
    }
}

type R<T> = Result<T, String>;

// TRLC-LINKS: REQ-TC-010
fn ureg_of(t: &Tok) -> Option<Ureg> {
    let s = t.id()?;
    // Reject things that merely start like a register (e.g. "R0x").
    Ureg::parse(s).filter(|u| u.is_valid())
}
// TRLC-LINKS: REQ-TC-010
fn group_reg(t: &Tok, g: u8) -> Option<u8> {
    let u = ureg_of(t)?;
    (u.0 >> 4 == g).then_some(u.0 & 15)
}
// TRLC-LINKS: REQ-TC-010
fn ireg(t: &Tok) -> Option<u8> {
    group_reg(t, 1)
}
// TRLC-LINKS: REQ-TC-010
fn mreg(t: &Tok) -> Option<u8> {
    group_reg(t, 2)
}
// TRLC-LINKS: REQ-TC-010
fn text(t: &[Tok]) -> String {
    t.iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

// TRLC-LINKS: REQ-TC-010
/// Index of the `)` matching the `(` at `open`.
fn close_paren(t: &[Tok], open: usize) -> Option<usize> {
    let mut d = 0;
    for (k, x) in t.iter().enumerate().skip(open) {
        d += paren_delta(x);
        if x.is_p(")") && d == 0 {
            return Some(k);
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-010
/// A register operand written alone (`[x]`) for which `f` gives a number.
fn one_reg(p: &[Tok], f: fn(&Tok) -> Option<u8>) -> Option<u8> {
    match p {
        [x] => f(x),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010
/// `(Mm, Ii)`: an indirect branch target.
fn indirect_target(parts: &[Vec<Tok>]) -> Option<Target> {
    let m = mreg(&parts[0][0])?;
    let i = one_reg(&parts[1], ireg)?;
    Some(Target::Indirect { i, m })
}

/// A two-part memory operand by its registers.
enum DagAddr {
    /// Both parts registers: post- or pre-modify.
    Reg(Addr),
    /// `(Ii, imm)`: post-modify by an immediate.
    PostImm(u8),
    /// `(imm, Ii)`: pre-modify by an immediate.
    PreImm(u8),
}

// TRLC-LINKS: REQ-TC-010
/// The address of a two-part memory operand `(a, b)`, if its registers fit one.
fn dag_addr(a: &[Tok], b: &[Tok]) -> Option<DagAddr> {
    let regs = (
        one_reg(a, ireg),
        one_reg(a, mreg),
        one_reg(b, ireg),
        one_reg(b, mreg),
    );
    match regs {
        (Some(i), _, _, Some(m)) => Some(DagAddr::Reg(Addr::Post { i, m })),
        (_, Some(m), Some(i), _) => Some(DagAddr::Reg(Addr::Pre { i, m })),
        (Some(i), _, _, _) => Some(DagAddr::PostImm(i)),
        (_, _, Some(i), _) => Some(DagAddr::PreImm(i)),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010
/// Strip trailing modifier groups `( KW [, KW]* )` with keywords from `allowed`.
fn strip_mods<'t>(mut t: &'t [Tok], allowed: &[&str]) -> R<(&'t [Tok], Vec<String>)> {
    let mut mods = Vec::new();
    while t.last().is_some_and(|x| x.is_p(")")) {
        let close = t.len() - 1;
        let open = (0..close)
            .rev()
            .find(|&k| close_paren(t, k) == Some(close) && t[k].is_p("("));
        let Some(open) = open else { break };
        let inner = &t[open + 1..close];
        let words: Vec<&Tok> = inner.iter().filter(|x| !x.is_p(",")).collect();
        if words.is_empty() || !words.iter().all(|w| allowed.iter().any(|a| w.is_kw(a))) {
            break;
        }
        for w in words {
            mods.push(w.id().unwrap().to_ascii_uppercase());
        }
        t = &t[..open];
    }
    Ok((t, mods))
}

struct P<'a, 'c> {
    cx: &'a Ctx<'c>,
    fix: Option<Fixup>,
    /// Error from a pattern that matched but whose operands were bad (reported if nothing
    /// else parses).
    late: Option<String>,
}

impl P<'_, '_> {
    // TRLC-LINKS: REQ-TC-010
    fn val(&self, t: &[Tok]) -> R<Val> {
        eval(t, self.cx.env, self.cx.allow_undef)
    }
    // TRLC-LINKS: REQ-TC-010
    /// An operand that no relocation can fill: its value must be known here.
    fn konst(&self, t: &[Tok]) -> R<i64> {
        match self.val(t)? {
            Val::Abs(v) => Ok(v),
            _ if self.cx.layout => Ok(0),
            Val::Sym { name, .. } => Err(format!(
                "undefined symbol {name}: '{}' must be a constant",
                text(t)
            )),
            _ => Err(format!("'{}' must be a constant", text(t))),
        }
    }
    // TRLC-LINKS: REQ-TC-010
    fn set_fix(&mut self, slot: Slot, val: Val) -> R<()> {
        if self.fix.is_some() {
            return Err("only one relocatable operand per instruction".into());
        }
        self.fix = Some(Fixup { slot, val });
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-010
    /// A data/address immediate: constant, or placeholder + fixup. A floating-point literal
    /// (`F0 = 0.5`) gives its IEEE single-precision bits (the 32-bit `<data32>`, PGR type 17).
    fn data(&mut self, t: &[Tok]) -> R<i64> {
        match t {
            [Tok::Float(x)] => return Ok((*x as f32).to_bits() as i64),
            [Tok::P("-"), Tok::Float(x)] => return Ok((-*x as f32).to_bits() as i64),
            _ => {}
        }
        match self.val(t)? {
            // R2: a 32-bit field holds -2^31 .. 2^32-1 ("asm error data field max 32-bits",
            // PGR 2-11); nothing is truncated silently.
            Val::Abs(v) if !(-(1i64 << 31)..1i64 << 32).contains(&v) => Err(format!(
                "'{}' = {v:#x} does not fit in a 32-bit field (R2; PGR 2-11)",
                text(t)
            )),
            Val::Abs(v) => Ok(v),
            // R7: MR registers are not universal registers (PGR 10-30); a name like MRF here
            // would otherwise become a reference to an external symbol.
            Val::Sym { name, .. } if crate::restrict::is_mr_name(&name) => Err(format!(
                "{name} is not a universal register and cannot be moved this way (R7; PGR 10-30)"
            )),
            v => {
                self.set_fix(Slot::Data, v)?;
                Ok(0x7FFF_FFFF)
            }
        }
    }
    // TRLC-LINKS: REQ-TC-010
    /// PC-relative operand: same-section labels resolve now.
    fn rel(&mut self, t: &[Tok], slot: Slot) -> R<i32> {
        let v = self.val(t)?;
        let explicit_pc_offset = matches!(v, Val::Abs(_));
        match v {
            Val::Abs(n) if explicit_pc_offset => Ok(n as i32),
            Val::Sec { sec, off } if sec == self.cx.sec => Ok((off - self.cx.off) as i32),
            v => {
                // Placeholder 0 fits every PC-relative field; with no compute part the 24-bit
                // form comes first in the table, with one only the 6-bit form exists.
                self.set_fix(slot, v)?;
                Ok(0)
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `(PC, offset)` or `(Mm, Ii)`, if `t` is one of them.
    fn paren_target(&mut self, t: &[Tok]) -> R<Option<Target>> {
        let wrapped =
            t.first().is_some_and(|x| x.is_p("(")) && close_paren(t, 0) == Some(t.len() - 1);
        if !wrapped {
            return Ok(None);
        }
        let parts = split_commas(&t[1..t.len() - 1]);
        if parts.len() != 2 || parts[0].len() != 1 {
            return Ok(None);
        }
        if parts[0][0].is_kw("PC") {
            let r = self.rel(&parts[1], Slot::Target { pcrel: true })?;
            return Ok(Some(Target::Rel(r)));
        }
        Ok(indirect_target(&parts))
    }

    // TRLC-LINKS: REQ-TC-010
    fn target(&mut self, t: &[Tok]) -> R<Target> {
        if let Some(tg) = self.paren_target(t)? {
            return Ok(tg);
        }
        match self.val(t)? {
            Val::Abs(a) => Ok(Target::Abs(a as u32)),
            v => {
                self.set_fix(Slot::Target { pcrel: false }, v)?;
                Ok(Target::Abs(0xFF_FFFF))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// The address inside `DM(...)`/`PM(...)` (None: two parts that are no DAG address).
    fn mem_addr(&mut self, parts: &[Vec<Tok>]) -> R<Option<Addr>> {
        match parts {
            [a] => Ok(Some(Addr::Abs(self.data(a)? as u32))),
            [a, b] => self.mem_addr2(a, b),
            _ => Err("bad memory address".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn mem_addr2(&mut self, a: &[Tok], b: &[Tok]) -> R<Option<Addr>> {
        Ok(match dag_addr(a, b) {
            Some(DagAddr::Reg(addr)) => Some(addr),
            Some(DagAddr::PostImm(i)) => Some(Addr::PostImm {
                i,
                imm: self.data(b)? as i32,
            }),
            Some(DagAddr::PreImm(i)) => Some(Addr::PreImm {
                i,
                imm: self.data(a)? as i32,
            }),
            None => None,
        })
    }

    // TRLC-LINKS: REQ-TC-010
    /// `DM(...)` / `PM(...)`: returns (pm, addr, index after the closing paren).
    fn mem(&mut self, t: &[Tok]) -> R<Option<(bool, Addr, usize)>> {
        let Some(pm) = mem_space(t) else {
            return Ok(None);
        };
        let close = close_paren(t, 1).ok_or("missing ')'")?;
        let parts = split_commas(&t[2..close]);
        let addr = self
            .mem_addr(&parts)?
            .ok_or_else(|| format!("bad memory address '{}'", text(&t[..=close])))?;
        Ok(Some((pm, addr, close + 1)))
    }

    // TRLC-LINKS: REQ-TC-010
    fn lw(&self, t: &[Tok]) -> R<bool> {
        match t {
            [] => Ok(false),
            [a, b, c] if a.is_p("(") && b.is_kw("LW") && c.is_p(")") => Ok(true),
            _ => Err(format!("unexpected '{}'", text(t))),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// A data move part, if `t` is one.
    fn mv(&mut self, t: &[Tok]) -> R<Option<Move>> {
        if let Some(m) = self.mem(t)? {
            return self.store(t, m).map(Some);
        }
        self.load(t)
    }

    // TRLC-LINKS: REQ-TC-010
    /// `DM(...) = ureg|data [(LW)]`, the memory operand already parsed.
    fn store(&mut self, t: &[Tok], (pm, addr, k): (bool, Addr, usize)) -> R<Move> {
        if !t.get(k).is_some_and(|x| x.is_p("=")) {
            return Err(format!(
                "'=' expected after memory operand in '{}'",
                text(t)
            ));
        }
        let rest = &t[k + 1..];
        let (body, lw) = if rest.len() >= 3 && rest[rest.len() - 2].is_kw("LW") {
            (&rest[..rest.len() - 3], self.lw(&rest[rest.len() - 3..])?)
        } else {
            (rest, false)
        };
        let reg = match body {
            [r] if ureg_of(r).is_some() => MoveReg::Reg(ureg_of(r).unwrap()),
            e => MoveReg::Imm(self.data(e)? as u32),
        };
        Ok(Move {
            pm,
            write: true,
            addr,
            reg,
            lw,
        })
    }

    // TRLC-LINKS: REQ-TC-010
    /// `ureg = DM(...) [(LW)]`, if `t` is one.
    fn load(&mut self, t: &[Tok]) -> R<Option<Move>> {
        if t.len() < 3 || !t[1].is_p("=") {
            return Ok(None);
        }
        let Some(r) = ureg_of(&t[0]) else {
            return Ok(None);
        };
        let Some((pm, addr, k)) = self.mem(&t[2..])? else {
            return Ok(None);
        };
        let lw = self.lw(&t[2 + k..])?;
        Ok(Some(Move {
            pm,
            write: false,
            addr,
            reg: MoveReg::Reg(r),
            lw,
        }))
    }

    // TRLC-LINKS: REQ-TC-010
    /// Compute operation over `t`, if it matches a pattern.
    fn compute(&mut self, t: &[Tok]) -> R<Option<Op>> {
        for p in cpat::patterns() {
            let Some(m) = cpat::match_pattern(p, t) else {
                continue;
            };
            match self.compute_op(p, &m, t) {
                Ok(op) => return Ok(Some(op)),
                Err(e) => self.late = Some(e),
            }
        }
        Ok(None)
    }

    // TRLC-LINKS: REQ-TC-010
    fn compute_op(&self, p: &cpat::Pattern, m: &cpat::Match, t: &[Tok]) -> R<Op> {
        match &p.skel {
            Skel::Compute(c) => {
                let c = cpat::remap(*c, &m.regs);
                if !cpat::mf_ranges_ok(&c) {
                    return Err(format!(
                        "multifunction operands must be R0-R3, R4-R7 (multiplier) and R8-R11, R12-R15 (ALU): '{}'",
                        text(t)
                    ));
                }
                Ok(Op::Compute(c))
            }
            Skel::ShiftImm(op) => self.shift_imm(*op, m),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn shift_imm(&self, op: sharc_isa::compute::ShiftOp, m: &cpat::Match) -> R<Op> {
        let rn = m.regs.get(&13).copied().unwrap_or(0);
        let rx = m.regs.get(&14).copied().unwrap_or(0);
        let data12 = match op.imm_kind() {
            ShiftImmKind::BitLen => self.bit_len(&m.imm)?,
            kind => {
                let v = self.konst(&m.imm)?;
                ShiftImm::canonical_data12(kind, v as i32)
                    .ok_or_else(|| format!("shift immediate {v} out of range"))?
            }
        };
        Ok(Op::ShiftImm(ShiftImm::Op { op, rn, rx, data12 }))
    }

    // TRLC-LINKS: REQ-TC-010
    /// `<bit6>:<len6>` as the 12-bit field.
    fn bit_len(&self, imm: &[Tok]) -> R<u16> {
        let k = imm
            .iter()
            .position(|x| x.is_p(":"))
            .ok_or("expected <bit6>:<len6>")?;
        let b = self.konst(&imm[..k])?;
        let l = self.konst(&imm[k + 1..])?;
        if !(0..64).contains(&b) || !(0..64).contains(&l) {
            return Err("bit6/len6 out of range 0..63".into());
        }
        Ok((l << 6 | b) as u16)
    }
}

// TRLC-LINKS: REQ-TC-010
/// `DM(` / `PM(`: whether the memory operand is program memory.
fn mem_space(t: &[Tok]) -> Option<bool> {
    let pm = match t.first() {
        Some(x) if x.is_kw("DM") => false,
        Some(x) if x.is_kw("PM") => true,
        _ => return None,
    };
    t.get(1).is_some_and(|x| x.is_p("(")).then_some(pm)
}

// TRLC-LINKS: REQ-TC-010
fn join(parts: &[Vec<Tok>]) -> Vec<Tok> {
    let mut v = Vec::new();
    for (k, p) in parts.iter().enumerate() {
        if k > 0 {
            v.push(Tok::P(","));
        }
        v.extend(p.iter().cloned());
    }
    v
}

// TRLC-LINKS: REQ-TC-010
fn base(kind: Kind) -> Insn {
    Insn {
        form: sharc_isa::FormId::T1a,
        cond: Cond::TRUE,
        op: Op::None,
        mv: [None, None],
        kind,
        reserved: 0,
    }
}

// TRLC-LINKS: REQ-TC-010
/// The SIMD notation of PGR ch. 9 (e.g. 9-10, 9-33) after `IF`: `IF PEx COND` and `IF (PEx
/// AND PEy COND)` name the explicit operation of the same encoding as `IF COND`; the PEy
/// operation is implied by the hardware in SIMD mode and has no syntax of its own. Returns the
/// rest and whether a `)` must close the condition.
fn simd_prefix(t: &[Tok]) -> R<(&[Tok], bool)> {
    if t.first().is_some_and(|x| x.is_kw("PEx")) {
        return Ok((&t[1..], false));
    }
    if t.first().is_some_and(|x| x.is_kw("PEy")) {
        return Err("'IF PEy COND' is the implied PEy operation (PGR 9-10); write 'IF COND' (or 'IF PEx COND')".into());
    }
    let words = ["PEx", "AND", "PEy"];
    let both = t.len() > 3 && t[0].is_p("(") && t[1..4].iter().zip(words).all(|(x, w)| x.is_kw(w));
    Ok(if both { (&t[4..], true) } else { (t, false) })
}

// TRLC-LINKS: REQ-TC-010
/// `IF [NOT] COND` (with the SIMD notation): the condition and the rest of the instruction.
fn parse_cond(t: &[Tok]) -> R<(Cond, &[Tok])> {
    if !t.first().is_some_and(|x| x.is_kw("IF")) {
        return Ok((Cond::TRUE, t));
    }
    let (t, close) = simd_prefix(&t[1..])?;
    let n = if t.first().is_some_and(|x| x.is_kw("NOT")) {
        2
    } else {
        1
    };
    if t.len() < n {
        return Err("condition expected after IF".into());
    }
    let cond = Cond::parse_if(&text(&t[..n]))
        .ok_or_else(|| format!("unknown condition '{}'", text(&t[..n])))?;
    let t = &t[n..];
    if !close {
        return Ok((cond, t));
    }
    if !t.first().is_some_and(|x| x.is_p(")")) {
        return Err("')' expected after 'IF (PEx AND PEy COND'".into());
    }
    Ok((cond, &t[1..]))
}

// TRLC-LINKS: REQ-TC-010
/// Parse one instruction (without the terminating `;`).
pub fn parse(toks: &[Tok], cx: &Ctx) -> R<(Insn, Option<Fixup>)> {
    let mut p = P {
        cx,
        fix: None,
        late: None,
    };
    let (cond, t) = parse_cond(toks)?;
    if t.is_empty() {
        return Err("empty instruction".into());
    }
    let parts = split_commas(t);
    if parts.iter().any(|p| p.is_empty()) {
        return Err("empty part between commas".into());
    }
    let kw = parts[0][0]
        .id()
        .map(|s| s.to_ascii_uppercase())
        .unwrap_or_default();
    let found = match single_word(&kw, t.len()) {
        Some(k) => Some(base(k)),
        None => keyword_insn(&mut p, &kw, &parts)?,
    };
    let mut i = match found {
        Some(i) => i,
        None => generic(&mut p, &parts)?,
    };
    i.cond = cond;
    Ok((i, p.fix))
}

// TRLC-LINKS: REQ-TC-010
/// `NOP`, `IDLE`, `EMUIDLE`, `RFRAME` alone.
fn single_word(kw: &str, len: usize) -> Option<Kind> {
    if len != 1 {
        return None;
    }
    match kw {
        "NOP" => Some(Kind::Nop),
        "IDLE" => Some(Kind::Idle),
        "EMUIDLE" => Some(Kind::EmuIdle),
        "RFRAME" => Some(Kind::Rframe),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010
/// An instruction named by its first keyword (None: parse it as a generic instruction).
fn keyword_insn(p: &mut P, kw: &str, parts: &[Vec<Tok>]) -> R<Option<Insn>> {
    match kw {
        "JUMP" | "CALL" => branch(p, kw, parts).map(Some),
        "RTS" | "RTI" => ret(p, kw, parts).map(Some),
        "LCNTR" => lcntr(p, parts),
        "CJUMP" if parts.len() == 1 => cjump(p, &parts[0]).map(Some),
        _ => other_keyword(p, kw, parts),
    }
}

// TRLC-LINKS: REQ-TC-010
fn other_keyword(p: &mut P, kw: &str, parts: &[Vec<Tok>]) -> R<Option<Insn>> {
    match kw {
        "DO" if parts.len() == 1 => do_loop(p, &parts[0]).map(Some),
        "BIT" if parts.len() == 1 => bit(p, &parts[0]).map(Some),
        "PUSH" | "POP" | "FLUSH" => stack(parts).map(Some),
        _ => Ok(None),
    }
}

// TRLC-LINKS: REQ-TC-010
fn branch(p: &mut P, kw: &str, parts: &[Vec<Tok>]) -> R<Insn> {
    let (tt, mods) = strip_mods(&parts[0][1..], &["DB", "LA", "CI"])?;
    let target = p.target(tt)?;
    let (els, op, mv) = tail(p, &parts[1..], true)?;
    let mut ins = base(Kind::Branch {
        call: kw == "CALL",
        la: mods.iter().any(|m| m == "LA"),
        db: mods.iter().any(|m| m == "DB"),
        ci: mods.iter().any(|m| m == "CI"),
        els,
        target,
    });
    ins.op = op;
    ins.mv[0] = mv;
    Ok(ins)
}

// TRLC-LINKS: REQ-TC-010
fn ret(p: &mut P, kw: &str, parts: &[Vec<Tok>]) -> R<Insn> {
    let (rest, mods) = strip_mods(&parts[0][1..], &["DB", "LR"])?;
    if !rest.is_empty() {
        return Err(format!("unexpected '{}'", text(rest)));
    }
    let (els, op, _) = tail(p, &parts[1..], false)?;
    let mut ins = base(Kind::Return {
        rti: kw == "RTI",
        db: mods.iter().any(|m| m == "DB"),
        lr: mods.iter().any(|m| m == "LR"),
        els,
    });
    ins.op = op;
    Ok(ins)
}

// TRLC-LINKS: REQ-TC-010
/// `LCNTR = count, DO ... UNTIL ...` (None: not this form).
fn lcntr(p: &mut P, parts: &[Vec<Tok>]) -> R<Option<Insn>> {
    let first = &parts[0];
    if !first.get(1).is_some_and(|x| x.is_p("=")) || parts.len() != 2 {
        return Ok(None);
    }
    let count = match &first[2..] {
        [r] if ureg_of(r).is_some() => LoopCount::Ureg(ureg_of(r).unwrap()),
        e => loop_count(p, e)?,
    };
    let (rel, term) = parse_do(p, &parts[1])?;
    Ok(Some(base(Kind::Do {
        count: Some(count),
        term,
        rel,
    })))
}

// TRLC-LINKS: REQ-TC-010
/// An LCNTR immediate (or a symbol, fixed up).
fn loop_count(p: &mut P, e: &[Tok]) -> R<LoopCount> {
    match p.val(e)? {
        Val::Abs(n) if !(0..=0xFFFF).contains(&n) => {
            Err(format!("loop count {n} out of range 0..65535"))
        }
        Val::Abs(n) => Ok(LoopCount::Imm(n as u16)),
        v => {
            p.set_fix(Slot::LoopCount, v)?;
            Ok(LoopCount::Imm(0xFFFF))
        }
    }
}

// TRLC-LINKS: REQ-TC-010
fn do_loop(p: &mut P, first: &[Tok]) -> R<Insn> {
    let (rel, term) = parse_do(p, first)?;
    Ok(base(Kind::Do {
        count: None,
        term,
        rel,
    }))
}

// TRLC-LINKS: REQ-TC-010
fn bit_op(w: Option<&str>) -> Option<BitOp> {
    match w {
        Some("SET") => Some(BitOp::Set),
        Some("CLR") => Some(BitOp::Clr),
        Some("TGL") => Some(BitOp::Tgl),
        Some("TST") => Some(BitOp::Tst),
        Some("XOR") => Some(BitOp::Xor),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010
fn bit(p: &mut P, first: &[Tok]) -> R<Insn> {
    let w = first
        .get(1)
        .and_then(|x| x.id())
        .map(|s| s.to_ascii_uppercase());
    let op = bit_op(w.as_deref()).ok_or("BIT SET|CLR|TGL|TST|XOR expected")?;
    let sreg = first
        .get(2)
        .and_then(ureg_of)
        .ok_or("system register expected")?;
    let data = p.data(&first[3..])? as u32;
    Ok(base(Kind::Bit { op, sreg, data }))
}

/// The type 20 stack operations, in the order of [`stack_flag`].
const STACK_WORDS: [[&str; 2]; 7] = [
    ["PUSH", "LOOP"],
    ["POP", "LOOP"],
    ["PUSH", "STS"],
    ["POP", "STS"],
    ["PUSH", "PCSTK"],
    ["POP", "PCSTK"],
    ["FLUSH", "CACHE"],
];

// TRLC-LINKS: REQ-TC-010
/// The flag of a type 20 stack operation written as `w`.
fn stack_flag<'s>(s: &'s mut StackOps, w: &[&str]) -> Option<&'s mut bool> {
    let k = STACK_WORDS.iter().position(|x| x[..] == *w)?;
    let flags = [
        &mut s.push_loop,
        &mut s.pop_loop,
        &mut s.push_sts,
        &mut s.pop_sts,
        &mut s.push_pc,
        &mut s.pop_pc,
        &mut s.flush_cache,
    ];
    flags.into_iter().nth(k)
}

// TRLC-LINKS: REQ-TC-010
fn stack(parts: &[Vec<Tok>]) -> R<Insn> {
    let mut s = StackOps::default();
    for part in parts {
        let w: Vec<String> = part
            .iter()
            .map(|x| x.to_string().to_ascii_uppercase())
            .collect();
        let w: Vec<&str> = w.iter().map(String::as_str).collect();
        let f = stack_flag(&mut s, &w).ok_or_else(|| format!("cannot parse '{}'", text(part)))?;
        if *f {
            return Err(format!("'{}' given twice", text(part)));
        }
        *f = true;
    }
    Ok(base(Kind::Stack(s)))
}

// TRLC-LINKS: REQ-TC-010
fn cjump(p: &mut P, first: &[Tok]) -> R<Insn> {
    let (tt, mods) = strip_mods(&first[1..], &["DB"])?;
    if mods != ["DB"] {
        return Err("CJUMP requires (DB) (PGR 9-73)".into());
    }
    Ok(base(Kind::Cjump(p.target(tt)?)))
}

// TRLC-LINKS: REQ-TC-010
/// A compute over the first one to three parts (multifunction computes span up to three comma
/// parts, longest first): the operation and the parts it took.
fn try_compute(p: &mut P, parts: &[Vec<Tok>]) -> R<Option<(Op, usize)>> {
    for n in (1..=3.min(parts.len())).rev() {
        if let Some(o) = p.compute(&join(&parts[..n]))? {
            p.late = None;
            return Ok(Some((o, n)));
        }
    }
    Ok(None)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The parse error of a part nothing matched.
fn cannot_parse(p: &mut P, t: &[Tok]) -> String {
    p.late
        .take()
        .unwrap_or_else(|| format!("cannot parse '{}'", text(t)))
}

// TRLC-LINKS: REQ-TC-010
/// A leading `ELSE` removed from the parts (true if there was one).
fn strip_else(parts: &[Vec<Tok>]) -> (bool, Vec<Vec<Tok>>) {
    let mut parts: Vec<Vec<Tok>> = parts.to_vec();
    let els = parts
        .first()
        .is_some_and(|t| t.first().is_some_and(|x| x.is_kw("ELSE")));
    if els {
        parts[0].remove(0);
    }
    (els, parts)
}

// TRLC-LINKS: REQ-TC-010
/// Parts after a branch or return: `[ELSE] compute` (a multifunction spans several parts),
/// and for branches a data move.
fn tail(p: &mut P, parts: &[Vec<Tok>], allow_move: bool) -> R<(bool, Op, Option<Move>)> {
    let (els, parts) = strip_else(parts);
    let mut op = Op::None;
    let mut mv = None;
    let mut k = 0;
    while k < parts.len() {
        let c = if op == Op::None {
            try_compute(p, &parts[k..])?
        } else {
            None
        };
        if let Some((o, n)) = c {
            op = o;
            k += n;
            continue;
        }
        let m = if allow_move && mv.is_none() {
            p.mv(&parts[k])?
        } else {
            None
        };
        if m.is_none() {
            return Err(cannot_parse(p, &parts[k]));
        }
        mv = m;
        k += 1;
    }
    Ok((els, op, mv))
}

// TRLC-LINKS: REQ-TC-010
/// The loop end of `DO tgt UNTIL`: `(PC, offset)` or a label.
fn do_target(p: &mut P, tgt: &[Tok]) -> R<i32> {
    let pc = tgt.first().is_some_and(|x| x.is_p("(")) && tgt.get(1).is_some_and(|x| x.is_kw("PC"));
    if !pc {
        return do_label(p, tgt);
    }
    let parts = split_commas(&tgt[1..tgt.len() - 1]);
    if parts.len() != 2 || !tgt.last().unwrap().is_p(")") {
        return Err("DO (PC, offset) expected".into());
    }
    p.rel(&parts[1], Slot::LoopEnd)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-131
fn do_label(p: &mut P, tgt: &[Tok]) -> R<i32> {
    match p.val(tgt)? {
        Val::Sec { sec, off } if sec == p.cx.sec => Ok((off - p.cx.off) as i32),
        Val::Abs(_) => {
            Err("DO needs a label or (PC, offset) (the loop end is PC-relative, PGR 10-18)".into())
        }
        v => {
            p.set_fix(Slot::LoopEnd, v)?;
            // SHARC+: a 23-bit offset (PRM 15-23); pass 2 rejects the relocation
            Ok(if p.cx.cpu.has_dp() {
                0x3F_FFFF
            } else {
                0x7F_FFFF
            })
        }
    }
}

// TRLC-LINKS: REQ-TC-010
fn parse_do(p: &mut P, t: &[Tok]) -> R<(i32, Cond)> {
    if !t.first().is_some_and(|x| x.is_kw("DO")) {
        return Err("DO expected".into());
    }
    let u = t
        .iter()
        .position(|x| x.is_kw("UNTIL"))
        .ok_or("UNTIL expected")?;
    let rel = do_target(p, &t[1..u])?;
    let term = Cond::parse_term(&text(&t[u + 1..]))
        .ok_or_else(|| format!("unknown termination '{}'", text(&t[u + 1..])))?;
    Ok((rel, term))
}

// TRLC-LINKS: REQ-TC-010
/// `Rd <-> Sc`, if `t` is a swap.
fn swap(t: &[Tok]) -> R<Option<Kind>> {
    if t.len() != 3 || !t[1].is_p("<->") {
        return Ok(None);
    }
    match (ureg_of(&t[0]), ureg_of(&t[2])) {
        (Some(a), Some(b)) if a.0 >> 4 == 0 && b.0 >> 4 == 5 => Ok(Some(Kind::Swap {
            dreg: a.0 & 15,
            cdreg: b.0 & 15,
        })),
        _ => Err(format!("'{}': swap is Rn <-> Sn (PGR 9-52)", text(t))),
    }
}

// TRLC-LINKS: REQ-TC-010
fn is_modify_kw(x: &Tok) -> bool {
    x.is_kw("MODIFY") || x.is_kw("BITREV")
}

// TRLC-LINKS: REQ-TC-010
/// The optional `Id =` of a MODIFY / BITREV, and the rest.
fn modify_dest(t: &[Tok]) -> (Option<u8>, &[Tok]) {
    let assign = t.len() > 2 && t[1].is_p("=");
    if assign && ireg(&t[0]).is_some() && is_modify_kw(&t[2]) {
        (ireg(&t[0]), &t[2..])
    } else {
        (None, t)
    }
}

// TRLC-LINKS: REQ-TC-010
/// The two arguments of `MODIFY(Ii, Mm|imm)`.
fn modify_args(body: &[Tok]) -> Option<Vec<Vec<Tok>>> {
    let paren =
        body.get(1).is_some_and(|x| x.is_p("(")) && close_paren(body, 1) == Some(body.len() - 1);
    if !paren {
        return None;
    }
    let args = split_commas(&body[2..body.len() - 1]);
    (args.len() == 2 && args[0].len() == 1).then_some(args)
}

// TRLC-LINKS: REQ-TC-010
/// MODIFY / BITREV, with optional `Id =`, if `t` is one.
fn modify(p: &mut P, t: &[Tok]) -> R<Option<Kind>> {
    let (id, body) = modify_dest(t);
    if !body.first().is_some_and(is_modify_kw) {
        return Ok(None);
    }
    let bitrev = body[0].is_kw("BITREV");
    let args =
        modify_args(body).ok_or_else(|| format!("'{}': MODIFY(Ii, Mm|imm) expected", text(t)))?;
    let is = ireg(&args[0][0]).ok_or("I register expected")?;
    let (m, imm) = match args[1].as_slice() {
        [x] if mreg(x).is_some() => (mreg(x), 0),
        e => (None, p.data(e)? as i32),
    };
    Ok(Some(Kind::Modify {
        is,
        id: id.unwrap_or(is),
        m,
        imm,
        bitrev,
    }))
}

// TRLC-LINKS: REQ-TC-010
/// `ureg = ureg` / `ureg = data`, if `t` is one.
fn ureg_assign(p: &mut P, t: &[Tok]) -> R<Option<Kind>> {
    if t.len() < 3 || !t[1].is_p("=") {
        return Ok(None);
    }
    let Some(dst) = ureg_of(&t[0]) else {
        return Ok(None);
    };
    let src = if t.len() == 3 { ureg_of(&t[2]) } else { None };
    if let Some(src) = src {
        return Ok(Some(Kind::UregMove { dst, src }));
    }
    let data = p.data(&t[2..])? as u32;
    Ok(Some(Kind::LoadImm { dst, data }))
}

// TRLC-LINKS: REQ-TC-010
/// A register transfer or modify of a generic instruction, if `t` is one.
fn reg_kind(p: &mut P, t: &[Tok]) -> R<Option<Kind>> {
    if let Some(k) = swap(t)? {
        return Ok(Some(k));
    }
    if let Some(k) = modify(p, t)? {
        return Ok(Some(k));
    }
    ureg_assign(p, t)
}

/// The parts of a generic instruction parsed so far.
struct Generic {
    op: Op,
    moves: Vec<Move>,
    kind: Kind,
}

impl Generic {
    // TRLC-LINKS: REQ-TC-010
    fn set_kind(&mut self, nk: Kind) -> R<()> {
        if self.kind != Kind::Plain {
            return Err("two register transfers/modifies in one instruction".into());
        }
        self.kind = nk;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-010
    /// One part that is not a compute (false: nothing matched).
    fn part(&mut self, p: &mut P, t: &[Tok], nparts: usize) -> R<bool> {
        if let Some(m) = p.mv(t)? {
            self.moves.push(m);
            return Ok(true);
        }
        if let Some(k) = reg_kind(p, t)? {
            self.set_kind(k)?;
            return Ok(true);
        }
        let nop = t.len() == 1 && t[0].is_kw("NOP") && nparts == 1;
        if nop {
            self.kind = Kind::Nop;
        }
        Ok(nop)
    }

    // TRLC-LINKS: REQ-TC-010
    fn finish(mut self) -> R<Insn> {
        if self.moves.len() > 2 {
            return Err("at most two data moves".into());
        }
        // Type 1 order: DM move first, PM second.
        self.moves.sort_by_key(|m| m.pm);
        let mut i = base(self.kind);
        i.op = self.op;
        for (n, m) in self.moves.into_iter().enumerate() {
            i.mv[n] = Some(m);
        }
        Ok(i)
    }
}

// TRLC-LINKS: REQ-TC-010
fn generic(p: &mut P, parts: &[Vec<Tok>]) -> R<Insn> {
    let mut g = Generic {
        op: Op::None,
        moves: Vec::new(),
        kind: Kind::Plain,
    };
    let mut k = 0;
    while k < parts.len() {
        let c = if g.op == Op::None {
            try_compute(p, &parts[k..])?
        } else {
            None
        };
        if let Some((o, n)) = c {
            g.op = o;
            k += n;
            continue;
        }
        let t = &parts[k];
        k += 1;
        // a compute with a bad operand is reported as that, not as the move it is not either
        match g.part(p, t, parts.len()) {
            Ok(true) => {}
            Ok(false) => return Err(cannot_parse(p, t)),
            Err(e) => return Err(p.late.take().unwrap_or(e)),
        }
    }
    g.finish()
}

// TRLC-LINKS: REQ-TC-010
/// Fields that may carry a relocation, per slot, in preference order.
fn slot_fields(s: Slot) -> &'static [F] {
    match s {
        Slot::Target { pcrel: false } => &[F::Addr24],
        Slot::Target { pcrel: true } => &[F::Rel24, F::Rel6],
        Slot::LoopEnd => &[F::Rel24],
        Slot::Data => &[F::Data32, F::Addr32, F::Data16, F::Data7, F::Data6],
        Slot::LoopCount => &[F::Count16, F::Data16],
    }
}

// TRLC-LINKS: REQ-TC-010
fn field_mask(hi: u8, lo: u8) -> u64 {
    ((1u64 << (hi - lo + 1)) - 1) << lo
}

// TRLC-LINKS: REQ-TC-010
/// Full compute operation -> the type 2c short compute with the same meaning.
fn short_computes() -> &'static std::collections::HashMap<Compute, ShortCompute> {
    static M: std::sync::OnceLock<std::collections::HashMap<Compute, ShortCompute>> =
        std::sync::OnceLock::new();
    M.get_or_init(|| {
        let mut m = std::collections::HashMap::new();
        let all = (0..16u8).flat_map(|op| {
            (0..16u8).flat_map(move |rn| (0..16u8).map(move |rx| ShortCompute { op, rn, rx }))
        });
        for s in all {
            m.entry(s.to_compute()).or_insert(s);
        }
        m
    })
}

// TRLC-LINKS: REQ-TC-010
/// Width of the relocatable field a form offers for `slot` (0 = none).
fn slot_width(f: &sharc_isa::insn::Form, slot: Slot) -> u8 {
    slot_fields(slot)
        .iter()
        .find_map(|want| {
            f.fields
                .iter()
                .find(|e| e.0 == *want)
                .map(|e| e.1 - e.2 + 1)
        })
        .unwrap_or(0)
}

// TRLC-LINKS: REQ-TC-010
/// The instruction and, in VISA space, its type 2c short-compute variant (PGR 12-12).
fn candidates(t: TInsn, space: Space) -> Vec<TInsn> {
    let mut cands = vec![t];
    let Op::Compute(c) = t.insn.op else {
        return cands;
    };
    if space != Space::Visa {
        return cands;
    }
    if let Some(&sc) = short_computes().get(&c) {
        let mut s = t;
        s.insn.op = Op::Short(sc);
        cands.push(s);
    }
    cands
}

/// A form choice: the encoded word, the instruction and its rank (smaller is better).
type Choice = (u64, TInsn, (i32, u8));

/// What [`select`] chooses for.
struct Sel {
    /// The core of the target: only its forms take part.
    core: Cores,
    space: Space,
    long_only: bool,
    fix: Option<Slot>,
}

impl Sel {
    // TRLC-LINKS: REQ-TC-010
    fn space_ok(&self, f: &sharc_isa::insn::Form) -> bool {
        match (f.spaces, self.space) {
            (Spaces::VisaOnly, Space::Isa) | (Spaces::IsaOnly, Space::Visa) => false,
            _ => !(self.long_only && f.size != 3),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// Instruction `i` in form `f`, if its encoding decodes back to it and has the field.
    fn try_form(&self, mut i: TInsn, f: &sharc_isa::insn::Form) -> Option<Choice> {
        i.insn.form = f.id;
        let w = i.encode().ok()?;
        if target::decode(w, self.space, i.cpu).as_ref() != Ok(&i) {
            return None;
        }
        let rank = (
            self.fix.map(|s| -(slot_width(f, s) as i32)).unwrap_or(0),
            f.size,
        );
        if self.fix.is_some_and(|s| slot_width(f, s) == 0) {
            return None;
        }
        Some((w, i, rank))
    }

    // TRLC-LINKS: REQ-TC-010
    /// The best form of `i`, if better than `best`.
    fn best_of(&self, i: TInsn, best: &mut Option<Choice>) {
        let forms = FORMS.iter().filter(|f| f.cores.has(self.core));
        for f in forms.filter(|f| self.space_ok(f)) {
            let Some(c) = self.try_form(i, f) else {
                continue;
            };
            if best.as_ref().is_none_or(|b| c.2 < b.2) {
                *best = Some(c);
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-010
/// Choose the form: among the forms of the code space whose encoding decodes back to the same
/// instruction, the shortest (VISA), and with a symbolic operand the one with the widest field
/// for it (its value is only known at link time); ties in table order. So the decoder is the
/// referee of every encoding.
/// Only the forms of the target's core take part, decoded for it.
pub fn select(t: TInsn, (space, long_only): (Space, bool), fix: Option<Slot>) -> R<(u64, TInsn)> {
    let sel = Sel {
        core: t.cpu.core().cores(),
        space,
        long_only,
        fix,
    };
    let mut best: Option<Choice> = None;
    for i in candidates(t, space) {
        sel.best_of(i, &mut best);
    }
    best.map(|(w, i, _)| (w, i)).ok_or_else(|| {
        "no encoding for this operand combination (check register groups, DAG1/DAG2 and immediate ranges)".into()
    })
}

// TRLC-LINKS: REQ-TC-010
/// Parse, select the form and describe the relocation (if any).
pub fn assemble(toks: &[Tok], cx: &Ctx) -> R<Assembled> {
    let (t, fix) = crate::plus::parse(toks, cx)?;
    let (mut word, t) = select(t, (cx.space, cx.long_only), fix.as_ref().map(|f| f.slot))?;
    let size = form(t.insn.form).size;
    let mut reloc = None;
    if let Some(fx) = fix {
        let f = form(t.insn.form);
        let pcrel = matches!(fx.slot, Slot::Target { pcrel: true } | Slot::LoopEnd);
        let (hi, lo) = slot_fields(fx.slot)
            .iter()
            .find_map(|want| f.fields.iter().find(|e| e.0 == *want).map(|e| (e.1, e.2)))
            .ok_or("symbolic operand in a form without an address/data field")?;
        word &= !field_mask(hi, lo);
        reloc = Some((lo, hi - lo + 1, pcrel, fx.val));
    }
    Ok(Assembled {
        word,
        size,
        insn: t.insn,
        ext: t.ext,
        reloc,
    })
}

#[cfg(test)]
mod tests;
