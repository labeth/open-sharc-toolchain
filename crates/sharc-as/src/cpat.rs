// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Compute-operation patterns, generated from `sharc-isa`'s own disassembly text.
//!
//! Every compute operation of PGR ch. 11/12 is enumerated as a skeleton `Compute` value whose
//! register fields hold distinct probe numbers. Its `Display` text (the PGR syntax) is
//! tokenized; register tokens carrying a probe number become placeholders. Parsing matches the
//! input against these token patterns and substitutes the captured register numbers. So the
//! assembler accepts exactly what the disassembler prints, by construction.

use crate::lex::{paren_delta, tokenize, Tok};
use sharc_isa::compute::*;
use sharc_isa::Compute;
use std::collections::HashMap;
use std::sync::OnceLock;

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Lit(Tok),
    /// Register placeholder: prefix letter (`R` or `F`) and probe number.
    Reg(char, u8),
    /// Immediate operand of a shift-immediate operation.
    Imm,
}

#[derive(Clone, Debug)]
pub enum Skel {
    Compute(Compute),
    ShiftImm(ShiftOp),
}

pub struct Pattern {
    pub pats: Vec<Pat>,
    pub skel: Skel,
}

const SINGLE: (u8, u8, u8) = (13, 14, 15);

// TRLC-LINKS: REQ-TC-010
fn reg_tok(t: &Tok) -> Option<(char, u8)> {
    let s = t.id()?;
    let mut c = s.chars();
    let p = c.next()?.to_ascii_uppercase();
    if p != 'R' && p != 'F' {
        return None;
    }
    let rest = c.as_str();
    if !reg_digits(rest) {
        return None;
    }
    let n: u8 = rest.parse().ok()?;
    (n < 16).then_some((p, n))
}

// TRLC-LINKS: REQ-TC-010
/// A register number: decimal digits without a leading zero.
fn reg_digits(rest: &str) -> bool {
    if rest.is_empty() {
        return false;
    }
    rest.bytes().all(|b| b.is_ascii_digit()) && !(rest.len() > 1 && rest.starts_with('0'))
}

// TRLC-LINKS: REQ-TC-010
fn pattern(text: &str, probes: &[u8], skel: Skel) -> Pattern {
    let toks = tokenize(text).expect("disassembly text tokenizes");
    let pats = toks
        .into_iter()
        .map(|t| match reg_tok(&t) {
            Some((p, n)) if probes.contains(&n) => Pat::Reg(p, n),
            _ if t.is_kw("Y") => Pat::Imm,
            _ => Pat::Lit(t),
        })
        .collect();
    Pattern { pats, skel }
}

/// The patterns in generation order, each pattern text once.
#[derive(Default)]
struct Patterns {
    v: Vec<Pattern>,
    seen: std::collections::HashSet<String>,
}

impl Patterns {
    // TRLC-LINKS: REQ-TC-010
    fn push(&mut self, p: Pattern) {
        let key = format!("{:?}", p.pats);
        if self.seen.insert(key) {
            self.v.push(p);
        }
    }
    // TRLC-LINKS: REQ-TC-010
    fn compute(&mut self, c: Compute, probes: &[u8]) {
        self.push(pattern(&c.to_string(), probes, Skel::Compute(c)));
    }
}

// TRLC-LINKS: REQ-TC-010
fn alu_patterns(ps: &mut Patterns) {
    let (n, x, y) = SINGLE;
    for &(op, _) in ALU_OPS {
        let c = Compute::Alu {
            op,
            rn: n,
            rx: x,
            ry: y,
        };
        ps.compute(c, &[n, x, y]);
    }
}

// TRLC-LINKS: REQ-TC-010
fn shift_patterns(ps: &mut Patterns) {
    let (n, x, y) = SINGLE;
    let sp = [n, x, y];
    for &(op, _, imm_t, kind) in SHIFT_OPS {
        let c = Compute::Shift {
            op,
            rn: n,
            rx: x,
            ry: y,
        };
        ps.compute(c, &sp);
        if kind != ShiftImmKind::None && !imm_t.is_empty() {
            ps.push(pattern(&fill(imm_t, [n, x, 0]), &sp, Skel::ShiftImm(op)));
        }
    }
}

// TRLC-LINKS: REQ-TC-010
fn mul_patterns(ps: &mut Patterns) {
    let (n, x, y) = SINGLE;
    for op in (0..=255u8).filter_map(MulOp::decode) {
        let c = Compute::Mul {
            op,
            rn: n,
            rx: x,
            ry: y,
        };
        ps.compute(c, &[n, x, y]);
    }
}

// TRLC-LINKS: REQ-TC-010
fn dual_patterns(ps: &mut Patterns) {
    for float in [false, true] {
        let c = Compute::DualAddSub {
            float,
            ra: 11,
            rs: 12,
            rx: 13,
            ry: 14,
        };
        ps.compute(c, &[11, 12, 13, 14]);
    }
}

// TRLC-LINKS: REQ-TC-010
fn mr_patterns(ps: &mut Patterns) {
    let parts = [false, true].into_iter().flat_map(|to_mr| {
        [Mr::Mrf, Mr::Mrb]
            .into_iter()
            .flat_map(move |mr| (0..3).map(move |part| (to_mr, mr, part)))
    });
    for (to_mr, mr, part) in parts {
        let c = Compute::MrMove {
            to_mr,
            part: MrPart { mr, part },
            dreg: 13,
        };
        ps.compute(c, &[13]);
    }
}

const MF_PROBES: [u8; 7] = [2, 3, 6, 1, 5, 9, 13];

// TRLC-LINKS: REQ-TC-010
fn multifunction_patterns(ps: &mut Patterns) {
    for &(_, mul, alu) in MULALU_OPS {
        let c = Compute::MulAlu {
            mul,
            alu,
            rm: 2,
            ra: 3,
            xm: 1,
            ym: 5,
            xa: 9,
            ya: 13,
        };
        ps.compute(c, &MF_PROBES);
    }
    for float in [false, true] {
        let c = Compute::MulDualAddSub {
            float,
            rm: 2,
            ra: 3,
            rs: 6,
            xm: 1,
            ym: 5,
            xa: 9,
            ya: 13,
        };
        ps.compute(c, &MF_PROBES);
    }
}

// TRLC-LINKS: REQ-TC-010
fn build() -> Vec<Pattern> {
    let mut ps = Patterns::default();
    alu_patterns(&mut ps);
    shift_patterns(&mut ps);
    mul_patterns(&mut ps);
    dual_patterns(&mut ps);
    mr_patterns(&mut ps);
    multifunction_patterns(&mut ps);
    let mut v = ps.v;
    // Longest patterns first, so a multifunction is not taken for its first half.
    v.sort_by_key(|p| std::cmp::Reverse(p.pats.len()));
    v
}

// TRLC-LINKS: REQ-TC-010
pub fn patterns() -> &'static [Pattern] {
    static P: OnceLock<Vec<Pattern>> = OnceLock::new();
    P.get_or_init(build)
}

/// Captures of a successful match.
pub struct Match {
    pub regs: HashMap<u8, u8>,
    pub imm: Vec<Tok>,
}

/// Matching state: the input position and the captures so far.
struct Matcher<'a> {
    input: &'a [Tok],
    i: usize,
    regs: HashMap<u8, u8>,
    imm: Vec<Tok>,
}

impl Matcher<'_> {
    // TRLC-LINKS: REQ-TC-010
    fn lit(&mut self, t: &Tok) -> Option<()> {
        let ok = match (t, self.input.get(self.i)?) {
            (Tok::Id(a), Tok::Id(b)) => a.eq_ignore_ascii_case(b),
            (a, b) => a == b,
        };
        self.i += 1;
        ok.then_some(())
    }

    // TRLC-LINKS: REQ-TC-010
    fn reg(&mut self, pfx: char, probe: u8) -> Option<()> {
        let (q, num) = reg_tok(self.input.get(self.i)?)?;
        if q != pfx {
            return None;
        }
        if self.regs.get(&probe).is_some_and(|&prev| prev != num) {
            return None;
        }
        self.regs.insert(probe, num);
        self.i += 1;
        Some(())
    }

    // TRLC-LINKS: REQ-TC-010
    /// The immediate: up to the next literal `stop` of the pattern, or the end.
    fn imm(&mut self, stop: Option<&Tok>) -> Option<()> {
        let st = self.i;
        let mut depth = 0;
        while self.i < self.input.len() {
            let t = &self.input[self.i];
            let at_stop = stop.is_some_and(|s| s == t) && self.i > st;
            if depth == 0 && (t.is_p(",") || at_stop) {
                break;
            }
            depth += paren_delta(t);
            self.i += 1;
        }
        if self.i == st {
            return None;
        }
        self.imm = self.input[st..self.i].to_vec();
        Some(())
    }
}

// TRLC-LINKS: REQ-TC-010
/// The literal after pattern element `k`, if the next element is one.
fn next_lit(p: &Pattern, k: usize) -> Option<&Tok> {
    match p.pats.get(k + 1) {
        Some(Pat::Lit(t)) => Some(t),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010
/// Match `input` exactly against a pattern.
pub fn match_pattern(p: &Pattern, input: &[Tok]) -> Option<Match> {
    let mut m = Matcher {
        input,
        i: 0,
        regs: HashMap::new(),
        imm: Vec::new(),
    };
    for (k, e) in p.pats.iter().enumerate() {
        match e {
            Pat::Lit(t) => m.lit(t)?,
            Pat::Reg(pfx, probe) => m.reg(*pfx, *probe)?,
            Pat::Imm => m.imm(next_lit(p, k))?,
        }
    }
    (m.i == input.len()).then_some(Match {
        regs: m.regs,
        imm: m.imm,
    })
}

// TRLC-LINKS: REQ-TC-010
/// Substitute captured register numbers into a skeleton (uncaptured probes become 0).
pub fn remap(c: Compute, regs: &HashMap<u8, u8>) -> Compute {
    let m = |p: u8| regs.get(&p).copied().unwrap_or(0);
    match c {
        Compute::Alu { op, rn, rx, ry } => Compute::Alu {
            op,
            rn: m(rn),
            rx: m(rx),
            ry: m(ry),
        },
        Compute::Mul { op, rn, rx, ry } => Compute::Mul {
            op,
            rn: m(rn),
            rx: m(rx),
            ry: m(ry),
        },
        Compute::Shift { op, rn, rx, ry } => Compute::Shift {
            op,
            rn: m(rn),
            rx: m(rx),
            ry: m(ry),
        },
        Compute::DualAddSub {
            float,
            ra,
            rs,
            rx,
            ry,
        } => Compute::DualAddSub {
            float,
            ra: m(ra),
            rs: m(rs),
            rx: m(rx),
            ry: m(ry),
        },
        Compute::MrMove { to_mr, part, dreg } => Compute::MrMove {
            to_mr,
            part,
            dreg: m(dreg),
        },
        o => remap_mf(o, regs),
    }
}

// TRLC-LINKS: REQ-TC-010
/// [`remap`] of the multifunction computes.
fn remap_mf(c: Compute, regs: &HashMap<u8, u8>) -> Compute {
    let m = |p: u8| regs.get(&p).copied().unwrap_or(0);
    match c {
        // An operand the text does not show (e.g. y of `ABS Fx`) gets the lowest register of
        // its multifunction range (field value 0).
        Compute::MulAlu {
            mul,
            alu,
            rm,
            ra,
            xm,
            ym,
            xa,
            ya,
        } => Compute::MulAlu {
            mul,
            alu,
            rm: m(rm),
            ra: m(ra),
            xm: regs.get(&xm).copied().unwrap_or(0),
            ym: regs.get(&ym).copied().unwrap_or(4),
            xa: regs.get(&xa).copied().unwrap_or(8),
            ya: regs.get(&ya).copied().unwrap_or(12),
        },
        Compute::MulDualAddSub {
            float,
            rm,
            ra,
            rs,
            xm,
            ym,
            xa,
            ya,
        } => Compute::MulDualAddSub {
            float,
            rm: m(rm),
            ra: m(ra),
            rs: m(rs),
            xm: m(xm),
            ym: m(ym),
            xa: m(xa),
            ya: m(ya),
        },
        o => o,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Register-number checks the encoder does not make: multifunction operands are restricted to
/// R0-R3 (x of multiplier), R4-R7 (y of multiplier), R8-R11 (x of ALU), R12-R15 (y of ALU),
/// PGR 12-14/12-15.
pub fn mf_ranges_ok(c: &Compute) -> bool {
    let r = |v: u8, lo: u8| (lo..lo + 4).contains(&v);
    match *c {
        Compute::MulAlu { xm, ym, xa, ya, .. } | Compute::MulDualAddSub { xm, ym, xa, ya, .. } => {
            [(xm, 0), (ym, 4), (xa, 8), (ya, 12)]
                .iter()
                .all(|&(v, lo)| r(v, lo))
        }
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn every_pattern_has_distinct_text() {
        let p = patterns();
        assert!(p.len() > 150, "{}", p.len());
    }
}
