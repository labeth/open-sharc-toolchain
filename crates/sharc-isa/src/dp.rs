// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! SHARC+ 64-bit floating-point compute operations (SHARC+ Core Programming Reference rev 1.5,
//! "PRM": table 3-13 pp. 3-23..3-25, opcodes tables 18-6 and 18-8 pp. 18-6..18-8, register
//! encoding tables 18-23 and 18-28 pp. 18-15..18-16).
//!
//! They use ALU opcodes 0x11-0x1F and multiplier opcodes 0x31-0x33 of the single-function
//! COMPUTE field, which are undefined on the ADSP-2146x (PGR tables 12-3, 12-5): there they
//! decode to [`Compute::Invalid`](crate::Compute::Invalid), and so they do in the instruction
//! table on every core. [`DpOp::decode`] gives the SHARC+ meaning of such a field; the
//! encoding is the same 23 bits, so every form with a compute field carries them unchanged.
//!
//! A 64-bit operand is a register pair `Fx:y`, x odd, y = x - 1, high word in the odd register
//! (PRM 3-25, figure 3-11); its 4-bit field holds y, so odd field values are invalid (table
//! 18-28). The multifunction 64-bit forms (`Fm:n = Fx:y * Fz:w, Fa:b = Fp:q +/- Fr:s`, table
//! 18-4 opcode `1 00xx11`) are not here: the PRM does not say which opcode is which
//! (docs/open-questions.md #sp-dp-multifn).

use core::fmt;

/// Operand template: `Dn`, `Dx`, `Dy` are register pairs (field = even register), `Rn`, `Rx`,
/// `Ry` fixed-point and `Fn`, `Fx`, `Fy` 32/40-bit float registers (field = register).
pub type Template = &'static str;

/// (computation unit CU, opcode bits 19-12, template, PRM page of the instruction).
pub const DP_OPS: &[(u8, u8, Template, &str)] = &[
    (0, 0x11, "Dn = Dx + Dy", "20-22"),
    (0, 0x12, "Dn = Dx - Dy", "20-23"),
    (0, 0x13, "COMP(Dx, Dy)", "20-24"),
    (0, 0x14, "Dn = -Dx", "20-25"),
    (0, 0x15, "Dn = ABS Dx", "20-25"),
    (0, 0x16, "Dn = PASS Dx", "20-26"),
    (0, 0x17, "Rn = FIX Dx", "20-28"),
    (0, 0x18, "Rn = FIX Dx BY Ry", "20-29"),
    (0, 0x19, "Rn = TRUNC Dx", "20-30"),
    (0, 0x1A, "Rn = TRUNC Dx BY Ry", "20-32"),
    (0, 0x1B, "Dn = FLOAT Rx", "20-33"),
    (0, 0x1C, "Dn = FLOAT Rx BY Ry", "20-34"),
    (0, 0x1D, "Dn = CVT Fx", "20-35"),
    (0, 0x1E, "Fn = CVT Dx", "20-36"),
    (0, 0x1F, "Dn = SCALB Dx BY Ry", "20-27"),
    (1, 0x31, "Dn = Dx * Dy", "23-2"),
    (1, 0x32, "Dn = Dx * Fy", "23-3"),
    (1, 0x33, "Dn = Fx * Fy", "23-4"),
];

/// A 64-bit operation: the table entry and the three 4-bit register fields (bits 11-8, 7-4,
/// 3-0). Fields the template does not use keep their value for exact re-encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DpOp {
    /// Index into [`DP_OPS`].
    pub op: u8,
    pub rn: u8,
    pub rx: u8,
    pub ry: u8,
}

/// A piece of a template: a literal byte or a placeholder (letter `D`, `R` or `F`; field 0-2
/// for n, x, y).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Piece {
    Lit(u8),
    Ph(u8, usize),
}

// TRLC-LINKS: REQ-TC-091
/// The placeholder at `b[i..]`: a letter, then n, x or y, as a word of its own.
fn placeholder(b: &[u8], i: usize) -> Option<Piece> {
    let (c, s) = (*b.get(i)?, *b.get(i + 1)?);
    let slot = [b'n', b'x', b'y'].iter().position(|&x| x == s)?;
    let starts = i == 0 || !b[i - 1].is_ascii_alphanumeric();
    let ends = b.get(i + 2).is_none_or(|c| !c.is_ascii_alphanumeric());
    (matches!(c, b'D' | b'R' | b'F') && starts && ends).then_some(Piece::Ph(c, slot))
}

// TRLC-LINKS: REQ-TC-091
/// The pieces of a template.
fn pieces(t: Template) -> Vec<Piece> {
    let b = t.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        match placeholder(b, i) {
            Some(p) => {
                out.push(p);
                i += 2;
            }
            None => {
                out.push(Piece::Lit(b[i]));
                i += 1;
            }
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-091
/// Placeholder letters of a template in field order n, x, y.
fn kinds(t: Template) -> [Option<u8>; 3] {
    let mut k = [None; 3];
    for p in pieces(t) {
        if let Piece::Ph(c, slot) = p {
            k[slot] = Some(c);
        }
    }
    k
}

impl DpOp {
    // TRLC-LINKS: REQ-TC-091
    /// The SHARC+ meaning of a 23-bit COMPUTE field, if it is a 64-bit operation with valid
    /// register pairs.
    pub fn decode(c: u32) -> Option<DpOp> {
        let c = c & 0x7F_FFFF;
        if c >> 22 != 0 {
            return None;
        }
        let cu = ((c >> 20) & 3) as u8;
        let code = ((c >> 12) & 0xFF) as u8;
        let op = DP_OPS.iter().position(|e| e.0 == cu && e.1 == code)?;
        let d = DpOp {
            op: u8::try_from(op).ok()?,
            rn: ((c >> 8) & 15) as u8,
            rx: ((c >> 4) & 15) as u8,
            ry: (c & 15) as u8,
        };
        d.pairs_ok().then_some(d)
    }

    // TRLC-LINKS: REQ-TC-091
    pub fn encode(self) -> u32 {
        let (cu, code, ..) = DP_OPS[self.op as usize];
        (cu as u32) << 20
            | (code as u32) << 12
            | (self.rn as u32 & 15) << 8
            | (self.rx as u32 & 15) << 4
            | (self.ry as u32 & 15)
    }

    // TRLC-LINKS: REQ-TC-091
    pub fn template(self) -> Template {
        DP_OPS[self.op as usize].2
    }

    // TRLC-LINKS: REQ-TC-091
    /// Every pair operand names an even register (PRM table 18-28).
    fn pairs_ok(self) -> bool {
        let f = [self.rn, self.rx, self.ry];
        kinds(self.template())
            .iter()
            .zip(f)
            .all(|(k, v)| *k != Some(b'D') || v % 2 == 0)
    }

    // TRLC-LINKS: REQ-TC-091
    /// The operation writes MRF or MRB as scratch (64-bit multiplies, PRM 3-25 warning).
    pub fn clobbers_mr(self) -> bool {
        DP_OPS[self.op as usize].0 == 1
    }

    // TRLC-LINKS: REQ-TC-091
    /// Parse the assembly text of a 64-bit operation (case and spacing free).
    pub fn parse(text: &str) -> Option<DpOp> {
        let s: String = text
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
            .to_ascii_uppercase();
        DP_OPS.iter().enumerate().find_map(|(k, e)| {
            let op = u8::try_from(k).ok()?;
            match_template(e.2, &s).map(|f| DpOp {
                op,
                rn: f[0],
                rx: f[1],
                ry: f[2],
            })
        })
    }
}

// TRLC-LINKS: REQ-TC-091
/// Register number at the start of `s` (0-15) and its length.
fn reg_num(s: &str) -> Option<(u8, usize)> {
    let n = s.bytes().take_while(|b| b.is_ascii_digit()).count();
    let v: u8 = s
        .get(..n)
        .filter(|d| (1..=2).contains(&d.len()))?
        .parse()
        .ok()?;
    (v < 16).then_some((v, n))
}

// TRLC-LINKS: REQ-TC-091
/// `Fx:y` at the start of `s`, x odd and y = x - 1: (y, length).
fn pair(s: &str) -> Option<(u8, usize)> {
    let r = s.strip_prefix('F')?;
    let (hi, a) = reg_num(r)?;
    let (lo, b) = reg_num(r[a..].strip_prefix(':')?)?;
    (hi % 2 == 1 && lo + 1 == hi).then_some((lo, 2 + a + b))
}

// TRLC-LINKS: REQ-TC-091
/// `Rn` or `Fn` (letter `c`, not a pair) at the start of `s`: (n, length).
fn single(c: u8, s: &str) -> Option<(u8, usize)> {
    let r = s.strip_prefix(c as char)?;
    let (v, a) = reg_num(r)?;
    (!r[a..].starts_with(':')).then_some((v, 1 + a))
}

// TRLC-LINKS: REQ-TC-091
/// Match `s` (no spaces, upper case) against the template `t`; the field values.
fn match_template(t: Template, s: &str) -> Option<[u8; 3]> {
    let mut f = [0u8; 3];
    let mut j = 0;
    for p in pieces(t).into_iter().filter(|p| *p != Piece::Lit(b' ')) {
        let rest = s.get(j..)?;
        let (v, n) = match p {
            Piece::Lit(c) => (0, rest.starts_with(c as char).then_some(1)?),
            Piece::Ph(b'D', _) => pair(rest)?,
            Piece::Ph(c, _) => single(c, rest)?,
        };
        if let Piece::Ph(_, slot) = p {
            f[slot] = v;
        }
        j += n;
    }
    (j == s.len()).then_some(f)
}

impl fmt::Display for DpOp {
    // TRLC-LINKS: REQ-TC-091
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let v = [self.rn, self.rx, self.ry];
        for p in pieces(self.template()) {
            match p {
                Piece::Ph(b'D', k) => write!(f, "F{}:{}", v[k] + 1, v[k])?,
                Piece::Ph(c, k) => write!(f, "{}{}", c as char, v[k])?,
                Piece::Lit(c) => write!(f, "{}", c as char)?,
            }
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::Compute;

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn dp_ops_are_undefined_on_the_2146x_and_round_trip() {
        for k in 0..DP_OPS.len() {
            let d = DpOp {
                op: u8::try_from(k).unwrap(),
                rn: 4,
                rx: 2,
                ry: 6,
            };
            let c = d.encode();
            assert!(matches!(Compute::decode(c), Compute::Invalid(_)), "{d}");
            assert_eq!(DpOp::decode(c), Some(d));
            // fields the operation does not use are not in the text (and parse as 0)
            let text = d.to_string();
            let p = DpOp::parse(&text).unwrap_or_else(|| panic!("{text}"));
            assert_eq!((p.to_string(), DpOp::decode(p.encode())), (text, Some(p)));
        }
    }

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn dp_syntax() {
        // PRM 3-25 example; an odd pair field is not a 64-bit operation (table 18-28)
        let d = DpOp::parse("F5:4 = F1:0 + F3:2").unwrap();
        assert_eq!((d.encode(), DpOp::decode(0x011_412)), (0x011_402, None));
        for bad in ["F4:5 = F1:0 + F3:2", "F5:4 = F1 + F3:2"] {
            assert_eq!(DpOp::parse(bad), None, "{bad}");
        }
        let fix = DpOp::parse("r3 = fix f1:0 by r7").map(|d| d.to_string());
        assert_eq!(fix.as_deref(), Some("R3 = FIX F1:0 BY R7"));
        let mul = DpOp::parse("F7:6 = F2 * F3").map(|d| d.clobbers_mr());
        assert_eq!(mul, Some(true));
    }
}
