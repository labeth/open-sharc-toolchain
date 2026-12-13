// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! Universal register codes (PGR 10-30..10-32, tables 10-2 and 10-3).

use core::fmt;

/// A 7-bit universal register code as it appears in an instruction (PGR table 10-2: bits 6-4
/// select the group, bits 3-0 the register).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ureg(pub u8);

/// Names of group 6 (PGR table 10-2). Code 0x62 is not assigned.
const G6: [Option<&str>; 16] = [
    Some("FADDR"),
    Some("DADDR"),
    None,
    Some("PC"),
    Some("PCSTK"),
    Some("PCSTKP"),
    Some("LADDR"),
    Some("CURLCNTR"),
    Some("LCNTR"),
    Some("EMUCLK"),
    Some("EMUCLK2"),
    Some("PX"),
    Some("PX1"),
    Some("PX2"),
    Some("TPERIOD"),
    Some("TCOUNT"),
];
/// Group 7, the system registers (PGR table 10-2; "LRPTL" in the table is LIRPTL, PGR B-4).
const G7: [&str; 16] = [
    "USTAT1", "USTAT2", "MODE1", "MMASK", "MODE2", "FLAGS", "ASTATX", "ASTATY", "STKYX", "STKYY",
    "IRPTL", "IMASK", "IMASKP", "LIRPTL", "USTAT3", "USTAT4",
];
const PFX: [char; 6] = ['R', 'I', 'M', 'L', 'B', 'S'];

impl Ureg {
    pub const FADDR: Ureg = Ureg(0x60);
    pub const DADDR: Ureg = Ureg(0x61);
    pub const PC: Ureg = Ureg(0x63);
    pub const PCSTK: Ureg = Ureg(0x64);
    pub const PCSTKP: Ureg = Ureg(0x65);
    pub const LADDR: Ureg = Ureg(0x66);
    pub const CURLCNTR: Ureg = Ureg(0x67);
    pub const LCNTR: Ureg = Ureg(0x68);
    pub const EMUCLK: Ureg = Ureg(0x69);
    pub const EMUCLK2: Ureg = Ureg(0x6A);
    pub const PX: Ureg = Ureg(0x6B);
    pub const PX1: Ureg = Ureg(0x6C);
    pub const PX2: Ureg = Ureg(0x6D);
    pub const TPERIOD: Ureg = Ureg(0x6E);
    pub const TCOUNT: Ureg = Ureg(0x6F);
    pub const USTAT1: Ureg = Ureg(0x70);
    pub const USTAT2: Ureg = Ureg(0x71);
    pub const MODE1: Ureg = Ureg(0x72);
    pub const MMASK: Ureg = Ureg(0x73);
    pub const MODE2: Ureg = Ureg(0x74);
    pub const FLAGS: Ureg = Ureg(0x75);
    pub const ASTATX: Ureg = Ureg(0x76);
    pub const ASTATY: Ureg = Ureg(0x77);
    pub const STKYX: Ureg = Ureg(0x78);
    pub const STKYY: Ureg = Ureg(0x79);
    pub const IRPTL: Ureg = Ureg(0x7A);
    pub const IMASK: Ureg = Ureg(0x7B);
    pub const IMASKP: Ureg = Ureg(0x7C);
    pub const LIRPTL: Ureg = Ureg(0x7D);
    pub const USTAT3: Ureg = Ureg(0x7E);
    pub const USTAT4: Ureg = Ureg(0x7F);

    // TRLC-LINKS: REQ-TC-001
    pub const fn r(n: u8) -> Ureg {
        Ureg(n & 15)
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn i(n: u8) -> Ureg {
        Ureg(0x10 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn m(n: u8) -> Ureg {
        Ureg(0x20 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn l(n: u8) -> Ureg {
        Ureg(0x30 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn b(n: u8) -> Ureg {
        Ureg(0x40 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn s(n: u8) -> Ureg {
        Ureg(0x50 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    /// System register `n` of type 18 (SREG field, PGR 10-24): group 7.
    pub const fn sreg(n: u8) -> Ureg {
        Ureg(0x70 | (n & 15))
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn group(self) -> u8 {
        (self.0 >> 4) & 7
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn index(self) -> u8 {
        self.0 & 15
    }
    // TRLC-LINKS: REQ-TC-001
    /// Data register R0-R15 (DREG).
    pub const fn is_dreg(self) -> bool {
        self.group() == 0
    }
    // TRLC-LINKS: REQ-TC-001
    /// Complementary data register S0-S15 (CDREG).
    pub const fn is_cdreg(self) -> bool {
        self.group() == 5
    }
    // TRLC-LINKS: REQ-TC-001
    pub const fn is_sreg(self) -> bool {
        self.group() == 7
    }
    // TRLC-LINKS: REQ-TC-001
    /// A DAG register (I, M, L, B).
    pub const fn is_dag(self) -> bool {
        matches!(self.group(), 1..=4)
    }
    // TRLC-LINKS: REQ-TC-001
    /// The register is assigned (PGR table 10-2).
    pub fn is_valid(self) -> bool {
        self.0 < 0x80 && self.0 != 0x62
    }

    // TRLC-LINKS: REQ-TC-003
    /// The register an instruction naming `self` uses in PEy in SIMD mode (PGR table 10-3), or
    /// `None` when the register has no complement (no implicit PEy transfer).
    pub const fn complement(self) -> Option<Ureg> {
        match self.0 {
            0x00..=0x0F => Some(Ureg(self.0 + 0x50)),
            0x50..=0x5F => Some(Ureg(self.0 - 0x50)),
            c => paired(c),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// Parse a register name (case-insensitive). `F0`-`F15` are accepted as `R0`-`R15` and
    /// `SF0`-`SF15` as `S0`-`S15` (same registers, float view, PGR 2-5).
    pub fn parse(s: &str) -> Option<Ureg> {
        let u = s.trim().to_ascii_uppercase();
        numbered(&u).or_else(|| named(&u))
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Canonical name, `None` for unassigned codes.
    pub fn name(self) -> Option<String> {
        match self.group() {
            6 => G6[self.index() as usize].map(str::to_string),
            7 => Some(G7[self.index() as usize].to_string()),
            g => Some(format!("{}{}", PFX[g as usize], self.index())),
        }
    }
}

/// The even codes of the PEx/PEy register pairs of group 6 and 7 (PX1/PX2, USTAT1/USTAT2,
/// ASTATX/ASTATY, STKYX/STKYY, USTAT3/USTAT4; PGR table 10-3).
const PAIRED: [u8; 5] = [0x6C, 0x70, 0x76, 0x78, 0x7E];

// TRLC-LINKS: REQ-TC-003
/// The other register of a PEx/PEy pair of groups 6 and 7.
const fn paired(c: u8) -> Option<Ureg> {
    let mut k = 0;
    while k < PAIRED.len() {
        if PAIRED[k] == c & !1 {
            return Some(Ureg(c ^ 1));
        }
        k += 1;
    }
    None
}

// TRLC-LINKS: REQ-TC-010
/// A register of a numbered group (`R0`-`S15`, also `F0`-`F15` and `SF0`-`SF15`); `u` is
/// upper case.
fn numbered(u: &str) -> Option<Ureg> {
    let num = |p: &str| -> Option<u8> {
        let n: u8 = u.strip_prefix(p)?.parse().ok()?;
        (n < 16 && !u[p.len()..].starts_with('+')).then_some(n)
    };
    PFX.iter()
        .enumerate()
        .find_map(|(g, p)| num(&p.to_string()).map(|n| Ureg((g as u8) << 4 | n)))
        .or_else(|| num("F").map(Ureg::r))
        .or_else(|| num("SF").map(Ureg::s))
}

// TRLC-LINKS: REQ-TC-010
/// A register of groups 6 and 7 by its name; `u` is upper case.
fn named(u: &str) -> Option<Ureg> {
    (0x60u8..0x80)
        .map(Ureg)
        .find(|r| r.name().as_deref() == Some(u))
}

impl fmt::Display for Ureg {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.name() {
            Some(n) => f.write_str(&n),
            None => write!(f, "UREG_{:#04X}", self.0),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    // TRLC-LINKS: REQ-TC-010, REQ-TC-040
    #[test]
    fn names_round_trip() {
        for c in 0..0x80u8 {
            let r = Ureg(c);
            if let Some(n) = r.name() {
                assert_eq!(Ureg::parse(&n), Some(r), "{n}");
            } else {
                assert_eq!(c, 0x62);
            }
        }
        assert_eq!(Ureg::parse("f3"), Some(Ureg::r(3)));
        assert_eq!(Ureg::parse("R16"), None);
    }
    // TRLC-LINKS: REQ-TC-003
    #[test]
    fn complement_is_involution() {
        for c in 0..0x80u8 {
            if let Some(k) = Ureg(c).complement() {
                assert_eq!(k.complement(), Some(Ureg(c)));
            }
        }
    }
}
