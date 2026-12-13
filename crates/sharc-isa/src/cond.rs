// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! IF conditions and DO UNTIL terminations (PGR table 10-4, 4-92..4-94).

use core::fmt;

/// A 5-bit COND/TERM code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cond(pub u8);

/// IF names, code 0..31 (PGR table 10-4). Code 14 is "BM" on bus-master parts and "SF" (bit FIFO
/// flag) on ADSP-214xx; the ADSP-2146x is listed for both (docs/open-questions.md #cond14).
const NAMES: [&str; 32] = [
    "EQ",
    "LT",
    "LE",
    "AC",
    "AV",
    "MV",
    "MS",
    "SV",
    "SZ",
    "FLAG0_IN",
    "FLAG1_IN",
    "FLAG2_IN",
    "FLAG3_IN",
    "TF",
    "SF",
    "NOT LCE",
    "NE",
    "GE",
    "GT",
    "NOT AC",
    "NOT AV",
    "NOT MV",
    "NOT MS",
    "NOT SV",
    "NOT SZ",
    "NOT FLAG0_IN",
    "NOT FLAG1_IN",
    "NOT FLAG2_IN",
    "NOT FLAG3_IN",
    "NOT TF",
    "NOT SF",
    "TRUE",
];

impl Cond {
    pub const EQ: Cond = Cond(0);
    /// DO UNTIL termination code LCE (PGR 4-94).
    pub const LCE: Cond = Cond(15);
    /// IF: always (no condition); DO UNTIL: FOREVER.
    pub const TRUE: Cond = Cond(31);

    // TRLC-LINKS: REQ-TC-001
    pub fn is_true(self) -> bool {
        self.0 == 31
    }
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Name in an IF clause.
    pub fn if_name(self) -> &'static str {
        NAMES[self.0 as usize & 31]
    }
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    /// Name as a DO UNTIL termination: code 15 is LCE, 31 FOREVER (PGR table 10-4).
    pub fn term_name(self) -> &'static str {
        match self.0 {
            15 => "LCE",
            31 => "FOREVER",
            c => NAMES[c as usize & 31],
        }
    }
    // TRLC-LINKS: REQ-TC-010
    /// Parse an IF condition (`EQ`, `NOT AC`, `FLAG0_IN`, `BM`, ...).
    pub fn parse_if(s: &str) -> Option<Cond> {
        let u = normalize(s);
        match u.as_str() {
            "BM" => return Some(Cond(14)),
            "NOT BM" => return Some(Cond(30)),
            "FOREVER" => return Some(Cond(31)),
            _ => {}
        }
        NAMES
            .iter()
            .position(|n| *n == u || n.replace("_IN", "") == u)
            .map(|p| Cond(p as u8))
    }
    // TRLC-LINKS: REQ-TC-010
    /// Parse a DO UNTIL termination.
    pub fn parse_term(s: &str) -> Option<Cond> {
        match normalize(s).as_str() {
            "LCE" => Some(Cond(15)),
            "FOREVER" => Some(Cond(31)),
            _ => Cond::parse_if(s).filter(|c| c.0 != 15),
        }
    }
}

// TRLC-LINKS: REQ-TC-010
fn normalize(s: &str) -> String {
    s.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_uppercase()
}

impl fmt::Display for Cond {
    // TRLC-LINKS: REQ-TC-040, REQ-TC-003
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.if_name())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn parse_names() {
        for c in 0..32u8 {
            assert_eq!(Cond::parse_if(Cond(c).if_name()), Some(Cond(c)));
            assert_eq!(Cond::parse_term(Cond(c).term_name()), Some(Cond(c)));
        }
        assert_eq!(Cond::parse_if("not  flag2"), Some(Cond(27)));
    }
}
