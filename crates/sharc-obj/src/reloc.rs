// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! SHARC relocation types (ours; see `docs/object-format.md`).
//!
//! Every type names one bit field inside one storage word. Instruction fields are in the
//! 48-bit opcode frame (bit 47 = MSB of the instruction). Field positions come from the
//! instruction-type layouts in PGR chapter 10 (e.g. type 8a ADDR in bits 23..0, PGR 10-13;
//! type 9a RELADDR in bits 32..27, PGR 10-14; type 12a DATA in bits 39..24, PGR 10-18).

use std::fmt;

/// A relocation type: a field `width` bits wide at bit `lsb` of the storage word.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RelocType {
    pub code: u8,
    pub name: &'static str,
    pub lsb: u8,
    pub width: u8,
    /// Value is S + A - P (P = address of the storage word / instruction).
    pub pcrel: bool,
    /// Field is two's complement; range check is signed.
    pub signed: bool,
    /// Range check also accepts the unsigned interpretation (e.g. a 32-bit word may hold
    /// either a signed or an unsigned constant).
    pub either: bool,
    /// VISA: the field is in the MSB-aligned 48-bit frame of an instruction of this many
    /// 16-bit parcels starting at the relocated short word (PGR 10-1); 0 = one storage word.
    pub parcels: u8,
}

macro_rules! rt {
    ($c:expr, $n:expr, $lsb:expr, $w:expr, $pc:expr, $s:expr, $e:expr) => {
        RelocType {
            code: $c,
            name: $n,
            lsb: $lsb,
            width: $w,
            pcrel: $pc,
            signed: $s,
            either: $e,
            parcels: 0,
        }
    };
    ($c:expr, $n:expr, $lsb:expr, $w:expr, $pc:expr, $s:expr, $e:expr, $p:expr) => {
        RelocType {
            code: $c,
            name: $n,
            lsb: $lsb,
            width: $w,
            pcrel: $pc,
            signed: $s,
            either: $e,
            parcels: $p,
        }
    };
}

pub const R_SHARC_NONE: RelocType = rt!(0, "R_SHARC_NONE", 0, 0, false, false, false);
/// A whole 32-bit data word (`.word sym`).
pub const R_SHARC_DATA32: RelocType = rt!(1, "R_SHARC_DATA32", 0, 32, false, false, true);
/// A whole 16-bit data word (short-word sections).
pub const R_SHARC_DATA16: RelocType = rt!(2, "R_SHARC_DATA16", 0, 16, false, false, true);
/// Low 32 bits of a 64-bit long word (upper half left as assembled).
pub const R_SHARC_DATA64_LO: RelocType = rt!(3, "R_SHARC_DATA64_LO", 0, 32, false, false, true);
/// 24-bit absolute address, opcode bits 23..0 (type 8a direct JUMP/CALL, PGR 10-13).
pub const R_SHARC_ADDR24: RelocType = rt!(4, "R_SHARC_ADDR24", 0, 24, false, false, false);
/// 24-bit PC-relative address, opcode bits 23..0 (types 8a/12a/13a RELADDR, PGR 10-13, 10-18).
pub const R_SHARC_PCREL24: RelocType = rt!(5, "R_SHARC_PCREL24", 0, 24, true, true, false);
/// 32-bit immediate, opcode bits 31..0 (types 14a-17a, 19a `<data32>`/`<addr32>`, PGR ch. 10).
pub const R_SHARC_ADDR32: RelocType = rt!(6, "R_SHARC_ADDR32", 0, 32, false, false, true);
/// 6-bit PC-relative address, opcode bits 32..27 (type 9a/10a RELADDR, PGR 10-14).
pub const R_SHARC_PCREL6: RelocType = rt!(7, "R_SHARC_PCREL6", 27, 6, true, true, false);
/// 16-bit immediate, opcode bits 39..24 (type 12a loop count DATA, PGR 10-18).
pub const R_SHARC_DATA16_I39: RelocType = rt!(8, "R_SHARC_DATA16_I39", 24, 16, false, false, true);
/// Upper 32 bits of a 48-bit data/instruction word (40-bit extended precision data, bits 47..16).
pub const R_SHARC_DATA48_HI32: RelocType =
    rt!(9, "R_SHARC_DATA48_HI32", 16, 32, false, false, true);

/// 32-bit little-endian value in four bytes of a byte section (DWARF addresses, e.g.
/// `DW_LNE_set_address`). The offset is the first byte.
pub const R_SHARC_BYTE32: RelocType = rt!(10, "R_SHARC_BYTE32", 0, 32, false, false, true);

// VISA instructions (short-word code, PGR 10-1): the field positions are those of the forms in
// the MSB-aligned 48-bit frame; P and S are short-word addresses for code.
/// 48-bit VISA instruction, ADDR24 (type 8a/25a).
pub const R_SHARC_V_ADDR24: RelocType = rt!(16, "R_SHARC_V_ADDR24", 0, 24, false, false, false, 3);
/// 48-bit VISA instruction, RELADDR24 (types 8a, 12a, 13a, 25a).
pub const R_SHARC_V_PCREL24: RelocType = rt!(17, "R_SHARC_V_PCREL24", 0, 24, true, true, false, 3);
/// 48-bit VISA instruction, `<data32>`/`<addr32>`.
pub const R_SHARC_V_ADDR32: RelocType = rt!(18, "R_SHARC_V_ADDR32", 0, 32, false, false, true, 3);
/// 48-bit VISA instruction, RELADDR6 (type 9a).
pub const R_SHARC_V_PCREL6: RelocType = rt!(19, "R_SHARC_V_PCREL6", 27, 6, true, true, false, 3);
/// 32-bit VISA instruction, RELADDR6 (type 9b).
pub const R_SHARC_V_PCREL6_32: RelocType =
    rt!(20, "R_SHARC_V_PCREL6_32", 27, 6, true, true, false, 2);
/// 32-bit VISA instruction, `<data16>` (types 16b, 17b).
pub const R_SHARC_V_DATA16_32: RelocType =
    rt!(21, "R_SHARC_V_DATA16_32", 16, 16, false, false, true, 2);
/// 48-bit VISA instruction, loop count `<data16>` (type 12a).
pub const R_SHARC_V_COUNT16: RelocType =
    rt!(22, "R_SHARC_V_COUNT16", 24, 16, false, false, true, 3);

impl RelocType {
    // TRLC-LINKS: REQ-TC-012
    /// Whether this type describes the field (lsb, width, pc-relative).
    fn describes(&self, (lsb, width, pcrel): (u8, u8, bool)) -> bool {
        self.lsb == lsb && self.width == width && self.pcrel == pcrel
    }

    // TRLC-LINKS: REQ-TC-012
    /// The VISA relocation for a field (lsb, width, pc-relative) of an instruction of
    /// `parcels` parcels, if defined.
    pub fn for_visa_field(parcels: u8, field: (u8, u8, bool)) -> Option<RelocType> {
        ALL.iter()
            .copied()
            .find(|r| r.parcels == parcels && r.describes(field))
    }

    // TRLC-LINKS: REQ-TC-012
    /// Apply to a run of short words (VISA instruction parcels), with range check.
    pub fn apply_parcels(&self, parcels: &mut [u64], value: i64) -> Result<(), RelocError> {
        let n = self.parcels as usize;
        let mut frame = 0u64;
        for (k, p) in parcels.iter().take(n).enumerate() {
            frame |= (p & 0xFFFF) << (32 - 16 * k);
        }
        let f = self.apply(frame, value)?;
        for (k, p) in parcels.iter_mut().take(n).enumerate() {
            *p = (f >> (32 - 16 * k)) & 0xFFFF;
        }
        Ok(())
    }
}

pub const ALL: &[RelocType] = &[
    R_SHARC_NONE,
    R_SHARC_DATA32,
    R_SHARC_DATA16,
    R_SHARC_DATA64_LO,
    R_SHARC_ADDR24,
    R_SHARC_PCREL24,
    R_SHARC_ADDR32,
    R_SHARC_PCREL6,
    R_SHARC_DATA16_I39,
    R_SHARC_DATA48_HI32,
    R_SHARC_BYTE32,
    R_SHARC_V_ADDR24,
    R_SHARC_V_PCREL24,
    R_SHARC_V_ADDR32,
    R_SHARC_V_PCREL6,
    R_SHARC_V_PCREL6_32,
    R_SHARC_V_DATA16_32,
    R_SHARC_V_COUNT16,
];

impl RelocType {
    // TRLC-LINKS: REQ-TC-012
    pub fn from_code(code: u8) -> Option<RelocType> {
        ALL.iter().copied().find(|r| r.code == code)
    }

    // TRLC-LINKS: REQ-TC-012
    /// Find the type describing a field (used by the assembler to map an encoder slot).
    pub fn for_field(lsb: u8, width: u8, pcrel: bool) -> Option<RelocType> {
        ALL.iter()
            .copied()
            .find(|r| r.code != 0 && r.parcels == 0 && r.describes((lsb, width, pcrel)))
    }

    // TRLC-LINKS: REQ-TC-012
    pub fn mask(&self) -> u64 {
        if self.width >= 64 {
            u64::MAX
        } else {
            ((1u64 << self.width) - 1) << self.lsb
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Whether `value` fits the field of width `w` > 0 (signed, unsigned, or either).
    fn fits(&self, w: u32, value: i64) -> bool {
        let smin = -(1i64 << (w - 1));
        let smax = (1i64 << (w - 1)) - 1;
        let umax = if w >= 63 { i64::MAX } else { (1i64 << w) - 1 };
        let signed = (smin..=smax).contains(&value);
        let unsigned = (0..=umax).contains(&value);
        if self.signed {
            signed || (self.either && unsigned)
        } else {
            unsigned || (self.either && signed)
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Check `value` fits the field.
    pub fn check(&self, value: i64) -> Result<(), RelocError> {
        let w = self.width as u32;
        if w == 0 || self.fits(w, value) {
            Ok(())
        } else {
            Err(RelocError::Overflow {
                rtype: self.name,
                value,
            })
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Insert `value` into `word`, with range check.
    pub fn apply(&self, word: u64, value: i64) -> Result<u64, RelocError> {
        self.check(value)?;
        let m = self.mask();
        Ok((word & !m) | (((value as u64) << self.lsb) & m))
    }

    // TRLC-LINKS: REQ-TC-012
    /// Read the field (sign-extended if signed).
    pub fn extract(&self, word: u64) -> i64 {
        let v = (word & self.mask()) >> self.lsb;
        let narrow = self.width > 0 && self.width < 64;
        if self.signed && narrow && (v >> (self.width - 1)) & 1 == 1 {
            (v as i64) - (1i64 << self.width)
        } else {
            v as i64
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocError {
    Overflow { rtype: &'static str, value: i64 },
}

impl fmt::Display for RelocError {
    // TRLC-LINKS: REQ-TC-012
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RelocError::Overflow { rtype, value } => {
                write!(f, "relocation {rtype}: value {value:#x} does not fit")
            }
        }
    }
}

impl std::error::Error for RelocError {}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn apply_and_extract() {
        let w = R_SHARC_PCREL24.apply(0x0E3E_0000_0000, -2).unwrap();
        assert_eq!(w, 0x0E3E_00FF_FFFE);
        assert_eq!(R_SHARC_PCREL24.extract(w), -2);
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn signed_six_bits() {
        let w = R_SHARC_PCREL6.apply(0, -1).unwrap();
        assert_eq!(w, 0x3F << 27);
        assert!(R_SHARC_PCREL6.apply(0, 32).is_err());
        assert!(R_SHARC_PCREL6.apply(0, -32).is_ok());
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn unsigned_24_bits() {
        assert!(R_SHARC_ADDR24.apply(0, 0x100_0000).is_err());
        assert!(R_SHARC_ADDR24.apply(0, -1).is_err());
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn either_signed_or_unsigned() {
        assert!(R_SHARC_DATA32.apply(0, -1).is_ok());
        assert!(R_SHARC_DATA32.apply(0, 0xFFFF_FFFF).is_ok());
        assert!(R_SHARC_DATA32.apply(0, 0x1_0000_0000).is_err());
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn data16_in_type_39() {
        assert_eq!(R_SHARC_DATA16_I39.apply(0, 0x1234).unwrap(), 0x1234 << 24);
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn visa_parcels() {
        // type 9b (two parcels): RELADDR6 in frame bits 32..27 straddles the parcels
        let mut p = [0x0000u64, 0x0000];
        R_SHARC_V_PCREL6_32.apply_parcels(&mut p, -1).unwrap();
        assert_eq!(p, [0x0001, 0xF800]);
        let mut p = [0u64, 0, 0];
        R_SHARC_V_ADDR24.apply_parcels(&mut p, 0x123456).unwrap();
        assert_eq!(p, [0, 0x0012, 0x3456]);
        assert_eq!(
            RelocType::for_visa_field(2, (16, 16, false)),
            Some(R_SHARC_V_DATA16_32)
        );
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn codes_unique() {
        for (i, a) in ALL.iter().enumerate() {
            for b in &ALL[i + 1..] {
                assert_ne!(a.code, b.code);
            }
            assert_eq!(RelocType::from_code(a.code), Some(*a));
        }
    }
}
