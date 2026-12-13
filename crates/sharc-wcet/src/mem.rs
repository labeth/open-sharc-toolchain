// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! ADSP-21469 memory map as the timing model needs it: which internal block (or the IOP space,
//! or external memory) a data or instruction address can be in.
//!
//! Address spaces: PGR 7-3..7-6 and the ADSP-21469 data sheet table 3 (IOP 0x0-0x3FFFF,
//! long word 0x40000-0x7FFFF, normal word 0x80000-0xFFFFF, short word 0x100000-0x1FFFFF, then
//! external memory from 0x200000). Four internal blocks, each single-ported (PGR 7-20).

use crate::val::{Base, Val};

/// The set of places an access may go to.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Region {
    /// Internal blocks 0-3 (bit k = block k).
    pub blocks: u8,
    /// Core or peripheral IOP registers (0x30000 and up: core IOP).
    pub iop_core: bool,
    pub iop_periph: bool,
    /// External memory (DDR2 or AMI).
    pub ext: bool,
}

impl Region {
    pub const ANY: Region = Region {
        blocks: 15,
        iop_core: true,
        iop_periph: true,
        ext: true,
    };
    pub const INTERNAL: Region = Region {
        blocks: 15,
        iop_core: false,
        iop_periph: false,
        ext: false,
    };
    pub const EXT: Region = Region {
        blocks: 0,
        iop_core: false,
        iop_periph: false,
        ext: true,
    };
    // TRLC-LINKS: REQ-TC-110
    pub fn block(b: u8) -> Region {
        Region {
            blocks: 1 << (b & 3),
            ..Default::default()
        }
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn union(self, o: Region) -> Region {
        Region {
            blocks: self.blocks | o.blocks,
            iop_core: self.iop_core | o.iop_core,
            iop_periph: self.iop_periph | o.iop_periph,
            ext: self.ext | o.ext,
        }
    }
    // TRLC-LINKS: REQ-TC-110
    /// The single internal block, if the access can only go there.
    pub fn only_block(self) -> Option<u8> {
        let internal = !(self.ext || self.iop_core || self.iop_periph);
        (internal && self.blocks.count_ones() == 1).then(|| self.blocks.trailing_zeros() as u8)
    }
    // TRLC-LINKS: REQ-TC-110
    pub fn may_block(self, b: u8) -> bool {
        self.blocks >> b & 1 != 0
    }

    // TRLC-LINKS: REQ-TC-110
    /// Parses `any`, `internal`, `ext`/`ddr2`, `iop`, `block0`..`block3` or a `|` list.
    pub fn parse(s: &str) -> Option<Region> {
        let mut r = Region::default();
        for p in s.split('|') {
            r = r.union(match p.trim() {
                "any" => Region::ANY,
                "internal" => Region::INTERNAL,
                "ext" | "ddr2" | "external" => Region::EXT,
                "iop" => Region {
                    iop_core: true,
                    iop_periph: true,
                    ..Default::default()
                },
                b => Region::block(b.strip_prefix("block")?.parse().ok().filter(|&k| k < 4)?),
            });
        }
        Some(r)
    }
}

// TRLC-LINKS: REQ-TC-110
/// The internal blocks the addresses `lo..=hi` touch in the space of 4 blocks of `1 << shift`
/// words from `base`.
fn blocks_in((lo, hi): (u64, u64), (base, shift): (u64, u32)) -> u8 {
    let end = base + (4u64 << shift) - 1;
    if lo > end || hi < base {
        return 0;
    }
    let a = lo.max(base);
    let b = hi.min(end);
    let mut m = 0;
    for k in (a - base) >> shift..=((b - base) >> shift).min(3) {
        m |= 1 << k;
    }
    m
}

// TRLC-LINKS: REQ-TC-110
/// Region of the absolute word addresses `lo..=hi` (data addresses; instruction addresses are
/// normal-word addresses and classify the same way).
pub fn region_of_range(lo: u64, hi: u64) -> Region {
    let mut r = Region::default();
    let ov = |a: u64, b: u64| lo <= b && hi >= a;
    if ov(0, 0x2_FFFF) {
        r.iop_periph = true;
    }
    if ov(0x3_0000, 0x3_FFFF) {
        r.iop_core = true;
    }
    // long word: 64K per block; normal word: 128K; short word: 256K (PGR 7-4)
    for (base, shift) in [(0x4_0000u64, 16u32), (0x8_0000, 17), (0x10_0000, 18)] {
        r.blocks |= blocks_in((lo, hi), (base, shift));
    }
    if hi >= 0x20_0000 {
        r.ext = true;
    }
    r
}

// TRLC-LINKS: REQ-TC-110
/// Block of an instruction address (internal code), `None` for external code.
pub fn code_block(pc: u32) -> Option<u8> {
    match pc {
        0x8_0000..=0xF_FFFF => Some(((pc - 0x8_0000) >> 17) as u8),
        0x10_0000..=0x1F_FFFF => Some(((pc - 0x10_0000) >> 18) as u8),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-110
/// External code (fetched through the external port and the instruction cache).
pub fn is_ext_code(pc: u32) -> bool {
    pc >= 0x20_0000
}

/// Where the regions of symbolic bases are: the stack and annotated objects.
#[derive(Clone, Debug)]
pub struct RegionMap {
    pub stack: Region,
    /// Region of `Base::Obj(k)`.
    pub objs: Vec<Region>,
    /// Region of `Base::Sec(k)`.
    pub secs: Vec<Region>,
    /// Region of an address the value analysis does not know.
    pub unknown: Region,
}

impl Default for RegionMap {
    // TRLC-LINKS: REQ-TC-110
    fn default() -> Self {
        RegionMap {
            stack: Region::INTERNAL,
            objs: Vec::new(),
            secs: Vec::new(),
            unknown: Region::ANY,
        }
    }
}

impl RegionMap {
    // TRLC-LINKS: REQ-TC-110
    /// Where an access at address value `v` can go.
    pub fn of(&self, v: Val) -> Region {
        match v {
            Val::Int(lo, hi) if lo >= 0 => region_of_range(lo as u64, hi as u64),
            Val::Int(..) => self.unknown,
            Val::Top => self.unknown,
            Val::Rel(Base::Stack, ..) => self.stack,
            Val::Rel(Base::Obj(k), ..) => {
                self.objs.get(k as usize).copied().unwrap_or(self.unknown)
            }
            Val::Rel(Base::Sec(k), ..) => {
                self.secs.get(k as usize).copied().unwrap_or(self.unknown)
            }
            Val::Rel(Base::Ret | Base::Mode1(_) | Base::EntryR(..) | Base::EntrySlot(..), ..) => {
                self.unknown
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn blocks() {
        assert_eq!(region_of_range(0x9_2000, 0x9_2000).only_block(), Some(0));
        assert_eq!(region_of_range(0xB_9200, 0xB_9300).only_block(), Some(1));
        assert_eq!(region_of_range(0xE_7800, 0xE_7FFF).only_block(), Some(3));
        assert_eq!(region_of_range(0xC_0000, 0xE_0000).blocks, 0b1100);
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn external_iop_and_code_blocks() {
        assert!(region_of_range(0x30_0000, 0x30_0000).ext);
        assert!(region_of_range(0x3_0000, 0x3_0001).iop_core);
        assert_eq!(code_block(0x9_1d32), Some(0));
        assert_eq!(code_block(0xA_C000), Some(1));
    }

    // TRLC-LINKS: REQ-TC-110
    #[test]
    fn parse() {
        assert_eq!(
            Region::parse("block3|ext"),
            Some(Region::block(3).union(Region::EXT))
        );
    }
}
