// ENGMODEL-OWNER-UNIT: FU-TC-LD
//! Memory description files (our own syntax) and the address-view arithmetic.
//!
//! The ADSP-2146x internal RAM is seen through four views (data sheet Table 3): long word
//! (64-bit), instruction / extended precision (48-bit), normal word (32-bit), short word
//! (16-bit). For each internal block, with `n` a normal-word address:
//!
//! - long word address  = n / 2          (block 0 SRAM: 0x92000 -> 0x49000)
//! - short word address = n * 2          (0x92000 -> 0x124000)
//! - 48-bit address     = B + (n - B) * 2 / 3, B = the block's base (0x80000 for block 0):
//!   block 0 SRAM normal 0x92000 -> 0x8C000, block 2 normal 0xC8000 -> 0xC5555 (Table 3).
//!
//! Internally everything is converted to *physical units* of 16 bits (one short word):
//! unit = short-word address. A 48-bit word covers 3 units, a normal word 2, a long word 4.
//!
//! Syntax (one statement per line, `#` comments):
//!
//! ```text
//! memory BLOCK0 internal base 0x80000 normal 0x92000 .. 0x9DFFF
//! memory DDR2   external normal 0x200000 .. 0x3FFFFFF
//! region IVT  BLOCK0 pm48 0x8C000 .. 0x8C0FF
//! region DATA BLOCK1 nw32 0xB2000 .. 0xBDFFF
//! place .ivt IVT
//! prefer .data.autopm.* PMDATA        # whole normal-data groups that fit; rest fall through
//! place .data .data.* .rodata* .bss* DATA
//! symbol __stack_end = end STACK
//! symbol __heap = start HEAP
//! symbol K = 0x1234
//! overlay OVLRUN DDR2LOAD .ovl.*      # overlays: same run address, packed load images
//! overflow CODE CODE2                 # input sections that do not fit CODE go to CODE2
//! orphan code CODE                    # sections no place/overlay matches: code here,
//! orphan data DATA                    # anything else here (else they are an error)
//! entry _start
//! [dm40] region DATA40 BLOCK3 ep40 0xE0000 .. 0xE5554   # only in a link with 40-bit DM data
//! [!dm40] region DATA3 BLOCK3 nw32 0xE0000 .. 0xE3FFF   # only in a link without
//! ```
//!
//! A statement may start with conditions in brackets: `[dm40]` (the link has a section of
//! 40-bit data for data memory, such as the compiler's `.data40` and `.bss40`), `[pm40]`
//! (one for program memory: `.pmdata40`, `.pmbss40`) and their negations `[!dm40]`,
//! `[!pm40]`. The statement belongs to the description only when all of them hold, so one
//! file gives a block to 40-bit data in the links that have such data and leaves every other
//! link as it was ([`MemoryMap::for_data`]).
//!
//! Ranges are inclusive (`..` as printed in the data sheet). Views: `pm48` (48-bit
//! instructions), `ep40` (40-bit data, same view as pm48), `nw32`, `sw16`, `lw64`.

use sharc_obj::Width;
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Memory {
    pub name: String,
    pub external: bool,
    /// Block base (48-bit view origin), internal only.
    pub base: u32,
    /// Inclusive normal-word range.
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    pub name: String,
    pub memory: usize,
    /// Physical unit range [start, end).
    pub ustart: u64,
    pub uend: u64,
    /// The view and range as written (for the map file).
    pub view: Width,
    pub vstart: u32,
    pub vend: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub patterns: Vec<String>,
    pub region: usize,
    pub prefer: bool,
}

/// `overlay RUN LOAD PATTERN...`: every matching section becomes an overlay that runs at the
/// same address in region RUN and is stored, packed into 32-bit words, in region LOAD.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Overlay {
    pub patterns: Vec<String>,
    pub run: usize,
    pub load: usize,
}

/// `orphan code|data REGION`: where the allocated sections that no `place` or `overlay`
/// statement matches go, executable ones (`code`) or the others (`data`); for sections named by
/// the program (`__attribute__((section("mycode")))`), as GNU ld places orphans by their flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Orphan {
    pub code: bool,
    pub region: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymDef {
    Start(usize),
    End(usize),
    Value(u32),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemoryMap {
    pub memories: Vec<Memory>,
    pub regions: Vec<Region>,
    pub places: Vec<Place>,
    pub overlays: Vec<Overlay>,
    pub orphans: Vec<Orphan>,
    /// `overflow FROM TO`: where the input sections go that do not fit region FROM.
    pub overflows: Vec<(usize, usize)>,
    pub symbols: Vec<(String, SymDef)>,
    pub entry: Option<String>,
    /// The descriptions of the links with 40-bit data, by (`dm40`, `pm40`), when the file
    /// has conditional statements ([`MemoryMap::for_data`]); the description itself is the
    /// one without such data.
    /// One with an error (regions that overlap, say) is an error of the links that need it.
    pub alts: Vec<((bool, bool), Result<MemoryMap, MemError>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemError {
    pub line: usize,
    pub msg: String,
}
impl fmt::Display for MemError {
    // TRLC-LINKS: REQ-TC-020
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "memory file line {}: {}", self.line, self.msg)
    }
}
impl std::error::Error for MemError {}

/// Built-in description of the ADSP-21469 (data sheet Table 3; DDR2 bank 0 per the external
/// memory table).
pub const ADSP21469: &str = include_str!("../mem/adsp21469.mem");
/// Built-in description of the ADSP-21371 (data sheet rev D, Tables 3 and 5).
pub const ADSP21371: &str = include_str!("../mem/adsp21371.mem");
/// Built-in description of the ADSP-21569.
pub const ADSP21569: &str = include_str!("../mem/adsp21569.mem");
/// ADSP-2148x data sheet rev I pp. 8–9, tables 5, 7 and 8: the 21489 shares
/// the SRAM views and bank 0 data and instruction windows, not the controller.
pub const ADSP21489: &str = include_str!("../mem/adsp21489.mem");

// TRLC-LINKS: REQ-TC-020
/// The built-in description of the processor family in the ELF `e_flags` of a link's inputs;
/// None for a family without one.
pub fn built_in(e_flags: u32) -> Option<&'static str> {
    sharc_isa::target::Cpu::from_elf_flags(e_flags).map(|c| c.chip().memory_map)
}

// TRLC-LINKS: REQ-TC-020
pub fn view_from_name(s: &str) -> Option<Width> {
    Some(match s {
        "pm48" => Width::W48,
        "ep40" => Width::W40,
        "nw32" | "normal" => Width::W32,
        "sw16" | "short" => Width::W16,
        "lw64" | "long" => Width::W64,
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-020
pub fn parse_num(s: &str) -> Option<u32> {
    let s = s.replace('_', "");
    if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u32::from_str_radix(h, 16).ok()
    } else {
        s.parse().ok()
    }
}

impl Memory {
    // TRLC-LINKS: REQ-TC-020
    /// Physical unit of a word address in a view; None if the view is not available or the
    /// address is not inside this memory.
    pub fn to_unit(&self, view: Width, addr: u32) -> Option<u64> {
        let a = addr as u64;
        if view == Width::W32 {
            return Some(a * 2);
        }
        if self.external {
            ext_to_unit(view, a)
        } else {
            self.int_to_unit(view, a)
        }
    }

    // TRLC-LINKS: REQ-TC-020
    /// [`Memory::to_unit`] of an internal block in a view other than normal word.
    fn int_to_unit(&self, view: Width, a: u64) -> Option<u64> {
        match view {
            Width::W16 => Some(a),
            Width::W64 => Some(a * 4),
            Width::W48 | Width::W40 => {
                let b = self.base as u64;
                (a >= b).then(|| 2 * b + (a - b) * 3)
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-020
    /// Word address in a view of a physical unit (must be aligned to that view's word).
    pub fn from_unit(&self, view: Width, u: u64) -> Option<u32> {
        let a = if view == Width::W32 {
            u.is_multiple_of(2).then_some(u / 2)
        } else if self.external {
            ext_from_unit(view, u)
        } else {
            self.int_from_unit(view, u)
        }?;
        u32::try_from(a).ok()
    }

    // TRLC-LINKS: REQ-TC-020
    /// [`Memory::from_unit`] of an internal block in a view other than normal word.
    fn int_from_unit(&self, view: Width, u: u64) -> Option<u64> {
        match view {
            Width::W16 => Some(u),
            Width::W64 => u.is_multiple_of(4).then_some(u / 4),
            Width::W48 | Width::W40 => {
                let b2 = 2 * self.base as u64;
                let ok = u >= b2 && (u - b2).is_multiple_of(3);
                ok.then(|| self.base as u64 + (u - b2) / 3)
            }
            _ => None,
        }
    }

    // TRLC-LINKS: REQ-TC-020
    /// Round a unit up to the next position where a word of `view` with word-address
    /// alignment `align` can start.
    pub fn align_unit(&self, view: Width, u: u64, align: u32) -> Option<u64> {
        let align = align.max(1);
        (u..u + 4 * align as u64 + 8).find(|&x| {
            self.from_unit(view, x)
                .is_some_and(|a| a.is_multiple_of(align))
        })
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-371
    /// The physical units [start, end) in which words of `view` can lie (other limits of
    /// the memory aside): the ISA and VISA windows of external memory, the 48-bit view from
    /// an internal block's base.
    pub fn view_units(&self, view: Width) -> (u64, u64) {
        match (self.external, view) {
            (_, Width::W32) => (0, u64::MAX),
            (true, Width::W48 | Width::W40) => EXT_ISA_UNITS,
            (true, Width::W16) => EXT_VISA_UNITS,
            (false, Width::W48 | Width::W40) => (2 * self.base as u64, u64::MAX),
            (false, Width::W16 | Width::W64) => (0, u64::MAX),
            _ => (0, 0),
        }
    }

    // TRLC-LINKS: REQ-TC-020
    // TRLC-LINKS: REQ-TC-1529
    /// The IMDW bit of the block in SYSCTL (bits 9 to 12 for blocks 0 to 3, PGR A-37;
    /// block b holds the normal-word addresses from 0x80000 + b * 0x20000): set, every
    /// data-register access to the block moves 40 bits. None for other memory.
    pub fn imdw_bit(&self) -> Option<u32> {
        let b = self.start.checked_sub(0x8_0000)? >> 17;
        (!self.external && b < 4).then(|| 1 << (9 + b))
    }
    // TRLC-LINKS: REQ-TC-020
    pub fn ustart(&self) -> u64 {
        self.start as u64 * 2
    }
    // TRLC-LINKS: REQ-TC-020
    pub fn uend(&self) -> u64 {
        (self.end as u64 + 1) * 2
    }
}

// TRLC-LINKS: REQ-TC-020
/// External memory is 16 bits wide: a 32-bit word takes two 16-bit locations, an ISA
/// instruction three and a VISA parcel one, so the physical location of ISA address L is 3L
/// (HWR 4-44..4-45, table 4-9, and 4-91 for DDR2); ISA code only in bank 0 at
/// 0x200000-0x5FFFFF, VISA at 0x600000-0xFFFFFF (data sheet table 5). Views other than
/// normal word.
fn ext_to_unit(view: Width, a: u64) -> Option<u64> {
    match view {
        Width::W48 if (0x20_0000..0x60_0000).contains(&a) => Some(a * 3),
        Width::W16 if (0x60_0000..0x100_0000).contains(&a) => Some(a),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-020
/// The inverse of [`ext_to_unit`].
fn ext_from_unit(view: Width, u: u64) -> Option<u64> {
    let within = |(s, e): (u64, u64)| (s..e).contains(&u);
    match view {
        Width::W48 if u.is_multiple_of(3) && within(EXT_ISA_UNITS) => Some(u / 3),
        Width::W16 if within(EXT_VISA_UNITS) => Some(u),
        _ => None,
    }
}

/// External memory units of ISA code (ISA addresses 0x200000-0x5FFFFF, three units each).
const EXT_ISA_UNITS: (u64, u64) = (0x60_0000, 0x120_0000);
/// External memory units of VISA code (parcel addresses 0x600000-0xFFFFFF, one unit each).
const EXT_VISA_UNITS: (u64, u64) = (0x60_0000, 0x100_0000);

// TRLC-LINKS: REQ-TC-020
/// The index of a named entry, or the "unknown KIND NAME" error.
fn index_of<'a>(
    mut names: impl Iterator<Item = &'a str>,
    name: &str,
    kind: &str,
) -> Result<usize, String> {
    names
        .position(|x| x == name)
        .ok_or_else(|| format!("unknown {kind} {name}"))
}

// TRLC-LINKS: REQ-TC-020
/// A number of the memory file, or the "bad number" error.
fn num(s: &str) -> Result<u32, String> {
    parse_num(s).ok_or_else(|| format!("bad number '{s}'"))
}

impl MemoryMap {
    // ENGMODEL-LINKS: DO-TC-MEMORY-MAP, IF-TC-MEMORY-DESC
    // TRLC-LINKS: REQ-TC-020, REQ-TC-431
    pub fn parse(text: &str) -> Result<MemoryMap, MemError> {
        let (mut m, conditional) = MemoryMap::parse_for(text, (false, false))?;
        m.check_pm_blocks()?;
        if conditional {
            for c in [(true, false), (false, true), (true, true)] {
                m.alts.push((c, MemoryMap::parse_for(text, c).map(|x| x.0)));
            }
        }
        Ok(m)
    }

    // TRLC-LINKS: REQ-TC-1528
    /// The description of a link with (`dm40`) or without 40-bit data for data memory and
    /// with (`pm40`) or without such data for program memory: the statements whose
    /// conditions hold. A file without conditional statements is one description.
    pub fn for_data(&self, dm40: bool, pm40: bool) -> Result<&MemoryMap, MemError> {
        match self.alts.iter().find(|(c, _)| *c == (dm40, pm40)) {
            Some((_, m)) => m.as_ref().map_err(|e| e.clone()),
            None => Ok(self),
        }
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-1528
    /// The statements of `text` whose conditions hold for `has` = (`dm40`, `pm40`), and
    /// whether any statement has a condition. (The three-block rule of
    /// [`MemoryMap::check_pm_blocks`] is for the caller: a description with a 40-bit block
    /// has only two blocks left for the stack and the 32-bit data.)
    fn parse_for(text: &str, has: (bool, bool)) -> Result<(MemoryMap, bool), MemError> {
        let mut m = MemoryMap::default();
        let mut conditional = false;
        for (ln, raw) in text.lines().enumerate() {
            let l = raw.split('#').next().unwrap_or("").trim();
            if l.is_empty() {
                continue;
            }
            let mut t: Vec<&str> = l.split_whitespace().collect();
            let mut holds = true;
            while t.first().is_some_and(|w| w.starts_with('[')) {
                conditional = true;
                holds &=
                    condition(t.remove(0), has).map_err(|msg| MemError { line: ln + 1, msg })?;
            }
            if !holds {
                continue;
            }
            if t.is_empty() {
                return Err(MemError {
                    line: ln + 1,
                    msg: "a condition without a statement".into(),
                });
            }
            m.statement(&t)
                .map_err(|msg| MemError { line: ln + 1, msg })?;
        }
        m.check_overlaps()?;
        Ok((m, conditional))
    }

    // ENGMODEL-LINKS: IF-TC-MEMORY-DESC
    // TRLC-LINKS: REQ-TC-020, REQ-TC-431
    /// One statement (its words `t`).
    fn statement(&mut self, t: &[&str]) -> Result<(), String> {
        match STATEMENTS.iter().find(|(k, _)| *k == t[0]) {
            Some((_, parse)) => parse(self, t),
            None => Err(format!("unknown statement '{}'", t[0])),
        }
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-060
    /// `entry SYMBOL`
    fn entry_statement(&mut self, t: &[&str]) -> Result<(), String> {
        if t.len() != 2 {
            return Err("expected 'entry SYMBOL'".into());
        }
        self.entry = Some(t[1].into());
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// `memory NAME internal base B normal S .. E | memory NAME external normal S .. E`
    fn memory(&mut self, t: &[&str]) -> Result<(), String> {
        let (external, rest) = match t.get(2).copied() {
            Some("internal") => (false, &t[3..]),
            Some("external") => (true, &t[3..]),
            _ => return Err("expected 'internal' or 'external'".into()),
        };
        let (base, rest) = if external {
            (0, rest)
        } else {
            internal_base(rest)?
        };
        let (start, end) = normal_range(rest)?;
        if !external && start < base {
            return Err("range below base".into());
        }
        if self.memories.iter().any(|x| x.name == t[1]) {
            return Err(format!("duplicate memory {}", t[1]));
        }
        self.memories.push(Memory {
            name: t[1].into(),
            external,
            base,
            start,
            end,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// `region NAME MEMORY VIEW START .. END`
    fn region(&mut self, t: &[&str]) -> Result<(), String> {
        if t.len() != 7 || t[5] != ".." {
            return Err("expected 'region NAME MEMORY VIEW START .. END'".into());
        }
        let mi = index_of(
            self.memories.iter().map(|x| x.name.as_str()),
            t[2],
            "memory",
        )?;
        let view = view_from_name(t[3]).ok_or_else(|| format!("unknown view {}", t[3]))?;
        let (vs, ve) = (num(t[4])?, num(t[6])?);
        let mem = &self.memories[mi];
        let us = mem
            .to_unit(view, vs)
            .ok_or_else(|| format!("view {} not available in {}", t[3], mem.name))?;
        let ue = mem.to_unit(view, ve).ok_or("bad end address")? + view.units() as u64;
        if ue <= us || us < mem.ustart() || ue > mem.uend() {
            return Err(format!("region {} outside memory {}", t[1], mem.name));
        }
        if self.regions.iter().any(|r| r.name == t[1]) {
            return Err(format!("duplicate region {}", t[1]));
        }
        self.regions.push(Region {
            name: t[1].into(),
            memory: mi,
            ustart: us,
            uend: ue,
            view,
            vstart: vs,
            vend: ve,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// The index of region `n`.
    fn region_index(&self, n: &str) -> Result<usize, String> {
        index_of(self.regions.iter().map(|r| r.name.as_str()), n, "region")
    }

    // TRLC-LINKS: REQ-TC-020
    /// `place PATTERN... REGION`
    fn place(&mut self, t: &[&str]) -> Result<(), String> {
        if t.len() < 3 {
            return Err("expected 'place PATTERN... REGION'".into());
        }
        let region = self.region_index(t[t.len() - 1])?;
        self.places.push(Place {
            patterns: t[1..t.len() - 1].iter().map(|s| s.to_string()).collect(),
            region,
            prefer: t[0] == "prefer",
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-022
    /// `overlay RUN-REGION LOAD-REGION PATTERN...`
    fn overlay(&mut self, t: &[&str]) -> Result<(), String> {
        if t.len() < 4 {
            return Err("expected 'overlay RUN-REGION LOAD-REGION PATTERN...'".into());
        }
        let (run, load) = (self.region_index(t[1])?, self.region_index(t[2])?);
        if self.memories[self.regions[run].memory].external {
            return Err("overlay run region must be internal memory".into());
        }
        self.overlays.push(Overlay {
            patterns: t[3..].iter().map(|s| s.to_string()).collect(),
            run,
            load,
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// `orphan code|data REGION`
    fn orphan(&mut self, t: &[&str]) -> Result<(), String> {
        let code = match (t.len(), t.get(1).copied()) {
            (3, Some("code")) => true,
            (3, Some("data")) => false,
            _ => return Err("expected 'orphan code|data REGION'".into()),
        };
        let region = self.region_index(t[2])?;
        if self.orphans.iter().any(|o| o.code == code) {
            return Err(format!("second 'orphan {}' statement", t[1]));
        }
        self.orphans.push(Orphan { code, region });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// `overflow FROM TO` (at most one per FROM, and no way back to it).
    fn overflow(&mut self, t: &[&str]) -> Result<(), String> {
        let [_, from, to] = t else {
            return Err("expected 'overflow REGION REGION'".into());
        };
        let (from, to) = (self.region_index(from)?, self.region_index(to)?);
        if self.overflow_of(from).is_some() {
            return Err(format!("second 'overflow {}' statement", t[1]));
        }
        let mut at = Some(to);
        while let Some(r) = at {
            if r == from {
                return Err(format!("'overflow' leads from {} back to it", t[1]));
            }
            at = self.overflow_of(r);
        }
        self.overflows.push((from, to));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// The region that takes what does not fit region `r`.
    pub fn overflow_of(&self, r: usize) -> Option<usize> {
        self.overflows
            .iter()
            .find(|(f, _)| *f == r)
            .map(|(_, t)| *t)
    }

    // TRLC-LINKS: REQ-TC-020, REQ-TC-060
    /// `symbol NAME = start|end REGION | VALUE`
    fn symbol(&mut self, t: &[&str]) -> Result<(), String> {
        if t.len() < 4 || t[2] != "=" {
            return Err("expected 'symbol NAME = start|end REGION | VALUE'".into());
        }
        let d = match (t[3], t.get(4)) {
            ("start", Some(r)) if t.len() == 5 => SymDef::Start(self.region_index(r)?),
            ("end", Some(r)) if t.len() == 5 => SymDef::End(self.region_index(r)?),
            (v, None) => SymDef::Value(num(v)?),
            _ => return Err("bad symbol definition".into()),
        };
        self.symbols.push((t[1].into(), d));
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-020
    /// Regions must not overlap physically.
    fn check_overlaps(&self) -> Result<(), MemError> {
        for (i, a) in self.regions.iter().enumerate() {
            if let Some(b) = self.regions[i + 1..].iter().find(|b| self.overlap(a, b)) {
                return Err(MemError {
                    line: 0,
                    msg: format!("regions {} and {} overlap", a.name, b.name),
                });
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-460
    /// The compiler pairs a stack access with an access to a default data section, and a
    /// `.pmdata` access with one to `.data`, `.bss` or `.rodata`, in one instruction
    /// (ADR-TC-PMDATA-BLOCK): those must lie in different internal blocks, or every such pair
    /// costs a cycle (PGR 4-110).
    fn check_pm_blocks(&self) -> Result<(), MemError> {
        let stack = self.symbols.iter().find_map(|(n, d)| match d {
            SymDef::Start(r) | SymDef::End(r) if n.starts_with("__stack") => {
                Some(self.regions[*r].memory)
            }
            _ => None,
        });
        let pm = self.section_block(".pmdata");
        let dm = [".data", ".bss", ".rodata"].map(|n| self.section_block(n));
        let internal = |b: &usize| !self.memories[*b].external;
        let shares = |x: Option<usize>, ys: &[Option<usize>]| {
            x.filter(internal)
                .is_some_and(|x| ys.iter().flatten().any(|y| *y == x))
        };
        let all_data = [dm[0], dm[1], dm[2], pm];
        if shares(stack, &all_data) || shares(pm, &dm) {
            return Err(MemError {
                line: 0,
                msg: "the stack, .pmdata and .data/.bss/.rodata must lie in three different \
                      internal blocks (ADR-TC-PMDATA-BLOCK)"
                    .into(),
            });
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-460
    /// The memory (block) of the region the section `name` is placed in.
    fn section_block(&self, name: &str) -> Option<usize> {
        let p = self
            .places
            .iter()
            .find(|p| p.patterns.iter().any(|g| glob(g, name)))?;
        Some(self.regions[p.region].memory)
    }

    // TRLC-LINKS: REQ-TC-020
    /// Regions `a` and `b` share physical units (of the same kind of memory).
    fn overlap(&self, a: &Region, b: &Region) -> bool {
        let same = self.memories[a.memory].external == self.memories[b.memory].external;
        same && a.ustart < b.uend && b.ustart < a.uend
    }
}

/// The statements of a memory file and their parsers.
type Statement = fn(&mut MemoryMap, &[&str]) -> Result<(), String>;
const STATEMENTS: [(&str, Statement); 9] = [
    ("memory", MemoryMap::memory),
    ("region", MemoryMap::region),
    ("place", MemoryMap::place),
    ("prefer", MemoryMap::place),
    ("overlay", MemoryMap::overlay),
    ("orphan", MemoryMap::orphan),
    ("overflow", MemoryMap::overflow),
    ("symbol", MemoryMap::symbol),
    ("entry", MemoryMap::entry_statement),
];

// TRLC-LINKS: REQ-TC-1528
/// Whether condition `w` (`[dm40]`, `[!dm40]`, `[pm40]`, `[!pm40]`) holds for
/// `has` = (`dm40`, `pm40`).
fn condition(w: &str, (dm40, pm40): (bool, bool)) -> Result<bool, String> {
    match w {
        "[dm40]" => Ok(dm40),
        "[!dm40]" => Ok(!dm40),
        "[pm40]" => Ok(pm40),
        "[!pm40]" => Ok(!pm40),
        _ => Err(format!(
            "unknown condition '{w}' (expected [dm40], [!dm40], [pm40] or [!pm40])"
        )),
    }
}

// TRLC-LINKS: REQ-TC-020
/// `normal START .. END` of a memory statement: the inclusive normal-word range.
fn normal_range(rest: &[&str]) -> Result<(u32, u32), String> {
    if rest.len() != 4 || rest[0] != "normal" || rest[2] != ".." {
        return Err("expected 'normal START .. END'".into());
    }
    let (start, end) = (num(rest[1])?, num(rest[3])?);
    if end < start {
        return Err("empty range".into());
    }
    Ok((start, end))
}

// TRLC-LINKS: REQ-TC-020
/// `base B` of an internal memory statement and the words after it.
fn internal_base<'a, 'b>(rest: &'a [&'b str]) -> Result<(u32, &'a [&'b str]), String> {
    if rest.first() != Some(&"base") || rest.len() < 2 {
        return Err("internal memory needs 'base ADDR'".into());
    }
    Ok((num(rest[1])?, &rest[2..]))
}

// TRLC-LINKS: REQ-TC-020
/// Glob match with `*` (any run) and `?` (one char).
pub fn glob(pat: &str, s: &str) -> bool {
    // TRLC-LINKS: REQ-TC-020
    fn go(p: &[u8], s: &[u8]) -> bool {
        match (p.first(), s.first()) {
            (None, None) => true,
            (Some(b'*'), _) => go(&p[1..], s) || (!s.is_empty() && go(p, &s[1..])),
            (Some(b'?'), Some(_)) => go(&p[1..], &s[1..]),
            (Some(a), Some(b)) if a == b => go(&p[1..], &s[1..]),
            _ => false,
        }
    }
    go(pat.as_bytes(), s.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-460
    /// `.pmdata` in the stack's block or in that of `.data`, or the stack in the block of
    /// `.data`, is refused; the built-in map keeps them apart (ADR-TC-PMDATA-BLOCK).
    #[test]
    fn pmdata_block_apart_from_stack_and_data() {
        assert!(MemoryMap::parse(ADSP21469).is_ok());
        let base = "memory B1 internal base 0xA0000 normal 0xB2000 .. 0xBDFFF\n\
                    memory B3 internal base 0xE0000 normal 0xE0000 .. 0xE7FFF\n\
                    region D B1 nw32 0xB2000 .. 0xBDFFF\n\
                    region P B3 nw32 0xE0000 .. 0xE3FFF\n\
                    region S B3 nw32 0xE4000 .. 0xE7FFF\n\
                    place .data .bss D\n";
        let ok = format!("{base}place .pmdata P\n");
        assert!(MemoryMap::parse(&ok).is_ok(), "no stack symbol: no claim");
        let stack = format!("{ok}symbol __stack_end = end S\n");
        let e = MemoryMap::parse(&stack).unwrap_err();
        assert!(e.msg.contains("ADR-TC-PMDATA-BLOCK"), "{e}");
        let data = format!("{base}place .pmdata D\n");
        assert!(MemoryMap::parse(&data).is_err());
        let stack_data = base.replace("place .data .bss D", "place .data .bss S")
            + "symbol __stack_start = start S\n";
        assert!(
            MemoryMap::parse(&stack_data).is_err(),
            "stack and .data in one block"
        );
    }

    // TRLC-LINKS: REQ-TC-020
    #[test]
    fn views_match_data_sheet_table3() {
        let m = MemoryMap::parse(ADSP21469).unwrap();
        let b0 = &m.memories[0];
        // Block 0 SRAM: long 0x49000, 48-bit 0x8C000, normal 0x92000, short 0x124000.
        let u = b0.to_unit(Width::W32, 0x92000).unwrap();
        assert_eq!(b0.from_unit(Width::W64, u), Some(0x49000));
        assert_eq!(b0.from_unit(Width::W48, u), Some(0x8C000));
        assert_eq!(b0.from_unit(Width::W16, u), Some(0x124000));
        // Block 0 SRAM end: 48-bit 0x93FFF ends at normal 0x9DFFF.
        let e = b0.to_unit(Width::W48, 0x93FFF).unwrap() + 3;
        assert_eq!(e, b0.to_unit(Width::W32, 0x9DFFF).unwrap() + 2);
        // Block 2: normal 0xC0000..0xC7FFF <-> 48-bit 0xC0000..0xC5554, short 0x180000.
        let b2 = m.memories.iter().find(|x| x.name == "BLOCK2").unwrap();
        assert_eq!(
            b2.from_unit(Width::W48, b2.to_unit(Width::W32, 0xC0000).unwrap()),
            Some(0xC0000)
        );
        let end48 = b2.to_unit(Width::W48, 0xC5554).unwrap() + 3;
        assert!(end48 <= b2.uend() && end48 + 3 > b2.uend());
        assert_eq!(b2.from_unit(Width::W16, b2.ustart()), Some(0x180000));
        // Block 3 long word start 0x70000.
        let b3 = m.memories.iter().find(|x| x.name == "BLOCK3").unwrap();
        assert_eq!(b3.from_unit(Width::W64, b3.ustart()), Some(0x70000));
    }

    // TRLC-LINKS: REQ-TC-020
    #[test]
    fn parse_errors() {
        assert!(MemoryMap::parse("bogus").is_err());
        assert!(
            MemoryMap::parse("memory A internal base 0x80000 normal 0x90000 .. 0x8FFFF").is_err()
        );
        let two = "memory A internal base 0x80000 normal 0x80000 .. 0x8FFFF\n\
                   region X A nw32 0x80000 .. 0x80FFF\nregion Y A sw16 0x101000 .. 0x101FFF";
        assert!(MemoryMap::parse(two).unwrap_err().msg.contains("overlap"));
        let ext =
            "memory D external normal 0x200000 .. 0x3FFFFF\nregion X D lw64 0x200000 .. 0x200010";
        assert!(MemoryMap::parse(ext).is_err());
        let regions = "memory A internal base 0x80000 normal 0x80000 .. 0x8FFFF\n\
                       region X A nw32 0x80000 .. 0x80FFF\nregion Y A nw32 0x81000 .. 0x81FFF\n";
        assert!(MemoryMap::parse(&format!("{regions}overflow X Y")).is_ok());
        for bad in [
            "overflow X",
            "overflow X X",
            "overflow X Y\noverflow Y X",
            "overflow X Z",
        ] {
            assert!(
                MemoryMap::parse(&format!("{regions}{bad}")).is_err(),
                "{bad}"
            );
        }
    }

    // TRLC-LINKS: REQ-TC-020
    #[test]
    fn glob_works() {
        assert!(glob(".text*", ".text"));
        assert!(glob(".text*", ".text.foo"));
        assert!(!glob(".text*", ".data"));
        assert!(glob("?bss", ".bss"));
    }

    // TRLC-LINKS: REQ-TC-020
    #[test]
    fn external_code_layout() {
        let m = MemoryMap::parse(ADSP21469).unwrap();
        let d = m.memories.iter().find(|x| x.external).unwrap();
        // ISA address 0x200000 = physical 16-bit location 0x600000 (HWR table 4-9) = the
        // first half of data word 0x300000
        assert_eq!(d.to_unit(Width::W48, 0x20_0000), Some(0x60_0000));
        assert_eq!(d.from_unit(Width::W32, 0x60_0000), Some(0x30_0000));
        assert_eq!(d.to_unit(Width::W48, 0x60_0000), None);
        assert_eq!(d.to_unit(Width::W16, 0x60_0000), Some(0x60_0000));
    }

    // TRLC-LINKS: REQ-TC-020
    #[test]
    fn align_48_in_block() {
        let m = MemoryMap::parse(ADSP21469).unwrap();
        let b0 = &m.memories[0];
        let u = b0.to_unit(Width::W32, 0x92001).unwrap();
        let a = b0.align_unit(Width::W48, u, 1).unwrap();
        assert_eq!(b0.from_unit(Width::W48, a), Some(0x8C001));
        let a = b0.align_unit(Width::W48, u, 4).unwrap();
        assert_eq!(b0.from_unit(Width::W48, a), Some(0x8C004));
    }
}
