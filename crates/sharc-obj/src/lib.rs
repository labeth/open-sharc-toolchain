// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! Object format for the open SHARC toolchain: ELF32 with SHARC word-addressed sections.
//!
//! The format is ours (documented in `docs/object-format.md`). It follows the System V gABI
//! ELF32 layout, little-endian, with these SHARC-specific rules:
//!
//! - `e_machine` = [`EM_SHARC_OPEN`] (a private value, not the officially registered SHARC
//!   number, so our files are never mistaken for vendor objects).
//! - Every allocatable section holds words of one width ([`Width`]); `sh_entsize` is the
//!   width in bytes (2, 4, 6 or 8) and each word is stored little-endian in that many bytes.
//! - `sh_addr`, `st_value` and relocation targets are *word addresses* in the address view
//!   that matches the width (short, normal, instruction/extended, long; data sheet table 3).
//!   `r_offset` is a byte offset into the section's data, always a multiple of `sh_entsize`.
//!
//! [`Object`] is the in-memory model used by the assembler, linker, loader and dumpers.

pub mod debug;
pub mod elf;
pub mod reloc;

pub use reloc::{RelocError, RelocType};

// TRLC-LINKS: REQ-TC-1550
/// `--version` anywhere on the command line prints the tool's name and the toolchain's version
/// and returns true: the tool then ends successfully. Every tool of a release asks this first.
pub fn version_asked(tool: &str) -> bool {
    let asked = std::env::args().skip(1).any(|a| a == "--version");
    if asked {
        println!(
            "{tool} (open-sharc-toolchain) {}",
            env!("CARGO_PKG_VERSION")
        );
    }
    asked
}

/// Private ELF machine number (in the 0x9000+ range used for unofficial machines).
pub const EM_SHARC_OPEN: u16 = 0x9053;
/// `e_flags` low byte: processor family. 1 = ADSP-2146x.
pub const EF_SHARC_2146X: u32 = 1;
/// `e_flags` low byte 2: SHARC+ (ADSP-2156x), sharc_isa::target::Cpu::elf_family.
pub const EF_SHARC_PLUS: u32 = 2;
/// `e_flags` bits 9..8: the format of C `double` the object's interface depends on
/// ([`float_abi_code`]: 0 none, the object links with any; 1 IEEE single, `-fdouble=32`;
/// 2 the 40-bit format, `-fdouble=40`; 3 IEEE double, `-fdouble=64`).
pub const EF_SHARC_DOUBLE_SHIFT: u32 = 8;
/// `e_flags` bits 11..10: the same for C `long double`.
pub const EF_SHARC_LONG_DOUBLE_SHIFT: u32 = 10;
/// The `e_flags` bits of both floating formats.
pub const EF_SHARC_FLOAT_ABI_MASK: u32 = 0xF << EF_SHARC_DOUBLE_SHIFT;

// TRLC-LINKS: REQ-TC-1465
/// The two-bit code of a floating format of `bits` bits (32, 40, 64; 0 for none).
pub fn float_abi_code(bits: u32) -> u32 {
    match bits {
        32 => 1,
        40 => 2,
        64 => 3,
        _ => 0,
    }
}

// TRLC-LINKS: REQ-TC-1465
/// The `e_flags` bits recording the formats of `double` and `long double` (in bits, 0 where
/// the interface does not depend on one).
pub fn float_abi_flags(double_bits: u32, long_double_bits: u32) -> u32 {
    float_abi_code(double_bits) << EF_SHARC_DOUBLE_SHIFT
        | float_abi_code(long_double_bits) << EF_SHARC_LONG_DOUBLE_SHIFT
}

// TRLC-LINKS: REQ-TC-1466
/// The formats of `double` and `long double` in bits (0: none) that `e_flags` records.
pub fn float_abi_of(flags: u32) -> (u32, u32) {
    let bits = |c: u32| match c & 3 {
        1 => 32,
        2 => 40,
        3 => 64,
        _ => 0,
    };
    (
        bits(flags >> EF_SHARC_DOUBLE_SHIFT),
        bits(flags >> EF_SHARC_LONG_DOUBLE_SHIFT),
    )
}

/// Section lives in program memory (PM) address space as seen by the programmer
/// (`.section` qualifier; on the 2146x PM and DM share the internal blocks, so this is a
/// placement hint for the linker).
pub const SHF_SHARC_PM: u32 = 0x1000_0000;
/// 48-bit storage holding 40-bit extended-precision data rather than instructions.
pub const SHF_SHARC_W40: u32 = 0x2000_0000;

/// Word width of a section and therefore its address view (data sheet table 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Width {
    /// 16-bit short words; short-word addresses.
    W16,
    /// 32-bit normal words; normal-word addresses.
    W32,
    /// 40-bit extended-precision data in 48-bit storage; 48-bit view addresses.
    W40,
    /// 48-bit instructions; instruction (48-bit view) addresses.
    W48,
    /// 64-bit long words; long-word addresses.
    W64,
    /// Bytes: non-allocated sections only (DWARF), never in SHARC memory.
    W8,
}

impl Width {
    // TRLC-LINKS: REQ-TC-012
    pub fn bytes(self) -> usize {
        match self {
            Width::W8 => 1,
            Width::W16 => 2,
            Width::W32 => 4,
            Width::W40 | Width::W48 => 6,
            Width::W64 => 8,
        }
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn bits(self) -> u32 {
        match self {
            Width::W8 => 8,
            Width::W16 => 16,
            Width::W32 => 32,
            Width::W40 | Width::W48 => 48,
            Width::W64 => 64,
        }
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn mask(self) -> u64 {
        if self == Width::W64 {
            u64::MAX
        } else {
            (1u64 << self.bits()) - 1
        }
    }
    // TRLC-LINKS: REQ-TC-012
    /// Size of one word in 16-bit physical units (short word = 1).
    pub fn units(self) -> u32 {
        match self {
            Width::W8 => 0,
            Width::W16 => 1,
            Width::W32 => 2,
            Width::W40 | Width::W48 => 3,
            Width::W64 => 4,
        }
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn name(self) -> &'static str {
        match self {
            Width::W8 => "byte",
            Width::W16 => "sw16",
            Width::W32 => "nw32",
            Width::W40 => "ep40",
            Width::W48 => "pm48",
            Width::W64 => "lw64",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SecFlags {
    pub alloc: bool,
    pub write: bool,
    pub exec: bool,
    /// PM-space qualifier ([`SHF_SHARC_PM`]).
    pub pm: bool,
    /// No file contents (zero-initialised, `SHT_NOBITS`).
    pub nobits: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reloc {
    /// Word index within the section.
    pub offset: u32,
    pub rtype: RelocType,
    /// Index into [`Object::symbols`].
    pub sym: usize,
    pub addend: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    pub name: String,
    pub width: Width,
    pub flags: SecFlags,
    /// Word address (meaningful once placed, or for absolute sections).
    pub addr: u32,
    /// Alignment in words (power of two, >= 1).
    pub align: u32,
    /// Contents (one entry per word, masked to the width). Empty for NOBITS.
    pub data: Vec<u64>,
    /// Size in words (== data.len() unless NOBITS).
    pub size: u32,
    pub relocs: Vec<Reloc>,
    /// Overlay load image: normal-word address where the loader stores the section's words
    /// packed into 32-bit words (as boot payload, `docs/object-format.md`); `addr` is the run
    /// address. `None` = loaded where it runs.
    pub lma: Option<u32>,
}

impl Section {
    // TRLC-LINKS: REQ-TC-012
    pub fn new(name: &str, width: Width, flags: SecFlags) -> Section {
        Section {
            name: name.to_string(),
            width,
            flags,
            addr: 0,
            align: 1,
            data: Vec::new(),
            size: 0,
            relocs: Vec::new(),
            lma: None,
        }
    }
    // TRLC-LINKS: REQ-TC-012
    /// Append one word; returns its word offset.
    pub fn push(&mut self, w: u64) -> u32 {
        let off = self.size;
        if !self.flags.nobits {
            self.data.push(w & self.width.mask());
        }
        self.size += 1;
        off
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn end(&self) -> u32 {
        self.addr + self.size
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymSection {
    Undef,
    Abs,
    Sec(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bind {
    Local,
    Global,
    Weak,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymKind {
    NoType,
    Object,
    Func,
    Section,
    File,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    /// Word offset in its section (relocatable) or word address (executable, absolute).
    pub value: u32,
    /// Size in words.
    pub size: u32,
    pub section: SymSection,
    pub bind: Bind,
    pub kind: SymKind,
}

impl Symbol {
    // TRLC-LINKS: REQ-TC-012
    pub fn new(name: &str, section: SymSection, value: u32) -> Symbol {
        Symbol {
            name: name.to_string(),
            value,
            size: 0,
            section,
            bind: Bind::Local,
            kind: SymKind::NoType,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjKind {
    Relocatable,
    Executable,
}

// ENGMODEL-LINKS: DO-TC-OBJECT
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    pub kind: ObjKind,
    pub flags: u32,
    /// Entry point (instruction address), executables only.
    pub entry: u32,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
}

impl Default for Object {
    // TRLC-LINKS: REQ-TC-012
    fn default() -> Self {
        Object {
            kind: ObjKind::Relocatable,
            flags: EF_SHARC_2146X,
            entry: 0,
            sections: Vec::new(),
            symbols: Vec::new(),
        }
    }
}

impl Object {
    // TRLC-LINKS: REQ-TC-012
    pub fn section_index(&self, name: &str) -> Option<usize> {
        self.sections.iter().position(|s| s.name == name)
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn symbol_index(&self, name: &str) -> Option<usize> {
        self.symbols.iter().position(|s| s.name == name)
    }
    // TRLC-LINKS: REQ-TC-012
    /// Absolute word address of a symbol in an executable (or offset for relocatables).
    pub fn symbol_address(&self, idx: usize) -> u32 {
        let s = &self.symbols[idx];
        match (self.kind, s.section) {
            (ObjKind::Relocatable, SymSection::Sec(i)) => self.sections[i].addr + s.value,
            _ => s.value,
        }
    }
    // TRLC-LINKS: REQ-TC-012
    pub fn to_bytes(&self) -> Vec<u8> {
        elf::write(self)
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    pub fn parse(bytes: &[u8]) -> Result<Object, elf::ElfError> {
        elf::read(bytes)
    }
}
#[cfg(kani)]
mod kani_proofs;
