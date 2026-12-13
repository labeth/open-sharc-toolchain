// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! ELF32 little-endian reader and writer for [`Object`] (System V gABI layout).

use crate::*;
use std::collections::HashMap;
use std::fmt;

const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const SHT_PROGBITS: u32 = 1;
const SHT_SYMTAB: u32 = 2;
const SHT_STRTAB: u32 = 3;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHF_WRITE: u32 = 1;
const SHF_ALLOC: u32 = 2;
const SHF_EXECINSTR: u32 = 4;
const SHF_INFO_LINK: u32 = 0x40;
const SHN_ABS: u16 = 0xFFF1;
const PT_LOAD: u32 = 1;

const EHDR: usize = 52;
const PHDR: usize = 32;
const SHDR: usize = 40;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfError(pub String);

impl fmt::Display for ElfError {
    // TRLC-LINKS: REQ-TC-013
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ELF: {}", self.0)
    }
}
impl std::error::Error for ElfError {}

// TRLC-LINKS: REQ-TC-013
fn err<T>(m: impl Into<String>) -> Result<T, ElfError> {
    Err(ElfError(m.into()))
}

struct StrTab {
    data: Vec<u8>,
    map: HashMap<String, u32>,
}
impl StrTab {
    // TRLC-LINKS: REQ-TC-012
    fn new() -> StrTab {
        StrTab {
            data: vec![0],
            map: HashMap::new(),
        }
    }
    // TRLC-LINKS: REQ-TC-012
    fn add(&mut self, s: &str) -> u32 {
        if s.is_empty() {
            return 0;
        }
        if let Some(&o) = self.map.get(s) {
            return o;
        }
        let o = self.data.len() as u32;
        self.data.extend_from_slice(s.as_bytes());
        self.data.push(0);
        self.map.insert(s.to_string(), o);
        o
    }
}

// TRLC-LINKS: REQ-TC-012
fn p16(v: &mut Vec<u8>, x: u16) {
    v.extend_from_slice(&x.to_le_bytes());
}
// TRLC-LINKS: REQ-TC-012
fn p32(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}

// TRLC-LINKS: REQ-TC-012
fn word_bytes(width: Width, data: &[u64]) -> Vec<u8> {
    let n = width.bytes();
    let mut out = Vec::with_capacity(data.len() * n);
    for &w in data {
        out.extend_from_slice(&w.to_le_bytes()[..n]);
    }
    out
}

#[derive(Default)]
struct Shdr {
    name: u32,
    typ: u32,
    flags: u32,
    addr: u32,
    offset: u32,
    size: u32,
    link: u32,
    info: u32,
    align: u32,
    entsize: u32,
}

// TRLC-LINKS: REQ-TC-012
fn bind_code(b: Bind) -> u8 {
    match b {
        Bind::Local => 0,
        Bind::Global => 1,
        Bind::Weak => 2,
    }
}

// TRLC-LINKS: REQ-TC-012
fn type_code(k: SymKind) -> u8 {
    match k {
        SymKind::NoType => 0,
        SymKind::Object => 1,
        SymKind::Func => 2,
        SymKind::Section => 3,
        SymKind::File => 4,
    }
}

// TRLC-LINKS: REQ-TC-012
fn shndx(s: SymSection) -> u16 {
    match s {
        SymSection::Undef => 0,
        SymSection::Abs => SHN_ABS,
        SymSection::Sec(k) => (k + 1) as u16,
    }
}

// TRLC-LINKS: REQ-TC-012
/// One `Elf32_Sym` entry.
fn sym_entry(symtab: &mut Vec<u8>, strtab: &mut StrTab, s: &Symbol) {
    p32(symtab, strtab.add(&s.name));
    p32(symtab, s.value);
    p32(symtab, s.size);
    symtab.push((bind_code(s.bind) << 4) | type_code(s.kind));
    symtab.push(0);
    p16(symtab, shndx(s.section));
}

/// The symbol table, its string table, the new index of every symbol and the first global.
struct SymTab {
    data: Vec<u8>,
    strtab: StrTab,
    newidx: Vec<u32>,
    first_global: usize,
}

// TRLC-LINKS: REQ-TC-012
/// Symbol order: null, locals, then globals (gABI: sh_info = first non-local).
fn symbol_table(obj: &Object) -> SymTab {
    let n = obj.symbols.len();
    let mut order: Vec<usize> = (0..n)
        .filter(|&i| obj.symbols[i].bind == Bind::Local)
        .collect();
    let first_global = order.len() + 1;
    order.extend((0..n).filter(|&i| obj.symbols[i].bind != Bind::Local));
    let mut newidx = vec![0u32; n];
    for (k, &i) in order.iter().enumerate() {
        newidx[i] = (k + 1) as u32;
    }
    let mut strtab = StrTab::new();
    let mut data = vec![0u8; 16];
    for &i in &order {
        sym_entry(&mut data, &mut strtab, &obj.symbols[i]);
    }
    SymTab {
        data,
        strtab,
        newidx,
        first_global,
    }
}

// TRLC-LINKS: REQ-TC-012
/// The ELF section flags of a section.
fn elf_flags(s: &Section) -> u32 {
    [
        (s.flags.alloc, SHF_ALLOC),
        (s.flags.write, SHF_WRITE),
        (s.flags.exec, SHF_EXECINSTR),
        (s.flags.pm, SHF_SHARC_PM),
        (s.width == Width::W40, SHF_SHARC_W40),
    ]
    .iter()
    .filter(|f| f.0)
    .fold(0, |a, f| a | f.1)
}

// TRLC-LINKS: REQ-TC-012
/// The `Elf32_Rela` entries of a section.
fn rela_bytes(s: &Section, newidx: &[u32]) -> Vec<u8> {
    let eb = s.width.bytes() as u32;
    let mut b = Vec::new();
    for r in &s.relocs {
        p32(&mut b, r.offset * eb);
        p32(&mut b, (newidx[r.sym] << 8) | r.rtype.code as u32);
        p32(&mut b, r.addend as i32 as u32);
    }
    b
}

/// The section headers being written and their contents.
struct Writer {
    shstr: StrTab,
    shdrs: Vec<Shdr>,
    blobs: Vec<Vec<u8>>,
}

impl Writer {
    // TRLC-LINKS: REQ-TC-012
    fn push(&mut self, h: Shdr, blob: Vec<u8>) {
        self.shdrs.push(h);
        self.blobs.push(blob);
    }

    // TRLC-LINKS: REQ-TC-012
    fn sections(&mut self, obj: &Object) {
        for s in &obj.sections {
            let eb = s.width.bytes() as u32;
            let typ = if s.flags.nobits {
                SHT_NOBITS
            } else {
                SHT_PROGBITS
            };
            let h = Shdr {
                name: self.shstr.add(&s.name),
                typ,
                flags: elf_flags(s),
                addr: s.addr,
                size: s.size * eb,
                align: s.align.max(1),
                entsize: eb,
                ..Default::default()
            };
            let blob = if s.flags.nobits {
                Vec::new()
            } else {
                word_bytes(s.width, &s.data)
            };
            self.push(h, blob);
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn relocations(&mut self, obj: &Object, (newidx, symtab_index): (&[u32], u32)) {
        for (k, s) in obj.sections.iter().enumerate() {
            if s.relocs.is_empty() {
                continue;
            }
            let b = rela_bytes(s, newidx);
            let h = Shdr {
                name: self.shstr.add(&format!(".rela{}", s.name)),
                typ: SHT_RELA,
                flags: SHF_INFO_LINK,
                size: b.len() as u32,
                link: symtab_index,
                info: (k + 1) as u32,
                align: 4,
                entsize: 12,
                ..Default::default()
            };
            self.push(h, b);
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// `.symtab`, `.strtab` and `.shstrtab` (whose index is returned).
    fn tables(&mut self, st: SymTab, symtab_index: u32) -> usize {
        let h = Shdr {
            name: self.shstr.add(".symtab"),
            typ: SHT_SYMTAB,
            size: st.data.len() as u32,
            link: symtab_index + 1,
            info: st.first_global as u32,
            align: 4,
            entsize: 16,
            ..Default::default()
        };
        self.push(h, st.data);
        let h = Shdr {
            name: self.shstr.add(".strtab"),
            typ: SHT_STRTAB,
            size: st.strtab.data.len() as u32,
            align: 1,
            ..Default::default()
        };
        self.push(h, st.strtab.data);
        let shstrndx = self.shdrs.len() + 1;
        let nm = self.shstr.add(".shstrtab");
        let shstr_data = std::mem::take(&mut self.shstr.data);
        let h = Shdr {
            name: nm,
            typ: SHT_STRTAB,
            size: shstr_data.len() as u32,
            align: 1,
            ..Default::default()
        };
        self.push(h, shstr_data);
        shstrndx
    }

    // TRLC-LINKS: REQ-TC-012
    /// The section contents (4-byte aligned) after `off` bytes of headers; the offset of
    /// the section header table.
    fn layout(&mut self, mut off: usize) -> (Vec<u8>, usize) {
        let mut body = Vec::new();
        for (h, b) in self.shdrs.iter_mut().zip(&self.blobs) {
            while !(off + body.len()).is_multiple_of(4) {
                body.push(0);
            }
            h.offset = (off + body.len()) as u32;
            body.extend_from_slice(b);
        }
        off += body.len();
        while !off.is_multiple_of(4) {
            body.push(0);
            off += 1;
        }
        (body, off)
    }
}

// TRLC-LINKS: REQ-TC-012
/// The ELF header.
fn file_header(
    obj: &Object,
    (nloads, shoff): (usize, usize),
    (nshdrs, shstrndx): (usize, usize),
) -> Vec<u8> {
    let exec = obj.kind == ObjKind::Executable;
    let mut out = Vec::new();
    out.extend_from_slice(&[0x7F, b'E', b'L', b'F', 1, 1, 1, 0]);
    out.extend_from_slice(&[0; 8]);
    p16(&mut out, if exec { ET_EXEC } else { ET_REL });
    p16(&mut out, EM_SHARC_OPEN);
    p32(&mut out, 1);
    p32(&mut out, if exec { obj.entry } else { 0 });
    p32(&mut out, if nloads == 0 { 0 } else { EHDR as u32 });
    p32(&mut out, shoff as u32);
    p32(&mut out, obj.flags);
    p16(&mut out, EHDR as u16);
    p16(&mut out, PHDR as u16);
    p16(&mut out, nloads as u16);
    p16(&mut out, SHDR as u16);
    p16(&mut out, (nshdrs + 1) as u16);
    p16(&mut out, shstrndx as u16);
    out
}

// TRLC-LINKS: REQ-TC-012
/// A `PT_LOAD` program header of a section (with its section header).
fn program_header(out: &mut Vec<u8>, s: &Section, h: &Shdr) {
    let f = 4 | (s.flags.write as u32) << 1 | s.flags.exec as u32; // PF_R, PF_W, PF_X
    p32(out, PT_LOAD);
    p32(out, h.offset);
    p32(out, s.addr);
    p32(out, s.lma.unwrap_or(s.addr));
    p32(out, if s.flags.nobits { 0 } else { h.size });
    p32(out, h.size);
    p32(out, f);
    p32(out, s.width.bytes() as u32);
}

// TRLC-LINKS: REQ-TC-012
/// The sections an executable loads.
fn loads(obj: &Object) -> Vec<usize> {
    if obj.kind != ObjKind::Executable {
        return Vec::new();
    }
    (0..obj.sections.len())
        .filter(|&i| obj.sections[i].flags.alloc && obj.sections[i].size > 0)
        .collect()
}

/// Serialise an object to ELF bytes.
// TRLC-LINKS: REQ-TC-012
pub fn write(obj: &Object) -> Vec<u8> {
    let mut w = Writer {
        shstr: StrTab::new(),
        shdrs: Vec::new(),
        blobs: Vec::new(),
    };
    let st = symbol_table(obj);
    w.sections(obj);
    let nrela = obj.sections.iter().filter(|s| !s.relocs.is_empty()).count();
    let symtab_index = (obj.sections.len() + 1 + nrela) as u32;
    w.relocations(obj, (&st.newidx, symtab_index));
    let shstrndx = w.tables(st, symtab_index);
    let loads = loads(obj);
    let (body, shoff) = w.layout(EHDR + loads.len() * PHDR);
    let mut out = file_header(obj, (loads.len(), shoff), (w.shdrs.len(), shstrndx));
    for &i in &loads {
        program_header(&mut out, &obj.sections[i], &w.shdrs[i]);
    }
    out.extend_from_slice(&body);
    out.extend_from_slice(&[0; SHDR]);
    for h in &w.shdrs {
        for x in [
            h.name, h.typ, h.flags, h.addr, h.offset, h.size, h.link, h.info, h.align, h.entsize,
        ] {
            p32(&mut out, x);
        }
    }
    out
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
fn g16(b: &[u8], o: usize) -> Result<u16, ElfError> {
    b.get(o..o + 2)
        .map(|s| u16::from_le_bytes([s[0], s[1]]))
        .ok_or_else(|| ElfError("truncated".into()))
}
// TRLC-LINKS: REQ-TC-012, REQ-TC-013
fn g32(b: &[u8], o: usize) -> Result<u32, ElfError> {
    b.get(o..o + 4)
        .map(|s| u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
        .ok_or_else(|| ElfError("truncated".into()))
}
// TRLC-LINKS: REQ-TC-012, REQ-TC-013
fn cstr(b: &[u8], o: usize) -> Result<String, ElfError> {
    let s = b
        .get(o..)
        .ok_or_else(|| ElfError("bad string offset".into()))?;
    let end = s
        .iter()
        .position(|&c| c == 0)
        .ok_or_else(|| ElfError("unterminated string".into()))?;
    Ok(String::from_utf8_lossy(&s[..end]).into_owned())
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// An ELF32 little-endian file.
fn check_class(b: &[u8]) -> Result<(), ElfError> {
    if b.len() < EHDR || &b[..4] != b"\x7FELF" {
        return err("not an ELF file");
    }
    if b[4] != 1 || b[5] != 1 {
        return err("not ELF32 little-endian");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// The object kind, entry and flags from the ELF header (checked).
fn read_ident(b: &[u8]) -> Result<(ObjKind, u32, u32), ElfError> {
    check_class(b)?;
    let etype = g16(b, 16)?;
    if g16(b, 18)? != EM_SHARC_OPEN {
        return err(format!("e_machine {:#x} is not EM_SHARC_OPEN", g16(b, 18)?));
    }
    let kind = match etype {
        ET_REL => ObjKind::Relocatable,
        ET_EXEC => ObjKind::Executable,
        t => return err(format!("unsupported e_type {t}")),
    };
    Ok((kind, g32(b, 24)?, g32(b, 36)?))
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// The raw section headers (ten words each).
fn section_headers(b: &[u8]) -> Result<Vec<[u32; 10]>, ElfError> {
    let shoff = g32(b, 32)? as usize;
    let shnum = g16(b, 48)? as usize;
    let mut sh = Vec::new();
    for i in 0..shnum {
        let o = shoff + i * SHDR;
        let mut f = [0u32; 10];
        for (k, x) in f.iter_mut().enumerate() {
            *x = g32(b, o + 4 * k)?;
        }
        sh.push(f);
    }
    Ok(sh)
}

// TRLC-LINKS: REQ-TC-012
fn bind_of(info: u8) -> Bind {
    match info >> 4 {
        0 => Bind::Local,
        1 => Bind::Global,
        _ => Bind::Weak,
    }
}

// TRLC-LINKS: REQ-TC-012
fn kind_of(info: u8) -> SymKind {
    match info & 15 {
        1 => SymKind::Object,
        2 => SymKind::Func,
        3 => SymKind::Section,
        4 => SymKind::File,
        _ => SymKind::NoType,
    }
}

/// The file being read: its bytes, section headers and section name table.
struct Reader<'a> {
    b: &'a [u8],
    sh: Vec<[u32; 10]>,
    shstr_off: usize,
}

impl Reader<'_> {
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn name(&self, h: &[u32; 10]) -> Result<String, ElfError> {
        cstr(self.b, self.shstr_off + h[0] as usize)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn width(&self, h: &[u32; 10]) -> Result<Width, ElfError> {
        Ok(match (h[9], h[2] & SHF_SHARC_W40 != 0) {
            (0 | 1, _) => Width::W8,
            (2, _) => Width::W16,
            (4, _) => Width::W32,
            (6, true) => Width::W40,
            (6, false) => Width::W48,
            (8, _) => Width::W64,
            (e, _) => {
                return err(format!(
                    "section {}: unsupported sh_entsize {e}",
                    self.name(h)?
                ))
            }
        })
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    /// The `size` words of a section with contents.
    fn data(&self, h: &[u32; 10], (eb, size): (usize, usize)) -> Result<Vec<u64>, ElfError> {
        let raw = self
            .b
            .get(h[4] as usize..h[4] as usize + size * eb)
            .ok_or_else(|| ElfError("section data out of range".into()))?;
        Ok(raw
            .chunks(eb)
            .map(|c| {
                let mut w = [0u8; 8];
                w[..eb].copy_from_slice(c);
                u64::from_le_bytes(w)
            })
            .collect())
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn section(&self, h: &[u32; 10]) -> Result<Section, ElfError> {
        let width = self.width(h)?;
        let eb = width.bytes();
        let nobits = h[1] == SHT_NOBITS;
        let size = h[5] as usize / eb;
        let data = if nobits {
            Vec::new()
        } else {
            self.data(h, (eb, size))?
        };
        Ok(Section {
            name: self.name(h)?,
            width,
            flags: SecFlags {
                alloc: h[2] & SHF_ALLOC != 0,
                write: h[2] & SHF_WRITE != 0,
                exec: h[2] & SHF_EXECINSTR != 0,
                pm: h[2] & SHF_SHARC_PM != 0,
                nobits,
            },
            addr: h[3],
            align: h[8].max(1),
            data,
            size: size as u32,
            relocs: Vec::new(),
            lma: None,
        })
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    /// The sections with contents or NOBITS; section header index -> section index.
    fn sections(&self, obj: &mut Object) -> Result<HashMap<usize, usize>, ElfError> {
        let mut secmap: HashMap<usize, usize> = HashMap::new();
        for (i, h) in self.sh.iter().enumerate() {
            if h[1] != SHT_PROGBITS && h[1] != SHT_NOBITS {
                continue;
            }
            let s = self.section(h)?;
            secmap.insert(i, obj.sections.len());
            obj.sections.push(s);
        }
        Ok(secmap)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013, REQ-TC-022
    /// Overlay load addresses: PT_LOAD with p_paddr != p_vaddr.
    fn overlays(&self, obj: &mut Object, secmap: &HashMap<usize, usize>) -> Result<(), ElfError> {
        let b = self.b;
        let phoff = g32(b, 28)? as usize;
        let phnum = g16(b, 44)? as usize;
        for k in 0..phnum {
            let o = phoff + k * PHDR;
            if g32(b, o)? != PT_LOAD {
                continue;
            }
            let (off, va, pa) = (g32(b, o + 4)?, g32(b, o + 8)?, g32(b, o + 12)?);
            if pa != va {
                self.overlay(obj, secmap, (off, va, pa));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013, REQ-TC-022
    /// The sections at file offset `off` and address `va` load at `pa`.
    fn overlay(
        &self,
        obj: &mut Object,
        secmap: &HashMap<usize, usize>,
        (off, va, pa): (u32, u32, u32),
    ) {
        for (shi, &oi) in secmap {
            if self.sh[*shi][4] == off && self.sh[*shi][3] == va {
                obj.sections[oi].lma = Some(pa);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    /// Symbol `k` of the table at `st` (string table at `stroff`).
    fn symbol(
        &self,
        (st, k): (&[u32; 10], usize),
        stroff: usize,
        secmap: &HashMap<usize, usize>,
    ) -> Result<Symbol, ElfError> {
        let b = self.b;
        let o = st[4] as usize + 16 * k;
        let nm = cstr(b, stroff + g32(b, o)? as usize)?;
        let info = *b.get(o + 12).ok_or_else(|| ElfError("truncated".into()))?;
        let section = match g16(b, o + 14)? {
            0 => SymSection::Undef,
            SHN_ABS => SymSection::Abs,
            x => SymSection::Sec(
                *secmap
                    .get(&(x as usize))
                    .ok_or_else(|| ElfError(format!("symbol {nm} in unknown section {x}")))?,
            ),
        };
        Ok(Symbol {
            name: nm,
            value: g32(b, o + 4)?,
            size: g32(b, o + 8)?,
            section,
            bind: bind_of(info),
            kind: kind_of(info),
        })
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    /// The symbols; symbol table index -> symbol index.
    fn symbols(
        &self,
        obj: &mut Object,
        secmap: &HashMap<usize, usize>,
    ) -> Result<HashMap<usize, usize>, ElfError> {
        let mut symmap: HashMap<usize, usize> = HashMap::new();
        let Some(st) = self.sh.iter().find(|h| h[1] == SHT_SYMTAB) else {
            return Ok(symmap);
        };
        let stroff = self
            .sh
            .get(st[6] as usize)
            .ok_or_else(|| ElfError("bad symtab link".into()))?[4] as usize;
        let n = st[5] as usize / 16;
        for k in 1..n {
            let s = self.symbol((st, k), stroff, secmap)?;
            symmap.insert(k, obj.symbols.len());
            obj.symbols.push(s);
        }
        Ok(symmap)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    /// Relocation `o` (byte offset) of a section of `eb`-byte words.
    fn reloc(
        &self,
        (o, eb): (usize, u32),
        symmap: &HashMap<usize, usize>,
    ) -> Result<Reloc, ElfError> {
        let b = self.b;
        let off = g32(b, o)?;
        let info = g32(b, o + 4)?;
        let add = g32(b, o + 8)? as i32 as i64;
        if !off.is_multiple_of(eb) {
            return err(format!("r_offset {off:#x} not word aligned"));
        }
        let rtype = RelocType::from_code(info as u8)
            .ok_or_else(|| ElfError(format!("unknown relocation type {}", info as u8)))?;
        let sym = *symmap
            .get(&((info >> 8) as usize))
            .ok_or_else(|| ElfError(format!("relocation symbol {} out of range", info >> 8)))?;
        Ok(Reloc {
            offset: off / eb,
            rtype,
            sym,
            addend: add,
        })
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn relocations(
        &self,
        obj: &mut Object,
        (secmap, symmap): (&HashMap<usize, usize>, &HashMap<usize, usize>),
    ) -> Result<(), ElfError> {
        for h in self.sh.iter().filter(|h| h[1] == SHT_RELA) {
            let target = *secmap
                .get(&(h[7] as usize))
                .ok_or_else(|| ElfError("relocation for unknown section".into()))?;
            let eb = obj.sections[target].width.bytes() as u32;
            for k in 0..h[5] as usize / 12 {
                let r = self.reloc((h[4] as usize + 12 * k, eb), symmap)?;
                obj.sections[target].relocs.push(r);
            }
        }
        Ok(())
    }
}

/// Parse ELF bytes written by [`write`] (or any conforming producer of our format).
// TRLC-LINKS: REQ-TC-012, REQ-TC-013
// ENGMODEL-LINKS: IF-TC-ELF
pub fn read(b: &[u8]) -> Result<Object, ElfError> {
    let (kind, entry, flags) = read_ident(b)?;
    let sh = section_headers(b)?;
    let shstrndx = g16(b, 50)? as usize;
    let shstr_off = sh
        .get(shstrndx)
        .ok_or_else(|| ElfError("bad e_shstrndx".into()))?[4] as usize;
    let r = Reader { b, sh, shstr_off };
    let mut obj = Object {
        kind,
        flags,
        entry,
        ..Default::default()
    };
    let secmap = r.sections(&mut obj)?;
    r.overlays(&mut obj, &secmap)?;
    let symmap = r.symbols(&mut obj, &secmap)?;
    r.relocations(&mut obj, (&secmap, &symmap))?;
    Ok(obj)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reloc::*;

    /// A code section with a relocation of its second word.
    fn sample_text() -> Section {
        let mut text = Section::new(
            ".text",
            Width::W48,
            SecFlags {
                alloc: true,
                exec: true,
                pm: true,
                ..Default::default()
            },
        );
        text.push(0x0F00_1234_5678);
        text.push(0x063E_0000_0000);
        text.relocs.push(Reloc {
            offset: 1,
            rtype: R_SHARC_ADDR24,
            sym: 1,
            addend: 3,
        });
        text
    }

    /// A 32-bit data section with a relocation, and a NOBITS section.
    fn sample_data() -> [Section; 2] {
        let mut data = Section::new(
            ".data",
            Width::W32,
            SecFlags {
                alloc: true,
                write: true,
                ..Default::default()
            },
        );
        data.push(0xDEAD_BEEF);
        data.relocs.push(Reloc {
            offset: 0,
            rtype: R_SHARC_DATA32,
            sym: 0,
            addend: -1,
        });
        let bss = Section {
            size: 10,
            ..Section::new(
                ".bss",
                Width::W32,
                SecFlags {
                    alloc: true,
                    write: true,
                    nobits: true,
                    ..Default::default()
                },
            )
        };
        [data, bss]
    }

    /// An allocated section of `width` with `data`.
    fn sample_words(name: &str, width: Width, data: Vec<u64>) -> Section {
        Section {
            size: data.len() as u32,
            data,
            ..Section::new(
                name,
                width,
                SecFlags {
                    alloc: true,
                    ..Default::default()
                },
            )
        }
    }

    fn sample() -> Object {
        let mut o = Object::default();
        let [data, bss] = sample_data();
        let sw = sample_words(".sdata", Width::W16, vec![0x1122, 0x3344, 0x5566]);
        let lw = sample_words(".ldata", Width::W64, vec![0x1111_2222_3333_4444]);
        o.sections = vec![sample_text(), data, bss, sw, lw];
        o.symbols.push(Symbol {
            bind: Bind::Global,
            kind: SymKind::Func,
            size: 2,
            ..Symbol::new("_start", SymSection::Sec(0), 0)
        });
        o.symbols.push(Symbol {
            bind: Bind::Global,
            ..Symbol::new("ext", SymSection::Undef, 0)
        });
        o.symbols.push(Symbol::new("local", SymSection::Sec(1), 0));
        o.symbols.push(Symbol::new("K", SymSection::Abs, 42));
        o
    }

    /// Locals come first in the file, so compare modulo symbol order.
    fn normalise(mut o: Object) -> Object {
        let mut idx: Vec<usize> = (0..o.symbols.len()).collect();
        idx.sort_by_key(|&i| (o.symbols[i].bind != Bind::Local, i));
        let perm: Vec<usize> = {
            let mut p = vec![0; idx.len()];
            for (n, &i) in idx.iter().enumerate() {
                p[i] = n;
            }
            p
        };
        o.symbols = idx.iter().map(|&i| o.symbols[i].clone()).collect();
        for s in &mut o.sections {
            for r in &mut s.relocs {
                r.sym = perm[r.sym];
            }
        }
        o
    }

    #[test]
    // TRLC-LINKS: REQ-TC-012
    fn roundtrip_relocatable() {
        let o = sample();
        let b = write(&o);
        let p = read(&b).unwrap();
        assert_eq!(p, normalise(o));
    }

    #[test]
    // TRLC-LINKS: REQ-TC-012
    fn roundtrip_executable() {
        let mut o = sample();
        o.kind = ObjKind::Executable;
        o.entry = 0x8C000;
        o.sections[0].addr = 0x8C000;
        o.sections[1].addr = 0xB8000;
        o.sections[0].lma = Some(0x30_0000);
        for s in &mut o.sections {
            s.relocs.clear();
        }
        let b = write(&o);
        assert_eq!(g16(&b, 44).unwrap(), 5); // five PT_LOAD
        let p = read(&b).unwrap();
        assert_eq!(p, normalise(o));
    }

    #[test]
    // TRLC-LINKS: REQ-TC-012
    fn word_storage_is_little_endian_by_width() {
        let o = sample();
        let b = write(&o);
        let p = read(&b).unwrap();
        assert_eq!(p.sections[0].data[0], 0x0F00_1234_5678);
        let needle = [0x78, 0x56, 0x34, 0x12, 0x00, 0x0F];
        assert!(b.windows(6).any(|w| w == needle));
    }

    #[test]
    // TRLC-LINKS: REQ-TC-013
    fn rejects_foreign_machine() {
        let mut b = write(&sample());
        b[18] = 133;
        b[19] = 0;
        assert!(read(&b).is_err());
    }

    #[test]
    // TRLC-LINKS: REQ-TC-013
    fn rejects_every_truncation() {
        let mut exec = sample();
        exec.kind = ObjKind::Executable;
        for b in [write(&sample()), write(&exec)] {
            let whole = write(&read(&b).unwrap());
            // a cut after the last part the reader needs may still parse, but only to the same
            // object
            let parsed = (0..b.len()).filter_map(|n| read(&b[..n]).ok().map(|p| (n, p)));
            for (n, p) in parsed {
                assert_eq!(write(&p), whole, "cut at {n}");
            }
        }
    }
}
