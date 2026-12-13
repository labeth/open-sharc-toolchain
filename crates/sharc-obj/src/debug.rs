// ENGMODEL-OWNER-UNIT: FU-TC-OBJ
//! Debug information: DWARF 4 `.debug_line` (writer and reader) and [`DebugInfo`], a
//! PC <-> file:line and symbol lookup over a linked executable, for simulators and tools.
//!
//! Addresses in the line program are SHARC instruction word addresses
//! (`minimum_instruction_length` = 1: one 48-bit instruction per address unit); see
//! `docs/object-format.md`. Source: DWARF Debugging Information Format version 4, section 6.2.

use crate::*;

/// Name of the line-number section.
pub const DEBUG_LINE: &str = ".debug_line";

/// One row of a line table, relative to the start of its code section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row {
    pub off: u32,
    /// 1-based index into the file table.
    pub file: u32,
    pub line: u32,
    pub col: u32,
}

/// One sequence: the rows of one code section, which ends at `end` (offset).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sequence {
    /// Symbol index the start address is relocated against (the section symbol).
    pub sym: usize,
    pub rows: Vec<Row>,
    pub end: u32,
}

// TRLC-LINKS: REQ-TC-012
fn uleb(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        if v == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

// TRLC-LINKS: REQ-TC-012
fn sleb(out: &mut Vec<u8>, mut v: i64) {
    loop {
        let b = (v & 0x7F) as u8;
        v >>= 7;
        let done = if b & 0x40 != 0 { v == -1 } else { v == 0 };
        out.push(if done { b } else { b | 0x80 });
        if done {
            return;
        }
    }
}

const OPCODE_BASE: u8 = 13;
const STD_LENGTHS: [u8; 12] = [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1];

// TRLC-LINKS: REQ-TC-012
/// The line program header after its length fields: the parameters, the standard opcode
/// lengths, no include directories, the files.
fn line_header(files: &[String]) -> Vec<u8> {
    // minimum_instruction_length, maximum_operations_per_instruction, default_is_stmt,
    // line_base (-5), line_range, opcode_base
    let mut hdr = vec![1, 1, 1, (-5i8) as u8, 14, OPCODE_BASE];
    hdr.extend_from_slice(&STD_LENGTHS);
    hdr.push(0); // no include_directories
    for f in files {
        hdr.extend_from_slice(f.as_bytes());
        hdr.push(0);
        uleb(&mut hdr, 0);
        uleb(&mut hdr, 0);
        uleb(&mut hdr, 0);
    }
    hdr.push(0);
    hdr
}

/// The line-number state machine registers while encoding a sequence.
struct RowState {
    off: u32,
    file: u32,
    line: i64,
    col: u32,
}

impl RowState {
    // TRLC-LINKS: REQ-TC-012
    /// The opcodes that move the state to row `r`, and a copy.
    fn row(&mut self, prog: &mut Vec<u8>, r: &Row) {
        if r.file != self.file {
            prog.push(4);
            uleb(prog, r.file as u64);
            self.file = r.file;
        }
        if r.col != self.col {
            prog.push(5);
            uleb(prog, r.col as u64);
            self.col = r.col;
        }
        if r.line as i64 != self.line {
            prog.push(3);
            sleb(prog, r.line as i64 - self.line);
            self.line = r.line as i64;
        }
        if r.off != self.off {
            prog.push(2);
            uleb(prog, (r.off - self.off) as u64);
            self.off = r.off;
        }
        prog.push(1); // copy
    }
}

// TRLC-LINKS: REQ-TC-012
/// One sequence: its address (to relocate: the offset of the operand is recorded in
/// `sites`), its rows and its end.
fn sequence(prog: &mut Vec<u8>, s: &Sequence, sites: &mut Vec<(usize, usize)>) {
    prog.extend_from_slice(&[0, 5, 2]);
    sites.push((prog.len(), s.sym));
    prog.extend_from_slice(&[0; 4]);
    let mut st = RowState {
        off: 0,
        file: 1,
        line: 1,
        col: 0,
    };
    for r in &s.rows {
        st.row(prog, r);
    }
    if s.end > st.off {
        prog.push(2);
        uleb(prog, (s.end - st.off) as u64);
    }
    prog.extend_from_slice(&[0, 1, 1]); // end_sequence
}

// TRLC-LINKS: REQ-TC-012
/// Encode a DWARF 4 line program. Returns the section bytes and the relocations
/// (`R_SHARC_BYTE32` at the byte offset of each `DW_LNE_set_address` operand).
pub fn write_line_program(files: &[String], seqs: &[Sequence]) -> (Vec<u8>, Vec<Reloc>) {
    let hdr = line_header(files);
    let mut prog = Vec::new();
    let mut sites = Vec::new();
    for s in seqs {
        sequence(&mut prog, s, &mut sites);
    }
    let mut out = Vec::new();
    let unit_len = 2 + 4 + hdr.len() + prog.len();
    out.extend_from_slice(&(unit_len as u32).to_le_bytes());
    out.extend_from_slice(&4u16.to_le_bytes());
    out.extend_from_slice(&(hdr.len() as u32).to_le_bytes());
    out.extend_from_slice(&hdr);
    let base = out.len();
    out.extend_from_slice(&prog);
    let relocs = sites
        .into_iter()
        .map(|(o, sym)| Reloc {
            offset: (base + o) as u32,
            rtype: reloc::R_SHARC_BYTE32,
            sym,
            addend: 0,
        })
        .collect();
    (out, relocs)
}

/// A decoded row with an absolute address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineRow {
    pub addr: u32,
    pub file: String,
    pub line: u32,
    pub col: u32,
    /// First address after the sequence this row belongs to.
    pub seq_end: u32,
}

struct Rd<'a> {
    b: &'a [u8],
    i: usize,
}
impl Rd<'_> {
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn u8(&mut self) -> Result<u8, String> {
        let v = *self.b.get(self.i).ok_or("truncated .debug_line")?;
        self.i += 1;
        Ok(v)
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn u16(&mut self) -> Result<u16, String> {
        Ok(self.u8()? as u16 | (self.u8()? as u16) << 8)
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn u32(&mut self) -> Result<u32, String> {
        Ok(self.u16()? as u32 | (self.u16()? as u32) << 16)
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn uleb(&mut self) -> Result<u64, String> {
        let (mut v, mut sh) = (0u64, 0);
        loop {
            let b = self.u8()?;
            v |= ((b & 0x7F) as u64) << sh;
            sh += 7;
            if b & 0x80 == 0 {
                return Ok(v);
            }
        }
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn sleb(&mut self) -> Result<i64, String> {
        let (mut v, mut sh) = (0i64, 0);
        loop {
            let b = self.u8()?;
            v |= ((b & 0x7F) as i64) << sh;
            sh += 7;
            if b & 0x80 == 0 {
                return Ok(sign_extend(v, (sh, b)));
            }
        }
    }
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn cstr(&mut self) -> Result<String, String> {
        let st = self.i;
        while self.u8()? != 0 {}
        Ok(String::from_utf8_lossy(&self.b[st..self.i - 1]).into_owned())
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// `v` of `sh` bits sign-extended when the last byte `b` has the sign bit.
fn sign_extend(v: i64, (sh, b): (u32, u8)) -> i64 {
    if sh < 64 && b & 0x40 != 0 {
        v | -1i64 << sh
    } else {
        v
    }
}

/// The header of one line program unit.
struct LineHeader {
    /// Offsets of the unit's end and of its program.
    end: usize,
    prog: usize,
    min_inst: u32,
    line_base: i64,
    line_range: u32,
    opcode_base: u8,
    /// Operand counts of the standard opcodes.
    lens: Vec<u8>,
    files: Vec<String>,
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
fn read_dirs(r: &mut Rd) -> Result<Vec<String>, String> {
    let mut dirs = vec![String::new()];
    loop {
        let d = r.cstr()?;
        if d.is_empty() {
            return Ok(dirs);
        }
        dirs.push(d);
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// The file names (with their directory unless absolute).
fn read_files(r: &mut Rd, dirs: &[String]) -> Result<Vec<String>, String> {
    let mut files = vec![String::new()];
    loop {
        let f = r.cstr()?;
        if f.is_empty() {
            return Ok(files);
        }
        let d = r.uleb()? as usize;
        r.uleb()?;
        r.uleb()?;
        let name = match dirs.get(d) {
            Some(dir) if !dir.is_empty() && !f.starts_with('/') => format!("{dir}/{f}"),
            _ => f,
        };
        files.push(name);
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
fn read_header(r: &mut Rd) -> Result<LineHeader, String> {
    let len = r.u32()? as usize;
    let end = r.i + len;
    if end > r.b.len() || len == 0xFFFF_FFFF {
        return Err("bad unit length".into());
    }
    let ver = r.u16()?;
    if !(2..=4).contains(&ver) {
        return Err(format!("unsupported .debug_line version {ver}"));
    }
    let hlen = r.u32()? as usize;
    let prog = r.i + hlen;
    let min_inst = r.u8()? as u32;
    if ver >= 4 {
        r.u8()?;
    }
    let _default_is_stmt = r.u8()?;
    let line_base = r.u8()? as i8 as i64;
    let line_range = r.u8()? as u32;
    if line_range == 0 {
        return Err("line program with line_range 0".into());
    }
    let opcode_base = r.u8()?;
    let lens = (0..opcode_base.saturating_sub(1))
        .map(|_| r.u8())
        .collect::<Result<Vec<u8>, String>>()?;
    let dirs = read_dirs(r)?;
    let files = read_files(r, &dirs)?;
    Ok(LineHeader {
        end,
        prog,
        min_inst,
        line_base,
        line_range,
        opcode_base,
        lens,
        files,
    })
}

/// The line-number state machine of one unit.
struct Machine<'h> {
    h: &'h LineHeader,
    addr: u32,
    file: usize,
    line: i64,
    col: u32,
    seq: Vec<LineRow>,
}

impl Machine<'_> {
    // TRLC-LINKS: REQ-TC-012
    fn row(&mut self) {
        self.seq.push(LineRow {
            addr: self.addr,
            file: self.h.files.get(self.file).cloned().unwrap_or_default(),
            line: self.line as u32,
            col: self.col,
            seq_end: 0,
        });
    }

    // TRLC-LINKS: REQ-TC-012
    fn special(&mut self, op: u8) {
        let adj = (op - self.h.opcode_base) as u32;
        self.addr = self
            .addr
            .wrapping_add((adj / self.h.line_range) * self.h.min_inst);
        self.line += self.h.line_base + (adj % self.h.line_range) as i64;
        self.row();
    }

    // TRLC-LINKS: REQ-TC-012
    /// DW_LNE_end_sequence: the sequence's rows are complete.
    fn end_sequence(&mut self, rows: &mut Vec<LineRow>) {
        for x in self.seq.iter_mut() {
            x.seq_end = self.addr;
        }
        rows.append(&mut self.seq);
        self.addr = 0;
        self.file = 1;
        self.line = 1;
        self.col = 0;
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn extended(&mut self, r: &mut Rd, rows: &mut Vec<LineRow>) -> Result<(), String> {
        let n = r.uleb()? as usize;
        let st = r.i;
        match r.u8()? {
            1 => self.end_sequence(rows),
            2 => self.addr = r.u32()?,
            _ => {}
        }
        r.i = st + n;
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn op(&mut self, op: u8, r: &mut Rd, rows: &mut Vec<LineRow>) -> Result<(), String> {
        if op >= self.h.opcode_base {
            self.special(op);
            return Ok(());
        }
        if op == 0 {
            return self.extended(r, rows);
        }
        self.standard(op, r)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn standard(&mut self, op: u8, r: &mut Rd) -> Result<(), String> {
        let min_inst = self.h.min_inst;
        match op {
            1 => self.row(),
            2 => self.addr = self.addr.wrapping_add(r.uleb()? as u32 * min_inst),
            3 => self.line += r.sleb()?,
            4 => self.file = r.uleb()? as usize,
            5 => self.col = r.uleb()? as u32,
            _ => self.other_op(op, r)?,
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    fn other_op(&mut self, op: u8, r: &mut Rd) -> Result<(), String> {
        let h = self.h;
        match op {
            6 | 7 | 11 | 10 => {}
            8 => {
                let adv = ((255 - h.opcode_base as u32) / h.line_range).wrapping_mul(h.min_inst);
                self.addr = self.addr.wrapping_add(adv);
            }
            9 => self.addr = self.addr.wrapping_add(r.u16()? as u32),
            _ => {
                for _ in 0..*h.lens.get(op as usize - 1).unwrap_or(&0) {
                    r.uleb()?;
                }
            }
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// Decode one unit; its rows are appended to `rows`.
fn read_unit(r: &mut Rd, rows: &mut Vec<LineRow>) -> Result<(), String> {
    let h = read_header(r)?;
    r.i = h.prog;
    let mut m = Machine {
        h: &h,
        addr: 0,
        file: 1,
        line: 1,
        col: 0,
        seq: Vec::new(),
    };
    while r.i < h.end {
        let op = r.u8()?;
        m.op(op, r, rows)?;
    }
    r.i = h.end;
    Ok(())
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-013
/// Decode every unit of a DWARF 2-4 `.debug_line` section (32-bit format, 4-byte addresses).
pub fn read_line_program(b: &[u8]) -> Result<Vec<LineRow>, String> {
    let mut rows = Vec::new();
    let mut r = Rd { b, i: 0 };
    while r.i < b.len() {
        read_unit(&mut r, &mut rows)?;
    }
    Ok(rows)
}

/// A line-table hit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line<'a> {
    pub file: &'a str,
    pub line: u32,
    pub col: u32,
}

/// A section of the executable with its load address and memory space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionInfo {
    pub name: String,
    /// Word address in the section's view.
    pub addr: u32,
    /// Size in words.
    pub size: u32,
    pub width: Width,
    pub pm: bool,
    pub exec: bool,
    pub nobits: bool,
}

/// Symbol and line lookup for a linked executable.
#[derive(Clone, Debug, Default)]
pub struct DebugInfo {
    /// Sorted by address.
    rows: Vec<LineRow>,
    /// (address, size, name, kind), sorted by address.
    syms: Vec<(u32, u32, String, SymKind)>,
    sections: Vec<SectionInfo>,
}

impl DebugInfo {
    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    pub fn from_elf(bytes: &[u8]) -> Result<DebugInfo, elf::ElfError> {
        let o = Object::parse(bytes)?;
        DebugInfo::from_object(&o).map_err(elf::ElfError)
    }

    // TRLC-LINKS: REQ-TC-012, REQ-TC-013
    pub fn from_object(o: &Object) -> Result<DebugInfo, String> {
        let mut d = DebugInfo::default();
        if let Some(s) = o.sections.iter().find(|s| s.name == DEBUG_LINE) {
            let bytes: Vec<u8> = s.data.iter().map(|&b| b as u8).collect();
            d.rows = read_line_program(&bytes)?;
            d.rows.sort_by_key(|r| r.addr);
        }
        for (i, s) in o.symbols.iter().enumerate() {
            if matches!(s.kind, SymKind::Section | SymKind::File) || s.section == SymSection::Undef
            {
                continue;
            }
            d.syms
                .push((o.symbol_address(i), s.size, s.name.clone(), s.kind));
        }
        d.syms.sort_by(|a, b| a.0.cmp(&b.0).then(a.2.cmp(&b.2)));
        d.sections = o
            .sections
            .iter()
            .filter(|s| s.flags.alloc)
            .map(|s| SectionInfo {
                name: s.name.clone(),
                addr: s.addr,
                size: s.size,
                width: s.width,
                pm: s.flags.pm,
                exec: s.flags.exec,
                nobits: s.flags.nobits,
            })
            .collect();
        Ok(d)
    }

    // TRLC-LINKS: REQ-TC-012
    /// Source line of the instruction at `pc`.
    pub fn line(&self, pc: u32) -> Option<Line<'_>> {
        let k = self.rows.partition_point(|r| r.addr <= pc);
        let r = self.rows.get(k.checked_sub(1)?)?;
        (pc < r.seq_end).then_some(Line {
            file: &r.file,
            line: r.line,
            col: r.col,
        })
    }

    // TRLC-LINKS: REQ-TC-012
    /// Function/data symbol containing `pc` (the nearest one at or below it), and the offset.
    pub fn symbol(&self, pc: u32) -> Option<(&str, u32)> {
        let k = self.syms.partition_point(|s| s.0 <= pc);
        let cand = &self.syms[..k];
        // prefer a sized symbol that covers pc, else the nearest label
        cand.iter()
            .rev()
            .find(|s| s.1 > 0 && pc < s.0 + s.1)
            .or_else(|| cand.last())
            .map(|s| (s.2.as_str(), pc - s.0))
    }

    // TRLC-LINKS: REQ-TC-012
    /// Addresses whose line-table rows match `file` (suffix match on path components) and
    /// `line`: the first address of each matching row.
    pub fn address_of(&self, file: &str, line: u32) -> Vec<u32> {
        let m = |f: &str| f == file || f.ends_with(&format!("/{file}"));
        let mut v: Vec<u32> = self
            .rows
            .iter()
            .filter(|r| r.line == line && m(&r.file))
            .map(|r| r.addr)
            .collect();
        v.dedup();
        v
    }

    // TRLC-LINKS: REQ-TC-012
    pub fn lookup_symbol(&self, name: &str) -> Option<u32> {
        self.syms.iter().find(|s| s.2 == name).map(|s| s.0)
    }

    // TRLC-LINKS: REQ-TC-012
    /// (name, address, size in words, kind) of every symbol, by address.
    pub fn symbols(&self) -> impl Iterator<Item = (&str, u32, u32, SymKind)> {
        self.syms.iter().map(|s| (s.2.as_str(), s.0, s.1, s.3))
    }

    // TRLC-LINKS: REQ-TC-012
    /// Allocated sections with load address and memory space.
    pub fn sections(&self) -> &[SectionInfo] {
        &self.sections
    }

    // TRLC-LINKS: REQ-TC-012
    /// All rows (address order).
    pub fn rows(&self) -> &[LineRow] {
        &self.rows
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn leb() {
        let mut v = Vec::new();
        uleb(&mut v, 624485);
        assert_eq!(v, [0xE5, 0x8E, 0x26]);
        let mut v = Vec::new();
        sleb(&mut v, -123456);
        assert_eq!(v, [0xC0, 0xBB, 0x78]);
        let mut r = Rd { b: &v, i: 0 };
        assert_eq!(r.sleb(), Ok(-123456));
    }

    /// Two sequences: rows in two files with a column, and one row.
    fn sample() -> (Vec<String>, Vec<Sequence>) {
        let files = vec!["a.c".to_string(), "inc/b.h".to_string()];
        let row = |(off, file, line, col)| Row {
            off,
            file,
            line,
            col,
        };
        let seqs = vec![
            Sequence {
                sym: 0,
                rows: vec![
                    row((0, 1, 10, 0)),
                    row((3, 1, 12, 5)),
                    row((4, 2, 3, 0)),
                    row((9, 1, 11, 0)),
                ],
                end: 12,
            },
            Sequence {
                sym: 1,
                rows: vec![row((0, 2, 100, 0))],
                end: 2,
            },
        ];
        (files, seqs)
    }

    /// The sample written, relocated (sequence 0 at 0x8C100, sequence 1 at 0x8D000) and read.
    fn decoded() -> Vec<LineRow> {
        let (files, seqs) = sample();
        let (mut b, rel) = write_line_program(&files, &seqs);
        assert_eq!(rel.len(), 2);
        for (r, a) in rel.iter().zip([0x8C100u32, 0x8D000]) {
            b[r.offset as usize..][..4].copy_from_slice(&a.to_le_bytes());
        }
        read_line_program(&b).unwrap()
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn line_program_round_trip() {
        let rows = decoded();
        assert_eq!(rows.len(), 5);
        assert_eq!((rows[1].addr, rows[1].line, rows[1].col), (0x8C103, 12, 5));
        assert_eq!(rows[2].file, "inc/b.h");
        assert_eq!((rows[3].seq_end, rows[4].addr), (0x8C100 + 12, 0x8D000));
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn line_lookup() {
        let mut d = DebugInfo {
            rows: decoded(),
            ..Default::default()
        };
        d.rows.sort_by_key(|r| r.addr);
        assert_eq!(
            d.line(0x8C102),
            Some(Line {
                file: "a.c",
                line: 10,
                col: 0
            })
        );
        assert_eq!(d.line(0x8C105).unwrap().file, "inc/b.h");
        assert_eq!(d.line(0x8C10B).unwrap().line, 11);
        assert_eq!(d.line(0x8C10C), None);
    }

    // TRLC-LINKS: REQ-TC-012
    #[test]
    fn address_lookup() {
        let mut d = DebugInfo {
            rows: decoded(),
            ..Default::default()
        };
        d.rows.sort_by_key(|r| r.addr);
        assert_eq!(d.address_of("b.h", 3), vec![0x8C104]);
        assert_eq!(d.address_of("a.c", 11), vec![0x8C109]);
    }
}
