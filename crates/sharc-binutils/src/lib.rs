// ENGMODEL-OWNER-UNIT: FU-TC-BINUTILS
//! `sharc-objdump` and `sharc-nm` for our ELF32 SHARC objects (`docs/object-format.md`).
//!
//! Disassembly uses `sharc-isa` (PGR syntax); its text re-assembles with `sharc-as` to the same
//! words (tested). Branch and loop targets are annotated with symbols.

pub mod abicheck;
pub mod loopcheck;
pub mod size;

use sharc_isa::target::Cpu;
use sharc_isa::Space;
use sharc_obj::*;
use std::collections::BTreeMap;
use std::fmt::Write as _;

// TRLC-LINKS: REQ-TC-040
fn sec_name(o: &Object, s: SymSection) -> &str {
    match s {
        SymSection::Undef => "*UND*",
        SymSection::Abs => "*ABS*",
        SymSection::Sec(k) => &o.sections[k].name,
    }
}

// TRLC-LINKS: REQ-TC-040
/// The flags column of a section header.
fn section_flags(s: &Section) -> Vec<&'static str> {
    let kind = if s.flags.exec { "CODE" } else { "DATA" };
    [
        (s.flags.alloc, "ALLOC"),
        (!s.flags.nobits, "CONTENTS"),
        (true, kind),
        (!s.flags.write, "READONLY"),
        (s.flags.pm, "PM"),
        (!s.relocs.is_empty(), "RELOC"),
    ]
    .into_iter()
    .filter(|f| f.0)
    .map(|f| f.1)
    .collect()
}

// TRLC-LINKS: REQ-TC-040
/// `-h`: section headers.
pub fn headers(o: &Object) -> String {
    let mut m = String::new();
    let _ = writeln!(
        m,
        "Idx Name             View  Address   Words    Align Flags"
    );
    for (i, s) in o.sections.iter().enumerate() {
        let _ = writeln!(
            m,
            "{:>3} {:<16} {} {:#09x} {:>8} {:>5} {}",
            i,
            s.name,
            s.width.name(),
            s.addr,
            s.size,
            s.align,
            section_flags(s).join(", ")
        );
    }
    m
}

// TRLC-LINKS: REQ-TC-040
fn bind_char(b: Bind) -> char {
    match b {
        Bind::Local => 'l',
        Bind::Global => 'g',
        Bind::Weak => 'w',
    }
}

// TRLC-LINKS: REQ-TC-040
fn kind_char(k: SymKind) -> char {
    match k {
        SymKind::Func => 'F',
        SymKind::Object => 'O',
        SymKind::Section => 'S',
        SymKind::File => 'f',
        SymKind::NoType => ' ',
    }
}

// TRLC-LINKS: REQ-TC-040
/// `-t`: symbol table.
pub fn symbols(o: &Object) -> String {
    let mut m = String::new();
    for s in &o.symbols {
        let (b, k) = (bind_char(s.bind), kind_char(s.kind));
        let _ = writeln!(
            m,
            "{:08x} {b}{k} {:<12} {:08x} {}",
            s.value,
            sec_name(o, s.section),
            s.size,
            s.name
        );
    }
    m
}

// TRLC-LINKS: REQ-TC-040
/// A relocation addend as `+0x..` (empty for 0).
fn addend_text(addend: i64) -> String {
    if addend == 0 {
        String::new()
    } else {
        format!("{addend:+#x}")
    }
}

// TRLC-LINKS: REQ-TC-040
/// `-r`: relocations.
pub fn relocs(o: &Object) -> String {
    let mut m = String::new();
    for s in o.sections.iter().filter(|s| !s.relocs.is_empty()) {
        let _ = writeln!(
            m,
            "RELOCATION RECORDS FOR [{}]:\nOFFSET   TYPE                VALUE",
            s.name
        );
        for r in &s.relocs {
            let n = &o.symbols[r.sym].name;
            let a = addend_text(r.addend);
            let _ = writeln!(m, "{:08x} {:<19} {n}{a}", r.offset, r.rtype.name);
        }
        m.push('\n');
    }
    m
}

// TRLC-LINKS: REQ-TC-040
/// A symbol that labels code (not a section or a `__start_`/`__stop_` bound).
fn is_label(s: &Symbol) -> bool {
    let bound = s.name.starts_with("__start_") || s.name.starts_with("__stop_");
    s.kind != SymKind::Section && !bound
}

// TRLC-LINKS: REQ-TC-040
/// Address -> label names, per section (executables: absolute; objects: offsets).
fn labels(o: &Object) -> BTreeMap<(usize, u32), Vec<String>> {
    let mut l: BTreeMap<(usize, u32), Vec<String>> = BTreeMap::new();
    for s in &o.symbols {
        let SymSection::Sec(k) = s.section else {
            continue;
        };
        if !is_label(s) {
            continue;
        }
        let off = if o.kind == ObjKind::Executable {
            s.value - o.sections[k].addr
        } else {
            s.value
        };
        l.entry((k, off)).or_default().push(s.name.clone());
    }
    l
}

// TRLC-LINKS: REQ-TC-040
/// `-d`: disassembly of code sections. Relocated fields are annotated with their symbol.
pub fn disassemble(o: &Object) -> String {
    disassemble_opts(o, false)
}

// TRLC-LINKS: REQ-TC-040, REQ-TC-002
/// The instruction word at parcel `p` of a code section, its code space and its size in
/// parcels. VISA sections: parcels of 16 bits, instructions of 1-3 parcels (PGR 10-1).
fn fetch(s: &Section, p: usize, cpu: Cpu) -> (u64, Space, usize) {
    if s.width != Width::W16 {
        return (s.data[p], Space::Isa, 1);
    }
    let mut f = 0u64;
    for j in 0..3 {
        f |= s.data.get(p + j).copied().unwrap_or(0) << (32 - 16 * j);
    }
    let n = sharc_isa::target::decode(f, Space::Visa, cpu)
        .map(|x| x.size() as usize)
        .unwrap_or(1);
    (f, Space::Visa, n)
}

// TRLC-LINKS: REQ-TC-040
/// The hex column: the parcels of a VISA instruction, or the 48-bit word.
fn hex_column(w: u64, space: Space, n: usize) -> String {
    if space == Space::Visa {
        let h = format!("{w:012X}");
        format!("{:<14}", h[..4 * n].to_string())
    } else {
        format!("{w:012X}  ")
    }
}

// TRLC-LINKS: REQ-TC-040
/// The relocation note of an instruction.
fn reloc_note(o: &Object, r: Option<&&Reloc>) -> String {
    r.map(|r| {
        let a = addend_text(r.addend);
        format!("  // {} {}{a}", r.rtype.name, o.symbols[r.sym].name)
    })
    .unwrap_or_default()
}

/// One instruction: where (offset in its section), the word, its space and size.
struct Word {
    off: u32,
    w: u64,
    space: Space,
    n: usize,
}

/// A disassembly being written.
struct Dis<'a> {
    o: &'a Object,
    dbg: Option<debug::DebugInfo>,
    labels: BTreeMap<(usize, u32), Vec<String>>,
    /// the target the object was built for (ELF e_flags, -mcpu)
    cpu: Cpu,
    /// absolute address -> name (for branch targets in executables)
    by_addr: BTreeMap<u32, String>,
    last_line: Option<(String, u32)>,
    m: String,
}

impl<'a> Dis<'a> {
    // TRLC-LINKS: REQ-TC-040
    fn new(o: &'a Object, lines: bool) -> Dis<'a> {
        let dbg = if lines && o.kind == ObjKind::Executable {
            debug::DebugInfo::from_object(o).ok()
        } else {
            None
        };
        let labels = labels(o);
        let mut by_addr: BTreeMap<u32, String> = BTreeMap::new();
        if o.kind == ObjKind::Executable {
            for ((k, off), names) in &labels {
                by_addr
                    .entry(o.sections[*k].addr + off)
                    .or_insert_with(|| names[0].clone());
            }
        }
        Dis {
            o,
            dbg,
            labels,
            cpu: Cpu::from_elf_flags(o.flags).unwrap_or_default(),
            by_addr,
            last_line: None,
            m: String::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-040
    fn section(&mut self, k: usize, s: &Section) {
        let _ = writeln!(self.m, "\nDisassembly of section {}:", s.name);
        let rel: BTreeMap<u32, &Reloc> = s.relocs.iter().map(|r| (r.offset, r)).collect();
        let mut p = 0usize;
        while p < s.data.len() {
            let (w, space, n) = fetch(s, p, self.cpu);
            let word = Word {
                off: p as u32,
                w,
                space,
                n,
            };
            p += n;
            self.insn((k, s), &word, &rel);
        }
    }

    // TRLC-LINKS: REQ-TC-040
    /// The labels at an instruction, and its source line when it changes.
    fn heading(&mut self, (k, off): (usize, u32), pc: u32) {
        for n in self.labels.get(&(k, off)).into_iter().flatten() {
            let _ = writeln!(self.m, "\n{pc:08x} <{n}>:");
        }
        let Some(l) = self.dbg.as_ref().and_then(|d| d.line(pc)) else {
            return;
        };
        let key = (l.file.to_string(), l.line);
        if self.last_line.as_ref() != Some(&key) {
            let _ = writeln!(self.m, "{}:{}", l.file, l.line);
            self.last_line = Some(key);
        }
    }

    // TRLC-LINKS: REQ-TC-040
    /// The branch target note: its label, or in an executable its address.
    fn target_note(&self, tg: u32) -> String {
        match self.by_addr.get(&tg) {
            Some(n) => format!("  // <{n}>"),
            None if self.o.kind == ObjKind::Executable => format!("  // {tg:#x}"),
            None => String::new(),
        }
    }

    // TRLC-LINKS: REQ-TC-040, REQ-TC-002
    fn insn_text(&self, w: u64, space: Space, pc: u32) -> String {
        match sharc_isa::target::decode(w, space, self.cpu) {
            Ok(insn) => {
                let note = insn
                    .insn
                    .branch_target(pc)
                    .map(|tg| self.target_note(tg))
                    .unwrap_or_default();
                format!("{insn};{note}")
            }
            Err(_) => format!(".pmword {w:#014X};  // undefined"),
        }
    }

    // TRLC-LINKS: REQ-TC-040
    fn insn(&mut self, (k, s): (usize, &Section), x: &Word, rel: &BTreeMap<u32, &Reloc>) {
        let pc = s.addr + x.off;
        self.heading((k, x.off), pc);
        let text = self.insn_text(x.w, x.space, pc);
        let r = reloc_note(self.o, rel.get(&x.off));
        let hex = hex_column(x.w, x.space, x.n);
        let _ = writeln!(self.m, "{pc:8x}:  {hex}{text}{r}");
    }
}

// TRLC-LINKS: REQ-TC-040
/// `-d -l`: with `lines`, source `file:line` before each new line-table row (executables).
pub fn disassemble_opts(o: &Object, lines: bool) -> String {
    let mut d = Dis::new(o, lines);
    let code = o
        .sections
        .iter()
        .enumerate()
        .filter(|(_, s)| s.flags.exec && !s.flags.nobits);
    for (k, s) in code {
        d.section(k, s);
    }
    d.m
}

// TRLC-LINKS: REQ-TC-040
/// Reads and parses an object file; on failure prints `tool: file: error` and exits with 1.
pub fn read_object_or_exit(tool: &str, f: &str) -> Object {
    let fail = |e: String| -> ! {
        eprintln!("{tool}: {f}: {e}");
        std::process::exit(1)
    };
    let b = std::fs::read(f).unwrap_or_else(|e| fail(e.to_string()));
    Object::parse(&b).unwrap_or_else(|e| fail(e.to_string()))
}

// TRLC-LINKS: REQ-TC-040
/// `sharc-addr2line`: `file:line` (and with `func` the containing symbol) for `pc`.
pub fn addr2line(d: &debug::DebugInfo, pc: u32, func: bool) -> String {
    let loc = d
        .line(pc)
        .map(|l| format!("{}:{}", l.file, l.line))
        .unwrap_or_else(|| "??:0".into());
    if func {
        let f = d
            .symbol(pc)
            .map(|(n, off)| {
                if off == 0 {
                    n.to_string()
                } else {
                    format!("{n}+{off:#x}")
                }
            })
            .unwrap_or_else(|| "??".into());
        format!("{f}\n{loc}")
    } else {
        loc
    }
}

// TRLC-LINKS: REQ-TC-040
/// `-s`: contents of all sections with data, one word per column.
pub fn contents(o: &Object) -> String {
    let mut m = String::new();
    for s in o.sections.iter().filter(|s| !s.flags.nobits && s.size > 0) {
        let _ = writeln!(m, "Contents of section {} ({}):", s.name, s.width.name());
        let per = match s.width {
            Width::W8 => 16,
            Width::W16 => 8,
            Width::W32 => 4,
            _ => 2,
        };
        let digits = s.width.bytes() * 2;
        for (row, chunk) in s.data.chunks(per).enumerate() {
            let words: Vec<String> = chunk.iter().map(|w| format!("{w:0digits$x}")).collect();
            let _ = writeln!(
                m,
                " {:08x} {}",
                s.addr + (row * per) as u32,
                words.join(" ")
            );
        }
    }
    m
}

// TRLC-LINKS: REQ-TC-040
/// The nm letter of a defined symbol's section (upper case).
fn section_letter(sec: &Section) -> char {
    if sec.flags.exec {
        'T'
    } else if sec.flags.nobits {
        'B'
    } else if !sec.flags.write {
        'R'
    } else {
        'D'
    }
}

// TRLC-LINKS: REQ-TC-040
/// The nm type letter of a symbol (lower case for locals).
fn type_letter(o: &Object, s: &Symbol) -> char {
    let c = match s.section {
        SymSection::Undef if s.bind == Bind::Weak => 'w',
        SymSection::Undef => 'U',
        SymSection::Abs => 'A',
        SymSection::Sec(_) if s.bind == Bind::Weak => 'W',
        SymSection::Sec(k) => section_letter(&o.sections[k]),
    };
    if s.bind == Bind::Local {
        c.to_ascii_lowercase()
    } else {
        c
    }
}

// TRLC-LINKS: REQ-TC-040
/// `sharc-nm` line per symbol: value, type letter, name (sorted by name like nm).
pub fn nm(o: &Object, sort_by_addr: bool) -> String {
    let mut v: Vec<&Symbol> = o
        .symbols
        .iter()
        .filter(|s| !matches!(s.kind, SymKind::Section | SymKind::File) && !s.name.is_empty())
        .collect();
    if sort_by_addr {
        v.sort_by_key(|s| (s.value, s.name.clone()));
    } else {
        v.sort_by(|a, b| a.name.cmp(&b.name));
    }
    let mut m = String::new();
    for s in v {
        let c = type_letter(o, s);
        if s.section == SymSection::Undef {
            let _ = writeln!(m, "         {c} {}", s.name);
        } else {
            let _ = writeln!(m, "{:08x} {c} {}", s.value, s.name);
        }
    }
    m
}

#[cfg(test)]
mod tests;
