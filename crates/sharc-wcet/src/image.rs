// ENGMODEL-OWNER-UNIT: FU-TC-WCET
//! A linked executable as the analysis sees it: instruction words by address, symbols, and the
//! placed sections (for the memory region of an address).

use sharc_obj::{Bind, ObjKind, Object, SymKind, SymSection, Width};
use std::collections::BTreeMap;

/// A placed section: name, word range, width.
#[derive(Clone, Debug)]
pub struct Placed {
    pub name: String,
    pub start: u32,
    pub end: u32,
    pub width: Width,
    pub exec: bool,
}

/// The executable image.
#[derive(Clone, Debug, Default)]
pub struct Image {
    /// 48-bit instruction words (ISA, normal-word addresses) by address.
    code: BTreeMap<u32, u64>,
    /// Symbols: name -> addresses (local names may repeat).
    syms: BTreeMap<String, Vec<(u32, bool)>>,
    /// Function-like symbols by address (for names in reports).
    by_addr: BTreeMap<u32, String>,
    pub sections: Vec<Placed>,
    /// Initial contents of 32-bit data sections (for read-only tables named in annotations).
    data: BTreeMap<u32, u32>,
    /// Loop bounds the compiler emitted (`.wcet.loops`: header, max, min per entry).
    pub wcet_loops: Vec<(u32, u64, u64)>,
    /// Versioning guards the compiler emitted (`.wcet.guards`), grouped by function and id.
    pub wcet_guards: Vec<Guard>,
    /// The raw `.wcet.guards` records (4 words each) until the symbols are known.
    guard_words: Vec<[u64; 4]>,
    /// Read-only data sections whose words are constants (crate::rodata).
    pub rodata: Vec<crate::rodata::RoSection>,
}

/// What a versioning guard's tests check (`.wcet.guards` word 3; README "Guards").
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum GuardKind {
    /// A circular-buffer rewrite's length and position tests.
    Ring,
    /// Address ranges that must not overlap (alias tests).
    Disjoint,
    /// Loop bound or zero-trip tests.
    Range,
    /// An unswitched loop's condition.
    Unswitch,
}

impl GuardKind {
    // TRLC-LINKS: REQ-TC-114
    fn from_word(w: u64) -> Option<GuardKind> {
        Some(match w {
            1 => GuardKind::Ring,
            2 => GuardKind::Disjoint,
            3 => GuardKind::Range,
            4 => GuardKind::Unswitch,
            _ => return None,
        })
    }

    // TRLC-LINKS: REQ-TC-114
    pub fn name(self) -> &'static str {
        match self {
            GuardKind::Ring => "ring",
            GuardKind::Disjoint => "disjoint",
            GuardKind::Range => "range",
            GuardKind::Unswitch => "unswitch",
        }
    }
}

/// One `.wcet.guards` record: addresses `a`, `b`, guard id, record kind (`role`), guard kind.
struct GuardRec {
    a: u32,
    b: u32,
    id: u32,
    role: u64,
    kind: GuardKind,
}

impl GuardRec {
    // TRLC-LINKS: REQ-TC-114
    fn parse(w: &[u64; 4]) -> Result<GuardRec, String> {
        let a = w[0] as u32;
        let kind = GuardKind::from_word(w[3] & 0xFFFF_FFFF)
            .ok_or_else(|| format!(".wcet.guards: guard kind {} at {a:#x}", w[3]))?;
        Ok(GuardRec {
            a,
            b: w[1] as u32,
            id: (w[2] & 0xFF_FFFF) as u32,
            role: w[2] >> 24 & 0xFF,
            kind,
        })
    }

    // TRLC-LINKS: REQ-TC-114
    /// The record added to its guard: the fallback (once) or a test block; one kind.
    fn add_to(&self, g: &mut Guard) -> Result<(), String> {
        let ok = g.kind == self.kind;
        match self.role {
            0 if ok && g.fallback == 0 => g.fallback = self.a,
            1 if ok && self.a < self.b => g.tests.push((self.a, self.b)),
            r => {
                return Err(format!(
                    ".wcet.guards: bad record {r} of guard {} at {:#x}",
                    self.id, self.a
                ))
            }
        }
        Ok(())
    }
}

/// One versioning guard: its fallback entry and its test blocks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guard {
    /// Number within its function (1-based, in code order).
    pub id: u32,
    pub kind: GuardKind,
    /// First instruction of the fallback.
    pub fallback: u32,
    /// Test blocks, `[start, end)`.
    pub tests: Vec<(u32, u32)>,
}

// TRLC-LINKS: REQ-TC-110
/// A symbol with a name and a place (not undefined, a file or a section symbol).
fn named_symbol(s: &sharc_obj::Symbol) -> bool {
    let placed = !matches!(s.section, SymSection::Undef) && s.kind != SymKind::File;
    placed && s.kind != SymKind::Section && !s.name.is_empty()
}

impl Image {
    // TRLC-LINKS: REQ-TC-110
    /// Reads an executable ELF image (`sharc-ld` output).
    pub fn from_elf(bytes: &[u8]) -> Result<Image, String> {
        let o = Object::parse(bytes).map_err(|e| format!("ELF: {}", e.0))?;
        Image::from_object(&o)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-115
    pub fn from_object(o: &Object) -> Result<Image, String> {
        if o.kind != ObjKind::Executable {
            return Err("not an executable (link it first)".into());
        }
        if sharc_isa::target::Cpu::from_elf_flags(o.flags)
            .is_some_and(|c| c != sharc_isa::target::Cpu::Adsp2146x)
        {
            return Err(
                "the image is for a SHARC+ processor: the WCET model covers the ADSP-2146x only"
                    .into(),
            );
        }
        let mut im = Image::default();
        for s in &o.sections {
            im.add_section(s);
        }
        let placed: Vec<(u32, u32)> = im.sections.iter().map(|s| (s.start, s.end)).collect();
        im.rodata = crate::rodata::alone(std::mem::take(&mut im.rodata), &placed);
        for (k, s) in o.symbols.iter().enumerate() {
            if named_symbol(s) {
                im.add_symbol(s, o.symbol_address(k));
            }
        }
        im.wcet_guards = im.group_guards()?;
        Ok(im)
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112, REQ-TC-115
    /// A section of the executable: loop bounds, or placed with its contents.
    fn add_section(&mut self, s: &sharc_obj::Section) {
        if s.name == ".wcet.loops" {
            // three words per entry: header address, maximum, minimum (agreed with sharc-cc)
            let loops = s
                .data
                .chunks_exact(3)
                .map(|e| (e[0] as u32, e[1] & 0xFFFF_FFFF, e[2] & 0xFFFF_FFFF));
            self.wcet_loops.extend(loops);
            return;
        }
        if s.name == ".wcet.guards" {
            let recs = s.data.chunks_exact(4).map(|e| [e[0], e[1], e[2], e[3]]);
            self.guard_words.extend(recs);
            return;
        }
        if !s.flags.alloc {
            return;
        }
        self.sections.push(Placed {
            name: s.name.clone(),
            start: s.addr,
            end: s.addr + s.size,
            width: s.width,
            exec: s.flags.exec,
        });
        self.rodata.extend(crate::rodata::RoSection::of(s));
        if !s.flags.nobits {
            self.add_contents(s);
        }
    }

    // TRLC-LINKS: REQ-TC-114
    /// The `.wcet.guards` records grouped into guards: by the function containing the record's
    /// address and the guard id; each guard needs one fallback record (kind 0), at least one
    /// test block (kind 1) and one guard kind.
    fn group_guards(&self) -> Result<Vec<Guard>, String> {
        let mut by: BTreeMap<(u32, u32), Guard> = BTreeMap::new();
        for w in &self.guard_words {
            let r = GuardRec::parse(w)?;
            let g = by.entry((self.func_range(r.a).0, r.id)).or_insert(Guard {
                id: r.id,
                kind: r.kind,
                fallback: 0,
                tests: vec![],
            });
            r.add_to(g)?;
        }
        let guards: Vec<Guard> = by.into_values().collect();
        match guards
            .iter()
            .find(|g| g.fallback == 0 || g.tests.is_empty())
        {
            Some(g) => Err(format!(
                ".wcet.guards: guard {} without fallback or tests",
                g.id
            )),
            None => Ok(guards),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Code (48-bit) and data (32-bit) words of a section.
    fn add_contents(&mut self, s: &sharc_obj::Section) {
        let words = s
            .data
            .iter()
            .enumerate()
            .map(|(k, w)| (s.addr + k as u32, *w));
        match s.width {
            Width::W48 if s.flags.exec || s.name.contains("text") => self.code.extend(words),
            Width::W32 => self.data.extend(words.map(|(a, w)| (a, w as u32))),
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// A symbol at `a`; global names are preferred for a code address.
    fn add_symbol(&mut self, s: &sharc_obj::Symbol, a: u32) {
        self.syms
            .entry(s.name.clone())
            .or_default()
            .push((a, s.bind != Bind::Local));
        if !self.code.contains_key(&a) {
            return;
        }
        let e = self.by_addr.entry(a).or_insert_with(|| s.name.clone());
        if s.bind != Bind::Local {
            *e = s.name.clone();
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// The instruction word at `pc`.
    pub fn word(&self, pc: u32) -> Option<u64> {
        self.code.get(&pc).copied()
    }

    // TRLC-LINKS: REQ-TC-110
    /// Initial 32-bit data word at `a`.
    pub fn data_word(&self, a: u32) -> Option<u32> {
        self.data.get(&a).copied()
    }

    // TRLC-LINKS: REQ-TC-110, REQ-TC-112
    /// Address of a symbol: `name`, `name+off`, `name-off` or a number. A name with several
    /// local definitions is an error unless one is global.
    pub fn resolve(&self, s: &str) -> Result<u32, String> {
        let s = s.trim();
        if let Some(v) = parse_num(s) {
            return Ok(v as u32);
        }
        let (name, off) = match s.rfind(['+', '-']) {
            Some(p) if p > 0 => {
                let o = parse_num(s[p + 1..].trim()).ok_or_else(|| format!("bad offset in {s}"))?;
                let o = if &s[p..p + 1] == "-" { -o } else { o };
                (s[..p].trim(), o)
            }
            _ => (s, 0),
        };
        let v = self
            .syms
            .get(name)
            .or_else(|| self.syms.get(&format!("_{name}")))
            .ok_or_else(|| format!("no symbol {name}"))?;
        let g: Vec<_> = v.iter().filter(|x| x.1).collect();
        let a = match (g.len(), v.len()) {
            (1, _) => g[0].0,
            (0, 1) => v[0].0,
            _ => {
                return Err(format!(
                    "symbol {name} is ambiguous ({} definitions)",
                    v.len()
                ))
            }
        };
        Ok((a as i64 + off) as u32)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The function symbol at or before `pc`, as `name+off`.
    pub fn name(&self, pc: u32) -> String {
        match self.by_addr.range(..=pc).next_back() {
            Some((a, n)) if pc - a < 0x10000 => {
                if *a == pc {
                    n.clone()
                } else {
                    format!("{}+{:#x}", n, pc - a)
                }
            }
            _ => format!("{pc:#x}"),
        }
    }

    // TRLC-LINKS: REQ-TC-110
    /// Address range of the function containing `pc`: from its symbol to the next code
    /// symbol (or the end of the code).
    pub fn func_range(&self, pc: u32) -> (u32, u32) {
        let start = self.by_addr.range(..=pc).next_back().map_or(pc, |x| *x.0);
        let end = self
            .by_addr
            .range(pc + 1..)
            .next()
            .map_or(u32::MAX, |x| *x.0);
        (start, end)
    }

    // TRLC-LINKS: REQ-TC-110
    /// The section containing word address `a` (data or code).
    pub fn section_of(&self, a: u32) -> Option<&Placed> {
        self.sections.iter().find(|s| s.start <= a && a < s.end)
    }
}

// TRLC-LINKS: REQ-TC-110
/// Decimal or `0x` hexadecimal, optionally negative.
pub fn parse_num(s: &str) -> Option<i64> {
    let s = s.trim();
    let (neg, s) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s),
    };
    let v = if let Some(h) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        i64::from_str_radix(h, 16).ok()?
    } else {
        s.parse::<i64>().ok()?
    };
    Some(if neg { -v } else { v })
}
