// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Pass 2: encode instructions and data with all labels known, symbolic operands as
//! relocations, and the instruction checks of every code section.

use super::{tok_text, Assembler, Def, Ev, Item, Loc, SymInfo};
use crate::expr::{eval, Val};
use crate::lex::Tok;
use crate::loops::{Finding, LInsn};
use crate::parse::{self, Assembled, Ctx};
use sharc_isa::{Kind, Space};
use sharc_obj::reloc::*;
use sharc_obj::*;
use std::collections::{HashMap, HashSet};

/// The object being built and the errors found on the way.
struct ObjBuild {
    obj: Object,
    symidx: HashMap<String, usize>,
    errors: Vec<String>,
}

impl ObjBuild {
    // TRLC-LINKS: REQ-TC-012
    /// The relocation target of a value: (symbol index, addend); an undefined symbol is added.
    fn sym_for(&mut self, a: &Assembler, v: &Val) -> Result<(usize, i64), String> {
        match v {
            Val::Sec { sec, off } => Ok((*sec, *off)),
            Val::Sym { name, add } => Ok((self.symbol(a, name), *add)),
            Val::Abs(_) => Err("internal: absolute value needs no relocation".into()),
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn symbol(&mut self, a: &Assembler, name: &str) -> usize {
        if let Some(&i) = self.symidx.get(name) {
            return i;
        }
        let i = self.obj.symbols.len();
        let bind = if a.info.get(name).is_some_and(|i| i.weak) {
            Bind::Weak
        } else {
            Bind::Global
        };
        self.obj.symbols.push(Symbol {
            bind,
            ..Symbol::new(name, SymSection::Undef, 0)
        });
        self.symidx.insert(name.to_string(), i);
        i
    }
}

/// One section being encoded.
struct SecOut<'b> {
    b: &'b mut ObjBuild,
    si: usize,
    width: Width,
    out: Vec<u64>,
    relocs: Vec<Reloc>,
    code: Vec<LInsn>,
    locs: HashMap<u32, Loc>,
}

/// One item being encoded: its environment, location, offset and index.
struct ItemCx<'a> {
    ev: Ev<'a>,
    l: &'a Loc,
    off: u32,
    k: usize,
}

// TRLC-LINKS: REQ-TC-012
fn bind_of(info: Option<&SymInfo>) -> Bind {
    match info {
        Some(i) if i.weak => Bind::Weak,
        Some(i) if i.global => Bind::Global,
        _ => Bind::Local,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-012
/// The relocation type of an instruction field (lsb, width, pc-relative).
fn insn_reloc_type((lsb, w, pcrel): (u8, u8, bool), (size, visa): (u8, bool)) -> Option<RelocType> {
    if visa {
        return RelocType::for_visa_field(size, (lsb, w, pcrel));
    }
    match (lsb, w, pcrel) {
        (0, 24, false) => Some(R_SHARC_ADDR24),
        (0, 24, true) => Some(R_SHARC_PCREL24),
        (0, 32, false) => Some(R_SHARC_ADDR32),
        (27, 6, true) => Some(R_SHARC_PCREL6),
        (24, 16, false) => Some(R_SHARC_DATA16_I39),
        _ => RelocType::for_field(lsb, w, pcrel),
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-012
/// The relocation type of a data word.
fn data_reloc_type(width: Width, hi32: bool) -> RelocType {
    match (width, hi32) {
        (_, true) => R_SHARC_DATA48_HI32,
        (Width::W16, _) => R_SHARC_DATA16,
        (Width::W32, _) => R_SHARC_DATA32,
        (Width::W64, _) => R_SHARC_DATA64_LO,
        _ => R_SHARC_NONE,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Whether value `n` fits a field of `bits` < 64 bits (signed or unsigned).
fn fits(n: i64, bits: u32) -> bool {
    let lim = 1i128 << bits;
    let n2 = n as i128;
    n2 < lim && n2 >= -(lim / 2)
}

// TRLC-LINKS: REQ-TC-012
/// A NOBITS item: only zero fills are allowed.
fn zero_fill(item: &Item, ev: &Ev) -> bool {
    match item {
        Item::Fill { val, .. } => eval(val, ev, false).ok() == Some(Val::Abs(0)),
        _ => false,
    }
}

impl ItemCx<'_> {
    // TRLC-LINKS: REQ-TC-011
    fn err(&self, m: impl std::fmt::Display) -> String {
        format!("{}:{}: error: {m}", self.l.file, self.l.line)
    }

    // TRLC-LINKS: REQ-TC-010
    fn encode(&self, item: &Item, so: &mut SecOut) {
        match item {
            Item::Insn(toks, _) => self.insn(toks, so),
            Item::Data { exprs, hi32 } => self.data(exprs, *hi32, so),
            Item::Float(vals) => self.floats(vals, so),
            Item::Raw(w) => so.out.extend(w.iter().map(|x| x & so.width.mask())),
            Item::Align(a) => self.align(*a, so),
            Item::Fill { n, val } => self.fill(*n, val, so),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// Alignment padding in a VISA section: 16-bit NOPs (PGR 10-26, type 21c), as the code
    /// before may run into it. A parcel of zeros would be the first of a 48-bit NOP and take
    /// the instruction after the padding with it.
    fn align(&self, a: u32, so: &mut SecOut) {
        let end = self.off.next_multiple_of(a);
        for off in self.off..end {
            let cx = Ctx {
                env: &self.ev,
                sec: so.si,
                off: off as i64,
                allow_undef: false,
                layout: false,
                space: Space::Visa,
                long_only: false,
                cpu: self.ev.a.cpu,
            };
            let nop = parse::assemble(&[Tok::Id("NOP".into())], &cx).expect("NOP parses");
            debug_assert_eq!(nop.size, 1);
            self.assembled(&nop, (off, true), so);
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn insn(&self, toks: &[Tok], so: &mut SecOut) {
        let visa = so.width == Width::W16;
        let a = self.ev.a;
        let cx = Ctx {
            env: &self.ev,
            sec: so.si,
            off: self.off as i64,
            allow_undef: true,
            layout: false,
            space: if visa { Space::Visa } else { Space::Isa },
            long_only: a.visa_long || a.long_items.contains(&(so.si, self.k)),
            cpu: a.cpu,
        };
        match parse::assemble(toks, &cx) {
            Ok(x) => self.assembled(&x, (self.off, visa), so),
            Err(m) => {
                so.b.errors
                    .push(self.err(format!("{m} in '{}'", tok_text(toks))));
                so.out
                    .extend(std::iter::repeat_n(0, if visa { 3 } else { 1 }));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-131
    /// The instruction `x` at `off`.
    fn assembled(&self, x: &Assembled, (off, visa): (u32, bool), so: &mut SecOut) {
        if self.ev.a.cpu.has_dp() && x.reloc.is_some() && matches!(x.insn.kind, Kind::Do { .. }) {
            // bit 23 of the offset field is the loop mode (PRM 15-23), which a 24-bit
            // relocation would overwrite; the body could not be checked either
            so.b.errors
                .push(self.err("SHARC+: the end of a DO loop must be a label of the same section"));
        }
        so.code.push(loop_view(x, (off, so.si)));
        so.locs.insert(off, self.l.clone());
        if let Some(r) = &x.reloc {
            self.insn_reloc(r, (x.size, visa), so);
        }
        if visa {
            so.out
                .extend((0..x.size as u32).map(|k| (x.word >> (32 - 16 * k)) & 0xFFFF));
        } else {
            so.out.push(x.word);
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-012
    fn insn_reloc(
        &self,
        (lsb, w, pcrel, v): &(u8, u8, bool, Val),
        (size, visa): (u8, bool),
        so: &mut SecOut,
    ) {
        let rt = insn_reloc_type((*lsb, *w, *pcrel), (size, visa));
        match (rt, so.b.sym_for(self.ev.a, v)) {
            (Some(rtype), Ok((sym, addend))) => so.relocs.push(Reloc {
                offset: self.off,
                rtype,
                sym,
                addend,
            }),
            (None, _) => so.b.errors.push(self.err(format!(
                "no relocation type for a {w}-bit field at bit {lsb}"
            ))),
            (_, Err(m)) => so.b.errors.push(self.err(m)),
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn data(&self, exprs: &[Vec<Tok>], hi32: bool, so: &mut SecOut) {
        for (k, x) in exprs.iter().enumerate() {
            let o = self.off + k as u32;
            match eval(x, &self.ev, true) {
                Ok(Val::Abs(n)) => {
                    let w = self.abs_word(n, hi32, so);
                    so.out.push(w);
                }
                Ok(v) => self.reloc_word((o, data_reloc_type(so.width, hi32)), &v, so),
                Err(m) => {
                    so.b.errors.push(self.err(m));
                    so.out.push(0);
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// A constant data word (range-checked).
    fn abs_word(&self, n: i64, hi32: bool, so: &mut SecOut) -> u64 {
        if hi32 {
            return R_SHARC_DATA48_HI32.apply(0, n).unwrap_or_else(|m| {
                so.b.errors.push(self.err(m));
                0
            });
        }
        let bits = so.width.bits();
        if bits < 64 && !fits(n, bits) {
            so.b.errors
                .push(self.err(format!("value {n:#x} does not fit {bits} bits")));
        }
        n as u64 & so.width.mask()
    }

    // TRLC-LINKS: REQ-TC-012
    /// A relocatable data word at offset `o`.
    fn reloc_word(&self, (o, rt): (u32, RelocType), v: &Val, so: &mut SecOut) {
        so.out.push(0);
        if rt == R_SHARC_NONE {
            return so.b.errors.push(self.err(format!(
                "relocatable value in a {} section (use .word32)",
                so.width.name()
            )));
        }
        match so.b.sym_for(self.ev.a, v) {
            Ok((sym, addend)) => so.relocs.push(Reloc {
                offset: o,
                rtype: rt,
                sym,
                addend,
            }),
            Err(m) => so.b.errors.push(self.err(m)),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn floats(&self, vals: &[String], so: &mut SecOut) {
        for v in vals {
            let Ok(f) = v.parse::<f32>() else {
                so.b.errors.push(self.err(format!("bad float '{v}'")));
                so.out.push(0);
                continue;
            };
            let b = f.to_bits() as u64;
            so.out
                .push(if so.width == Width::W32 { b } else { b << 16 });
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn fill(&self, n: u32, val: &[Tok], so: &mut SecOut) {
        match eval(val, &self.ev, false) {
            Ok(Val::Abs(v)) => so
                .out
                .extend(std::iter::repeat_n(v as u64 & so.width.mask(), n as usize)),
            _ => {
                so.b.errors.push(self.err("fill value must be a constant"));
                so.out.extend(std::iter::repeat_n(0, n as usize));
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-033
/// Where a branch at section offset `off` of section `si` goes: targets in the same section
/// become offsets, other relocated targets are outside, absolute constants are not known in an
/// object.
fn branch_dest(a: &Assembled, (off, si): (u32, usize)) -> crate::loops::Dest {
    use crate::loops::Dest;
    let (Kind::Branch { target, .. } | Kind::Cjump(target)) = a.insn.kind else {
        return Dest::None;
    };
    match (target, &a.reloc) {
        (sharc_isa::Target::Indirect { .. }, _) => Dest::Unknown,
        (_, Some((_, _, _, Val::Sec { sec, off: t }))) if *sec == si => Dest::Addr(*t as u32),
        (_, Some(_)) => Dest::Outside,
        (sharc_isa::Target::Rel(r), None) => Dest::Addr(off.wrapping_add(r as u32)),
        (sharc_isa::Target::Abs(_), None) => Dest::Unknown,
    }
}

// TRLC-LINKS: REQ-TC-033, REQ-TC-131
/// The loop checker's view of an assembled instruction at section offset `off`.
fn loop_view(a: &Assembled, (off, si): (u32, usize)) -> LInsn {
    let loop_end = match a.insn.kind {
        Kind::Do { rel, .. } => Some(match &a.reloc {
            Some((_, _, true, _)) => None,
            _ => Some(off.wrapping_add(rel as u32)),
        }),
        _ => None,
    };
    LInsn {
        addr: off,
        size: a.size as u32,
        insn: a.insn,
        dest: branch_dest(a, (off, si)),
        loop_end,
        f1: a.ext.op == sharc_isa::target::PlusOp::F1Loop,
    }
}

// TRLC-LINKS: REQ-TC-012
/// `.L` locals that no relocation references are dropped.
fn drop_unused_locals(obj: &mut Object) {
    let used: HashSet<usize> = obj
        .sections
        .iter()
        .flat_map(|s| s.relocs.iter().map(|r| r.sym))
        .collect();
    let keep = |(i, s): &(usize, &Symbol)| {
        let local = s.name.starts_with(".L") && s.kind != SymKind::Section && s.bind == Bind::Local;
        !local || used.contains(i)
    };
    let mut remap = vec![usize::MAX; obj.symbols.len()];
    let mut syms = Vec::new();
    for (i, s) in obj.symbols.iter().enumerate().filter(keep) {
        remap[i] = syms.len();
        syms.push(s.clone());
    }
    obj.symbols = syms;
    let relocs = obj.sections.iter_mut().flat_map(|s| s.relocs.iter_mut());
    for r in relocs {
        r.sym = remap[r.sym];
    }
}

impl Assembler {
    // TRLC-LINKS: REQ-TC-012
    /// An empty object for the target: e_flags processor family
    /// (sharc_isa::target::Cpu::elf_family; 1 = ADSP-2146x) and the floating formats of
    /// `.double_size` and `.long_double_size`.
    fn new_object(&self) -> Object {
        Object {
            flags: self.cpu.elf_family() | self.float_abi,
            ..Default::default()
        }
    }

    // ENGMODEL-LINKS: STATE-AS-PASS2
    // TRLC-LINKS: REQ-TC-010, REQ-TC-012
    /// Pass 2: encode and build the object.
    pub fn pass2(&mut self) -> Option<Object> {
        let mut b = ObjBuild {
            obj: self.new_object(),
            symidx: HashMap::new(),
            errors: Vec::new(),
        };
        // symbols: one section symbol per section, then labels.
        self.section_symbols(&mut b.obj);
        self.label_symbols(&mut b);
        self.equ_symbols(&mut b);
        for si in 0..self.secs.len() {
            self.encode_section(si, &mut b);
        }
        self.symbol_sizes(&mut b);
        self.line_info(&mut b.obj);
        drop_unused_locals(&mut b.obj);
        self.errors.extend(b.errors);
        self.equ_limit_error();
        if self.errors.is_empty() {
            Some(b.obj)
        } else {
            None
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn section_symbols(&self, obj: &mut Object) {
        for s in &self.secs {
            let mut sec = s.sec.clone();
            sec.data = Vec::new();
            sec.size = 0;
            obj.sections.push(sec);
        }
        for (i, s) in self.secs.iter().enumerate() {
            obj.symbols.push(Symbol {
                kind: SymKind::Section,
                ..Symbol::new(&s.sec.name, SymSection::Sec(i), 0)
            });
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn label_symbols(&self, b: &mut ObjBuild) {
        let mut names: Vec<&String> = self.defs.keys().collect();
        names.sort();
        for n in names {
            let Def::Label { sec, off } = self.defs[n] else {
                continue;
            };
            let info = self.info.get(n);
            b.symidx.insert(n.clone(), b.obj.symbols.len());
            b.obj.symbols.push(Symbol {
                bind: bind_of(info),
                kind: info.and_then(|i| i.kind).unwrap_or(SymKind::NoType),
                ..Symbol::new(n, SymSection::Sec(sec), off)
            });
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Global absolute `.equ` symbols.
    fn equ_symbols(&mut self, b: &mut ObjBuild) {
        let mut equs: Vec<(String, Loc)> = self
            .defs
            .iter()
            .filter_map(|(n, d)| match d {
                Def::Equ(defs) if self.info.get(n).is_some_and(|i| i.global) => {
                    Some((n.clone(), defs.last()?.l.clone()))
                }
                _ => None,
            })
            .collect();
        equs.sort_by(|a, b| a.0.cmp(&b.0));
        for (n, l) in equs {
            match self.const_expr(&[Tok::Id(n.clone())], None) {
                Ok(v) => {
                    b.symidx.insert(n.clone(), b.obj.symbols.len());
                    b.obj.symbols.push(Symbol {
                        bind: Bind::Global,
                        ..Symbol::new(&n, SymSection::Abs, v as u32)
                    });
                }
                Err(e) => self.err(&l, e),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-012, REQ-TC-131
    fn encode_section(&mut self, si: usize, b: &mut ObjBuild) {
        let items = std::mem::take(&mut self.secs[si].items);
        let nobits = self.secs[si].sec.flags.nobits;
        let mut so = SecOut {
            b,
            si,
            width: self.secs[si].sec.width,
            out: Vec::new(),
            relocs: Vec::new(),
            code: Vec::new(),
            locs: HashMap::new(),
        };
        for (k, it) in items.iter().enumerate() {
            let ic = ItemCx {
                ev: self.ev_at(Some((si, it.off)), it.at),
                l: &it.l,
                off: it.off,
                k,
            };
            if !nobits {
                ic.encode(&it.item, &mut so);
            } else if !zero_fill(&it.item, &ic.ev) {
                so.b.errors
                    .push(ic.err("initialised data in a NOBITS section"));
            }
        }
        if !so.code.is_empty() {
            self.mark_f1_loops(&mut so);
        }
        let s = &mut so.b.obj.sections[si];
        s.size = self.secs[si].sec.size;
        if !nobits {
            debug_assert_eq!(so.out.len() as u32, s.size);
            s.data = std::mem::take(&mut so.out);
        }
        s.relocs = std::mem::take(&mut so.relocs);
        self.secs[si].items = items;
        if !so.code.is_empty() {
            self.check_code(&mut so);
        }
    }

    // TRLC-LINKS: REQ-TC-131
    /// SHARC+: set the F1-active mode bit (bit 23, PRM 15-23) of the counter loops that may run
    /// F1-active (crate::loops rule F), as the PRM's assembler does (4-37).
    fn mark_f1_loops(&self, so: &mut SecOut) {
        if self.cpu.core() != sharc_isa::target::Core::SharcPlus || self.no_f1_loops {
            return;
        }
        for d in crate::loops::f1_loops(&so.code) {
            let x = &mut so.code[d];
            x.f1 = true;
            // the 48-bit frame: an ISA word, or the second of three VISA parcels
            match so.width {
                Width::W16 => so.out[x.addr as usize + 1] |= 1 << 7,
                _ => so.out[x.addr as usize] |= 1 << 23,
            }
        }
    }

    // TRLC-LINKS: REQ-TC-033, REQ-TC-011, REQ-TC-130, REQ-TC-163
    /// The instruction restrictions, hardware-loop rules and hazards of a code section.
    fn check_code(&mut self, so: &mut SecOut) {
        let mut found = crate::restrict::check(&so.code, self.strict_dag);
        if self.loop_check {
            let external = self.secs[so.si].sec.name.starts_with(".exttext");
            let lr = crate::hazards::loop_ranges(&so.code);
            found.extend(crate::loops::check_rules(
                &so.code,
                crate::loops::Rules {
                    visa: so.width == Width::W16,
                    cpu: self.cpu,
                    strict_tails: self.strict_tails,
                },
            ));
            found.extend(crate::hazards::check(&so.code, external, &lr));
        }
        for f in found {
            self.report(f, so);
        }
    }

    // TRLC-LINKS: REQ-TC-011
    fn report(&mut self, f: Finding, so: &mut SecOut) {
        let l = so.locs.get(&f.addr).cloned().unwrap_or(Loc {
            file: "?".into(),
            line: 0,
        });
        if f.error {
            so.b.errors
                .push(format!("{}:{}: error: {}", l.file, l.line, f.msg));
        } else {
            self.warnings
                .push(format!("{}:{}: warning: {}", l.file, l.line, f.msg));
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Symbol sizes from `.size`.
    fn symbol_sizes(&self, b: &mut ObjBuild) {
        let mut info: Vec<(&String, &SymInfo)> = self.info.iter().collect();
        info.sort_by_key(|(n, _)| *n);
        for (n, i) in info {
            let (Some(d), Some(&k)) = (&i.size, b.symidx.get(n)) else {
                continue;
            };
            match self.const_at(&d.toks, d.at) {
                Ok(v) => b.obj.symbols[k].size = v as u32,
                Err(m) => b
                    .errors
                    .push(format!("{}:{}: error: .size {n}: {m}", d.l.file, d.l.line)),
            }
        }
    }
}
