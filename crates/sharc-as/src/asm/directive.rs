// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Pass 1 directives (`docs/assembler.md`): sections, symbols, data and source positions.

use super::{section_kind, tok_text, Assembler, Def, Item, SecSpec, Stmt};
use crate::expr::{eval, Val};
use crate::lex::{split_commas, Tok};
use sharc_obj::{SymKind, Width};

/// One directive statement: where it is, its name (lower case), its text and its operands.
struct Dir<'a> {
    l: &'a super::Loc,
    d: &'a str,
    s: &'a str,
    args: &'a [Tok],
}

type Handler = fn(&mut Assembler, &Dir);

/// The directives and their handlers (`.macro`/`.rept` are handled by pass 1 itself).
const DIRECTIVES: &[(&[&str], Handler)] = &[
    (
        &[".section", ".section/pm", ".section/dm", ".segment"],
        Assembler::dir_section,
    ),
    (
        &[".text", ".data", ".bss", ".rodata"],
        Assembler::dir_std_section,
    ),
    (&[".previous"], Assembler::dir_previous),
    (&[".abi_exempt"], Assembler::dir_abi_exempt),
    (&[".abi_exempt_end"], Assembler::dir_abi_exempt_end),
    (&[".strict_loop_tails"], Assembler::dir_strict_loop_tails),
    (
        &[".double_size", ".long_double_size"],
        Assembler::dir_float_size,
    ),
    (
        &[".global", ".globl", ".extern", ".weak", ".local"],
        Assembler::dir_binding,
    ),
    (&[".type"], Assembler::dir_type),
    (&[".size"], Assembler::dir_size),
    (&[".equ", ".set"], Assembler::dir_equ),
    (
        &[
            ".word", ".long", ".int", ".word32", ".short", ".half", ".hword", ".dword", ".quad",
            ".pmword",
        ],
        Assembler::dir_data,
    ),
    (&[".float", ".single"], Assembler::dir_float),
    (&[".string", ".asciz", ".ascii"], Assembler::dir_string),
    (&[".space", ".zero", ".skip", ".fill"], Assembler::dir_space),
    (&[".align", ".balign", ".p2align"], Assembler::dir_align),
    (&[".file"], Assembler::dir_file),
    (&[".loc"], Assembler::dir_loc),
    (
        &[".ident", ".endm", ".endr", ".end"],
        Assembler::dir_ignored,
    ),
];

// TRLC-LINKS: REQ-TC-012
/// The symbol names of a list of operands.
fn names(a: &[Tok]) -> Vec<String> {
    split_commas(a)
        .into_iter()
        .filter_map(|p| p.first().and_then(|t| t.id()).map(str::to_string))
        .collect()
}

// TRLC-LINKS: REQ-TC-012
/// The first identifier of operand `k`.
fn ident(p: &[Vec<Tok>], k: usize) -> Option<&str> {
    p.get(k).and_then(|x| x.first()).and_then(|t| t.id())
}

// TRLC-LINKS: REQ-TC-012
/// `.section/pm name` tokenizes as ".section" "/" "pm" "name": the qualifier and the rest.
fn section_qual(args: &[Tok]) -> (Option<&str>, &[Tok]) {
    if args.first().is_some_and(|t| t.is_p("/")) {
        (
            args.get(1).and_then(|t| t.id()),
            args.get(2..).unwrap_or(&[]),
        )
    } else {
        (None, args)
    }
}

// TRLC-LINKS: REQ-TC-012
/// The flags string of a `.section`.
fn section_flags(parts: &[Vec<Tok>]) -> Option<String> {
    parts.get(1).and_then(|p| match p.first() {
        Some(Tok::Str(f)) => Some(f.clone()),
        _ => None,
    })
}

/// The ABI rule codes of `.abi_exempt` (sharc-binutils abicheck).
fn abi_rule(rule: Option<&str>) -> Option<u32> {
    match rule {
        Some("mconst") => Some(1),
        Some("frame") => Some(2),
        Some("linkage") => Some(4),
        Some("all") => Some(7),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-012
fn symbol_kind(k: &[Tok]) -> Result<SymKind, String> {
    match tok_text(k).replace(' ', "").to_ascii_lowercase().as_str() {
        "@function" | "%function" | "function" => Ok(SymKind::Func),
        "@object" | "%object" | "object" => Ok(SymKind::Object),
        "@notype" => Ok(SymKind::NoType),
        o => Err(format!("unknown symbol type {o}")),
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The width a sized data directive needs (None: any).
fn data_width(d: &str) -> Option<Width> {
    match d {
        ".short" | ".half" | ".hword" => Some(Width::W16),
        ".long" | ".int" => Some(Width::W32),
        ".dword" | ".quad" => Some(Width::W64),
        ".pmword" => Some(Width::W48),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// `.word32` in a 48- or 40-bit section: the value in bits 47..16.
fn is_hi32(d: &str, w: Width) -> bool {
    d == ".word32" && matches!(w, Width::W48 | Width::W40)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// Why data directive `d` cannot be in a section of width `w`.
fn data_width_error(d: &str, w: Width) -> Option<String> {
    let sized = data_width(d).is_some_and(|n| n != w && !(n == Width::W48 && w == Width::W40));
    if sized {
        return Some(format!("{d} in a {} section", w.name()));
    }
    let word32 = d == ".word32" && !is_hi32(d, w);
    (word32 && w != Width::W32).then(|| format!(".word32 in a {} section", w.name()))
}

// TRLC-LINKS: REQ-TC-010
/// The alignment of `.align n` / `.p2align n`.
fn alignment(d: &str, n: i64) -> i64 {
    if d == ".p2align" {
        1i64 << n.clamp(0, 24)
    } else {
        n
    }
}

// TRLC-LINKS: REQ-TC-010
/// The words of `.string`, `.asciz` and `.ascii` operands.
fn string_words(d: &str, args: &[Tok]) -> Result<Vec<u64>, String> {
    let mut words = Vec::new();
    for t in args {
        match t {
            Tok::Str(v) => {
                words.extend(v.chars().map(|c| c as u64));
                words.extend((d != ".ascii").then_some(0));
            }
            Tok::P(",") => {}
            o => return Err(format!("string expected, found '{o}'")),
        }
    }
    Ok(words)
}

impl Assembler {
    // TRLC-LINKS: REQ-TC-010
    pub(super) fn directive(&mut self, st: &Stmt, d: &str) {
        let x = Dir {
            l: &st.l,
            d,
            s: &st.s,
            args: &st.toks[1..],
        };
        match DIRECTIVES.iter().find(|(names, _)| names.contains(&d)) {
            Some((_, h)) => h(self, &x),
            None => self.err(x.l, format!("unknown directive {d}")),
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_section(&mut self, x: &Dir) {
        let (qual, rest) = section_qual(x.args);
        let parts = split_commas(rest);
        // A name, or a quoted string for any other name (`.section ".data.my-buf"`, as GNU as).
        let name = match parts.first().and_then(|p| p.first()) {
            Some(Tok::Str(n)) if !n.is_empty() => n.clone(),
            _ => match ident(&parts, 0) {
                Some(n) => n.to_string(),
                None => return self.err(x.l, ".section needs a name"),
            },
        };
        let flags = section_flags(&parts);
        let view = parts
            .iter()
            .skip(1)
            .find_map(|p| p.first().and_then(|t| t.id()).map(str::to_string));
        let explicit = flags.is_some() || view.is_some() || qual.is_some();
        let k = section_kind(&SecSpec {
            name: &name,
            qual,
            flags: flags.as_deref(),
            view: view.as_deref(),
        });
        self.switch(&name, (k, explicit), x.l);
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_std_section(&mut self, x: &Dir) {
        let k = section_kind(&SecSpec::named(x.d));
        self.switch(x.d, (k, false), x.l);
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_previous(&mut self, _: &Dir) {
        std::mem::swap(&mut self.cur, &mut self.prev);
    }

    // `.abi_exempt rule, "reason"` ... `.abi_exempt_end`: the instructions between are
    // exempt from one ABI rule of sharc-loopcheck (sharc-binutils abicheck: `mconst`,
    // `frame`, `linkage`, `all`); recorded in the non-allocated section `.abi_exempt`
    // (start, end, rule) so the waiver travels with the code.
    fn dir_abi_exempt(&mut self, x: &Dir) {
        let p = split_commas(x.args);
        let Some(code) = abi_rule(ident(&p, 0)) else {
            return self.err(x.l, ".abi_exempt mconst|frame|linkage|all, \"reason\"");
        };
        let reason_ok =
            matches!(p.get(1).and_then(|x| x.first()), Some(Tok::Str(r)) if !r.trim().is_empty());
        if !reason_ok {
            return self.err(x.l, ".abi_exempt needs a reason string");
        }
        let Some(sec) = self.cur_sec(x.l) else { return };
        let lab = format!(".L.abiex.{}.a", self.abi_count);
        self.abi_count += 1;
        self.label_here(&lab, sec, x.l);
        self.abi_open.push((x.l.clone(), code, lab, sec));
    }

    fn dir_abi_exempt_end(&mut self, x: &Dir) {
        let Some((_, code, start, sec)) = self.abi_open.pop() else {
            return self.err(x.l, ".abi_exempt_end without .abi_exempt");
        };
        if self.cur != Some(sec) {
            return self.err(
                x.l,
                ".abi_exempt_end in another section than its .abi_exempt",
            );
        }
        let end = format!("{}b", start.trim_end_matches('a'));
        self.label_here(&end, sec, x.l);
        let (cur, prev) = (self.cur, self.prev);
        let k = section_kind(&SecSpec {
            flags: Some(""),
            view: Some("nw32"),
            ..SecSpec::named(".abi_exempt")
        });
        self.switch(".abi_exempt", (k, true), x.l);
        let exprs = vec![
            vec![Tok::Id(start)],
            vec![Tok::Id(end)],
            vec![Tok::Num(code as i64)],
        ];
        self.emit(x.l, Item::Data { exprs, hi32: false }, 3);
        self.cur = cur;
        self.prev = prev;
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_binding(&mut self, x: &Dir) {
        for n in names(x.args) {
            let e = self.info.entry(n).or_default();
            match x.d {
                ".weak" => e.weak = true,
                ".local" => e.global = false,
                ".extern" => {}
                _ => e.global = true,
            }
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_type(&mut self, x: &Dir) {
        let p = split_commas(x.args);
        let (Some(n), Some(k)) = (ident(&p, 0), p.get(1)) else {
            return self.err(x.l, ".type sym, @function|@object");
        };
        match symbol_kind(k) {
            Ok(kind) => self.info.entry(n.to_string()).or_default().kind = Some(kind),
            Err(e) => self.err(x.l, e),
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_size(&mut self, x: &Dir) {
        let p = split_commas(x.args);
        let (Some(n), Some(e)) = (ident(&p, 0), p.get(1)) else {
            return self.err(x.l, ".size sym, expr");
        };
        if self.cur.is_some_and(|c| self.is_visa(c)) {
            self.size_visa(n, e);
        } else {
            self.size_now((n, e), x.l);
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// VISA offsets move during relaxation: `.` becomes a hidden label here.
    fn size_visa(&mut self, n: &str, e: &[Tok]) {
        let c = self.cur.unwrap();
        let here = format!(".L.here.{}", self.label_items.len());
        let off = self.secs[c].sec.size;
        self.defs.insert(here.clone(), Def::Label { sec: c, off });
        self.label_items
            .insert(here.clone(), (c, self.secs[c].items.len()));
        let e: Vec<Tok> = e
            .iter()
            .map(|t| {
                if t.is_kw(".") || t.is_kw("$") {
                    Tok::Id(here.clone())
                } else {
                    t.clone()
                }
            })
            .collect();
        self.info.entry(n.to_string()).or_default().size = Some(e);
    }

    // TRLC-LINKS: REQ-TC-012
    /// Evaluate now so `.` means this location.
    fn size_now(&mut self, (n, e): (&str, &[Tok]), l: &super::Loc) {
        let here = self.cur.map(|c| (c, self.secs[c].sec.size));
        let size = match eval(e, &self.ev(here), false) {
            Ok(Val::Abs(v)) => vec![Tok::Num(v)],
            Ok(_) => return self.err(l, ".size must be constant"),
            Err(_) => e.to_vec(),
        };
        self.info.entry(n.to_string()).or_default().size = Some(size);
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-012
    fn dir_equ(&mut self, x: &Dir) {
        let p = split_commas(x.args);
        let (Some(n), Some(e)) = (ident(&p, 0), p.get(1)) else {
            return self.err(x.l, format!("{} NAME, expr", x.d));
        };
        if p[0].len() != 1 {
            return self.err(x.l, format!("{} NAME, expr", x.d));
        }
        // `.set` may redefine; resolve `.` now
        let here = self.cur.map(|c| (c, self.secs[c].sec.size));
        let v = match eval(e, &self.ev(here), false) {
            Ok(Val::Abs(v)) => vec![Tok::Num(v)],
            _ => e.clone(),
        };
        if x.d == ".equ" && self.defs.contains_key(n) {
            return self.err(x.l, format!("symbol {n} defined twice"));
        }
        self.define(n, Def::Equ(v, x.l.clone()), x.l);
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_data(&mut self, x: &Dir) {
        let Some(sec) = self.cur_sec(x.l) else { return };
        let w = self.secs[sec].sec.width;
        if let Some(m) = data_width_error(x.d, w) {
            return self.err(x.l, m);
        }
        let exprs: Vec<Vec<Tok>> = split_commas(x.args);
        if exprs.iter().any(|e| e.is_empty()) {
            return self.err(x.l, format!("{}: empty operand", x.d));
        }
        let n = exprs.len() as u32;
        let hi32 = is_hi32(x.d, w);
        self.emit(x.l, Item::Data { exprs, hi32 }, n);
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_float(&mut self, x: &Dir) {
        let Some(sec) = self.cur_sec(x.l) else { return };
        let w = self.secs[sec].sec.width;
        if !matches!(w, Width::W32 | Width::W40 | Width::W48) {
            return self.err(x.l, format!(".float in a {} section", w.name()));
        }
        let body = x.s.trim_start()[x.d.len()..].to_string();
        let vals: Vec<String> = body
            .split(',')
            .map(|v| v.trim().to_string())
            .filter(|v| !v.is_empty())
            .collect();
        let n = vals.len() as u32;
        self.emit(x.l, Item::Float(vals), n);
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_string(&mut self, x: &Dir) {
        match string_words(x.d, x.args) {
            Ok(words) => {
                let n = words.len() as u32;
                self.emit(x.l, Item::Raw(words), n);
            }
            Err(e) => self.err(x.l, e),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_space(&mut self, x: &Dir) {
        let p = split_commas(x.args);
        let Some(nt) = p.first() else {
            return self.err(x.l, format!("{} count", x.d));
        };
        let here = self.cur.map(|c| (c, self.secs[c].sec.size));
        let n = match self.const_expr(nt, here) {
            Ok(n) if (0..=0x0100_0000).contains(&n) => n as u32,
            Ok(n) => return self.err(x.l, format!("{} count {n} out of range", x.d)),
            Err(e) => return self.err(x.l, e),
        };
        let val = p.get(1).cloned().unwrap_or(vec![Tok::Num(0)]);
        self.emit(x.l, Item::Fill { n, val }, n);
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_align(&mut self, x: &Dir) {
        let a = match self.const_expr(x.args, None) {
            Ok(n) => alignment(x.d, n),
            Err(e) => return self.err(x.l, e),
        };
        if a <= 0 || a & (a - 1) != 0 {
            return self.err(x.l, ".align needs a power of two (in words)");
        }
        let Some(sec) = self.cur_sec(x.l) else { return };
        let a = a as u32;
        let s = &mut self.secs[sec].sec;
        s.align = s.align.max(a);
        let pad = (a - s.size % a) % a;
        if self.is_visa(sec) {
            return self.emit(x.l, Item::Align(a), pad);
        }
        if pad > 0 {
            let val = vec![Tok::Num(0)];
            self.emit(x.l, Item::Fill { n: pad, val }, pad);
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_file(&mut self, x: &Dir) {
        match x.args {
            [Tok::Num(n), Tok::Str(f)] if *n >= 0 => {
                self.files.insert(*n as u32, f.clone());
            }
            [Tok::Str(_)] => {} // the primary source name: no line table entry
            _ => self.err(x.l, ".file N \"name\" expected"),
        }
    }

    // TRLC-LINKS: REQ-TC-012
    fn dir_loc(&mut self, x: &Dir) {
        let nums: Vec<i64> = x
            .args
            .iter()
            .map_while(|t| if let Tok::Num(n) = t { Some(*n) } else { None })
            .collect();
        let [f, line, rest @ ..] = nums.as_slice() else {
            return self.err(x.l, ".loc FILE LINE [COLUMN] expected");
        };
        if *f <= 0 || *line < 0 {
            return self.err(x.l, ".loc FILE LINE [COLUMN] expected");
        }
        if !self.files.contains_key(&(*f as u32)) {
            return self.err(x.l, format!(".loc: file {f} not declared by .file"));
        }
        let col = rest.first().copied().unwrap_or(0).max(0) as u32;
        self.cur_loc = Some((*f as u32, *line as u32, col));
    }

    // TRLC-LINKS: REQ-TC-010
    fn dir_ignored(&mut self, _: &Dir) {}
    // TRLC-LINKS: REQ-TC-163
    /// `.strict_loop_tails`: the file is compiler output; the SHARC+ loop-tail warnings
    /// (crate::loops P3, P4) are errors in every code section.
    fn dir_strict_loop_tails(&mut self, x: &Dir) {
        if !x.args.is_empty() {
            return self.err(x.l, ".strict_loop_tails takes no operands");
        }
        self.strict_tails = true;
    }

    // TRLC-LINKS: REQ-TC-1465
    /// `.double_size N` / `.long_double_size N` (N = 32, 40 or 64): the object's interface
    /// depends on that format of C `double` / `long double` (`e_flags`, sharc_obj
    /// `EF_SHARC_DOUBLE_SHIFT`); the linker refuses to link it with another format.
    fn dir_float_size(&mut self, x: &Dir) {
        let shift = if x.d == ".double_size" {
            sharc_obj::EF_SHARC_DOUBLE_SHIFT
        } else {
            sharc_obj::EF_SHARC_LONG_DOUBLE_SHIFT
        };
        let code = match x.args {
            [Tok::Num(n)] => sharc_obj::float_abi_code(*n as u32),
            _ => 0,
        };
        if code == 0 {
            return self.err(x.l, format!("{} 32, 40 or 64 expected", x.d));
        }
        let old = self.float_abi >> shift & 3;
        if old != 0 && old != code {
            return self.err(x.l, format!("{} contradicts an earlier one", x.d));
        }
        self.float_abi |= code << shift;
    }
}
