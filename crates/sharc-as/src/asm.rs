// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! Statements, directives, the two passes and object emission.
//!
//! Pass 1 splits the preprocessed source into statements, expands `.macro`/`.rept`, assigns
//! every label its section offset (every ISA instruction is one 48-bit word, data directives
//! have a size known from their operand count), and records `.equ` definitions. Pass 2 encodes
//! instructions and data with all labels known; operands that remain symbolic become
//! relocations. Any error suppresses the object (REQ-TC-011).

mod directive;
mod layout;
mod pass2;

use crate::expr::{eval, Env, Val};
use crate::lex::{split_commas, tokenize, Tok};
use crate::pp::Line;
use sharc_obj::*;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

#[derive(Clone, Debug)]
struct Loc {
    file: Rc<str>,
    line: usize,
}

/// `.macro` definitions: name -> (parameters, body statements).
type Macros = HashMap<String, MacroDef>;

/// A macro: its parameters and body statements.
type MacroDef = (Vec<String>, Vec<(Loc, String)>);

#[derive(Clone, Debug)]
enum Item {
    /// Instruction and its `.loc` source position (file number, line, column).
    Insn(Vec<Tok>, Option<(u32, u32, u32)>),
    /// Data words of the section width; `hi32` = 32-bit value in bits 47..16 of a 48-bit word.
    Data {
        exprs: Vec<Vec<Tok>>,
        hi32: bool,
    },
    Float(Vec<String>),
    Raw(Vec<u64>),
    Fill {
        n: u32,
        val: Vec<Tok>,
    },
    /// Alignment padding in a VISA section (its size follows instruction relaxation).
    Align(u32),
}

/// An item in its section.
struct Put {
    l: Loc,
    off: u32,
    /// The definitions made before it ([`Assembler::clock`]).
    at: u32,
    item: Item,
}

struct Sec {
    sec: Section,
    items: Vec<Put>,
}

/// One `.equ` or `.set` of a name.
#[derive(Clone)]
struct EquDef {
    toks: Vec<Tok>,
    l: Loc,
    /// Its number among all definitions, from 1 ([`Assembler::clock`]).
    at: u32,
}

#[derive(Clone)]
enum Def {
    Label {
        sec: usize,
        off: u32,
    },
    /// The definitions in source order: one, or more by `.set`.
    Equ(Vec<EquDef>),
}

#[derive(Default)]
struct SymInfo {
    global: bool,
    weak: bool,
    kind: Option<SymKind>,
    /// `.size`: the expression and where it stands.
    size: Option<EquDef>,
}

pub struct Assembler {
    secs: Vec<Sec>,
    cur: Option<usize>,
    prev: Option<usize>,
    defs: HashMap<String, Def>,
    info: HashMap<String, SymInfo>,
    pub errors: Vec<String>,
    pub warnings: Vec<String>,
    /// `-g`: line info for the assembly source itself where no `.loc` is given.
    pub debug: bool,
    /// `.file N "name"`.
    files: std::collections::BTreeMap<u32, String>,
    /// Current `.loc`.
    cur_loc: Option<(u32, u32, u32)>,
    /// VISA sections: only 48-bit forms (`--visa-long`).
    pub visa_long: bool,
    /// Labels of VISA sections: (section, index of the next item) for relaxation.
    label_items: HashMap<String, (usize, usize)>,
    /// VISA items (section, item index) that must use 48-bit forms: the last four instructions
    /// of hardware loops (PGR 4-54; eleven on SHARC+, PRM 4-42).
    long_items: HashSet<(usize, usize)>,
    /// Check the hardware-loop restrictions ([`crate::loops`]); on by default.
    pub loop_check: bool,
    pub strict_dag: bool,
    /// Target processor (`-mcpu=`).
    pub cpu: sharc_isa::target::Cpu,
    /// SHARC+: do not mark counter loops F1-active (`--no-f1-loops`; crate::loops rule F).
    pub no_f1_loops: bool,
    /// The source is compiler output (`.strict_loop_tails`): the SHARC+ loop-tail warnings
    /// (crate::loops P3, P4) are errors.
    pub strict_tails: bool,
    /// The floating formats of the interface (`.double_size`, `.long_double_size`), as
    /// `e_flags` bits (sharc_obj::float_abi_flags).
    pub float_abi: u32,
    /// Open `.abi_exempt` ranges: (where, rule code, start label, section).
    abi_open: Vec<(Loc, u32, String, usize)>,
    abi_count: usize,
    /// What `.macro`/`.rept` expansion has produced so far (REQ-TC-920).
    expanded: Expanded,
    /// The `.equ` whose evaluation exceeded [`EQU_MAX_EVALS`] (REQ-TC-920); from then on no
    /// `.equ` is evaluated.
    equ_over: RefCell<Option<Loc>>,
    equ_reported: bool,
    /// The number of `.equ` and `.set` so far. An expression sees the definitions before it, so
    /// that a later `.set` does not change it.
    clock: u32,
    /// Values pass 1 had to use while the instructions before them had no final size: the
    /// expression, its text and the value ([`Assembler::check_early`]).
    early: Vec<(EquDef, String, i64)>,
}

/// The statements and bytes of statement text that `.macro` calls and `.rept` repetitions
/// may produce in one assembly, all expansions together (REQ-TC-920). Nesting multiplies
/// (a macro calling itself twice doubles with every level, nested `.rept` counts multiply), so
/// without a bound a few lines of source take unbounded time; the statement bound is about
/// the number of words of on-chip memory, more than a program that fits can need.
const EXPAND_MAX_STMTS: usize = 1 << 18;
const EXPAND_MAX_BYTES: usize = 16 << 20;
/// The longest statement an expansion may produce (macro arguments can double it per level).
const EXPAND_MAX_STMT_BYTES: usize = 64 << 10;

/// The running total of expansion against [`EXPAND_MAX_STMTS`] and [`EXPAND_MAX_BYTES`].
#[derive(Default)]
struct Expanded {
    stmts: usize,
    bytes: usize,
    /// The bound was reached (reported once; nothing more is expanded).
    over: bool,
}

struct Ev<'a> {
    a: &'a Assembler,
    here: Option<(usize, u32)>,
    /// The definitions the expression sees ([`Assembler::clock`]).
    at: Cell<u32>,
    /// The expression used a label that VISA relaxation may move.
    moves: Cell<bool>,
    /// The definitions being evaluated: name and index.
    busy: RefCell<HashSet<(String, usize)>>,
    /// `.equ` values found without meeting a recursive definition (REQ-TC-920): the same
    /// for every later lookup at `here`, so a symbol used many times is evaluated once.
    memo: RefCell<HashMap<(String, usize), Option<Val>>>,
    /// Lookups that met a symbol being evaluated (a recursive definition).
    cycles: Cell<usize>,
    /// `.equ` evaluations so far, against [`EQU_MAX_EVALS`].
    evals: Cell<usize>,
}

/// The `.equ` evaluations one expression may take (REQ-TC-920). Values are memoised, so this
/// bounds only expressions over recursive definitions, whose evaluation is otherwise
/// exponential in their number.
const EQU_MAX_EVALS: usize = 1 << 16;

impl Ev<'_> {
    // TRLC-LINKS: REQ-TC-010
    /// The value of `name` from its `.equ` definitions `defs`: the last one before the
    /// expression; a use before the first sees the last.
    fn equ(&self, name: &str, defs: &[EquDef]) -> Option<Val> {
        let before = defs.partition_point(|d| d.at <= self.at.get());
        let n = if before > 0 { before } else { defs.len() } - 1;
        let key = (name.to_string(), n);
        if let Some(v) = self.memo.borrow().get(&key) {
            return v.clone();
        }
        if self.a.equ_over.borrow().is_some() {
            return None;
        }
        if !self.busy.borrow_mut().insert(key.clone()) {
            self.cycles.set(self.cycles.get() + 1);
            return None; // recursive definition
        }
        let cycles = self.cycles.get();
        let v = self.evaluated(&defs[n]);
        self.busy.borrow_mut().remove(&key);
        let over = self.a.equ_over.borrow().is_some();
        if !over && self.cycles.get() == cycles {
            self.memo.borrow_mut().insert(key, v.clone());
        }
        v
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-920
    /// The value of the definition `d`, unless the expression has used up its evaluations.
    fn evaluated(&self, d: &EquDef) -> Option<Val> {
        self.evals.set(self.evals.get() + 1);
        if self.evals.get() > EQU_MAX_EVALS {
            *self.a.equ_over.borrow_mut() = Some(d.l.clone());
            return None;
        }
        let at = self.at.replace(d.at - 1);
        let v = eval(&d.toks, self, true).ok();
        self.at.set(at);
        v
    }
}

impl Env for Ev<'_> {
    // TRLC-LINKS: REQ-TC-010
    fn lookup(&self, name: &str) -> Option<Val> {
        match self.a.defs.get(name)? {
            Def::Label { sec, off } => {
                if self.a.is_visa(*sec) && !self.a.visa_long {
                    self.moves.set(true);
                }
                Some(Val::Sec {
                    sec: *sec,
                    off: *off as i64,
                })
            }
            Def::Equ(defs) => self.equ(name, defs),
        }
    }
    // TRLC-LINKS: REQ-TC-010
    fn here(&self) -> Option<Val> {
        self.here.map(|(sec, off)| Val::Sec {
            sec,
            off: off as i64,
        })
    }
}

/// What a section directive names: the section and its ADI-style qualifier, flags and view.
struct SecSpec<'a> {
    name: &'a str,
    qual: Option<&'a str>,
    flags: Option<&'a str>,
    view: Option<&'a str>,
}

impl<'a> SecSpec<'a> {
    // TRLC-LINKS: REQ-TC-012
    fn named(name: &'a str) -> SecSpec<'a> {
        SecSpec {
            name,
            qual: None,
            flags: None,
            view: None,
        }
    }
}

type SecKind = (Width, SecFlags);

/// Section attributes: width and (exec, write, pm, nobits).
type Attrs = (Width, [bool; 4]);

// TRLC-LINKS: REQ-TC-012
/// Allocated section attributes: width and (exec, write, pm, nobits).
fn alloc_kind((w, [exec, write, pm, nobits]): Attrs) -> SecKind {
    (
        w,
        SecFlags {
            alloc: true,
            exec,
            write,
            pm,
            nobits,
        },
    )
}

const CODE: Attrs = (Width::W48, [true, false, true, false]);
const DATA: Attrs = (Width::W32, [false, true, false, false]);

/// Section attributes by name prefix (anything else is data).
const BY_NAME: [(&[&str], Attrs); 4] = [
    (&[".text", ".exttext", ".ivt", ".init"], CODE),
    (&[".pmdata"], (Width::W32, [false, true, true, false])),
    (
        &[".bss", ".extbss", ".sbss"],
        (Width::W32, [false, true, false, true]),
    ),
    (&[".rodata"], (Width::W32, [false, false, false, false])),
];

/// Section views: names, width and whether the view is program memory.
const VIEWS: [(&[&str], Width, bool); 10] = [
    (&["pm48", "code"], Width::W48, true),
    (&["visa"], Width::W16, true),
    (&["ep40"], Width::W40, false),
    (&["pm40"], Width::W40, true),
    (&["nw32", "dm32"], Width::W32, false),
    (&["pm32"], Width::W32, true),
    (&["sw16", "dm16"], Width::W16, false),
    (&["pm16"], Width::W16, true),
    (&["lw64", "dm64"], Width::W64, false),
    (&["pm64"], Width::W64, true),
];

// TRLC-LINKS: REQ-TC-012
fn kind_by_name(n: &str) -> SecKind {
    let k = BY_NAME
        .iter()
        .find(|(pfx, _)| pfx.iter().any(|p| n.starts_with(p)))
        .map_or(DATA, |e| e.1);
    alloc_kind(k)
}

// TRLC-LINKS: REQ-TC-012
/// The attributes `.section NAME` gives a section without qualifier, flags or view: code for
/// `.text*`, `.exttext*`, `.ivt*`, `.init*`, NOBITS for `.bss*`, `.extbss*`, `.sbss*`, and so
/// on; data for any other name. A compiler adds flags when what it puts there differs.
pub fn section_flags_by_name(name: &str) -> SecFlags {
    kind_by_name(name).1
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-011
fn kind_by_qual(q: &str) -> Result<SecKind, String> {
    match q.to_ascii_lowercase().as_str() {
        "pm" => Ok(alloc_kind(CODE)),
        "dm" => Ok(alloc_kind(DATA)),
        q => Err(format!("unknown section qualifier /{q}")),
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-011
/// A flags string; one without 'a' declares a non-allocated section (tool data such as
/// `.wcet.loops`, kept in the executable but not loaded).
fn apply_flags(k: &mut SecKind, f: &str) -> Result<(), String> {
    k.1.alloc = f.contains('a');
    k.1.exec = f.contains('x');
    k.1.write = f.contains('w');
    k.1.nobits = f.contains('b');
    match f.chars().find(|c| !"awxb".contains(*c)) {
        Some(c) => Err(format!("unknown section flag '{c}'")),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-011
/// A view sets the width and the memory; without flags it also decides `exec`.
fn apply_view(k: &mut SecKind, v: &str, flags: bool) -> Result<(), String> {
    let lv = v.to_ascii_lowercase();
    let Some(&(_, w, pm)) = VIEWS.iter().find(|e| e.0.contains(&lv.as_str())) else {
        return Err(format!("unknown section view '{lv}'"));
    };
    k.0 = w;
    k.1.pm = pm;
    if !flags {
        k.1.exec = w == Width::W48 || v.eq_ignore_ascii_case("visa");
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-012, REQ-TC-011
/// Section kind from name, ADI-style qualifier, flags and view (see `docs/assembler.md`).
fn section_kind(spec: &SecSpec) -> Result<SecKind, String> {
    let mut k = kind_by_name(spec.name);
    if let Some(q) = spec.qual {
        k = kind_by_qual(q)?;
    }
    if let Some(f) = spec.flags {
        apply_flags(&mut k, f)?;
    }
    if let Some(v) = spec.view {
        apply_view(&mut k, v, spec.flags.is_some())?;
    }
    if k.1.exec && !matches!(k.0, Width::W48 | Width::W16) {
        return Err("executable sections must be pm48 (ISA) or visa (short-word code)".into());
    }
    Ok(k)
}

// TRLC-LINKS: REQ-TC-010
fn tok_text(t: &[Tok]) -> String {
    t.iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

// TRLC-LINKS: REQ-TC-010
/// The value of `t`, which must be a constant.
fn constant(t: &[Tok], ev: &Ev) -> Result<i64, String> {
    match eval(t, ev, false)? {
        Val::Abs(v) => Ok(v),
        _ => Err(format!("'{}' must be a constant", tok_text(t))),
    }
}

/// One statement: where it is, its text and its tokens.
struct Stmt {
    l: Loc,
    s: String,
    toks: Vec<Tok>,
}

/// The statements of one level (the source, a macro body or a `.rept` body) and the next one.
struct Stmts {
    v: Vec<(Loc, String)>,
    k: usize,
}

impl Stmts {
    // TRLC-LINKS: REQ-TC-010
    fn next(&mut self) -> Option<(Loc, String)> {
        let st = self.v.get(self.k).cloned();
        self.k += 1;
        st
    }

    // TRLC-LINKS: REQ-TC-010
    /// The statements up to the `close` of an `open` block (nested blocks included), which is
    /// consumed.
    fn block(&mut self, open: &str, close: &str) -> Vec<(Loc, String)> {
        let mut body = Vec::new();
        let mut nest = 0;
        while self.k < self.v.len() {
            let t = self.v[self.k].1.trim().to_ascii_lowercase();
            self.k += 1;
            if t.starts_with(open) {
                nest += 1;
            }
            let closing = t.starts_with(close);
            if closing && nest == 0 {
                break;
            }
            if closing {
                nest -= 1;
            }
            body.push(self.v[self.k - 1].clone());
        }
        body
    }
}

/// Pass 1's statement splitter: statements end at ';' (outside strings); directives, labels
/// and macro calls also end at the end of a line, instructions continue on the next one.
#[derive(Default)]
struct Splitter {
    stmts: Vec<(Loc, String)>,
    pending: Option<(Loc, String)>,
    macro_names: HashSet<String>,
}

impl Splitter {
    // TRLC-LINKS: REQ-TC-010
    fn line(&mut self, ln: &Line) {
        self.note_macro(ln.text.trim_start());
        let loc = Loc {
            file: ln.file.clone(),
            line: ln.line,
        };
        let rest = self.split_semicolons(&ln.text, &loc);
        let rest = rest.trim();
        if rest.is_empty() {
            return;
        }
        if let Some((_, p)) = self.pending.as_mut() {
            p.push(' ');
            p.push_str(rest);
            return;
        }
        self.unterminated(rest, loc);
    }

    // TRLC-LINKS: REQ-TC-010
    /// Remember the name of a `.macro` (its calls end at the end of a line).
    fn note_macro(&mut self, tl: &str) {
        if !tl.to_ascii_lowercase().starts_with(".macro") {
            return;
        }
        let name = tl[6..]
            .split(|c: char| c.is_whitespace() || c == ',')
            .find(|x| !x.is_empty());
        if let Some(n) = name {
            self.macro_names.insert(n.to_string());
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// Ends the statements of `text` at its semicolons; returns the text after the last one.
    fn split_semicolons(&mut self, text: &str, loc: &Loc) -> String {
        let mut cur = String::new();
        let mut in_str = false;
        for ch in text.chars() {
            if ch == '"' {
                in_str = !in_str;
            }
            if ch == ';' && !in_str {
                self.end_stmt(std::mem::take(&mut cur), loc);
                continue;
            }
            cur.push(ch);
        }
        cur
    }

    // TRLC-LINKS: REQ-TC-010
    fn end_stmt(&mut self, t: String, loc: &Loc) {
        match self.pending.take() {
            Some((pl, mut p)) => {
                p.push(' ');
                p.push_str(&t);
                self.stmts.push((pl, p));
            }
            None => self.stmts.push((loc.clone(), t)),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// A line without ';': directives and labels end here; instructions continue.
    fn unterminated(&mut self, rest: &str, loc: Loc) {
        let (label_part, body) = split_label(rest);
        let body_t = body.trim();
        let first_word = body_t
            .split(|c: char| !crate::lex::is_ident_char(c))
            .next()
            .unwrap_or("");
        if body_t.is_empty() || body_t.starts_with('.') || self.macro_names.contains(first_word) {
            self.stmts.push((loc, rest.to_string()));
            return;
        }
        if let Some(lp) = label_part {
            self.stmts.push((loc.clone(), format!("{lp}:")));
        }
        self.pending = Some((loc, body_t.to_string()));
    }
}

// TRLC-LINKS: REQ-TC-010
/// A macro body line with the parameters `pnames` (`\name`) replaced by `args`: at each `\` the
/// longest parameter name that stands there (`\x1` is `x1` where there is one, else `x` and a
/// `1`). The text of an argument is not searched again.
fn expand_macro_line(t: &str, pnames: &[String], args: &[String]) -> String {
    let mut out = String::new();
    let mut rest = t;
    while let Some(k) = rest.find('\\') {
        out.push_str(&rest[..k]);
        rest = &rest[k + 1..];
        let named = pnames
            .iter()
            .zip(args)
            .filter(|(p, _)| rest.starts_with(p.as_str()));
        match named.max_by_key(|(p, _)| p.len()) {
            Some((p, v)) => {
                out.push_str(v);
                rest = &rest[p.len()..];
            }
            None => out.push('\\'),
        }
    }
    out.push_str(rest);
    out
}

impl Default for Assembler {
    // TRLC-LINKS: REQ-TC-010
    fn default() -> Self {
        Self::new()
    }
}

impl Assembler {
    // TRLC-LINKS: REQ-TC-010
    pub fn new() -> Assembler {
        Assembler {
            secs: Vec::new(),
            cur: None,
            prev: None,
            defs: HashMap::new(),
            info: HashMap::new(),
            errors: Vec::new(),
            warnings: Vec::new(),
            debug: false,
            files: std::collections::BTreeMap::new(),
            cur_loc: None,
            visa_long: false,
            label_items: HashMap::new(),
            abi_open: Vec::new(),
            abi_count: 0,
            expanded: Expanded::default(),
            equ_over: RefCell::new(None),
            equ_reported: false,
            clock: 0,
            early: Vec::new(),
            long_items: HashSet::new(),
            loop_check: true,
            strict_dag: false,
            cpu: sharc_isa::target::Cpu::default(),
            no_f1_loops: false,
            strict_tails: false,
            float_abi: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-011
    fn err(&mut self, l: &Loc, m: impl std::fmt::Display) {
        self.errors
            .push(format!("{}:{}: error: {m}", l.file, l.line));
    }

    // TRLC-LINKS: REQ-TC-010
    /// The expression environment at `here` (section, offset), after all definitions so far.
    fn ev(&self, here: Option<(usize, u32)>) -> Ev<'_> {
        self.ev_at(here, self.clock)
    }

    // TRLC-LINKS: REQ-TC-010
    /// The expression environment at `here` after the first `at` definitions.
    fn ev_at(&self, here: Option<(usize, u32)>, at: u32) -> Ev<'_> {
        Ev {
            a: self,
            here,
            at: Cell::new(at),
            moves: Cell::new(false),
            busy: RefCell::new(HashSet::new()),
            memo: RefCell::new(HashMap::new()),
            cycles: Cell::new(0),
            evals: Cell::new(0),
        }
    }

    // TRLC-LINKS: REQ-TC-920
    /// The error of an `.equ` evaluation that exceeded [`EQU_MAX_EVALS`], once.
    pub(crate) fn equ_limit_error(&mut self) {
        if self.equ_reported {
            return;
        }
        if let Some(l) = self.equ_over.get_mut().clone() {
            self.equ_reported = true;
            self.err(
                &l,
                format!(
                    "evaluating .equ takes more than {EQU_MAX_EVALS} steps (recursive definitions)"
                ),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-012
    /// Make section `name` current; `kind`: its attributes and whether they were written.
    fn switch(&mut self, name: &str, (kind, explicit): (Result<SecKind, String>, bool), l: &Loc) {
        let k = match kind {
            Ok(k) => k,
            Err(e) => return self.err(l, e),
        };
        let idx = match self.secs.iter().position(|s| s.sec.name == name) {
            Some(i) => {
                let s = &self.secs[i].sec;
                if explicit && (s.width, s.flags) != k {
                    self.err(
                        l,
                        format!("section {name} redeclared with different attributes"),
                    );
                }
                i
            }
            None => {
                self.secs.push(Sec {
                    sec: Section::new(name, k.0, k.1),
                    items: Vec::new(),
                });
                self.secs.len() - 1
            }
        };
        self.prev = self.cur;
        self.cur = Some(idx);
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn cur_sec(&mut self, l: &Loc) -> Option<usize> {
        if self.cur.is_none() {
            self.err(l, "statement outside a section (use .section)");
        }
        self.cur
    }

    // TRLC-LINKS: REQ-TC-010
    fn emit(&mut self, l: &Loc, item: Item, words: u32) {
        let Some(s) = self.cur_sec(l) else { return };
        let off = self.secs[s].sec.size;
        self.secs[s].sec.size += words;
        self.secs[s].items.push(Put {
            l: l.clone(),
            off,
            at: self.clock,
            item,
        });
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn define(&mut self, name: &str, d: Def, l: &Loc) {
        if self.defs.contains_key(name) && matches!(d, Def::Label { .. }) {
            return self.err(l, format!("symbol {name} defined twice"));
        }
        if let Some(Def::Label { .. }) = self.defs.get(name) {
            return self.err(l, format!("symbol {name} is a label"));
        }
        self.defs.insert(name.to_string(), d);
    }

    // TRLC-LINKS: REQ-TC-010
    /// A definition of `name` by `.equ` or `.set`, after those it has.
    fn define_equ(&mut self, name: &str, toks: Vec<Tok>, l: &Loc) {
        self.clock += 1;
        let d = EquDef {
            toks,
            l: l.clone(),
            at: self.clock,
        };
        match self.defs.get_mut(name) {
            Some(Def::Equ(defs)) => defs.push(d),
            _ => self.define(name, Def::Equ(vec![d]), l),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// Label `name` at the current end of section `sec` (also for VISA relaxation).
    fn label_here(&mut self, name: &str, sec: usize, l: &Loc) {
        let off = self.secs[sec].sec.size;
        self.define(name, Def::Label { sec, off }, l);
        let n = self.secs[sec].items.len();
        self.label_items.insert(name.to_string(), (sec, n));
    }

    // TRLC-LINKS: REQ-TC-010
    fn const_expr(&self, t: &[Tok], here: Option<(usize, u32)>) -> Result<i64, String> {
        constant(t, &self.ev(here))
    }

    // TRLC-LINKS: REQ-TC-010
    /// The constant `t` of a directive that pass 1 needs now (a count or an alignment).
    fn const_now(&mut self, t: &[Tok], l: &Loc) -> Result<i64, String> {
        let toks = self.fix_here(t, l)?;
        let ev = self.ev(None);
        let v = constant(&toks, &ev)?;
        if ev.moves.get() {
            let d = EquDef {
                toks,
                l: l.clone(),
                at: self.clock,
            };
            self.early.push((d, tok_text(t), v));
        }
        Ok(v)
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    /// After VISA relaxation: a count that pass 1 used and that has another value now is an
    /// error.
    fn check_early(&mut self) {
        for (d, text, v) in std::mem::take(&mut self.early) {
            let now = self.const_at(&d.toks, d.at);
            if now != Ok(v) {
                let now = now.map_or_else(|e| e, |n| n.to_string());
                self.err(
                    &d.l,
                    format!(
                        "'{text}' depends on the size of VISA instructions, which is not known \
                         here ({v} with 48-bit instructions, {now} as assembled)"
                    ),
                );
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// The constant `t` after the first `at` definitions.
    fn const_at(&self, t: &[Tok], at: u32) -> Result<i64, String> {
        constant(t, &self.ev_at(None, at))
    }

    // ENGMODEL-LINKS: STATE-AS-PASS1
    // TRLC-LINKS: REQ-TC-010
    /// Pass 1 over preprocessed lines.
    pub fn pass1(&mut self, lines: &[Line]) {
        let mut sp = Splitter::default();
        for ln in lines {
            sp.line(ln);
        }
        if let Some((l, p)) = sp.pending {
            self.err(&l, format!("missing ';' after '{}'", p.trim()));
        }
        let mut macros: Macros = HashMap::new();
        self.run_stmts(sp.stmts, &mut macros, 0);
        for (l, ..) in std::mem::take(&mut self.abi_open) {
            self.err(&l, ".abi_exempt without .abi_exempt_end");
        }
        self.equ_limit_error();
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011, REQ-TC-920
    fn too_deep(&mut self, stmts: &[(Loc, String)], depth: usize) -> bool {
        if depth <= 32 {
            return false;
        }
        if !self.expanded.over {
            if let Some((l, _)) = stmts.first() {
                self.err(l, "macro expansion too deep");
            }
        }
        // REQ-TC-920: nothing more is expanded, so a recursive macro is reported once.
        self.expanded.over = true;
        true
    }

    // TRLC-LINKS: REQ-TC-920
    /// Counts the statements of one expansion (a macro call or one `.rept` repetition; an
    /// empty one counts as one) against the bound; false once it is exceeded, reported once.
    fn charge(&mut self, at: &Loc, stmts: &[(Loc, String)]) -> bool {
        let e = &mut self.expanded;
        if e.over {
            return false;
        }
        e.stmts = e.stmts.saturating_add(stmts.len().max(1));
        e.bytes = e
            .bytes
            .saturating_add(stmts.iter().map(|(_, s)| s.len()).sum());
        let long = stmts.iter().any(|(_, s)| s.len() > EXPAND_MAX_STMT_BYTES);
        if e.stmts <= EXPAND_MAX_STMTS && e.bytes <= EXPAND_MAX_BYTES && !long {
            return true;
        }
        e.over = true;
        self.err(
            at,
            format!(
                "macro and .rept expansion too large (over {EXPAND_MAX_STMTS} statements, {} MiB, \
                 or {} KiB in one statement)",
                EXPAND_MAX_BYTES >> 20,
                EXPAND_MAX_STMT_BYTES >> 10
            ),
        );
        false
    }

    // TRLC-LINKS: REQ-TC-010
    fn run_stmts(&mut self, stmts: Vec<(Loc, String)>, macros: &mut Macros, depth: usize) {
        if self.too_deep(&stmts, depth) {
            return;
        }
        let mut cur = Stmts { v: stmts, k: 0 };
        while let Some((l, s)) = cur.next() {
            let Some(s) = self.labels(&l, s.trim()) else {
                return;
            };
            if s.is_empty() {
                continue;
            }
            match tokenize(&s) {
                Ok(toks) => self.statement(&mut cur, Stmt { l, s, toks }, (macros, depth)),
                Err(e) => self.err(&l, e),
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// The leading labels (possibly several) of `s` defined; the rest of the statement, or
    /// None outside a section.
    fn labels(&mut self, l: &Loc, s: &str) -> Option<String> {
        let mut s = s.to_string();
        loop {
            let (lab, body) = split_label(&s);
            let Some(lab) = lab else { break };
            let lab = lab.to_string();
            let body = body.to_string();
            let sec = self.cur_sec(l)?;
            self.label_here(&lab, sec, l);
            s = body.trim().to_string();
        }
        Some(s)
    }

    // TRLC-LINKS: REQ-TC-010
    fn statement(&mut self, cur: &mut Stmts, st: Stmt, (macros, depth): (&mut Macros, usize)) {
        let first = st.toks[0].id().unwrap_or("").to_string();
        let fl = first.to_ascii_lowercase();
        if fl == ".macro" {
            return self.macro_def(cur, &st, macros);
        }
        if fl == ".rept" {
            return self.rept(cur, &st, (macros, depth));
        }
        if let Some(m) = macros.get(&first).cloned() {
            return self.macro_call(&st, (&first, m), (macros, depth));
        }
        if fl.starts_with('.') {
            self.directive(&st, &fl);
        } else {
            self.instruction(&st.l, st.toks);
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `.macro name params` ... `.endm`.
    fn macro_def(&mut self, cur: &mut Stmts, st: &Stmt, macros: &mut Macros) {
        let Some(name) = st.toks.get(1).and_then(|t| t.id()).map(str::to_string) else {
            return self.err(&st.l, ".macro needs a name");
        };
        let params: Vec<String> = split_commas(&st.toks[2..])
            .into_iter()
            .filter(|p| !p.is_empty())
            .map(|p| tok_text(&p))
            .collect();
        let body = cur.block(".macro", ".endm");
        macros.insert(name, (params, body));
    }

    // TRLC-LINKS: REQ-TC-010
    /// `.rept n` ... `.endr`.
    fn rept(&mut self, cur: &mut Stmts, st: &Stmt, (macros, depth): (&mut Macros, usize)) {
        let n = match self.const_now(&st.toks[1..], &st.l) {
            Ok(n) if (0..=100_000).contains(&n) => n,
            Ok(_) => {
                self.err(&st.l, ".rept count out of range");
                0
            }
            Err(e) => {
                self.err(&st.l, e);
                0
            }
        };
        let body = cur.block(".rept", ".endr");
        for _ in 0..n {
            if !self.charge(&st.l, &body) {
                return;
            }
            self.run_stmts(body.clone(), macros, depth + 1);
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// A call of macro `name`: its body with the arguments, at the line of the call.
    fn macro_call(
        &mut self,
        st: &Stmt,
        (name, (params, body)): (&str, MacroDef),
        (macros, depth): (&mut Macros, usize),
    ) {
        let args: Vec<String> = if st.toks.len() == 1 {
            Vec::new()
        } else {
            split_commas(&st.toks[1..])
                .into_iter()
                .map(|a| tok_text(&a))
                .collect()
        };
        if args.len() > params.len() {
            return self.err(
                &st.l,
                format!("macro {name} takes {} arguments", params.len()),
            );
        }
        if self.expanded.over {
            return;
        }
        let mut a = args;
        a.resize(params.len(), String::new());
        let exp: Vec<(Loc, String)> = body
            .iter()
            .map(|(bl, t)| {
                let l = Loc {
                    file: bl.file.clone(),
                    line: st.l.line,
                };
                (l, expand_macro_line(t, &params, &a))
            })
            .collect();
        if self.charge(&st.l, &exp) {
            self.run_stmts(exp, macros, depth + 1);
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn instruction(&mut self, l: &Loc, toks: Vec<Tok>) {
        match self.cur_sec(l) {
            Some(sec) if self.secs[sec].sec.flags.exec => {
                let src = self.cur_loc;
                // VISA: provisional 3 parcels until relaxation
                let n = if self.is_visa(sec) { 3 } else { 1 };
                self.emit(l, Item::Insn(toks, src), n)
            }
            Some(_) => self.err(l, "instruction in a non-code section"),
            None => {}
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn is_visa(&self, sec: usize) -> bool {
        self.secs[sec].sec.flags.exec && self.secs[sec].sec.width == Width::W16
    }
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-091
/// `F1:0` is a SHARC+ register pair (PRM 3-25), not a label `F1`: `name` a data register and
/// `r` (from its ':') a ':' and a digit.
fn reg_pair(name: &str, r: &str) -> bool {
    let digit = r[1.min(r.len())..]
        .trim_start()
        .starts_with(|c: char| c.is_ascii_digit());
    digit && sharc_isa::Ureg::parse(name).is_some_and(|u| u.is_dreg() || u.is_cdreg())
}

// TRLC-LINKS: REQ-TC-010
/// Split a leading `label:` (identifier followed by ':', not `::`).
fn split_label(s: &str) -> (Option<&str>, &str) {
    let t = s.trim_start();
    let end = t
        .find(|c: char| !crate::lex::is_ident_char(c))
        .unwrap_or(t.len());
    if end > 0 && crate::lex::is_ident_start(t.chars().next().unwrap()) {
        let rest = &t[end..];
        let r = rest.trim_start();
        if r.starts_with(':') && !r.starts_with("::") && !reg_pair(&t[..end], r) {
            return (Some(&t[..end]), &r[1..]);
        }
    }
    (None, s)
}

#[cfg(test)]
mod split_label_tests {
    use super::split_label;

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn multibyte_after_a_name_is_not_sliced() {
        // A multi-byte character right after a label-like name (or a register name) once
        // made the register-pair test slice inside the character and panic.
        for s in ["F1 é", "F1é", "lab €x", "R0 ü:0", "x\u{2028}"] {
            assert_eq!(split_label(s), (None, s), "{s:?}");
        }
        assert_eq!(split_label("lab: é"), (Some("lab"), " é"));
        assert_eq!(split_label("F1:0"), (None, "F1:0"));
    }
}
