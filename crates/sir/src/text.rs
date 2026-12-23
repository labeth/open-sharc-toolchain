// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Text form of the IR: printer and parser. The grammar (one item per line):
//!
//! ```text
//! global @tab: dm 4 = [1, 2, @x+1, 0] const export
//! global @buf: pm 16
//! global @big: dm 65536 section @.ext
//! global @lut: dm 4 section ".data.my-lut"
//! global @dly: dm 259 private ring 256 3
//! global @k: dm 8 private init_const
//! extern func @f(i32, ...) -> i32
//! extern data @g: dm
//! func @main(i32, ptr.dm) -> i32 export {
//! bb0(%0: i32, %1: ptr.dm):
//!   %2: i32 = add.sat %0, %0
//!   %3: i1 = cmp.lt %0, %2
//!   %4: acc = acc.mac.ssf.rnd %a, %x, %y
//!   store %1, %2
//!   cbr %3, bb1(%2), bb2()
//! ...
//! }
//! func @compute(ptr.dm noalias 300, i32) export ring %0 20 256 0 ronly %0 0 12 lanes %0 4 [276 280] {
//! bb3():
//!   cbr.p2 %9, bb4(), bb5()
//! ```
//!
//! Facts (crate::facts): `noalias N` after a pointer parameter; `private`, `ring LEN GUARD`,
//! `init_const` and `prec T` after a global; `init`, `ring OBJ OFF LEN GUARD`,
//! `ronly OBJ OFF WORDS`, `range OBJ OFF WORDS LO HI`, `lanes OBJ WIDTH [OFF ..]`, `prec T`
//! and `reserve %k OFF WORDS [pm AT WORDS]` after a function's other attributes (OBJ is `%k`, a
//! parameter, or `@g`); `cbr.pN` gives a
//! branch probability in thousandths.
//!
//! Opcode suffixes: a condition (`cmp.lt`), a multiplier format (`acc.mac.ssf`), a lane
//! (`vget.1`) or the size of an array (`bitcast.8`), then any of `.sat`, `.rnd`, `.sub`. Comments start with `;` and run to the
//! end of the line.

use crate::arith::MulFmt;
use crate::ir::*;
use std::fmt::{self, Write};

impl fmt::Display for Module {
    // TRLC-LINKS: REQ-TC-451
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for l in self.asm.iter().flat_map(|a| a.lines()) {
            writeln!(f, "asm {}", quoted(l))?;
        }
        for e in &self.externs {
            writeln!(f, "{}", extern_str(e))?;
        }
        for g in &self.globals {
            writeln!(f, "{}", global_str(g))?;
        }
        for func in &self.funcs {
            write!(f, "{}", func)?;
        }
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-451
/// An external declaration in the text form.
fn extern_str(e: &Extern) -> String {
    match e {
        Extern::Func(n, s) => format!("extern func @{}{}", n, sig_str(s)),
        Extern::Data(n, sp) => format!("extern data @{}: {}", n, sp.name()),
    }
}

// TRLC-LINKS: REQ-TC-451
/// A global definition in the text form (one line, without its newline).
fn global_str(g: &Global) -> String {
    let mut s = format!("global @{}: {} {}", g.name, g.space.name(), g.words);
    if let Some(init) = &g.init {
        let _ = write!(s, " = [{}]", init_str(init));
    }
    for (on, w) in [(g.readonly, " const"), (g.export, " export")] {
        if on {
            s.push_str(w);
        }
    }
    if g.align > 1 {
        let _ = write!(s, " align {}", g.align);
    }
    if g.wide {
        s.push_str(" wide");
    }
    if let Some(sec) = &g.section {
        let _ = write!(s, " section {}", section_name(sec));
    }
    s.push_str(&global_facts_str(&g.facts));
    s
}

// TRLC-LINKS: REQ-TC-451
/// The words of an initializer, separated by commas.
fn init_str(init: &[InitWord]) -> String {
    let words: Vec<String> = init
        .iter()
        .map(|w| match w {
            InitWord::Word(v) => format!("{:#x}", v),
            InitWord::Wide(v) => format!("{:#x}", v),
            InitWord::Addr(s, o) => format!("@{}{}", s, off_str(*o)),
        })
        .collect();
    words.join(", ")
}

// TRLC-LINKS: REQ-TC-451
fn off_str(o: i64) -> String {
    match o {
        0 => String::new(),
        o if o > 0 => format!("+{}", o),
        o => format!("{}", o),
    }
}

// TRLC-LINKS: REQ-TC-451
/// A signature in the text form: `(i32, ...) -> f32`.
fn sig_str(s: &Sig) -> String {
    let mut parts: Vec<String> = s.params.iter().map(|p| p.to_string()).collect();
    if s.variadic {
        parts.push("...".into());
    }
    let ret = s.ret.map(|r| format!(" -> {}", r)).unwrap_or_default();
    format!("({}){}", parts.join(", "), ret)
}

// TRLC-LINKS: REQ-TC-150
/// The facts of a global in the text form (` private ring 256 3`; empty without).
fn global_facts_str(g: &GlobalFacts) -> String {
    let mut s = String::new();
    if g.private {
        s.push_str(" private");
    }
    if let Some((len, guard)) = g.ring {
        let _ = write!(s, " ring {} {}", len, guard);
    }
    if g.init_const {
        s.push_str(" init_const");
    }
    if let Some(t) = g.prec {
        let _ = write!(s, " prec {}", t);
    }
    s
}

// TRLC-LINKS: REQ-TC-150
/// A function's signature with `noalias N` after its parameters that have it.
fn func_sig_str(s: &Sig, a: &FuncAttrs) -> String {
    let mut parts: Vec<String> = s
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| param_str(*p, a.noalias_of(i as u32)))
        .collect();
    if s.variadic {
        parts.push("...".into());
    }
    let ret = s.ret.map(|r| format!(" -> {}", r)).unwrap_or_default();
    format!("({}){}", parts.join(", "), ret)
}

// TRLC-LINKS: REQ-TC-150
/// A parameter type with its `noalias N`.
fn param_str(p: Type, noalias: Option<u32>) -> String {
    match noalias {
        Some(n) => format!("{} noalias {}", p, n),
        None => p.to_string(),
    }
}

// TRLC-LINKS: REQ-TC-150
fn obj_str(o: &ObjRef) -> String {
    match o {
        ObjRef::Param(k) => format!("%{}", k),
        ObjRef::Global(g) => format!("@{}", g),
    }
}

// TRLC-LINKS: REQ-TC-150
/// The function facts in the text form (` ring %0 20 256 0 lanes %0 4 [8 12]`).
fn func_facts_str(a: &FuncAttrs) -> String {
    let mut s = String::new();
    for r in &a.regions {
        match r.kind {
            RegionKind::Ring { len, guard } => {
                let _ = write!(s, " ring {} {} {} {}", obj_str(&r.obj), r.off, len, guard);
            }
            RegionKind::ReadOnly => {
                let _ = write!(s, " ronly {} {} {}", obj_str(&r.obj), r.off, r.words);
            }
            RegionKind::Range { lo, hi } => {
                let _ = write!(
                    s,
                    " range {} {} {} {} {}",
                    obj_str(&r.obj),
                    r.off,
                    r.words,
                    lo,
                    hi
                );
            }
        }
    }
    for l in &a.lanes {
        s.push_str(&lanes_str(l));
    }
    if let Some(t) = a.prec {
        let _ = write!(s, " prec {}", t);
    }
    if let Some(r) = &a.reserve {
        s.push_str(&reserve_str(r));
    }
    s
}

// TRLC-LINKS: REQ-TC-869, REQ-TC-930
/// A `reserve` fact in the text form (` reserve %0 15 96 pm 111 64`).
fn reserve_str(r: &Reserve) -> String {
    let pm =
        r.pm.map(|p| format!(" pm {} {}", p.at, p.words))
            .unwrap_or_default();
    format!(" reserve %{} {} {}{pm}", r.param, r.off, r.words)
}

// TRLC-LINKS: REQ-TC-150, REQ-TC-153
/// A `lanes` fact in the text form (` lanes %0 4 [8 12] in [0 1]`).
fn lanes_str(l: &Lanes) -> String {
    let mut s = format!(
        " lanes {} {} {}",
        obj_str(&l.obj),
        l.width,
        list_str(&l.offs)
    );
    for (w, v) in [("in", &l.ins), ("out", &l.outs), ("stride", &l.strides)] {
        if !v.is_empty() {
            let _ = write!(s, " {} {}", w, list_str(v));
        }
    }
    s
}

// TRLC-LINKS: REQ-TC-150
/// A list of numbers in the text form (`[8 12]`).
fn list_str(v: &[u32]) -> String {
    let w: Vec<String> = v.iter().map(|o| o.to_string()).collect();
    format!("[{}]", w.join(" "))
}

// TRLC-LINKS: REQ-TC-451
fn fmt_name(m: MulFmt) -> String {
    m.letters().to_lowercase()
}

// TRLC-LINKS: REQ-TC-451
fn target_str(t: &Target) -> String {
    let args: Vec<String> = t.args.iter().map(|a| a.to_string()).collect();
    format!("{}({})", t.block, args.join(", "))
}

// TRLC-LINKS: REQ-TC-451
/// Prints one instruction (without indentation or newline).
pub fn inst_str(inst: &Inst) -> String {
    let mut s = String::new();
    if let (Some(r), Some(t)) = (inst.result, inst.ty) {
        let _ = write!(s, "{}: {} = ", r, t);
    }
    s.push_str(inst.op.name());
    s.push_str(&imm_suffix(inst));
    let flags = &inst.flags;
    for (on, w) in [
        (flags.sat, ".sat"),
        (flags.rnd, ".rnd"),
        (flags.sub, ".sub"),
        (flags.fast, ".fast"),
        (flags.vol, ".vol"),
        (flags.nomem, ".nomem"),
        (flags.al, ".al"),
    ] {
        if on {
            s.push_str(w);
        }
    }
    s.push_str(&operands_str(inst));
    s
}

// TRLC-LINKS: REQ-TC-451
/// The opcode suffix of an immediate: a condition, a multiplier format, a lane or an array size.
fn imm_suffix(inst: &Inst) -> String {
    match &inst.imm {
        Imm::Cond(c) => format!(".{}", c.name()),
        Imm::Mul(m) => format!(".{}", fmt_name(*m)),
        Imm::Int(n) if matches!(inst.op, Opcode::VGet | Opcode::Bitcast) => format!(".{}", n),
        _ => String::new(),
    }
}

// TRLC-LINKS: REQ-TC-451
/// The operands of an instruction after its opcode (with a leading space).
fn operands_str(inst: &Inst) -> String {
    match (&inst.op, &inst.imm) {
        (Opcode::Const, Imm::Int(n)) | (Opcode::Stack, Imm::Int(n)) => format!(" {}", n),
        (Opcode::Addr, Imm::Sym(n, o)) => format!(" @{}{}", n, off_str(*o)),
        _ => call_operands_str(inst),
    }
}

// TRLC-LINKS: REQ-TC-451
/// The operands of a call, an indirect call or an intrinsic, else the plain operand list.
fn call_operands_str(inst: &Inst) -> String {
    let args: Vec<String> = inst.args.iter().map(|a| a.to_string()).collect();
    match (&inst.op, &inst.imm) {
        (Opcode::Call, Imm::Sym(n, _)) => format!(" @{}({})", n, args.join(", ")),
        (Opcode::CallInd, _) => format!(" {}({})", args[0], args[1..].join(", ")),
        (Opcode::Intrin, Imm::Name(n)) => format!(" \"{}\"({})", n, args.join(", ")),
        _ if args.is_empty() => String::new(),
        _ => format!(" {}", args.join(", ")),
    }
}

// TRLC-LINKS: REQ-TC-451
/// The text of a block terminator.
fn term_str(t: &Term) -> String {
    match t {
        Term::Br(t) => format!("br {}", target_str(t)),
        Term::CondBr(c, a, b) => format!("cbr {}, {}, {}", c, target_str(a), target_str(b)),
        Term::Switch(v, d, cs) => {
            let cs: Vec<String> = cs
                .iter()
                .map(|(k, t)| format!("{}: {}", k, target_str(t)))
                .collect();
            format!("switch {}, {}, [{}]", v, target_str(d), cs.join(", "))
        }
        Term::Ret(Some(v)) => format!("ret {}", v),
        Term::Ret(None) => "ret".to_string(),
        Term::Unreachable => "unreachable".to_string(),
        Term::Open => "open".to_string(),
    }
}

// TRLC-LINKS: REQ-TC-050
/// A function's attributes in the text form: ` export noinline section @x` (empty without).
fn attrs_str(a: &FuncAttrs) -> String {
    let mut s = String::new();
    for (on, n) in [
        (a.export, "export"),
        (a.interrupt && !a.fast_interrupt, "interrupt"),
        (a.fast_interrupt, "interrupt_fast"),
        (a.noreturn, "noreturn"),
        (a.opt_size, "opt_size"),
        (a.no_unroll, "no_unroll"),
        (a.no_version, "no_version"),
        (a.no_inline, "no_inline"),
        (a.no_simd, "no_simd"),
        (a.circbuf, "circbuf"),
        (a.split_streams, "split_streams"),
        (a.pair_streams, "pair_streams"),
        (a.no_index_spans, "no_index_spans"),
        (a.no_wrapped_rings, "no_wrapped_rings"),
        (a.no_pipeline, "no_pipeline"),
        (a.wcet_safe, "wcet_safe"),
        (a.noinline, "noinline"),
        (a.init, "init"),
    ] {
        if on {
            s.push(' ');
            s.push_str(n);
        }
    }
    if let Some(sec) = &a.section {
        s.push_str(" section ");
        s.push_str(&section_name(sec));
    }
    s.push_str(&func_facts_str(a));
    s
}

// TRLC-LINKS: REQ-TC-050
/// `t` as a string token: in double quotes, `\` and `"` escaped with a backslash.
fn quoted(t: &str) -> String {
    format!("\"{}\"", t.replace('\\', "\\\\").replace('"', "\\\""))
}

// TRLC-LINKS: REQ-TC-050
/// An output section name: `@name` when it lexes as one symbol, else a quoted string (GCC
/// takes any name, such as `.data.my-buf`).
fn section_name(n: &str) -> String {
    if !n.is_empty() && n.chars().all(sym_char) {
        format!("@{}", n)
    } else {
        quoted(n)
    }
}

// TRLC-LINKS: REQ-TC-050
/// A character of a `@symbol`, `%value` or word token.
fn sym_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$')
}

impl fmt::Display for Function {
    // TRLC-LINKS: REQ-TC-451, REQ-TC-515
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(
            f,
            "func @{}{}",
            self.name,
            func_sig_str(&self.sig, &self.attrs)
        )?;
        write!(f, "{}", attrs_str(&self.attrs))?;
        writeln!(f, " {{")?;
        for (i, b) in self.blocks.iter().enumerate() {
            let ps: Vec<String> = b
                .params
                .iter()
                .map(|p| format!("{}: {}", p, self.ty(*p)))
                .collect();
            let mut marks = String::new();
            if let Some((max, min)) = b.loop_count {
                marks += &format!(" loop_count {} {}", max, min);
            }
            if let Some(g) = b.wcet_guard {
                marks += &format!(" {}", g.text());
            }
            for w in &b.private {
                marks += &format!(
                    " private {} {}{}",
                    w.root,
                    w.off,
                    if w.loads { " loads" } else { "" }
                );
            }
            writeln!(f, "bb{}({}){}:", i, ps.join(", "), marks)?;
            for inst in &b.insts {
                writeln!(f, "  {}", inst_str(inst))?;
            }
            let t = term_str(&b.term);
            match (b.prob, &b.term) {
                (Some(p), Term::CondBr(..)) => writeln!(f, "  cbr.p{}{}", p, &t[3..])?,
                _ => writeln!(f, "  {}", t)?,
            }
        }
        writeln!(f, "}}")
    }
}

// --- Parser ---------------------------------------------------------------------------

/// A parse error with its 1-based line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseError {
    pub line: usize,
    pub msg: String,
}

impl fmt::Display for ParseError {
    // TRLC-LINKS: REQ-TC-451
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "line {}: {}", self.line, self.msg)
    }
}

impl std::error::Error for ParseError {}

#[derive(Clone, Debug, PartialEq)]
enum Tok {
    Word(String),
    Val(u32),
    Sym(String),
    Num(i64),
    Str(String),
    Punct(char),
    Arrow,
    Ellipsis,
}

// TRLC-LINKS: REQ-TC-451
/// The tokens of one line (up to a `;` comment).
fn lex_line(line: &str, ln: usize) -> Result<Vec<Tok>, ParseError> {
    let mut lx = Lexer {
        line,
        c: line.chars().collect(),
        i: 0,
        ln,
        out: Vec::new(),
    };
    while lx.i < lx.c.len() && lx.c[lx.i] != ';' {
        lx.token()?;
    }
    Ok(lx.out)
}

/// The lexer of one line: its text and characters, the position, the line number and the
/// tokens so far.
struct Lexer<'a> {
    line: &'a str,
    c: Vec<char>,
    i: usize,
    ln: usize,
    out: Vec<Tok>,
}

impl Lexer<'_> {
    // TRLC-LINKS: REQ-TC-451
    fn err(&self, m: &str) -> ParseError {
        ParseError {
            line: self.ln,
            msg: m.to_string(),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// The token at the position (or skips a blank).
    fn token(&mut self) -> Result<(), ParseError> {
        let ch = self.c[self.i];
        if ch.is_whitespace() {
            self.i += 1;
            return Ok(());
        }
        if ch == '%' || ch == '@' {
            return self.name(ch);
        }
        if ch == '"' {
            let (t, next) = lex_string(&self.c, self.i + 1);
            self.out.push(Tok::Str(t));
            self.i = next;
            return Ok(());
        }
        self.other(ch)
    }
    // TRLC-LINKS: REQ-TC-451
    /// An arrow, an ellipsis, a number, a word or a punctuation character.
    fn other(&mut self, ch: char) -> Result<(), ParseError> {
        if self.arrow_or_ellipsis(ch) {
            return Ok(());
        }
        if self.number_start(ch) {
            return self.number();
        }
        if sym_char(ch) {
            let st = self.i;
            self.skip_word();
            self.out
                .push(Tok::Word(self.c[st..self.i].iter().collect()));
            return Ok(());
        }
        self.out.push(Tok::Punct(ch));
        self.i += 1;
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-451
    /// `%value` or `@symbol` (`ch` is the sigil).
    fn name(&mut self, ch: char) -> Result<(), ParseError> {
        let st = self.i + 1;
        self.i += 1;
        self.skip_word();
        let s: String = self.c[st..self.i].iter().collect();
        let t = if ch == '%' {
            Tok::Val(s.parse().map_err(|_| self.err("bad value"))?)
        } else {
            Tok::Sym(s)
        };
        self.out.push(t);
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-451
    fn skip_word(&mut self) {
        while self.i < self.c.len() && sym_char(self.c[self.i]) {
            self.i += 1;
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// `->` or `...`: pushes it and returns true.
    fn arrow_or_ellipsis(&mut self, ch: char) -> bool {
        if ch == '-' && self.c.get(self.i + 1) == Some(&'>') {
            self.out.push(Tok::Arrow);
            self.i += 2;
            return true;
        }
        if ch == '.' && self.line[self.i..].starts_with("...") {
            self.out.push(Tok::Ellipsis);
            self.i += 3;
            return true;
        }
        false
    }
    // TRLC-LINKS: REQ-TC-451
    /// A digit, or a sign before a digit.
    fn number_start(&self, ch: char) -> bool {
        let sign = ch == '-' || ch == '+';
        let digit_next = self.c.get(self.i + 1).is_some_and(|d| d.is_ascii_digit());
        ch.is_ascii_digit() || (sign && digit_next)
    }
    // TRLC-LINKS: REQ-TC-451
    fn number(&mut self) -> Result<(), ParseError> {
        let st = self.i;
        self.i += 1;
        while self.i < self.c.len() && self.c[self.i].is_ascii_alphanumeric() {
            self.i += 1;
        }
        let s: String = self.c[st..self.i].iter().collect();
        let n = parse_int(&s).ok_or_else(|| self.err("bad number"))?;
        self.out.push(Tok::Num(n));
        Ok(())
    }
}

// TRLC-LINKS: REQ-TC-050
/// The string whose text starts at `c[i]` (after the opening quote) and the index after its
/// closing quote: `\"` and `\\` stand for `"` and `\`, any other backslash is itself.
fn lex_string(c: &[char], mut i: usize) -> (String, usize) {
    let mut t = String::new();
    while i < c.len() && c[i] != '"' {
        let escaped = c[i] == '\\' && matches!(c.get(i + 1), Some('"' | '\\'));
        i += usize::from(escaped);
        t.push(c[i]);
        i += 1;
    }
    (t, i + 1)
}

// TRLC-LINKS: REQ-TC-451
fn parse_int(s: &str) -> Option<i64> {
    let (neg, s) = match s.strip_prefix('-') {
        Some(r) => (true, r),
        None => (false, s.strip_prefix('+').unwrap_or(s)),
    };
    let v = if let Some(h) = s.strip_prefix("0x") {
        u64::from_str_radix(h, 16).ok()? as i64
    } else {
        s.parse::<u64>().ok()? as i64
    };
    Some(if neg { v.wrapping_neg() } else { v })
}

// TRLC-LINKS: REQ-TC-451
/// Parses a type name.
pub fn parse_type(s: &str) -> Option<Type> {
    if let Some(t) = scalar_type(s) {
        return Some(t);
    }
    if let Some(sp) = s.strip_prefix("ptr.") {
        return parse_space(sp).map(Type::Ptr);
    }
    if let Some(sp) = s.strip_prefix("circ.") {
        return parse_space(sp).map(Type::Circ);
    }
    let l = s.strip_prefix("v2")?;
    Some(Type::V2(Scalar::from_ty(parse_type(l)?)?))
}

// TRLC-LINKS: REQ-TC-451
fn parse_space(s: &str) -> Option<Space> {
    match s {
        "dm" => Some(Space::Dm),
        "pm" => Some(Space::Pm),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-451
fn parse_mulfmt(s: &str) -> Option<MulFmt> {
    let b: Vec<char> = s.chars().collect();
    if b.len() != 3 {
        return None;
    }
    let sg = |c: char| match c {
        's' => Some(true),
        'u' => Some(false),
        _ => None,
    };
    Some(MulFmt {
        x_signed: sg(b[0])?,
        y_signed: sg(b[1])?,
        frac: match b[2] {
            'f' => true,
            'i' => false,
            _ => return None,
        },
    })
}

struct P {
    toks: Vec<Tok>,
    pos: usize,
    line: usize,
}

impl P {
    // TRLC-LINKS: REQ-TC-451
    fn err<T>(&self, m: impl Into<String>) -> Result<T, ParseError> {
        Err(ParseError {
            line: self.line,
            msg: m.into(),
        })
    }
    // TRLC-LINKS: REQ-TC-451
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos)
    }
    // TRLC-LINKS: REQ-TC-451
    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.pos).cloned();
        self.pos += 1;
        t
    }
    // TRLC-LINKS: REQ-TC-451
    fn eat(&mut self, c: char) -> bool {
        if self.peek() == Some(&Tok::Punct(c)) {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn expect(&mut self, c: char) -> Result<(), ParseError> {
        if self.eat(c) {
            Ok(())
        } else {
            self.err(format!("expected '{}'", c))
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn word(&mut self) -> Result<String, ParseError> {
        match self.next() {
            Some(Tok::Word(w)) => Ok(w),
            t => self.err(format!("expected word, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn ty(&mut self) -> Result<Type, ParseError> {
        let w = self.word()?;
        match parse_type(&w) {
            Some(t) => Ok(t),
            None => self.err(format!("unknown type {}", w)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn val(&mut self) -> Result<Value, ParseError> {
        match self.next() {
            Some(Tok::Val(v)) => Ok(Value(v)),
            t => self.err(format!("expected value, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn num(&mut self) -> Result<i64, ParseError> {
        match self.next() {
            Some(Tok::Num(v)) => Ok(v),
            t => self.err(format!("expected number, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-160
    /// An optional versioning guard mark after a block header: `guard ID KIND ROLE`.
    fn guard_mark(&mut self) -> Result<Option<crate::guard::WcetGuard>, ParseError> {
        if !matches!(self.peek(), Some(Tok::Word(w)) if w == "guard") {
            return Ok(None);
        }
        self.pos += 1;
        let (id, kind, role) = (self.num()?, self.word()?, self.word()?);
        match crate::guard::WcetGuard::parse(id, &kind, &role) {
            Some(g) => Ok(Some(g)),
            None => self.err(format!("bad guard mark {} {} {}", id, kind, role)),
        }
    }
    // TRLC-LINKS: REQ-TC-515
    /// A block's `private %ROOT OFF [loads]` marks.
    fn private_words(&mut self) -> Result<Vec<PrivateWord>, ParseError> {
        let mut out = Vec::new();
        while matches!(self.peek(), Some(Tok::Word(w)) if w == "private") {
            self.pos += 1;
            let (root, off) = (self.val()?, self.num()?);
            let loads = matches!(self.peek(), Some(Tok::Word(w)) if w == "loads");
            if loads {
                self.pos += 1;
            }
            out.push(PrivateWord { root, off, loads });
        }
        Ok(out)
    }
    // TRLC-LINKS: REQ-TC-451
    fn sym(&mut self) -> Result<String, ParseError> {
        match self.next() {
            Some(Tok::Sym(v)) => Ok(v),
            t => self.err(format!("expected @symbol, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-050
    /// An output section name: `@name` or a quoted string.
    fn section_name(&mut self) -> Result<String, ParseError> {
        match self.next() {
            Some(Tok::Sym(v) | Tok::Str(v)) => Ok(v),
            t => self.err(format!("expected a section name, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn sym_off(&mut self) -> Result<(String, i64), ParseError> {
        let s = self.sym()?;
        let o = match self.peek() {
            Some(Tok::Num(_)) => self.num()?,
            _ => 0,
        };
        Ok((s, o))
    }
    // TRLC-LINKS: REQ-TC-451
    fn done(&self) -> bool {
        self.pos >= self.toks.len()
    }
    // TRLC-LINKS: REQ-TC-451
    fn end(&self) -> Result<(), ParseError> {
        if self.done() {
            Ok(())
        } else {
            self.err(format!("trailing tokens: {:?}", &self.toks[self.pos..]))
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn vals_until(&mut self, close: char) -> Result<Vec<Value>, ParseError> {
        let mut v = Vec::new();
        if self.eat(close) {
            return Ok(v);
        }
        loop {
            v.push(self.val()?);
            if self.eat(close) {
                return Ok(v);
            }
            self.expect(',')?;
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn target(&mut self) -> Result<Target, ParseError> {
        let w = self.word()?;
        let b = match w.strip_prefix("bb").and_then(|n| n.parse().ok()) {
            Some(n) => Block(n),
            None => return self.err(format!("expected block, got {}", w)),
        };
        self.expect('(')?;
        let args = self.vals_until(')')?;
        Ok(Target { block: b, args })
    }
    // TRLC-LINKS: REQ-TC-451
    fn sig(&mut self) -> Result<Sig, ParseError> {
        let (s, noalias) = self.sig_noalias()?;
        if !noalias.is_empty() {
            return self.err("noalias only on the parameters of a function definition");
        }
        Ok(s)
    }
    // TRLC-LINKS: REQ-TC-150
    /// A signature whose parameters may carry `noalias N`: (signature, (index, N) pairs).
    fn sig_noalias(&mut self) -> Result<(Sig, NoaliasParams), ParseError> {
        self.expect('(')?;
        let mut sig = Sig {
            params: Vec::new(),
            ret: None,
            variadic: false,
        };
        let mut noalias = Vec::new();
        let mut more = !self.eat(')');
        while more {
            more = self.sig_param(&mut sig, &mut noalias)?;
        }
        if self.peek() == Some(&Tok::Arrow) {
            self.pos += 1;
            sig.ret = Some(self.ty()?);
        }
        Ok((sig, noalias))
    }
    // TRLC-LINKS: REQ-TC-150
    /// One parameter (or `...`) with its `noalias N` and separator; false after the `)`.
    fn sig_param(
        &mut self,
        sig: &mut Sig,
        noalias: &mut NoaliasParams,
    ) -> Result<bool, ParseError> {
        if self.peek() == Some(&Tok::Ellipsis) {
            self.pos += 1;
            sig.variadic = true;
            self.expect(')')?;
            return Ok(false);
        }
        sig.params.push(self.ty()?);
        if matches!(self.peek(), Some(Tok::Word(w)) if w == "noalias") {
            self.pos += 1;
            noalias.push((sig.params.len() as u32 - 1, self.count()?));
        }
        if self.eat(')') {
            return Ok(false);
        }
        self.expect(',')?;
        Ok(true)
    }
    // TRLC-LINKS: REQ-TC-150
    /// A non-negative number that fits a u32.
    fn count(&mut self) -> Result<u32, ParseError> {
        let n = self.num()?;
        u32::try_from(n).or_else(|_| self.err(format!("{} out of range", n)))
    }
    // TRLC-LINKS: REQ-TC-150
    /// The object of a function fact: `%k` or `@g`.
    fn obj(&mut self) -> Result<ObjRef, ParseError> {
        match self.next() {
            Some(Tok::Val(k)) => Ok(ObjRef::Param(k)),
            Some(Tok::Sym(g)) => Ok(ObjRef::Global(g)),
            t => self.err(format!("expected %param or @global, got {:?}", t)),
        }
    }
    // TRLC-LINKS: REQ-TC-150
    /// A function fact after its keyword `w`; false if `w` is not one.
    fn func_fact(&mut self, attrs: &mut FuncAttrs, w: &str) -> Result<bool, ParseError> {
        match w {
            "ring" => attrs.regions.push(self.ring_region()?),
            "ronly" => {
                let obj = self.obj()?;
                let (off, words) = (self.count()?, self.count()?);
                attrs.regions.push(Region {
                    obj,
                    off,
                    words,
                    kind: RegionKind::ReadOnly,
                });
            }
            "range" => attrs.regions.push(self.range_region()?),
            "lanes" => attrs.lanes.push(self.lanes()?),
            "prec" => attrs.prec = Some(self.ty()?),
            "reserve" => attrs.reserve = Some(self.reserve()?),
            _ => return Ok(false),
        }
        Ok(true)
    }
    // TRLC-LINKS: REQ-TC-869, REQ-TC-930
    /// `reserve %k OFF WORDS [pm AT WORDS]` after its keyword.
    fn reserve(&mut self) -> Result<Reserve, ParseError> {
        let ObjRef::Param(param) = self.obj()? else {
            return self.err("reserve: the object is a parameter");
        };
        let (off, words) = (self.count()?, self.count()?);
        let pm = match self.peek() {
            Some(Tok::Word(w)) if w == "pm" => {
                self.pos += 1;
                let (at, words) = (self.count()?, self.count()?);
                Some(PmReserve { at, words })
            }
            _ => None,
        };
        Ok(Reserve {
            param,
            off,
            words,
            pm,
        })
    }
    // TRLC-LINKS: REQ-TC-410
    /// `range OBJ OFF WORDS LO HI` after its keyword (LO and HI signed 32-bit integers).
    fn range_region(&mut self) -> Result<Region, ParseError> {
        let obj = self.obj()?;
        let (off, words) = (self.count()?, self.count()?);
        let (lo, hi) = (self.int32()?, self.int32()?);
        Ok(Region {
            obj,
            off,
            words,
            kind: RegionKind::Range { lo, hi },
        })
    }
    // TRLC-LINKS: REQ-TC-410
    /// A signed number that fits an i32.
    fn int32(&mut self) -> Result<i32, ParseError> {
        let n = self.num()?;
        i32::try_from(n).or_else(|_| self.err(format!("{} out of range", n)))
    }
    // TRLC-LINKS: REQ-TC-150
    /// `ring OBJ OFF LEN GUARD` after its keyword.
    fn ring_region(&mut self) -> Result<Region, ParseError> {
        let obj = self.obj()?;
        let (off, len, guard) = (self.count()?, self.count()?, self.count()?);
        let words = len.checked_add(guard).ok_or(ParseError {
            line: self.line,
            msg: "ring too large".into(),
        })?;
        Ok(Region {
            obj,
            off,
            words,
            kind: RegionKind::Ring { len, guard },
        })
    }
    // TRLC-LINKS: REQ-TC-150
    /// `lanes OBJ WIDTH [OFF ..] [in [I ..]] [out [Q ..]]` after its keyword.
    fn lanes(&mut self) -> Result<Lanes, ParseError> {
        let obj = self.obj()?;
        let width = self.count()?;
        let offs = self.counts()?;
        let ins = self.channels("in")?;
        let outs = self.channels("out")?;
        let strides = self.channels("stride")?;
        Ok(Lanes {
            obj,
            width,
            offs,
            ins,
            outs,
            strides,
        })
    }
    // TRLC-LINKS: REQ-TC-150
    /// `[N ..]`: a list of non-negative numbers.
    fn counts(&mut self) -> Result<Vec<u32>, ParseError> {
        self.expect('[')?;
        let mut v = Vec::new();
        while !self.eat(']') {
            v.push(self.count()?);
        }
        Ok(v)
    }
    // TRLC-LINKS: REQ-TC-153
    /// The optional channel list `w [N ..]` of a `lanes` fact (empty when absent).
    fn channels(&mut self, w: &str) -> Result<Vec<u32>, ParseError> {
        if !matches!(self.peek(), Some(Tok::Word(x)) if x == w) {
            return Ok(Vec::new());
        }
        self.pos += 1;
        self.counts()
    }
    // TRLC-LINKS: REQ-TC-150
    /// A function's attributes up to its `{`.
    fn func_attrs(&mut self, attrs: &mut FuncAttrs) -> Result<(), ParseError> {
        while !self.eat('{') {
            let w = self.word()?;
            self.func_attr(attrs, &w)?;
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-150
    /// One function attribute `w` (a flag, `section`, or a fact).
    fn func_attr(&mut self, attrs: &mut FuncAttrs, w: &str) -> Result<(), ParseError> {
        if w == "section" {
            attrs.section = Some(self.section_name()?);
            return Ok(());
        }
        if set_func_attr(attrs, w) || self.func_fact(attrs, w)? {
            return Ok(());
        }
        self.err(format!("unknown function attribute {}", w))
    }
    // TRLC-LINKS: REQ-TC-150
    /// A global's attributes up to the end of its line.
    fn global_attrs(&mut self) -> Result<GlobalAttrs, ParseError> {
        let mut a = GlobalAttrs::default();
        while !self.done() {
            let w = self.word()?;
            self.global_attr(&mut a, &w)?;
        }
        Ok(a)
    }
    // TRLC-LINKS: REQ-TC-150
    /// One global attribute `w` (`const`, `export`, `section`, or a fact).
    fn global_attr(&mut self, a: &mut GlobalAttrs, w: &str) -> Result<(), ParseError> {
        match w {
            "const" => a.readonly = true,
            "export" => a.export = true,
            "align" => a.align = self.count()?,
            "wide" => a.wide = true,
            "section" => a.section = Some(self.section_name()?),
            _ if self.global_fact(&mut a.facts, w)? => {}
            _ => return self.err(format!("unknown global attribute {}", w)),
        }
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-150
    /// A global fact after its keyword `w`; false if `w` is not one.
    fn global_fact(&mut self, f: &mut GlobalFacts, w: &str) -> Result<bool, ParseError> {
        match w {
            "private" => f.private = true,
            "ring" => f.ring = Some((self.count()?, self.count()?)),
            "init_const" => f.init_const = true,
            "prec" => f.prec = Some(self.ty()?),
            _ => return Ok(false),
        }
        Ok(true)
    }
}

/// `noalias N` of a signature's parameters, as (index, N) pairs.
type NoaliasParams = Vec<(u32, u32)>;

/// The attributes of a global in the text form.
#[derive(Default)]
struct GlobalAttrs {
    readonly: bool,
    export: bool,
    /// `align N`; 0 without.
    align: u32,
    wide: bool,
    section: Option<String>,
    facts: GlobalFacts,
}

/// The function attributes of the text form and how each sets [`FuncAttrs`].
#[allow(clippy::type_complexity)]
const FUNC_ATTRS: &[(&str, fn(&mut FuncAttrs))] = &[
    ("export", |a| a.export = true),
    ("interrupt", |a| a.interrupt = true),
    ("interrupt_fast", |a| {
        a.interrupt = true;
        a.fast_interrupt = true;
    }),
    ("noreturn", |a| a.noreturn = true),
    ("opt_size", |a| a.opt_size = true),
    ("no_unroll", |a| a.no_unroll = true),
    ("no_version", |a| a.no_version = true),
    ("no_inline", |a| a.no_inline = true),
    ("no_simd", |a| a.no_simd = true),
    ("circbuf", |a| a.circbuf = true),
    ("split_streams", |a| a.split_streams = true),
    ("pair_streams", |a| a.pair_streams = true),
    ("no_index_spans", |a| a.no_index_spans = true),
    ("no_wrapped_rings", |a| a.no_wrapped_rings = true),
    ("no_pipeline", |a| a.no_pipeline = true),
    ("wcet_safe", |a| a.wcet_safe = true),
    ("noinline", |a| a.noinline = true),
    ("init", |a| a.init = true),
];

// TRLC-LINKS: REQ-TC-451
/// Sets the function attribute `w`; false when there is none of that name.
fn set_func_attr(attrs: &mut FuncAttrs, w: &str) -> bool {
    FUNC_ATTRS
        .iter()
        .find(|(n, _)| *n == w)
        .map(|(_, set)| set(attrs))
        .is_some()
}

// TRLC-LINKS: REQ-TC-451
/// Parses a module from text.
pub fn parse_module(src: &str) -> Result<Module, ParseError> {
    let mut m = Module::default();
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let ln = i + 1;
        let toks = lex_line(lines[i], ln)?;
        i += 1;
        if toks.is_empty() {
            continue;
        }
        let mut p = P {
            toks,
            pos: 0,
            line: ln,
        };
        i = p.top_item(&mut m, (&lines, i))?;
    }
    Ok(m)
}

impl P {
    // TRLC-LINKS: REQ-TC-451
    /// One top-level item of `m` starting on this line; returns the index of the next line
    /// (after a function's body).
    fn top_item(
        &mut self,
        m: &mut Module,
        (lines, i): (&[&str], usize),
    ) -> Result<usize, ParseError> {
        let kw = self.word()?;
        match kw.as_str() {
            // One line of file-scope assembly.
            "asm" => m.asm.push(self.asm_line()?),
            "extern" => m.externs.push(self.extern_decl()?),
            "global" => m.globals.push(self.global()?),
            "func" => {
                let (f, ni) = self.func(lines, i)?;
                m.funcs.push(f);
                return Ok(ni);
            }
            _ => return self.err(format!("unexpected {}", kw)),
        }
        Ok(i)
    }
    // TRLC-LINKS: REQ-TC-451
    /// The string of an `asm "..."` line.
    fn asm_line(&mut self) -> Result<String, ParseError> {
        let t = match self.toks.get(self.pos) {
            Some(Tok::Str(t)) => t.clone(),
            _ => return self.err("expected a string after asm"),
        };
        self.pos += 1;
        self.end()?;
        Ok(t)
    }
    // TRLC-LINKS: REQ-TC-451
    /// `extern func @f(SIG)` or `extern data @d: SPACE` after `extern`.
    fn extern_decl(&mut self) -> Result<Extern, ParseError> {
        let k = self.word()?;
        let name = self.sym()?;
        let e = match k.as_str() {
            "func" => Extern::Func(name, self.sig()?),
            "data" => {
                self.expect(':')?;
                Extern::Data(name, self.space()?)
            }
            _ => return self.err("expected func or data"),
        };
        self.end()?;
        Ok(e)
    }
    // TRLC-LINKS: REQ-TC-451
    fn space(&mut self) -> Result<Space, ParseError> {
        let w = self.word()?;
        parse_space(&w).ok_or(ParseError {
            line: self.line,
            msg: "bad space".into(),
        })
    }
    // TRLC-LINKS: REQ-TC-451
    /// `global @g: SPACE WORDS [= [INIT]] ATTRS` after `global`.
    fn global(&mut self) -> Result<Global, ParseError> {
        let name = self.sym()?;
        self.expect(':')?;
        let space = self.space()?;
        let words = self.num()? as u32;
        let init = if self.eat('=') {
            Some(self.init_words()?)
        } else {
            None
        };
        let ga = self.global_attrs()?;
        let init = init.map(|v| {
            let wide = |w| match w {
                InitWord::Word(x) if ga.wide => InitWord::Wide(x as u64),
                w => w,
            };
            v.into_iter().map(wide).collect()
        });
        Ok(Global {
            name,
            space,
            words,
            align: ga.align.max(1),
            wide: ga.wide,
            init,
            readonly: ga.readonly,
            export: ga.export,
            section: ga.section,
            facts: ga.facts,
        })
    }
    // TRLC-LINKS: REQ-TC-451
    /// `[W, @s+O, ..]`: an initializer.
    fn init_words(&mut self) -> Result<Vec<InitWord>, ParseError> {
        self.expect('[')?;
        let mut v = Vec::new();
        if self.eat(']') {
            return Ok(v);
        }
        loop {
            v.push(self.init_word()?);
            if self.eat(']') {
                return Ok(v);
            }
            self.expect(',')?;
        }
    }
    // TRLC-LINKS: REQ-TC-451
    fn init_word(&mut self) -> Result<InitWord, ParseError> {
        if let Some(Tok::Sym(_)) = self.peek() {
            let (s, o) = self.sym_off()?;
            return Ok(InitWord::Addr(s, o));
        }
        // A number beyond 32 bits is a word of a `wide` global; `global` makes all of them so.
        let n = self.num()?;
        Ok(match u32::try_from(n as u64) {
            Ok(w) => InitWord::Word(w),
            Err(_) => InitWord::Wide(n as u64 & 0xFF_FFFF_FFFF),
        })
    }
    // TRLC-LINKS: REQ-TC-451
    /// `func @f(SIG) ATTRS {` after `func`, then the body from line `i` on; returns the
    /// function and the index of the line after it.
    fn func(&mut self, lines: &[&str], i: usize) -> Result<(Function, usize), ParseError> {
        let name = self.sym()?;
        let (sig, noalias) = self.sig_noalias()?;
        let mut attrs = FuncAttrs {
            variadic: sig.variadic,
            noalias,
            ..Default::default()
        };
        self.func_attrs(&mut attrs)?;
        self.end()?;
        let f = Function {
            name,
            sig,
            attrs,
            values: Vec::new(),
            blocks: Vec::new(),
        };
        parse_body(lines, i, f)
    }
    // TRLC-LINKS: REQ-TC-451
    /// `loop_count MAX MIN` after a block's parameters, if there.
    fn loop_count(&mut self) -> Result<Option<(u32, u32)>, ParseError> {
        if !matches!(self.peek(), Some(Tok::Word(w)) if w == "loop_count") {
            return Ok(None);
        }
        self.pos += 1;
        let max = self.num()?;
        let min = self.num()?;
        Ok(Some((max as u32, min as u32)))
    }
    // TRLC-LINKS: REQ-TC-451
    /// `br`, `switch`, `ret`, `unreachable` or `open` (`w`, not yet consumed); none for another word.
    fn simple_term(&mut self, w: &str) -> Result<Option<Term>, ParseError> {
        if !matches!(w, "br" | "switch" | "ret" | "unreachable" | "open") {
            return Ok(None);
        }
        self.pos += 1;
        let t = match w {
            "br" => Term::Br(self.target()?),
            "switch" => self.switch()?,
            "ret" => Term::Ret(if self.done() { None } else { Some(self.val()?) }),
            "open" => Term::Open,
            _ => Term::Unreachable,
        };
        Ok(Some(t))
    }
    // TRLC-LINKS: REQ-TC-451
    /// `C, bbT(..), bbE(..)` after `cbr`.
    fn cond_br(&mut self) -> Result<Term, ParseError> {
        let c = self.val()?;
        self.expect(',')?;
        let a = self.target()?;
        self.expect(',')?;
        Ok(Term::CondBr(c, a, self.target()?))
    }
    // TRLC-LINKS: REQ-TC-451
    /// `V, bbD(..), [K: bbK(..), ..]` after `switch`.
    fn switch(&mut self) -> Result<Term, ParseError> {
        let v = self.val()?;
        self.expect(',')?;
        let d = self.target()?;
        self.expect(',')?;
        self.expect('[')?;
        let mut cs = Vec::new();
        if self.eat(']') {
            return Ok(Term::Switch(v, d, cs));
        }
        loop {
            let k = self.num()?;
            self.expect(':')?;
            cs.push((k, self.target()?));
            if self.eat(']') {
                return Ok(Term::Switch(v, d, cs));
            }
            self.expect(',')?;
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// The branch probability of `cbr.pN` (none for `cbr`).
    fn cbr_prob(&self, w: &str) -> Result<Option<u16>, ParseError> {
        let Some(n) = w.strip_prefix("cbr.p") else {
            return Ok(None);
        };
        match n.parse::<u16>() {
            Ok(k) if k <= 1000 => Ok(Some(k)),
            _ => self.err(format!("bad branch probability {}", w)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// The opcode of `full` (`cmp.lt.sat`: the longest name of one or two parts) and its
    /// remaining suffixes.
    fn opcode<'w>(&self, full: &'w str) -> Result<(Opcode, Vec<&'w str>), ParseError> {
        let parts: Vec<&str> = full.split('.').collect();
        let found = (1..=parts.len().min(2))
            .rev()
            .find_map(|k| Opcode::from_name(&parts[..k].join(".")).map(|o| (o, k)));
        match found {
            Some((o, k)) => Ok((o, parts[k..].to_vec())),
            None => self.err(format!("unknown opcode {}", full)),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// The flags and the immediate that opcode suffixes give.
    fn suffixes(&self, parts: &[&str]) -> Result<(Flags, Imm), ParseError> {
        let mut flags = Flags::default();
        let mut imm = Imm::None;
        for s in parts {
            match FLAG_SUFFIXES.iter().find(|(n, _)| n == s) {
                Some((_, set)) => set(&mut flags),
                None => imm = self.suffix_imm(s)?,
            }
        }
        Ok((flags, imm))
    }
    // TRLC-LINKS: REQ-TC-451
    /// The immediate of a suffix: a condition, a multiplier format or a number.
    fn suffix_imm(&self, s: &str) -> Result<Imm, ParseError> {
        if let Some(c) = Cond::ALL.iter().find(|c| c.name() == s) {
            return Ok(Imm::Cond(*c));
        }
        if let Some(m) = parse_mulfmt(s) {
            return Ok(Imm::Mul(m));
        }
        if let Ok(n) = s.parse::<i64>() {
            return Ok(Imm::Int(n));
        }
        self.err(format!("unknown suffix .{}", s))
    }
    // TRLC-LINKS: REQ-TC-451
    /// The operands of `op` (an immediate operand goes to `imm`).
    fn operands(&mut self, op: Opcode, imm: &mut Imm) -> Result<Vec<Value>, ParseError> {
        match op {
            Opcode::Const | Opcode::Stack => *imm = Imm::Int(self.num()?),
            Opcode::Addr => {
                let (s, o) = self.sym_off()?;
                *imm = Imm::Sym(s, o);
            }
            Opcode::Call | Opcode::CallInd | Opcode::Intrin => return self.call_operands(op, imm),
            _ => return self.value_list(),
        }
        Ok(Vec::new())
    }
    // TRLC-LINKS: REQ-TC-451
    /// `@f(ARGS)`, `%p(ARGS)` or `"name"(ARGS)`.
    fn call_operands(&mut self, op: Opcode, imm: &mut Imm) -> Result<Vec<Value>, ParseError> {
        match op {
            Opcode::CallInd => {
                let mut args = vec![self.val()?];
                self.expect('(')?;
                args.extend(self.vals_until(')')?);
                return Ok(args);
            }
            Opcode::Call => *imm = Imm::Sym(self.sym()?, 0),
            _ => *imm = self.intrin_name()?,
        }
        self.expect('(')?;
        self.vals_until(')')
    }
    // TRLC-LINKS: REQ-TC-451
    fn intrin_name(&mut self) -> Result<Imm, ParseError> {
        match self.next() {
            Some(Tok::Str(s)) => Ok(Imm::Name(s)),
            _ => self.err("expected intrinsic name string"),
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// `%a, %b, ..` up to the end of the line.
    fn value_list(&mut self) -> Result<Vec<Value>, ParseError> {
        let mut args = Vec::new();
        if self.done() {
            return Ok(args);
        }
        loop {
            args.push(self.val()?);
            if self.done() {
                return Ok(args);
            }
            self.expect(',')?;
        }
    }
}

/// The flag suffixes of an opcode and how each sets [`Flags`].
#[allow(clippy::type_complexity)]
const FLAG_SUFFIXES: &[(&str, fn(&mut Flags))] = &[
    ("sat", |f| f.sat = true),
    ("rnd", |f| f.rnd = true),
    ("sub", |f| f.sub = true),
    ("vol", |f| f.vol = true),
    ("fast", |f| f.fast = true),
    ("nomem", |f| f.nomem = true),
    ("al", |f| f.al = true),
];

// TRLC-LINKS: REQ-TC-451
/// The block number of a block header line (`bbN(..) ...:`), if it is one.
fn block_header(p: &P) -> Option<usize> {
    let Some(Tok::Word(w)) = p.peek() else {
        return None;
    };
    let n = w.strip_prefix("bb").and_then(|n| n.parse::<usize>().ok())?;
    (p.toks.last() == Some(&Tok::Punct(':'))).then_some(n)
}

/// A function body being parsed: the function, the type each value was defined with, the
/// current block and whether it has its terminator.
struct Body {
    f: Function,
    /// Values may be used before their definition in the text (back edges), so types are
    /// recorded at definition and checked afterwards by the verifier.
    defined: Vec<Option<Type>>,
    cur: Option<usize>,
    has_term: bool,
}

// TRLC-LINKS: REQ-TC-451
/// Parses a function body from line `i` on (after the `{` line) into `f`; returns the function
/// and the index of the line after its `}`.
fn parse_body(lines: &[&str], mut i: usize, f: Function) -> Result<(Function, usize), ParseError> {
    let mut body = Body {
        f,
        defined: Vec::new(),
        cur: None,
        has_term: false,
    };
    loop {
        if i >= lines.len() {
            return Err(ParseError {
                line: i,
                msg: "unterminated function".into(),
            });
        }
        let ln = i + 1;
        let toks = lex_line(lines[i], ln)?;
        i += 1;
        if toks.is_empty() {
            continue;
        }
        let mut p = P {
            toks,
            pos: 0,
            line: ln,
        };
        if p.eat('}') {
            p.end()?;
            break;
        }
        body.line(&mut p)?;
    }
    body.finish(i)
}

impl Body {
    // TRLC-LINKS: REQ-TC-451
    /// Records the definition of `v` with type `t` (on line `line`).
    fn def(&mut self, v: Value, t: Type, line: usize) -> Result<(), ParseError> {
        let k = v.0 as usize;
        if self.defined.len() <= k {
            self.defined.resize(k + 1, None);
        }
        if self.defined[k].is_some() {
            return Err(ParseError {
                line,
                msg: format!("{} defined twice", v),
            });
        }
        self.defined[k] = Some(t);
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-451
    /// One line of the body: a block header, a terminator or an instruction.
    fn line(&mut self, p: &mut P) -> Result<(), ParseError> {
        if let Some(n) = block_header(p) {
            return self.block(p, n);
        }
        let b = match self.cur {
            Some(b) if !self.has_term => b,
            _ => return p.err("instruction outside a block"),
        };
        if let Some(t) = self.term(p, b)? {
            p.end()?;
            self.f.blocks[b].term = t;
            self.has_term = true;
            return Ok(());
        }
        let inst = self.inst(p)?;
        self.f.blocks[b].insts.push(inst);
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-451, REQ-TC-515
    /// The header of block `n`: `bbN(%v: T, ..) [loop_count MAX MIN] [guard ..]:`.
    fn block(&mut self, p: &mut P, n: usize) -> Result<(), ParseError> {
        p.pos += 1;
        if n != self.f.blocks.len() {
            return p.err(format!(
                "blocks must be numbered in order, expected bb{}",
                self.f.blocks.len()
            ));
        }
        if self.cur.is_some() && !self.has_term {
            return p.err("previous block has no terminator");
        }
        p.expect('(')?;
        let params = self.block_params(p)?;
        let loop_count = p.loop_count()?;
        let wcet_guard = p.guard_mark()?;
        let private = p.private_words()?;
        p.expect(':')?;
        p.end()?;
        self.f.blocks.push(BlockData {
            params,
            insts: Vec::new(),
            term: Term::Open,
            loop_count,
            prob: None,
            wcet_guard,
            private,
        });
        self.cur = Some(n);
        self.has_term = false;
        Ok(())
    }
    // TRLC-LINKS: REQ-TC-451
    /// A block's parameters after its `(`, up to the `)`.
    fn block_params(&mut self, p: &mut P) -> Result<Vec<Value>, ParseError> {
        let mut params = Vec::new();
        if p.eat(')') {
            return Ok(params);
        }
        loop {
            let v = p.val()?;
            p.expect(':')?;
            let t = p.ty()?;
            self.def(v, t, p.line)?;
            params.push(v);
            if p.eat(')') {
                return Ok(params);
            }
            p.expect(',')?;
        }
    }
    // TRLC-LINKS: REQ-TC-451
    /// The terminator of block `b` on this line, if it is one (`cbr.pN` also sets the
    /// block's branch probability).
    fn term(&mut self, p: &mut P, b: usize) -> Result<Option<Term>, ParseError> {
        let Some(Tok::Word(w)) = p.peek().cloned() else {
            return Ok(None);
        };
        if w != "cbr" && !w.starts_with("cbr.p") {
            return p.simple_term(&w);
        }
        p.pos += 1;
        if let Some(k) = p.cbr_prob(&w)? {
            self.f.blocks[b].prob = Some(k);
        }
        Ok(Some(p.cond_br()?))
    }
    // TRLC-LINKS: REQ-TC-451
    /// An instruction: `[%r: T =] OPCODE[.SUFFIX..] OPERANDS`.
    fn inst(&mut self, p: &mut P) -> Result<Inst, ParseError> {
        let (result, ty) = self.inst_result(p)?;
        let full = p.word()?;
        let (op, suffixes) = p.opcode(&full)?;
        let (flags, mut imm) = p.suffixes(&suffixes)?;
        let args = p.operands(op, &mut imm)?;
        p.end()?;
        Ok(Inst {
            result,
            ty,
            op,
            flags,
            imm,
            args,
        })
    }
    // TRLC-LINKS: REQ-TC-451
    /// `%r: T =` before an instruction, if there.
    fn inst_result(&mut self, p: &mut P) -> Result<(Option<Value>, Option<Type>), ParseError> {
        if !matches!(p.peek(), Some(Tok::Val(_))) {
            return Ok((None, None));
        }
        let v = p.val()?;
        p.expect(':')?;
        let t = p.ty()?;
        p.expect('=')?;
        self.def(v, t, p.line)?;
        Ok((Some(v), Some(t)))
    }
    // TRLC-LINKS: REQ-TC-451
    /// The function after its `}` on line `i`: every block terminated; gaps in the
    /// numbering (values deleted by a pass) get a placeholder type, and the verifier rejects
    /// any use of an undefined value.
    fn finish(self, i: usize) -> Result<(Function, usize), ParseError> {
        if self.cur.is_some() && !self.has_term {
            return Err(ParseError {
                line: i,
                msg: "last block has no terminator".into(),
            });
        }
        let mut f = self.f;
        f.values = self
            .defined
            .iter()
            .map(|t| t.unwrap_or(Type::I32))
            .collect();
        Ok((f, i))
    }
}
