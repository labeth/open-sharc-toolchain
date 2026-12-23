// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The preprocessor: translation phases 1-4 (C11 5.1.1.2, 6.10).
//!
//! Macro expansion follows the classic hide-set algorithm (D. Prosser):
//! every token carries the set of macro names that must not be expanded
//! again when it is rescanned, which gives exactly the rescanning rules of
//! 6.10.3.4 including the examples of 6.10.3.5.

mod expr;
pub mod lexer;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::diag::{Diags, FileId, FileTable, Level, Loc};
use crate::headers;
use crate::Options;

/// Kind of a preprocessing token (6.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TokenKind {
    /// Identifier or keyword.
    Ident,
    /// pp-number (integer, floating or fixed-point constant spelling).
    Number,
    /// Character constant, with prefix and quotes.
    Char,
    /// String literal, with prefix and quotes.
    Str,
    /// Punctuator (digraphs are canonicalised, e.g. `<:` becomes `[`).
    Punct,
    /// Any other single non-white-space character.
    Other,
    /// A `#pragma` directive or `_Pragma` operator; `text` holds the
    /// pragma's tokens after the word `pragma`, separated by single spaces.
    Pragma,
    /// Internal placemarker used during `##` processing (never output).
    Placemarker,
}

/// Set of macro names a token must not be expanded by (internal).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HideSet(Option<Rc<Vec<Rc<str>>>>);

impl HideSet {
    // TRLC-LINKS: REQ-TC-051
    fn contains(&self, n: &str) -> bool {
        self.0.as_ref().is_some_and(|v| v.iter().any(|x| &**x == n))
    }
    // TRLC-LINKS: REQ-TC-051
    fn with(&self, n: &Rc<str>) -> HideSet {
        if self.contains(n) {
            return self.clone();
        }
        let mut v: Vec<Rc<str>> = self.0.as_ref().map(|v| (**v).clone()).unwrap_or_default();
        v.push(n.clone());
        HideSet(Some(Rc::new(v)))
    }
    // TRLC-LINKS: REQ-TC-051
    fn union(&self, o: &HideSet) -> HideSet {
        // The same set as adding `o`'s names one by one, without a copy per name: expansion
        // unions every token it produces (REQ-TC-923).
        match (&self.0, &o.0) {
            (_, None) => return self.clone(),
            (None, _) => return o.clone(),
            (Some(a), Some(b)) if Rc::ptr_eq(a, b) => return self.clone(),
            _ => {}
        }
        let mut r = self.clone();
        if let Some(v) = &o.0 {
            for n in v.iter() {
                r = r.with(n);
            }
        }
        r
    }
    // TRLC-LINKS: REQ-TC-051
    fn intersect(&self, o: &HideSet) -> HideSet {
        match (&self.0, &o.0) {
            (Some(a), Some(_)) => {
                let v: Vec<Rc<str>> = a.iter().filter(|n| o.contains(n)).cloned().collect();
                if v.is_empty() {
                    HideSet(None)
                } else {
                    HideSet(Some(Rc::new(v)))
                }
            }
            _ => HideSet(None),
        }
    }
}

/// A preprocessing token.
#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    /// Token kind.
    pub kind: TokenKind,
    /// Spelling (for `Pragma`, the pragma text).
    pub text: String,
    /// Presumed location used for diagnostics and debug information: for
    /// tokens produced by macro expansion, the outermost invocation.
    pub loc: Loc,
    /// Where the token's text was written (inside a macro definition for
    /// expanded tokens).
    pub spelling: Loc,
    /// White space precedes the token.
    pub space: bool,
    /// First token on a source line.
    pub bol: bool,
    /// Hide set (internal to macro expansion).
    pub hide: HideSet,
}

impl Token {
    // TRLC-LINKS: REQ-TC-051
    fn is_punct(&self, s: &str) -> bool {
        self.kind == TokenKind::Punct && self.text == s
    }
    // TRLC-LINKS: REQ-TC-051
    fn is_ident(&self, s: &str) -> bool {
        self.kind == TokenKind::Ident && self.text == s
    }
    // TRLC-LINKS: REQ-TC-051
    fn synth(kind: TokenKind, text: impl Into<String>, loc: Loc) -> Token {
        Token {
            kind,
            text: text.into(),
            loc,
            spelling: loc,
            space: false,
            bol: false,
            hide: HideSet::default(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BuiltinMacro {
    File,
    Line,
    Pragma,
}

#[derive(Clone, Debug)]
struct Macro {
    name: Rc<str>,
    function_like: bool,
    params: Vec<String>,
    variadic: bool,
    body: Vec<Token>,
    builtin: Option<BuiltinMacro>,
}

impl Macro {
    // TRLC-LINKS: REQ-TC-051
    fn same_definition(&self, o: &Macro) -> bool {
        let header = (self.function_like, &self.params, self.variadic)
            == (o.function_like, &o.params, o.variadic);
        header
            && self.body.len() == o.body.len()
            && self
                .body
                .iter()
                .zip(&o.body)
                .enumerate()
                .all(|(i, (a, b))| same_body_token(i, a, b))
    }
}

// TRLC-LINKS: REQ-TC-051
/// Body tokens `a` and `b` at index `i` agree (white space before the first does not count).
fn same_body_token(i: usize, a: &Token, b: &Token) -> bool {
    (&a.text, a.kind) == (&b.text, b.kind) && (i == 0 || a.space == b.space)
}

/// The state of one macro body substitution.
struct Subst<'a> {
    m: &'a Macro,
    args: &'a [Vec<Token>],
    inv: &'a Token,
    out: Vec<Token>,
    /// Fully expanded arguments, by parameter index.
    expanded: BTreeMap<usize, Vec<Token>>,
}

/// A file to push: its include directory and its `#pragma once` key.
type Origin = (Option<PathBuf>, Option<String>);

#[derive(Clone, Debug)]
struct Cond {
    /// Current group is being processed.
    active: bool,
    /// Some group of this conditional has already been taken.
    taken: bool,
    /// Enclosing region is active.
    parent_active: bool,
    seen_else: bool,
    loc: Loc,
}

struct FileState {
    toks: Vec<Token>,
    pos: usize,
    /// Directory for `#include "..."` lookups.
    dir: Option<PathBuf>,
    /// Real file id (as lexed).
    real: FileId,
    /// Presumed file id (after `#line`).
    presumed: FileId,
    /// Added to the real line to get the presumed line.
    line_delta: i64,
    conds: Vec<Cond>,
    once_key: Option<String>,
}

/// The preprocessor state.
pub struct Preprocessor<'o> {
    opts: &'o Options,
    /// File-name table for all locations.
    pub files: FileTable,
    /// Diagnostics.
    pub diags: Diags,
    macros: BTreeMap<String, Macro>,
    stack: Vec<FileState>,
    /// Token streams: index 0 is backed by the file stack; nested streams
    /// (argument pre-expansion, `#if` lines) are self-contained.
    streams: Vec<Vec<Token>>,
    once: BTreeSet<String>,
    /// `#if` evaluation mode: `defined` is an operator.
    in_if: bool,
    /// Tokens macro expansion has produced or collected as arguments so far, at every level
    /// of a nested expansion (REQ-TC-923).
    work: usize,
    /// Source tokens lexed so far (all files).
    seen: usize,
    /// Argument pre-expansions in progress (REQ-TC-923).
    nesting: usize,
    /// An expansion bound was exceeded: that one error is reported, nothing more is
    /// preprocessed and the unit is not parsed (REQ-TC-923).
    pub fatal: bool,
}

const MAX_INCLUDE_DEPTH: usize = 200;

/// The tokens macro expansion may produce, and collect as arguments, in one translation
/// unit, counting every level of a nested expansion: this many plus [`PP_WORK_PER_TOKEN`] per
/// source token (REQ-TC-923). Macros that use another macro more than once double with every
/// level, so without a bound a few `#define`s take unbounded time and memory. The programs of
/// the repository need under 6000.
const PP_MAX_WORK: usize = 1 << 17;
const PP_WORK_PER_TOKEN: usize = 16;

/// The deepest nesting of macro invocations in macro arguments (REQ-TC-923): each level
/// pre-expands its arguments recursively.
const PP_MAX_NESTING: usize = 256;

impl<'o> Preprocessor<'o> {
    // TRLC-LINKS: REQ-TC-051
    /// Creates a preprocessor with the predefined macros and command-line
    /// definitions of `opts`.
    pub fn new(opts: &'o Options) -> Self {
        let mut p = Preprocessor {
            opts,
            files: FileTable::default(),
            diags: Diags::default(),
            macros: BTreeMap::new(),
            stack: Vec::new(),
            streams: vec![Vec::new()],
            once: BTreeSet::new(),
            in_if: false,
            work: 0,
            seen: 0,
            nesting: 0,
            fatal: false,
        };
        let cmdline = p.files.intern("<command line>");
        let pre = command_line_source(opts);
        p.add_builtin_macros();
        let (toks, errs) = lexer::lex(&pre, cmdline, false);
        for (l, m) in errs {
            p.error(l, m);
        }
        p.push_file(toks, cmdline, (None, None));
        // Run the command-line "file": it only holds directives.
        while let Some(t) = p.next_expanded() {
            p.error(
                t.loc,
                format!("unexpected token '{}' in command-line definitions", t.text),
            );
        }
        p
    }

    // TRLC-LINKS: REQ-TC-051
    fn add_builtin_macros(&mut self) {
        for (name, b) in [
            ("__FILE__", BuiltinMacro::File),
            ("__LINE__", BuiltinMacro::Line),
            ("_Pragma", BuiltinMacro::Pragma),
        ] {
            self.macros.insert(
                name.into(),
                Macro {
                    name: name.into(),
                    function_like: false,
                    params: vec![],
                    variadic: false,
                    body: vec![],
                    builtin: Some(b),
                },
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn error(&mut self, loc: Loc, m: impl Into<String>) {
        if !self.fatal {
            self.diags.emit(&self.files, (Level::Error, loc), m);
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn warn(&mut self, loc: Loc, m: impl Into<String>) {
        if !self.fatal {
            self.diags.emit(&self.files, (Level::Warning, loc), m);
        }
    }

    // TRLC-LINKS: REQ-TC-923
    /// An expansion bound exceeded at `loc` (REQ-TC-923): one error `msg`, and preprocessing
    /// stops.
    fn stop(&mut self, loc: Loc, msg: &str) {
        self.error(loc, msg);
        self.fatal = true;
    }

    // TRLC-LINKS: REQ-TC-923
    /// Counts `n` tokens of expansion at `loc` against [`PP_MAX_WORK`] (`false` beyond it).
    fn spend(&mut self, n: usize, loc: Loc) -> bool {
        let over = n > self.room();
        self.work = self.work.saturating_add(n);
        if over {
            self.stop(
                loc,
                "macro expansion too large (macros that use each other repeatedly)",
            );
        }
        !self.fatal
    }

    // TRLC-LINKS: REQ-TC-923
    /// The tokens of expansion still allowed by [`PP_MAX_WORK`].
    fn room(&self) -> usize {
        PP_MAX_WORK
            .saturating_add(self.seen.saturating_mul(PP_WORK_PER_TOKEN))
            .saturating_sub(self.work)
    }

    // TRLC-LINKS: REQ-TC-051
    fn push_file(&mut self, toks: Vec<Token>, id: FileId, (dir, once_key): Origin) {
        self.seen = self.seen.saturating_add(toks.len());
        self.stack.push(FileState {
            toks,
            pos: 0,
            dir,
            real: id,
            presumed: id,
            line_delta: 0,
            conds: vec![],
            once_key,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// Preprocesses a main source file; returns the output tokens.
    pub fn run(&mut self, src: &str, file: &str) -> Vec<Token> {
        let id = self.files.intern(file);
        let (toks, errs) = lexer::lex(src, id, self.opts.trigraphs);
        for (l, m) in errs {
            self.error(l, m);
        }
        let dir = Path::new(file).parent().map(|p| p.to_path_buf());
        self.push_file(toks, id, (dir, Some(file.to_string())));
        let mut out = Vec::new();
        while let Some(t) = self.next_expanded() {
            if t.kind != TokenKind::Placemarker {
                out.push(t);
            }
        }
        out
    }

    // ---------------------------------------------------------------
    // File-level token reading, directives and conditional inclusion.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn presume(fs: &FileState, mut t: Token) -> Token {
        if fs.presumed != fs.real || fs.line_delta != 0 {
            t.loc.file = fs.presumed;
            t.loc.line = (t.loc.line as i64 + fs.line_delta).max(1) as u32;
            t.spelling = t.loc;
        }
        t
    }

    // TRLC-LINKS: REQ-TC-051
    fn skipping(&self) -> bool {
        self.stack
            .last()
            .and_then(|f| f.conds.last())
            .is_some_and(|c| !c.active)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Next token of the current file line, or `None` at end of line.
    fn line_tok(&mut self) -> Option<Token> {
        let fs = self.stack.last_mut()?;
        let t = fs.toks.get(fs.pos)?;
        if t.bol {
            return None;
        }
        let t = t.clone();
        fs.pos += 1;
        Some(Self::presume(fs, t))
    }

    // TRLC-LINKS: REQ-TC-051
    fn rest_of_line(&mut self) -> Vec<Token> {
        let mut v = Vec::new();
        while let Some(t) = self.line_tok() {
            v.push(t);
        }
        v
    }

    // TRLC-LINKS: REQ-TC-051
    /// The next token of the file stack, popping finished files; `None` when it is empty.
    fn next_stack_token(&mut self) -> Option<Token> {
        loop {
            let fs = self.stack.last_mut()?;
            if let Some(t) = fs.toks.get(fs.pos).cloned() {
                fs.pos += 1;
                return Some(Self::presume(fs, t));
            }
            let fs = self.stack.pop().unwrap();
            for c in &fs.conds {
                self.error(c.loc, "unterminated conditional directive");
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Returns the next token from the file stack (directives processed).
    fn next_file_token(&mut self) -> Option<Token> {
        loop {
            let t = self.next_stack_token()?;
            let out = if t.bol && t.is_punct("#") {
                self.directive(t.loc)
            } else {
                (!self.skipping()).then_some(t)
            };
            if out.is_some() {
                return out;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Processes one directive; returns a pragma token if it was `#pragma`.
    fn directive(&mut self, hash_loc: Loc) -> Option<Token> {
        let name = self.line_tok()?; // None: null directive
        let skipping = self.skipping();
        match name.text.as_str() {
            "if" | "ifdef" | "ifndef" => self.open_cond(&name, hash_loc, skipping),
            "elif" | "else" | "endif" => self.cond_directive(&name),
            _ if skipping => {
                self.rest_of_line();
            }
            "pragma" => {
                let toks = self.rest_of_line();
                return self.pragma(toks, hash_loc);
            }
            _ => self.other_directive(&name),
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// The directives other than the conditionals and `#pragma`, in an active group.
    fn other_directive(&mut self, name: &Token) {
        match name.text.as_str() {
            "define" => self.define(),
            "undef" => self.undef(name.loc),
            "include" | "include_next" => self.include(name.loc),
            "line" => self.line_directive(name.loc),
            "error" | "warning" => self.message(name),
            "ident" | "sccs" => {
                self.rest_of_line();
            }
            _ => self.unknown_directive(name),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn push_cond(&mut self, c: Cond) {
        self.stack.last_mut().unwrap().conds.push(c);
    }

    // TRLC-LINKS: REQ-TC-051
    /// `#if`, `#ifdef` or `#ifndef` (in a skipped group only nesting is tracked).
    fn open_cond(&mut self, name: &Token, hash_loc: Loc, skipping: bool) {
        if skipping {
            self.rest_of_line();
            self.push_cond(Cond {
                active: false,
                taken: true,
                parent_active: false,
                seen_else: false,
                loc: hash_loc,
            });
            return;
        }
        let v = if name.text == "if" {
            self.eval_if(name.loc)
        } else {
            self.ifdef(name)
        };
        self.push_cond(Cond {
            active: v,
            taken: v,
            parent_active: true,
            seen_else: false,
            loc: hash_loc,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// The condition of `#ifdef` or `#ifndef`.
    fn ifdef(&mut self, name: &Token) -> bool {
        let n = &name.text;
        let toks = self.rest_of_line();
        let Some(t) = toks.first().filter(|t| t.kind == TokenKind::Ident) else {
            self.error(name.loc, format!("macro name missing in #{n}"));
            return false;
        };
        self.warn_extra(&toks, n);
        let d = self.macros.contains_key(&t.text);
        d == (n == "ifdef")
    }

    // TRLC-LINKS: REQ-TC-051
    /// Warns about tokens after the operand of `#what`.
    fn warn_extra(&mut self, toks: &[Token], what: &str) {
        if let Some(t) = toks.get(1) {
            self.warn(t.loc, format!("extra tokens at end of #{what} directive"));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Warns about tokens after `#else` or `#endif` unless the enclosing group is skipped.
    fn warn_extra_outer(&mut self, rest: &[Token], what: &str) {
        let outer = self
            .stack
            .last()
            .unwrap()
            .conds
            .last()
            .is_some_and(|c| c.parent_active);
        if let (Some(t), true) = (rest.first(), outer) {
            self.warn(t.loc, format!("extra tokens at end of #{what} directive"));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn cond_directive(&mut self, name: &Token) {
        match name.text.as_str() {
            "elif" => self.elif(name),
            "else" => self.else_directive(name),
            _ => self.endif(name),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn elif(&mut self, name: &Token) {
        let Some(c) = self.stack.last().unwrap().conds.last().cloned() else {
            self.rest_of_line();
            self.error(name.loc, "#elif without #if");
            return;
        };
        if c.seen_else {
            self.error(name.loc, "#elif after #else");
        }
        let v = if c.parent_active && !c.taken {
            self.eval_if(name.loc)
        } else {
            self.rest_of_line();
            false
        };
        let c = self.stack.last_mut().unwrap().conds.last_mut().unwrap();
        c.active = v;
        c.taken |= v;
    }

    // TRLC-LINKS: REQ-TC-051
    fn else_directive(&mut self, name: &Token) {
        let rest = self.rest_of_line();
        self.warn_extra_outer(&rest, "else");
        let Some(c) = self.stack.last_mut().unwrap().conds.last_mut() else {
            self.error(name.loc, "#else without #if");
            return;
        };
        let dup = c.seen_else;
        c.seen_else = true;
        c.active = c.parent_active && !c.taken;
        c.taken = true;
        if dup {
            self.error(name.loc, "#else after #else");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn endif(&mut self, name: &Token) {
        let rest = self.rest_of_line();
        self.warn_extra_outer(&rest, "endif");
        if self.stack.last_mut().unwrap().conds.pop().is_none() {
            self.error(name.loc, "#endif without #if");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn undef(&mut self, loc: Loc) {
        let toks = self.rest_of_line();
        let Some(t) = toks.first().filter(|t| t.kind == TokenKind::Ident) else {
            self.error(loc, "macro name missing in #undef");
            return;
        };
        if t.text == "defined" {
            self.error(t.loc, "\"defined\" cannot be used as a macro name");
        }
        self.macros.remove(&t.text);
        self.warn_extra(&toks, "undef");
    }

    // TRLC-LINKS: REQ-TC-051
    /// `#error` or `#warning`.
    fn message(&mut self, name: &Token) {
        let toks = self.rest_of_line();
        let msg = format!("#{} {}", name.text, spell(&toks));
        if name.text == "error" {
            self.error(name.loc, msg);
        } else {
            self.warn(name.loc, msg);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn unknown_directive(&mut self, name: &Token) {
        if name.kind == TokenKind::Number {
            // GNU line marker "# 12 "file"": treat like #line.
            self.stack.last_mut().unwrap().pos -= 1;
            self.line_directive(name.loc);
            return;
        }
        self.rest_of_line();
        self.error(
            name.loc,
            format!("invalid preprocessing directive #{}", name.text),
        );
    }

    // TRLC-LINKS: REQ-TC-051
    fn pragma(&mut self, toks: Vec<Token>, loc: Loc) -> Option<Token> {
        if toks.len() == 1 && toks[0].is_ident("once") {
            if let Some(k) = self.stack.last().and_then(|f| f.once_key.clone()) {
                self.once.insert(k);
            }
            return None;
        }
        let text = toks
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        let mut t = Token::synth(TokenKind::Pragma, text, loc);
        t.bol = true;
        Some(t)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The operand of `defined` at `raw[i]` (`defined X` or `defined ( X )`) and the number
    /// of tokens taken; no name when it is malformed.
    fn defined_operand(raw: &[Token], i: usize) -> (Option<String>, usize) {
        let ident = |t: &Token| t.kind == TokenKind::Ident;
        if raw.get(i + 1).is_some_and(|t| t.is_punct("(")) {
            return match (raw.get(i + 2), raw.get(i + 3)) {
                (Some(n), Some(r)) if ident(n) && r.is_punct(")") => (Some(n.text.clone()), 4),
                _ => (None, 1),
            };
        }
        match raw.get(i + 1) {
            Some(n) if ident(n) => (Some(n.text.clone()), 2),
            _ => (None, 1),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Replaces each `defined` operation of an `#if` line by 1 or 0; `None` after an error.
    fn resolve_defined(&mut self, raw: &[Token]) -> Option<Vec<Token>> {
        let mut toks = Vec::new();
        let mut i = 0;
        while i < raw.len() {
            let t = &raw[i];
            if !t.is_ident("defined") {
                toks.push(t.clone());
                i += 1;
                continue;
            }
            let (name, adv) = Self::defined_operand(raw, i);
            let Some(n) = name else {
                self.error(t.loc, "operator \"defined\" requires an identifier");
                return None;
            };
            let v = if self.macros.contains_key(&n) {
                "1"
            } else {
                "0"
            };
            toks.push(Token::synth(TokenKind::Number, v, t.loc));
            i += adv;
        }
        Some(toks)
    }

    // TRLC-LINKS: REQ-TC-051
    fn eval_if(&mut self, loc: Loc) -> bool {
        let raw = self.rest_of_line();
        // Resolve `defined` before expansion.
        let Some(toks) = self.resolve_defined(&raw) else {
            return false;
        };
        self.in_if = true;
        let exp = self.expand_isolated(toks);
        self.in_if = false;
        if self.fatal {
            return false;
        }
        let toks: Vec<Token> = exp
            .into_iter()
            .filter(|t| t.kind != TokenKind::Placemarker)
            .map(|t| {
                if t.kind == TokenKind::Ident {
                    Token::synth(TokenKind::Number, "0", t.loc)
                } else {
                    t
                }
            })
            .collect();
        match expr::eval(&toks, loc) {
            Ok(v) => v,
            Err((l, m)) => {
                self.error(l, m);
                false
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The name of a `#define`; `None` (the line consumed) after an error.
    fn define_name(&mut self) -> Option<Token> {
        let Some(name) = self.line_tok() else {
            let l = self
                .stack
                .last()
                .map(|f| f.toks[f.pos - 1].loc)
                .unwrap_or_default();
            self.error(l, "macro name missing in #define");
            return None;
        };
        let msg = if name.kind != TokenKind::Ident {
            "macro names must be identifiers".to_string()
        } else if matches!(name.text.as_str(), "defined" | "__VA_ARGS__") {
            format!("\"{}\" cannot be used as a macro name", name.text)
        } else {
            return Some(name);
        };
        self.rest_of_line();
        self.error(name.loc, msg);
        None
    }

    // TRLC-LINKS: REQ-TC-051
    fn define(&mut self) {
        let Some(name) = self.define_name() else {
            return;
        };
        let mut toks = self.rest_of_line();
        let mut m = Macro {
            name: name.text.as_str().into(),
            function_like: false,
            params: vec![],
            variadic: false,
            body: vec![],
            builtin: None,
        };
        if toks.first().is_some_and(|t| t.is_punct("(") && !t.space) {
            m.function_like = true;
            let Some(n) = self.macro_params(&mut m, &toks, name.loc) else {
                return;
            };
            toks.drain(..n);
        }
        for t in &mut toks {
            t.bol = false;
        }
        if let Some(t) = toks.first_mut() {
            t.space = false;
        }
        if !self.body_ok(&m, &toks, name.loc) {
            return;
        }
        self.warn_va_args(&m, &toks);
        m.body = toks;
        self.warn_redefinition(&name, &m);
        self.macros.insert(name.text, m);
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parses the parameter list of a function-like macro (`toks[0]` is the `(`) into `m`:
    /// the number of tokens it takes, or `None` after an error.
    fn macro_params(&mut self, m: &mut Macro, toks: &[Token], loc: Loc) -> Option<usize> {
        let mut i = 1;
        let mut expect_param = true;
        while i < toks.len() {
            let t = &toks[i];
            i += 1;
            if closes_params(m, t, expect_param) {
                return Some(i);
            }
            match Self::param_step(m, t, expect_param) {
                ParamStep::Next(e) => expect_param = e,
                ParamStep::Duplicate => {
                    self.error(t.loc, format!("duplicate macro parameter \"{}\"", t.text));
                    return None;
                }
                ParamStep::Stop => break,
            }
        }
        self.error(loc, "invalid macro parameter list");
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// Takes parameter-list token `t` into `m`.
    fn param_step(m: &mut Macro, t: &Token, expect_param: bool) -> ParamStep {
        if !expect_param {
            return after_param(m, t);
        }
        if t.is_punct("...") {
            m.variadic = true;
            return ParamStep::Next(false);
        }
        if t.kind != TokenKind::Ident || m.variadic {
            return ParamStep::Stop;
        }
        if m.params.contains(&t.text) {
            return ParamStep::Duplicate;
        }
        m.params.push(t.text.clone());
        ParamStep::Next(false)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Checks the constraints on a replacement list (6.10.3.2p1, 6.10.3.3p1).
    fn body_ok(&mut self, m: &Macro, toks: &[Token], loc: Loc) -> bool {
        if paste_at_end(toks) {
            self.error(loc, "'##' cannot appear at either end of a macro expansion");
            return false;
        }
        if !m.function_like {
            return true;
        }
        let bad = toks
            .iter()
            .enumerate()
            .find(|&(i, t)| t.is_punct("#") && !stringizes_param(m, toks.get(i + 1)));
        if let Some((_, t)) = bad {
            self.error(t.loc, "'#' is not followed by a macro parameter");
            return false;
        }
        true
    }

    // TRLC-LINKS: REQ-TC-051
    fn warn_va_args(&mut self, m: &Macro, toks: &[Token]) {
        if m.variadic {
            return;
        }
        if let Some(t) = toks.iter().find(|t| t.is_ident("__VA_ARGS__")) {
            self.warn(
                t.loc,
                "__VA_ARGS__ can only appear in the expansion of a C99 variadic macro",
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn warn_redefinition(&mut self, name: &Token, m: &Macro) {
        let Some(old) = self.macros.get(&name.text) else {
            return;
        };
        let msg = if old.builtin.is_some() {
            format!("redefining builtin macro \"{}\"", name.text)
        } else if !old.same_definition(m) {
            format!("\"{}\" redefined", name.text)
        } else {
            return;
        };
        self.warn(name.loc, msg);
    }

    // TRLC-LINKS: REQ-TC-051
    fn line_directive(&mut self, loc: Loc) {
        let raw = self.rest_of_line();
        let toks = self.expand_isolated(raw);
        let toks: Vec<Token> = toks
            .into_iter()
            .filter(|t| t.kind != TokenKind::Placemarker)
            .collect();
        let Some(n) = toks
            .first()
            .filter(|t| t.kind == TokenKind::Number && t.text.chars().all(|c| c.is_ascii_digit()))
        else {
            self.error(loc, "#line directive requires a simple digit sequence");
            return;
        };
        let Ok(line) = n.text.parse::<i64>() else {
            self.error(loc, "line number out of range");
            return;
        };
        let file = match toks.get(1) {
            Some(t) if t.kind == TokenKind::Str => {
                match crate::literal::parse_string(&t.text, crate::literal::Encoding::Plain) {
                    Ok(v) => Some(
                        v.iter()
                            .filter_map(|&c| char::from_u32(c))
                            .collect::<String>(),
                    ),
                    Err(e) => {
                        self.error(t.loc, e);
                        None
                    }
                }
            }
            Some(t) => {
                self.error(t.loc, "invalid filename in #line directive");
                None
            }
            None => None,
        };
        let fid = file.map(|f| self.files.intern(&f));
        let fs = self.stack.last_mut().unwrap();
        // The next source line (the real line after the directive) gets number `line`.
        let directive_real = loc.line as i64 - fs.line_delta;
        fs.line_delta = line - (directive_real + 1);
        if let Some(f) = fid {
            fs.presumed = f;
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn include(&mut self, loc: Loc) {
        let Some((name, quoted)) = self.include_name(loc) else {
            return;
        };
        if self.stack.len() >= MAX_INCLUDE_DEPTH {
            self.error(loc, "#include nested too deeply");
            return;
        }
        let cands = self.include_candidates(&name, quoted);
        if let Some(c) = cands.into_iter().find(|c| self.has_file(c)) {
            self.include_file(&c, loc);
            return;
        }
        if let Some(src) = headers::builtin_header(&name) {
            self.include_builtin(&name, src);
            return;
        }
        self.error(loc, format!("'{name}' file not found"));
    }

    // TRLC-LINKS: REQ-TC-051
    /// The header name of an `#include` line and whether it was quoted.
    fn include_name(&mut self, loc: Loc) -> Option<(String, bool)> {
        let mut toks = self.rest_of_line();
        if !toks
            .first()
            .is_some_and(|t| t.kind == TokenKind::Str || t.is_punct("<"))
        {
            toks = self
                .expand_isolated(toks)
                .into_iter()
                .filter(|t| t.kind != TokenKind::Placemarker)
                .collect();
        }
        match toks.first() {
            Some(t) if t.kind == TokenKind::Str && !t.text.starts_with(['u', 'U', 'L']) => {
                Some((t.text[1..t.text.len() - 1].to_string(), true))
            }
            Some(t) if t.is_punct("<") => self.angle_name(&toks[1..], loc).map(|s| (s, false)),
            _ => {
                self.error(loc, "#include expects \"FILENAME\" or <FILENAME>");
                None
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The header name of `<` tokens `>` from the tokens after the `<`.
    fn angle_name(&mut self, toks: &[Token], loc: Loc) -> Option<String> {
        let Some(close) = toks.iter().position(|t| t.is_punct(">")) else {
            self.error(loc, "missing terminating > character");
            return None;
        };
        let mut s = String::new();
        for t in &toks[..close] {
            if t.space && !s.is_empty() {
                s.push(' ');
            }
            s.push_str(&t.text);
        }
        Some(s)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Search order: the including file's directory (quoted form only), the include
    /// directories (the built-in headers come after them).
    fn include_candidates(&self, name: &str, quoted: bool) -> Vec<PathBuf> {
        let mut cands: Vec<PathBuf> = Vec::new();
        if quoted {
            match self.stack.last().and_then(|f| f.dir.clone()) {
                Some(d) => cands.push(d.join(name)),
                None => cands.push(PathBuf::from(name)),
            }
        }
        for d in &self.opts.include_dirs {
            cands.push(d.join(name));
        }
        cands
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1570
    fn has_file(&self, c: &Path) -> bool {
        match &self.opts.files {
            Some(m) => m.contains_key(c),
            None => c.is_file(),
        }
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1570
    fn read_file(&self, c: &Path) -> std::io::Result<String> {
        match &self.opts.files {
            Some(m) => Ok(m.get(c).cloned().unwrap_or_default()),
            None => std::fs::read_to_string(c),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn include_file(&mut self, c: &Path, loc: Loc) {
        let key = c.to_string_lossy().to_string();
        if self.once.contains(&key) {
            return;
        }
        match self.read_file(c) {
            Ok(src) => {
                let id = self.files.intern(&key);
                let (toks, errs) = lexer::lex(&src, id, self.opts.trigraphs);
                for (l, m) in errs {
                    self.error(l, m);
                }
                self.push_file(toks, id, (c.parent().map(|p| p.to_path_buf()), Some(key)));
            }
            Err(e) => self.error(loc, format!("cannot read '{}': {e}", c.display())),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn include_builtin(&mut self, name: &str, src: &str) {
        let key = format!("<builtin>/{name}");
        if self.once.contains(&key) {
            return;
        }
        let id = self.files.intern(&key);
        let (toks, _) = lexer::lex(src, id, false);
        self.push_file(toks, id, (None, Some(key)));
    }

    // ---------------------------------------------------------------
    // Macro expansion.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    /// Next raw token of the current stream (not expanded).
    fn next_tok(&mut self) -> Option<Token> {
        if let Some(t) = self.streams.last_mut().unwrap().pop() {
            return Some(t);
        }
        if self.streams.len() == 1 {
            return self.next_file_token();
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    fn push_back(&mut self, t: Token) {
        self.streams.last_mut().unwrap().push(t);
    }

    // TRLC-LINKS: REQ-TC-051
    fn push_all(&mut self, toks: Vec<Token>) {
        let s = self.streams.last_mut().unwrap();
        s.extend(toks.into_iter().rev());
    }

    // TRLC-LINKS: REQ-TC-051
    /// Next fully macro-expanded token of the current stream.
    fn next_expanded(&mut self) -> Option<Token> {
        loop {
            if self.fatal {
                return None;
            }
            let t = self.next_tok()?;
            if t.kind != TokenKind::Ident {
                return Some(t);
            }
            if let Some(t) = self.try_expand(t) {
                return Some(t);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Fully expands a token list in isolation (no file reads).
    fn expand_isolated(&mut self, toks: Vec<Token>) -> Vec<Token> {
        if self.nesting >= PP_MAX_NESTING {
            if let Some(t) = toks.first() {
                let l = t.loc;
                self.stop(l, "macro invocations nested too deeply in macro arguments");
            }
            return Vec::new();
        }
        self.nesting += 1;
        self.streams.push(toks.into_iter().rev().collect());
        let mut out = Vec::new();
        while let Some(t) = self.next_expanded() {
            out.push(t);
        }
        self.streams.pop();
        self.nesting -= 1;
        out
    }

    // TRLC-LINKS: REQ-TC-051
    /// Tries to expand identifier `t`. Returns `Some(t)` when it is not a
    /// macro invocation; `None` when the expansion was pushed back onto the
    /// stream.
    fn try_expand(&mut self, t: Token) -> Option<Token> {
        if t.hide.contains(&t.text) {
            return Some(t);
        }
        if self.in_if && t.text == "defined" {
            return Some(t);
        }
        let Some(m) = self.macros.get(&t.text).cloned() else {
            return Some(t);
        };
        if let Some(b) = m.builtin {
            return self.builtin(b, t);
        }
        if !m.function_like {
            let hs = t.hide.with(&m.name);
            let body = self.substitute(&m, &[], &t);
            self.push_expansion(body, &hs, &t);
            return None;
        }
        // Function-like: requires a following '('.
        let Some(next) = self.next_tok() else {
            return Some(t);
        };
        if !next.is_punct("(") {
            self.push_back(next);
            return Some(t);
        }
        let (args, rparen) = self.collect_args(&m, &t)?;
        let hs = t.hide.intersect(&rparen.hide).with(&m.name);
        let body = self.substitute(&m, &args, &t);
        self.push_expansion(body, &hs, &t);
        None
    }

    // TRLC-LINKS: REQ-TC-923
    /// Pushes the expansion `body` of invocation `inv` back onto the stream for rescanning,
    /// unless it exceeds the expansion bound (REQ-TC-923).
    fn push_expansion(&mut self, body: Vec<Token>, hs: &HideSet, inv: &Token) {
        if self.spend(body.len(), inv.loc) {
            let out = self.finish_expansion(body, hs, inv);
            self.push_all(out);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn finish_expansion(&self, body: Vec<Token>, hs: &HideSet, inv: &Token) -> Vec<Token> {
        let mut out: Vec<Token> = body
            .into_iter()
            .map(|mut b| {
                b.hide = b.hide.union(hs);
                b.loc = inv.loc;
                b.bol = false;
                b
            })
            .collect();
        if let Some(f) = out.first_mut() {
            f.space = inv.space;
            f.bol = inv.bol;
        }
        out
    }

    // TRLC-LINKS: REQ-TC-051
    fn builtin(&mut self, b: BuiltinMacro, t: Token) -> Option<Token> {
        match b {
            BuiltinMacro::File => {
                let mut text = String::from("\"");
                push_escaped(&mut text, self.files.name(t.loc.file));
                text.push('"');
                Some(Token {
                    kind: TokenKind::Str,
                    text,
                    ..t
                })
            }
            BuiltinMacro::Line => Some(Token {
                kind: TokenKind::Number,
                text: t.loc.line.to_string(),
                ..t
            }),
            BuiltinMacro::Pragma => self.pragma_operator(t),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `_Pragma ( string-literal )` (6.10.9) as a pragma token.
    fn pragma_operator(&mut self, t: Token) -> Option<Token> {
        let mut got = Vec::new();
        if !self.pragma_operand(&mut got) {
            self.error(t.loc, "_Pragma takes a parenthesized string literal");
            for g in got.into_iter().rev() {
                self.push_back(g);
            }
            return None;
        }
        let d = destringize(&got[1].text);
        let toks = lexer::lex_fragment(&d, t.loc).unwrap_or_default();
        let text = toks
            .iter()
            .map(|t| t.text.as_str())
            .collect::<Vec<_>>()
            .join(" ");
        Some(Token {
            kind: TokenKind::Pragma,
            text,
            hide: HideSet::default(),
            ..t
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// Reads `( string-literal )` into `got`: whether all of it was there.
    fn pragma_operand(&mut self, got: &mut Vec<Token>) -> bool {
        let Some(lp) = self.next_tok() else {
            return false;
        };
        let is_lp = lp.is_punct("(");
        got.push(lp);
        if !is_lp {
            return false;
        }
        // The operand may come from macro expansion (6.10.9, e.g.
        // `_Pragma(STR(loop_count(16)))` with `#define STR(x) #x`).
        let Some(s) = self.next_expanded() else {
            return false;
        };
        let is_s = s.kind == TokenKind::Str;
        got.push(s);
        if !is_s {
            return false;
        }
        let Some(rp) = self.next_tok() else {
            return false;
        };
        let ok = rp.is_punct(")");
        got.push(rp);
        ok
    }

    // TRLC-LINKS: REQ-TC-051
    /// Collects macro arguments after the '('. Returns the argument token
    /// lists (variadic arguments joined) and the closing parenthesis.
    fn collect_args(&mut self, m: &Macro, inv: &Token) -> Option<(Vec<Vec<Token>>, Token)> {
        let (mut args, rparen) = self.read_args(m, inv)?;
        drop_empty_arg(m, &mut args);
        if !self.check_arg_count(m, inv, &mut args) {
            return None;
        }
        Some((args, rparen))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Reads the argument tokens up to the closing parenthesis.
    fn read_args(&mut self, m: &Macro, inv: &Token) -> Option<(Vec<Vec<Token>>, Token)> {
        let mut args: Vec<Vec<Token>> = vec![vec![]];
        let mut depth = 0;
        loop {
            let Some(t) = self.next_tok() else {
                self.error(
                    inv.loc,
                    format!("unterminated argument list invoking macro \"{}\"", m.name),
                );
                return None;
            };
            if t.kind == TokenKind::Pragma {
                // A pragma inside macro arguments is kept as-is (rare).
                continue;
            }
            if !self.spend(1, inv.loc) {
                return None;
            }
            let t = arg_token(t);
            match (depth, arg_separator(m, &args, &t)) {
                (0, Some(true)) => return Some((args, t)),
                (0, Some(false)) => args.push(vec![]),
                _ => {
                    depth += paren_delta(&t);
                    args.last_mut().unwrap().push(t);
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Checks the number of arguments (adding an empty variadic part when it is missing).
    fn check_arg_count(&mut self, m: &Macro, inv: &Token, args: &mut Vec<Vec<Token>>) -> bool {
        let np = m.params.len();
        if !m.variadic {
            if args.len() != np {
                self.error(
                    inv.loc,
                    format!(
                        "macro \"{}\" passed {} arguments, but takes {}",
                        m.name,
                        args.len(),
                        np
                    ),
                );
            }
            return args.len() == np;
        }
        if args.len() < np {
            self.error(
                inv.loc,
                format!(
                    "macro \"{}\" requires at least {} arguments, but only {} given",
                    m.name,
                    np,
                    args.len()
                ),
            );
            return false;
        }
        if args.len() == np {
            // Missing variadic part entirely (accepted, as by common compilers).
            args.push(vec![]);
        }
        true
    }

    // TRLC-LINKS: REQ-TC-051
    fn param_index(m: &Macro, t: &Token) -> Option<usize> {
        if t.kind != TokenKind::Ident {
            return None;
        }
        if m.variadic && t.text == "__VA_ARGS__" {
            return Some(m.params.len());
        }
        m.params.iter().position(|p| *p == t.text)
    }

    // TRLC-LINKS: REQ-TC-051
    fn substitute(&mut self, m: &Macro, args: &[Vec<Token>], inv: &Token) -> Vec<Token> {
        let mut s = Subst {
            m,
            args,
            inv,
            out: Vec::new(),
            expanded: BTreeMap::new(),
        };
        let mut i = 0;
        let room = self.room();
        while i < m.body.len() {
            i += self.subst_step(&mut s, i);
            if s.out.len() > room {
                // Beyond the bound already: the caller's `spend` reports it.
                break;
            }
        }
        s.out.retain(|t| t.kind != TokenKind::Placemarker);
        s.out
    }

    // TRLC-LINKS: REQ-TC-051
    /// Substitutes at body token `i`; the number of body tokens taken.
    fn subst_step(&mut self, s: &mut Subst, i: usize) -> usize {
        let m = s.m;
        let body = &m.body;
        let t = &body[i];
        // # param
        if let Some(p) = Self::stringized_param(m, i) {
            let mut st = stringize(&s.args[p], s.inv.loc);
            st.space = t.space;
            s.out.push(st);
            return 2;
        }
        // ## operand
        if t.is_punct("##") && i + 1 < body.len() {
            self.paste_operand(s, &body[i + 1]);
            return 2;
        }
        if let Some(p) = Self::param_index(m, t) {
            self.param_operand(s, i, p);
            return 1;
        }
        s.out.push(t.clone());
        1
    }

    // TRLC-LINKS: REQ-TC-051
    /// The parameter stringized by a `#` at body token `i`.
    fn stringized_param(m: &Macro, i: usize) -> Option<usize> {
        if !m.body[i].is_punct("#") {
            return None;
        }
        m.body.get(i + 1).and_then(|n| Self::param_index(m, n))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `## rhs`: pastes the last output token and the right operand.
    fn paste_operand(&mut self, s: &mut Subst, rhs_tok: &Token) {
        let rhs: Vec<Token> = match Self::param_index(s.m, rhs_tok) {
            Some(p) if comma_va_args(s, p) => {
                // GNU extension: `, ## __VA_ARGS__` drops the comma when empty.
                if s.args[p].is_empty() {
                    s.out.pop();
                } else {
                    s.out.extend(s.args[p].iter().cloned());
                }
                return;
            }
            Some(p) => s.args[p].clone(),
            None => vec![rhs_tok.clone()],
        };
        let lhs = s.out.pop();
        match (lhs, rhs.is_empty()) {
            (None, _) => s.out.extend(rhs),
            (Some(l), true) => s.out.push(l),
            (Some(l), false) if l.kind == TokenKind::Placemarker => {
                let mut rhs = rhs;
                rhs[0].space = l.space;
                s.out.extend(rhs);
            }
            (Some(l), false) => self.paste_nonempty(s, l, rhs),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Pastes `l` and the first token of non-empty `rhs` (a placemarker leaves `l`).
    fn paste_nonempty(&mut self, s: &mut Subst, l: Token, rhs: Vec<Token>) {
        let mut it = rhs.into_iter();
        let r = it.next().unwrap();
        if r.kind == TokenKind::Placemarker {
            s.out.push(l);
        } else {
            let p = self.paste(&l, &r, s.inv);
            s.out.extend(p);
        }
        s.out.extend(it);
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parameter `p` at body token `i`: its argument as written before `##`, fully
    /// expanded otherwise.
    fn param_operand(&mut self, s: &mut Subst, i: usize, p: usize) {
        let body = &s.m.body;
        let space = body[i].space;
        let next_is_paste = body.get(i + 1).is_some_and(|n| n.is_punct("##"));
        let mut toks = if next_is_paste {
            paste_arg(&s.args[p], s.inv.loc)
        } else {
            self.expanded_arg(s, p)
        };
        if let Some(f) = toks.first_mut() {
            f.space = space;
        }
        s.out.append(&mut toks);
    }

    // TRLC-LINKS: REQ-TC-051
    fn expanded_arg(&mut self, s: &mut Subst, p: usize) -> Vec<Token> {
        if !s.expanded.contains_key(&p) {
            let e = self.expand_isolated(s.args[p].clone());
            s.expanded.insert(p, e);
        }
        s.expanded[&p].clone()
    }

    // TRLC-LINKS: REQ-TC-051
    fn paste(&mut self, l: &Token, r: &Token, inv: &Token) -> Vec<Token> {
        let s = format!("{}{}", l.text, r.text);
        match lexer::lex_fragment(&s, l.loc) {
            Some(v) if v.len() == 1 => {
                let mut t = v.into_iter().next().unwrap();
                t.space = l.space;
                t.hide = l.hide.clone();
                t.spelling = l.spelling;
                vec![t]
            }
            _ => {
                self.error(
                    inv.loc,
                    format!(
                        "pasting \"{}\" and \"{}\" does not give a valid preprocessing token",
                        l.text, r.text
                    ),
                );
                vec![l.clone(), r.clone()]
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-051
fn stringize(toks: &[Token], loc: Loc) -> Token {
    let mut s = String::from("\"");
    for (i, t) in toks.iter().enumerate() {
        if i > 0 && t.space {
            s.push(' ');
        }
        if matches!(t.kind, TokenKind::Str | TokenKind::Char) {
            push_escaped(&mut s, &t.text);
        } else {
            s.push_str(&t.text);
        }
    }
    s.push('"');
    Token::synth(TokenKind::Str, s, loc)
}

// TRLC-LINKS: REQ-TC-051
/// Appends `text` with `"` and `\` escaped.
fn push_escaped(s: &mut String, text: &str) {
    for c in text.chars() {
        if matches!(c, '"' | '\\') {
            s.push('\\');
        }
        s.push(c);
    }
}

// TRLC-LINKS: REQ-TC-051
/// The text of the string literal `s` with `\"` and `\\` unescaped (the `_Pragma` operand).
fn destringize(s: &str) -> String {
    let body = &s[s.find('"').unwrap() + 1..s.len() - 1];
    let mut d = String::new();
    let mut it = body.chars().peekable();
    while let Some(c) = it.next() {
        if c == '\\' && matches!(it.peek(), Some('"') | Some('\\')) {
            d.push(it.next().unwrap());
        } else {
            d.push(c);
        }
    }
    d
}

// TRLC-LINKS: REQ-TC-051
/// The `#define` lines of the predefined and command-line macros.
fn command_line_source(opts: &Options) -> String {
    let mut pre = String::new();
    for (n, v) in predefined(opts) {
        pre.push_str(&format!("#define {n} {v}\n"));
    }
    for (n, v) in &opts.defines {
        let v = v.as_deref().unwrap_or("1");
        pre.push_str(&format!("#define {n} {v}\n"));
    }
    for n in &opts.undefines {
        pre.push_str(&format!("#undef {n}\n"));
    }
    pre
}

/// One step of a macro parameter list.
enum ParamStep {
    /// Taken; whether a parameter name comes next.
    Next(bool),
    /// A parameter named twice.
    Duplicate,
    /// Not part of a valid list.
    Stop,
}

// TRLC-LINKS: REQ-TC-051
/// A `)` that may end the parameter list at this point.
fn closes_params(m: &Macro, t: &Token, expect_param: bool) -> bool {
    let may_close = !expect_param || m.params.is_empty() || m.variadic;
    t.is_punct(")") && may_close
}

// TRLC-LINKS: REQ-TC-051
/// The token after a parameter: a comma (outside a variadic list) wants another one.
fn after_param(m: &Macro, t: &Token) -> ParamStep {
    if t.is_punct(",") && !m.variadic {
        ParamStep::Next(true)
    } else {
        ParamStep::Stop
    }
}

// TRLC-LINKS: REQ-TC-051
/// `##` at the start or (with more than one token) the end of a replacement list.
fn paste_at_end(toks: &[Token]) -> bool {
    let first = toks.first().is_some_and(|t| t.is_punct("##"));
    let last = toks.len() > 1 && toks.last().is_some_and(|t| t.is_punct("##"));
    first || last
}

// TRLC-LINKS: REQ-TC-051
/// `next` (after a `#`) names a parameter of `m`.
fn stringizes_param(m: &Macro, next: Option<&Token>) -> bool {
    next.is_some_and(|n| n.kind == TokenKind::Ident && is_param_name(m, &n.text))
}

// TRLC-LINKS: REQ-TC-051
fn is_param_name(m: &Macro, s: &str) -> bool {
    m.params.iter().any(|p| p == s) || (m.variadic && s == "__VA_ARGS__")
}

// TRLC-LINKS: REQ-TC-051
/// A macro argument token: a new-line inside the arguments is white space (6.10.3p10).
fn arg_token(mut t: Token) -> Token {
    if t.bol {
        t.space = true;
    }
    t.bol = false;
    t
}

// TRLC-LINKS: REQ-TC-051
/// At depth 0: `Some(true)` for the closing parenthesis, `Some(false)` for a comma that
/// separates arguments (not one inside the variadic part).
fn arg_separator(m: &Macro, args: &[Vec<Token>], t: &Token) -> Option<bool> {
    if t.is_punct(")") {
        Some(true)
    } else if t.is_punct(",") && !(m.variadic && args.len() > m.params.len()) {
        Some(false)
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-051
fn paren_delta(t: &Token) -> i32 {
    if t.is_punct("(") {
        1
    } else if t.is_punct(")") {
        -1
    } else {
        0
    }
}

// TRLC-LINKS: REQ-TC-051
/// `f()` of a macro without parameters has no arguments, not one empty one.
fn drop_empty_arg(m: &Macro, args: &mut Vec<Vec<Token>>) {
    let one_empty = args.len() == 1 && args[0].is_empty();
    if m.params.is_empty() && !m.variadic && one_empty {
        args.clear();
    }
}

// TRLC-LINKS: REQ-TC-051
/// The argument of a parameter before `##`: a placemarker when it is empty.
fn paste_arg(arg: &[Token], loc: Loc) -> Vec<Token> {
    if arg.is_empty() {
        vec![Token::synth(TokenKind::Placemarker, "", loc)]
    } else {
        arg.to_vec()
    }
}

// TRLC-LINKS: REQ-TC-051
/// `, ## __VA_ARGS__` (the GNU comma-dropping form) for parameter `p`.
fn comma_va_args(s: &Subst, p: usize) -> bool {
    s.m.variadic && p == s.m.params.len() && s.out.last().is_some_and(|l| l.is_punct(","))
}

// TRLC-LINKS: REQ-TC-051
fn spell(toks: &[Token]) -> String {
    let mut s = String::new();
    for (i, t) in toks.iter().enumerate() {
        if i > 0 && t.space {
            s.push(' ');
        }
        s.push_str(&t.text);
    }
    s
}

/// The predefined macros that do not depend on the options.
const BASE_PREDEFINED: [(&str, &str); 35] = [
    ("__STDC__", "1"),
    ("__STDC_VERSION__", "201112L"),
    ("__STDC_HOSTED__", "0"),
    ("__STDC_NO_ATOMICS__", "1"),
    ("__STDC_NO_COMPLEX__", "1"),
    ("__STDC_NO_THREADS__", "1"),
    ("__STDC_NO_VLA__", "1"),
    ("__DATE__", "\"Jan  1 1970\""),
    ("__TIME__", "\"00:00:00\""),
    ("__CHAR_BIT__", "32"),
    ("__SHARC__", "1"),
    ("__ADSP21469__", "1"),
    ("__CFRONT__", "1"),
    ("__SIZEOF_CHAR__", "1"),
    ("__SIZEOF_SHORT__", "1"),
    ("__SIZEOF_INT__", "1"),
    ("__SIZEOF_LONG__", "1"),
    ("__SIZEOF_LONG_LONG__", "2"),
    ("__SIZEOF_POINTER__", "1"),
    ("__SIZEOF_FLOAT__", "1"),
    ("__SIZEOF_SIZE_T__", "1"),
    ("__SIZEOF_PTRDIFF_T__", "1"),
    ("__SIZEOF_WCHAR_T__", "1"),
    ("__SIZEOF_FRACT__", "1"),
    ("__SIZEOF_ACCUM__", "3"),
    ("__SIZE_TYPE__", "unsigned int"),
    ("__PTRDIFF_TYPE__", "int"),
    ("__WCHAR_TYPE__", "int"),
    ("__INTMAX_TYPE__", "long long"),
    ("__UINTMAX_TYPE__", "unsigned long long"),
    ("__INT_MAX__", "2147483647"),
    ("__LONG_MAX__", "2147483647L"),
    ("__LONG_LONG_MAX__", "9223372036854775807LL"),
    ("__SCHAR_MAX__", "2147483647"),
    ("__SHRT_MAX__", "2147483647"),
];

// TRLC-LINKS: REQ-TC-051, REQ-TC-1461
/// The predefined macros of the target model (name, replacement). The floating data model:
/// `__SHARC_DOUBLE_BITS__` and `__SHARC_LONG_DOUBLE_BITS__` (32, 40 or 64, the `N` of
/// `-fdouble=N` and of the format `long double` has), `__SIZEOF_DOUBLE__` and
/// `__SIZEOF_LONG_DOUBLE__` in words, `__DOUBLES_ARE_FLOATS__` when `double` is `float`, and
/// `__LONG_DOUBLE_F40__` when `long double` is `__f40`. Options whose formats do not fit
/// together ([`Options::float_formats`]) are reported by the parse; here `long double` is then
/// taken as written.
pub fn predefined(opts: &Options) -> Vec<(&'static str, &'static str)> {
    use crate::types::FloatFormat;
    let mut v = BASE_PREDEFINED.to_vec();
    v.push(("__SHARC_F40__", "1"));
    v.push(("__SIZEOF_F40__", "2"));
    let d = opts.double;
    let ld = opts.long_double.unwrap_or(d);
    let words = |f: FloatFormat| if f == FloatFormat::F32 { "1" } else { "2" };
    let bits = |f: FloatFormat| match f {
        FloatFormat::F32 => "32",
        FloatFormat::F40 => "40",
        FloatFormat::F64 => "64",
    };
    if d == FloatFormat::F32 {
        v.push(("__DOUBLES_ARE_FLOATS__", "1"));
    }
    v.push(("__SIZEOF_DOUBLE__", words(d)));
    v.push(("__SIZEOF_LONG_DOUBLE__", words(ld)));
    v.push(("__SHARC_DOUBLE_BITS__", bits(d)));
    v.push(("__SHARC_LONG_DOUBLE_BITS__", bits(ld)));
    if ld == FloatFormat::F40 {
        v.push(("__LONG_DOUBLE_F40__", "1"));
    }
    v
}

// TRLC-LINKS: REQ-TC-051
/// Renders tokens as text (for `-E`-like output): a new line whenever the
/// presumed line changes, a space where the source had white space.
pub fn tokens_to_string(toks: &[Token]) -> String {
    let mut s = String::new();
    let mut last: Option<Loc> = None;
    let mut prev: Option<&Token> = None;
    for t in toks {
        if t.kind == TokenKind::Pragma {
            end_line(&mut s);
            s.push_str("#pragma ");
            s.push_str(&t.text);
            s.push('\n');
            last = None;
            continue;
        }
        separate(&mut s, last, (prev, t));
        s.push_str(&t.text);
        last = Some(t.loc);
        prev = Some(t);
    }
    end_line(&mut s);
    s
}

// TRLC-LINKS: REQ-TC-051
/// Ends a non-empty last line.
fn end_line(s: &mut String) {
    if !s.is_empty() && !s.ends_with('\n') {
        s.push('\n');
    }
}

// TRLC-LINKS: REQ-TC-051
/// What goes between the last token printed (at `last`, `prev`) and `t`: a space on the
/// same line, up to seven new-lines to reach a near following line, a new-line otherwise.
fn separate(s: &mut String, last: Option<Loc>, (prev, t): (Option<&Token>, &Token)) {
    match last {
        Some(l) if same_line(l, t) => {
            if needs_space(prev, t) {
                s.push(' ');
            }
        }
        Some(l) if near_below(l, t) => {
            (0..(t.loc.line - l.line)).for_each(|_| s.push('\n'));
        }
        None if s.is_empty() => {}
        _ => {
            if !s.ends_with('\n') {
                s.push('\n');
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-051
fn same_line(l: Loc, t: &Token) -> bool {
    l.file == t.loc.file && l.line == t.loc.line
}

// TRLC-LINKS: REQ-TC-051
/// `t` is on one of the seven lines after `l` in the same file.
fn near_below(l: Loc, t: &Token) -> bool {
    l.file == t.loc.file && t.loc.line > l.line && t.loc.line - l.line < 8
}

// TRLC-LINKS: REQ-TC-051
/// `t` had white space before it, or printing it right after `prev` would re-lex differently.
fn needs_space(prev: Option<&Token>, t: &Token) -> bool {
    t.space || prev.is_some_and(|p| glues(p, t))
}

// TRLC-LINKS: REQ-TC-051
/// Would printing `b` right after `a` re-lex differently?
fn glues(a: &Token, b: &Token) -> bool {
    let joined = format!("{}{}", a.text, b.text);
    match lexer::lex_fragment(&joined, a.loc) {
        Some(v) => v.len() != 2 || v[0].text != a.text,
        None => true,
    }
}
