// ENGMODEL-OWNER-UNIT: FU-TC-AS
//! C-like preprocessor: comments, `#include`/`.include`, `#define` (object- and function-like),
//! `#undef`, `#if/#ifdef/#ifndef/#elif/#else/#endif` with `defined()`, `#error`.
//! Predefined: `__ASSEMBLER__`, `__SHARC__`, `__ADSP2146X__`, `__ADSP21469__`.

use crate::expr::{eval, Env, Val};
use crate::lex::{is_ident_char, is_ident_start, tokenize};
use std::cell::Cell;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// One logical source line after preprocessing.
#[derive(Clone, Debug)]
pub struct Line {
    pub file: Rc<str>,
    pub line: usize,
    pub text: String,
}

#[derive(Clone, Debug)]
pub struct Macro {
    pub params: Option<Vec<String>>,
    pub body: String,
}

/// Source of included files (a trait so tests can use in-memory files).
pub trait Fs {
    fn read(&self, path: &Path) -> Option<String>;
}

pub struct RealFs;
impl Fs for RealFs {
    // TRLC-LINKS: REQ-TC-010
    fn read(&self, path: &Path) -> Option<String> {
        std::fs::read_to_string(path).ok()
    }
}

pub struct Pp<'a> {
    pub defines: HashMap<String, Macro>,
    pub include_dirs: Vec<PathBuf>,
    pub fs: &'a dyn Fs,
    pub out: Vec<Line>,
    pub errors: Vec<String>,
    depth: usize,
    /// Characters macro expansion has produced so far, at every level (REQ-TC-920).
    work: Cell<usize>,
    /// The expansion bound was exceeded and reported.
    over: bool,
    /// Characters of source lines seen so far.
    seen: usize,
}

/// The characters macro expansion may produce in one run, counting every level of a nested
/// expansion: this many plus [`PP_WORK_PER_CHAR`] per source character (REQ-TC-920). Macros
/// that use another macro more than once double with every level, so without a bound a few
/// `#define`s take unbounded time and memory.
const PP_MAX_WORK: usize = 16 << 20;
const PP_WORK_PER_CHAR: usize = 16;

// TRLC-LINKS: REQ-TC-920
/// The error of an expansion beyond the bound.
fn too_much() -> String {
    "macro expansion too large (macros that use each other repeatedly)".into()
}

/// A character scanner over one line, with the text it produces.
struct Scan {
    c: Vec<char>,
    i: usize,
    out: String,
}

impl Scan {
    // TRLC-LINKS: REQ-TC-010
    fn new(s: &str) -> Scan {
        Scan {
            c: s.chars().collect(),
            i: 0,
            out: String::new(),
        }
    }
    // TRLC-LINKS: REQ-TC-010
    fn peek(&self) -> Option<char> {
        self.c.get(self.i).copied()
    }
    // TRLC-LINKS: REQ-TC-010
    fn at(&self, k: usize) -> Option<char> {
        self.c.get(k).copied()
    }
    // TRLC-LINKS: REQ-TC-010
    /// The first position from `j` that is not white space.
    fn skip_ws(&self, mut j: usize) -> usize {
        while self.at(j).is_some_and(char::is_whitespace) {
            j += 1;
        }
        j
    }
    // TRLC-LINKS: REQ-TC-010
    /// The end of the identifier characters from `j`.
    fn ident_end(&self, mut j: usize) -> usize {
        while self.at(j).is_some_and(is_ident_char) {
            j += 1;
        }
        j
    }
    // TRLC-LINKS: REQ-TC-010
    /// The identifier characters at the position (consumed).
    fn take_ident(&mut self) -> String {
        let st = self.i;
        self.i = self.ident_end(st);
        self.c[st..self.i].iter().collect()
    }
    // TRLC-LINKS: REQ-TC-010
    /// A `"` ... `"` literal, copied with its escapes.
    fn copy_string(&mut self) {
        self.out.push('"');
        self.i += 1;
        while let Some(ch) = self.peek() {
            self.out.push(ch);
            if ch == '\\' && self.i + 1 < self.c.len() {
                self.out.push(self.c[self.i + 1]);
                self.i += 2;
                continue;
            }
            self.i += 1;
            if ch == '"' {
                break;
            }
        }
    }

    // ---- comments ----

    // TRLC-LINKS: REQ-TC-010
    /// Inside a block comment: true at its end (consumed).
    fn block_end(&mut self) -> bool {
        if self.peek() == Some('*') && self.at(self.i + 1) == Some('/') {
            self.i += 2;
            self.out.push(' ');
            return true;
        }
        self.i += 1;
        false
    }
    // TRLC-LINKS: REQ-TC-010
    /// One character inside a string literal (the comment stripper's view).
    fn string_char(&mut self, in_str: &mut bool) {
        let ch = self.c[self.i];
        self.out.push(ch);
        if ch == '\\' && self.i + 1 < self.c.len() {
            self.out.push(self.c[self.i + 1]);
            self.i += 2;
            return;
        }
        if ch == '"' {
            *in_str = false;
        }
        self.i += 1;
    }
    // TRLC-LINKS: REQ-TC-010
    /// One character of code: true at a `//` comment (the rest of the line is dropped).
    fn code_char(&mut self, (in_str, in_block): (&mut bool, &mut bool)) -> bool {
        match (self.c[self.i], self.at(self.i + 1)) {
            ('"', _) => {
                *in_str = true;
                self.out.push('"');
                self.i += 1;
            }
            ('/', Some('/')) => return true,
            ('/', Some('*')) => {
                *in_block = true;
                self.i += 2;
            }
            (ch, _) => {
                self.out.push(ch);
                self.i += 1;
            }
        }
        false
    }
}

// TRLC-LINKS: REQ-TC-010
/// Remove `//` and `/* */` comments, keeping line structure; `in_block` carries a block
/// comment across lines.
fn strip_comments(s: &str, in_block: &mut bool) -> String {
    let mut x = Scan::new(s);
    let mut in_str = false;
    while x.i < x.c.len() {
        if *in_block {
            *in_block = !x.block_end();
        } else if in_str {
            x.string_char(&mut in_str);
        } else if x.code_char((&mut in_str, in_block)) {
            break;
        }
    }
    x.out
}

/// Where a line is, for its diagnostics.
struct At {
    file: Rc<str>,
    line: usize,
}

impl At {
    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    fn err(&self, m: String) -> String {
        format!("{}:{}: {m}", self.file, self.line)
    }
}

/// The conditional stack of one file: (active, taken-already, else-seen).
struct FileState {
    file: Rc<str>,
    path: PathBuf,
    stack: Vec<(bool, bool, bool)>,
    in_block: bool,
}

impl FileState {
    // TRLC-LINKS: REQ-TC-010
    fn active(&self) -> bool {
        self.stack.iter().all(|e| e.0)
    }
    // TRLC-LINKS: REQ-TC-010
    /// Whether the enclosing levels of the innermost conditional are active.
    fn parent_active(&self) -> bool {
        self.stack[..self.stack.len() - 1].iter().all(|e| e.0)
    }
}

// TRLC-LINKS: REQ-TC-010
/// A line and the lines it continues with a trailing `\`; the index after them.
fn join_continued(lines: &[&str], n: usize) -> (String, usize) {
    let mut raw = lines[n].to_string();
    let mut n = n + 1;
    while raw.ends_with('\\') && n < lines.len() {
        raw.pop();
        raw.push_str(lines[n]);
        n += 1;
    }
    (raw, n)
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-011
/// The arguments of a macro call from just after its `(` at `j`, and the index after its `)`.
fn collect_args(c: &[char], mut j: usize, name: &str) -> Result<(Vec<String>, usize), String> {
    let mut args = vec![String::new()];
    let mut d = 0;
    loop {
        let Some(&x) = c.get(j) else {
            return Err(format!("unterminated call of macro {name}"));
        };
        j += 1;
        match (x, d) {
            ('(', _) => d += 1,
            (')', 0) => break,
            (')', _) => d -= 1,
            (',', 0) => {
                args.push(String::new());
                continue;
            }
            _ => {}
        }
        args.last_mut().unwrap().push(x);
    }
    Ok((args, j))
}

struct Defs;
impl Env for Defs {
    // TRLC-LINKS: REQ-TC-010
    fn lookup(&self, _: &str) -> Option<Val> {
        Some(Val::Abs(0)) // undefined identifiers in #if are 0 (C11 6.10.1)
    }
}

impl<'a> Pp<'a> {
    // TRLC-LINKS: REQ-TC-010
    pub fn new(fs: &'a dyn Fs) -> Pp<'a> {
        let mut defines = HashMap::new();
        for d in [
            "__ASSEMBLER__",
            "__SHARC__",
            "__ADSP2146X__",
            "__ADSP21469__",
        ] {
            defines.insert(
                d.to_string(),
                Macro {
                    params: None,
                    body: "1".into(),
                },
            );
        }
        Pp {
            defines,
            include_dirs: Vec::new(),
            fs,
            out: Vec::new(),
            errors: Vec::new(),
            depth: 0,
            work: Cell::new(0),
            over: false,
            seen: 0,
        }
    }

    // TRLC-LINKS: REQ-TC-010
    pub fn define(&mut self, name: &str, body: &str) {
        self.defines.insert(
            name.to_string(),
            Macro {
                params: None,
                body: body.to_string(),
            },
        );
    }

    // TRLC-LINKS: REQ-TC-010
    /// Expand macros in a line.
    pub fn expand(&self, s: &str) -> Result<String, String> {
        self.expand_depth(s, 0, &mut Vec::new())
    }

    // TRLC-LINKS: REQ-TC-010
    fn expand_depth(
        &self,
        s: &str,
        depth: usize,
        active: &mut Vec<String>,
    ) -> Result<String, String> {
        if depth > 64 {
            return Err("macro expansion too deep".into());
        }
        if depth > 0 {
            self.spend(s.len())?;
        }
        let mut x = Scan::new(s);
        while let Some(ch) = x.peek() {
            if ch == '"' {
                x.copy_string();
            } else if ch.is_ascii_digit() {
                let w = x.take_ident();
                x.out.push_str(&w);
            } else if is_ident_start(ch) {
                self.expand_ident(&mut x, (depth, active))?;
            } else {
                x.out.push(ch);
                x.i += 1;
            }
        }
        Ok(x.out)
    }

    // TRLC-LINKS: REQ-TC-010
    /// An identifier at the scan position: a macro (not being expanded) is replaced.
    fn expand_ident(
        &self,
        x: &mut Scan,
        (depth, active): (usize, &mut Vec<String>),
    ) -> Result<(), String> {
        let name = x.take_ident();
        let Some(m) = self.defines.get(&name).filter(|_| !active.contains(&name)) else {
            x.out.push_str(&name);
            return Ok(());
        };
        let body = match &m.params {
            None => m.body.clone(),
            Some(params) => match self.call_body(x, (&name, m, params), (depth, active))? {
                Some(b) => b,
                None => {
                    x.out.push_str(&name);
                    return Ok(());
                }
            },
        };
        active.push(name);
        let e = self.expand_depth(&body, depth + 1, active);
        active.pop();
        let e = e?;
        self.spend(e.len())?;
        x.out.push_str(&e);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-920
    /// Counts `n` characters of expansion against [`PP_MAX_WORK`].
    fn spend(&self, n: usize) -> Result<(), String> {
        let w = self.work.get().saturating_add(n);
        self.work.set(w);
        if w > self.max_work() {
            return Err(too_much());
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-920
    /// The expansion bound so far.
    fn max_work(&self) -> usize {
        PP_MAX_WORK.saturating_add(self.seen.saturating_mul(PP_WORK_PER_CHAR))
    }

    // TRLC-LINKS: REQ-TC-010
    /// The body of a call of function-like macro `m` (None: no `(` follows the name).
    fn call_body(
        &self,
        x: &mut Scan,
        (name, m, params): (&str, &Macro, &[String]),
        (depth, active): (usize, &mut Vec<String>),
    ) -> Result<Option<String>, String> {
        let j = x.skip_ws(x.i);
        if x.at(j) != Some('(') {
            return Ok(None);
        }
        let (mut args, end) = collect_args(&x.c, j + 1, name)?;
        x.i = end;
        if params.is_empty() && args.len() == 1 && args[0].trim().is_empty() {
            args.clear();
        }
        if args.len() != params.len() {
            return Err(format!("macro {name} takes {} arguments", params.len()));
        }
        let args: Vec<String> = args
            .iter()
            .map(|a| self.expand_depth(a.trim(), depth + 1, active))
            .collect::<Result<_, _>>()?;
        let room = self.max_work().saturating_sub(self.work.get());
        match substitute_within(&m.body, (params, &args), room) {
            Some(b) => Ok(Some(b)),
            None => {
                self.work.set(usize::MAX);
                Err(too_much())
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `defined(X)` / `defined X` at token `k`: its value and the tokens it takes.
    fn defined_at(&self, toks: &[&str], k: usize) -> Option<(&'static str, usize)> {
        if toks[k] != "defined" {
            return None;
        }
        let (name, adv) = if toks.get(k + 1) == Some(&"(") {
            (toks.get(k + 2).copied().unwrap_or(""), 4)
        } else {
            (toks.get(k + 1).copied().unwrap_or(""), 2)
        };
        let v = if self.defines.contains_key(name) {
            " 1 "
        } else {
            " 0 "
        };
        Some((v, adv))
    }

    // TRLC-LINKS: REQ-TC-010
    fn eval_if(&self, s: &str) -> Result<bool, String> {
        // replace defined(X) / defined X before expansion
        let mut t = String::new();
        let toks: Vec<&str> = split_keep(s);
        let mut k = 0;
        while k < toks.len() {
            let (text, adv) = self.defined_at(&toks, k).unwrap_or((toks[k], 1));
            t.push_str(text);
            k += adv;
        }
        let e = self.expand(&t)?;
        let v = eval(&tokenize(&e)?, &Defs, true)?;
        Ok(v.abs().ok_or("#if expression is not constant")? != 0)
    }

    // TRLC-LINKS: REQ-TC-010
    fn resolve(&self, name: &str, from: &Path) -> Option<(PathBuf, String)> {
        let mut cands = vec![from.parent().unwrap_or(Path::new(".")).join(name)];
        cands.extend(self.include_dirs.iter().map(|d| d.join(name)));
        cands
            .into_iter()
            .find_map(|p| self.fs.read(&p).map(|t| (p, t)))
    }

    // ENGMODEL-LINKS: STATE-AS-PREPROCESSING
    // TRLC-LINKS: REQ-TC-010
    /// Preprocess a file's text.
    pub fn run(&mut self, path: &Path, text: &str) {
        self.depth += 1;
        if self.depth > 32 {
            self.errors
                .push(format!("{}: includes nested too deeply", path.display()));
            self.depth -= 1;
            return;
        }
        let mut f = FileState {
            file: path.display().to_string().into(),
            path: path.to_path_buf(),
            stack: Vec::new(),
            in_block: false,
        };
        let lines: Vec<&str> = text.lines().collect();
        let mut n = 0;
        while n < lines.len() {
            let (raw, next) = join_continued(&lines, n);
            let at = At {
                file: f.file.clone(),
                line: n + 1,
            };
            n = next;
            self.line(&mut f, &raw, &at);
        }
        if !f.stack.is_empty() {
            self.errors.push(format!("{}: unterminated #if", f.file));
        }
        if f.in_block {
            self.errors
                .push(format!("{}: unterminated comment", f.file));
        }
        self.depth -= 1;
    }

    // TRLC-LINKS: REQ-TC-010
    /// One logical line of a file.
    fn line(&mut self, f: &mut FileState, raw: &str, at: &At) {
        let s = strip_comments(raw, &mut f.in_block);
        let tr = s.trim();
        if let Some(d) = tr.strip_prefix('#') {
            return self.directive(f, d, at);
        }
        if !f.active() || self.dot_include(tr, &f.path, at) {
            return;
        }
        if self.over {
            return;
        }
        self.seen = self.seen.saturating_add(s.len());
        match self.expand(&s) {
            Ok(t) => self.out.push(Line {
                file: f.file.clone(),
                line: at.line,
                text: t,
            }),
            Err(e) => {
                self.over = self.work.get() > self.max_work();
                self.errors.push(at.err(e));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `.include "file"` (true when the line is one).
    fn dot_include(&mut self, tr: &str, path: &Path, at: &At) -> bool {
        let Some(rest) = tr.strip_prefix(".include") else {
            return false;
        };
        if !rest.starts_with(char::is_whitespace) {
            return false;
        }
        self.include(rest.trim().trim_end_matches(';').trim(), path, &|m| {
            at.err(m)
        });
        true
    }

    // TRLC-LINKS: REQ-TC-010
    /// A `#` line (`d`: the text after the `#`).
    fn directive(&mut self, f: &mut FileState, d: &str, at: &At) {
        let (kw, rest) = split_kw(d.trim_start());
        let rest = rest.trim();
        if self.conditional(f, (kw, rest), at) || !f.active() {
            return;
        }
        self.active_directive(f, (kw, rest), at);
    }

    // TRLC-LINKS: REQ-TC-010
    /// A directive other than a conditional, in an active part of the file.
    fn active_directive(&mut self, f: &FileState, (kw, rest): (&str, &str), at: &At) {
        match kw {
            "define" => self.define_line(rest, at),
            "undef" => {
                self.defines.remove(rest);
            }
            "include" => self.include(rest, &f.path, &|m| at.err(m)),
            "error" => self.errors.push(at.err(format!("#error {rest}"))),
            "warning" | "pragma" | "line" | "" => {}
            k => self.errors.push(at.err(format!("unknown directive #{k}"))),
        }
    }

    // TRLC-LINKS: REQ-TC-010
    /// `#if`, `#ifdef`, `#ifndef`, `#elif`, `#else`, `#endif` (true when `kw` is one).
    fn conditional(&mut self, f: &mut FileState, (kw, rest): (&str, &str), at: &At) -> bool {
        match kw {
            "if" | "ifdef" | "ifndef" => self.if_line(f, (kw, rest), at),
            "elif" => self.elif_line(f, rest, at),
            "else" => self.else_line(f, at),
            "endif" => {
                if f.stack.pop().is_none() {
                    self.errors.push(at.err("#endif without #if".into()));
                }
            }
            _ => return false,
        }
        true
    }

    // TRLC-LINKS: REQ-TC-010
    fn if_line(&mut self, f: &mut FileState, (kw, rest): (&str, &str), at: &At) {
        let v = if !f.active() {
            false
        } else if kw == "if" {
            self.eval_if(rest).unwrap_or_else(|e| {
                self.errors.push(at.err(e));
                false
            })
        } else {
            self.defines.contains_key(rest) == (kw == "ifdef")
        };
        f.stack.push((v, v, false));
    }

    // TRLC-LINKS: REQ-TC-010
    fn elif_line(&mut self, f: &mut FileState, rest: &str, at: &At) {
        let Some((_, taken, false)) = f.stack.last().copied() else {
            return self.errors.push(at.err("#elif without #if".into()));
        };
        let v = f.parent_active()
            && !taken
            && self.eval_if(rest).unwrap_or_else(|e| {
                self.errors.push(at.err(e));
                false
            });
        *f.stack.last_mut().unwrap() = (v, taken || v, false);
    }

    // TRLC-LINKS: REQ-TC-010
    fn else_line(&mut self, f: &mut FileState, at: &At) {
        let Some((_, taken, false)) = f.stack.last().copied() else {
            return self.errors.push(at.err("#else without #if".into()));
        };
        let parent = f.parent_active();
        *f.stack.last_mut().unwrap() = (parent && !taken, true, true);
    }

    // TRLC-LINKS: REQ-TC-010
    fn define_line(&mut self, rest: &str, at: &At) {
        let name_end = rest.find(|c: char| !is_ident_char(c)).unwrap_or(rest.len());
        let name = &rest[..name_end];
        if name.is_empty() {
            self.errors.push(at.err("#define needs a name".into()));
        } else if rest[name_end..].starts_with('(') {
            let close = rest.find(')').unwrap_or(rest.len());
            let params: Vec<String> = rest[name_end + 1..close]
                .split(',')
                .map(|p| p.trim().to_string())
                .filter(|p| !p.is_empty())
                .collect();
            let body = rest.get(close + 1..).unwrap_or("").trim().to_string();
            self.defines.insert(
                name.into(),
                Macro {
                    params: Some(params),
                    body,
                },
            );
        } else {
            self.defines.insert(
                name.into(),
                Macro {
                    params: None,
                    body: rest[name_end..].trim().to_string(),
                },
            );
        }
    }

    // TRLC-LINKS: REQ-TC-010
    fn include(&mut self, spec: &str, from: &Path, err: &dyn Fn(String) -> String) {
        let name = spec.trim_matches(|c| c == '"' || c == '<' || c == '>');
        match self.resolve(name, from) {
            Some((p, t)) => self.run(&p, &t),
            None => self
                .errors
                .push(err(format!("cannot find include file {name}"))),
        }
    }
}

// TRLC-LINKS: REQ-TC-010
fn is_word_byte(b: u8) -> bool {
    (b as char).is_ascii_alphanumeric() || b == b'_'
}

// TRLC-LINKS: REQ-TC-010
/// The end of the word that starts at `i`.
fn word_end(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && is_word_byte(b[i]) {
        i += 1;
    }
    i
}

// TRLC-LINKS: REQ-TC-010
/// A directive's keyword and the rest of its line.
fn split_kw(d: &str) -> (&str, &str) {
    d.split_at(
        d.find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(d.len()),
    )
}

// TRLC-LINKS: REQ-TC-010
fn split_keep(s: &str) -> Vec<&str> {
    let mut v = Vec::new();
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        let st = i;
        i = if is_word_byte(b[st]) {
            word_end(b, st)
        } else {
            st + 1
        };
        v.push(&s[st..i]);
    }
    v
}

// TRLC-LINKS: REQ-TC-010
/// `a ## b` at the scan position: drop the white space on both sides of the `##`.
fn paste(x: &mut Scan) {
    while x.out.ends_with(char::is_whitespace) {
        x.out.pop();
    }
    x.i = x.skip_ws(x.i + 2);
}

// TRLC-LINKS: REQ-TC-010
/// `#param` at the scan position: the argument as a string literal (false if no parameter
/// follows the `#`).
fn stringise(x: &mut Scan, arg_of: &dyn Fn(&str) -> Option<String>) -> bool {
    let st = x.skip_ws(x.i + 1);
    let j = x.ident_end(st);
    let w: String = x.c[st..j].iter().collect();
    let Some(a) = arg_of(&w) else {
        return false;
    };
    x.out.push('"');
    x.out
        .push_str(&a.replace('\\', "\\\\").replace('"', "\\\""));
    x.out.push('"');
    x.i = j;
    true
}

// TRLC-LINKS: REQ-TC-010
/// Replace parameter names (whole identifiers) in a macro body.
/// Replace parameter names (whole identifiers) in a function-like macro body, with `#param`
/// (stringising) and `a ## b` (token pasting), C11 6.10.3.2-6.10.3.3.
pub fn substitute(body: &str, params: &[String], args: &[String]) -> String {
    substitute_within(body, (params, args), usize::MAX).unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-010, REQ-TC-920
/// [`substitute`], or None once the result would be longer than `max`.
fn substitute_within(
    body: &str,
    (params, args): (&[String], &[String]),
    max: usize,
) -> Option<String> {
    let mut x = Scan::new(body);
    let arg_of = |w: &str| params.iter().position(|p| p == w).map(|k| args[k].clone());
    while let Some(ch) = x.peek() {
        substitute_at(&mut x, ch, &arg_of);
        if x.out.len() > max {
            return None;
        }
    }
    Some(x.out)
}

// TRLC-LINKS: REQ-TC-010
/// One step of [`substitute`] at character `ch`: a paste, a stringised or substituted
/// parameter, an identifier or a character.
fn substitute_at(x: &mut Scan, ch: char, arg_of: &dyn Fn(&str) -> Option<String>) {
    if ch == '#' && x.at(x.i + 1) == Some('#') {
        return paste(x);
    }
    if ch == '#' && stringise(x, arg_of) {
        return;
    }
    if is_ident_start(ch) {
        let w = x.take_ident();
        let v = arg_of(&w).unwrap_or(w);
        x.out.push_str(&v);
    } else {
        x.out.push(ch);
        x.i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Mem(HashMap<PathBuf, String>);
    impl Fs for Mem {
        fn read(&self, p: &Path) -> Option<String> {
            self.0.get(p).cloned()
        }
    }

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn preprocess() {
        let mut m = HashMap::new();
        m.insert(
            PathBuf::from("dir/regs.h"),
            "#define SPICTL 0x1000\n#ifndef __ASSEMBLER__\nint x;\n#endif\n".to_string(),
        );
        let fs = Mem(m);
        let mut pp = Pp::new(&fs);
        pp.run(
            Path::new("dir/a.s"),
            "#include \"regs.h\"\n#define BIT(n) (1 << (n))\n/* multi\nline */ r0 = BIT(3) | 1; // c\n\
             #if defined(SPICTL) && SPICTL > 0x10\n dm(SPICTL) = r0;\n#else\n bad;\n#endif\n#ifdef NOPE\nx\n#elif 1\nok;\n#endif",
        );
        assert!(pp.errors.is_empty(), "{:?}", pp.errors);
        let t: Vec<String> = pp
            .out
            .iter()
            .map(|l| l.text.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        assert_eq!(t, vec!["r0 = (1 << (3)) | 1;", "dm(0x1000) = r0;", "ok;"]);
        assert_eq!(
            pp.out.iter().find(|l| l.text.contains("dm(")).unwrap().line,
            6
        );
    }

    // TRLC-LINKS: REQ-TC-010
    #[test]
    fn paste_and_stringise() {
        let fs = Mem(HashMap::new());
        let mut pp = Pp::new(&fs);
        pp.run(
            Path::new("a.s"),
            "#define LINE(k) B##k = DM(I##k, M0)\n#define NAME(x) .string #x\n#define CAT(a, b) a ## b\nLINE(8);\nNAME(hi there)\nr0 = CAT(0x, 10);\n",
        );
        assert!(pp.errors.is_empty(), "{:?}", pp.errors);
        let t: Vec<String> = pp
            .out
            .iter()
            .map(|l| l.text.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        assert_eq!(
            t,
            vec!["B8 = DM(I8, M0);", ".string \"hi there\"", "r0 = 0x10;"]
        );
    }

    // TRLC-LINKS: REQ-TC-010, REQ-TC-011
    #[test]
    fn errors() {
        let fs = Mem(HashMap::new());
        let mut pp = Pp::new(&fs);
        pp.run(
            Path::new("a.s"),
            "#include \"missing.h\"\n#if 1\n#error stop\n",
        );
        assert_eq!(pp.errors.len(), 3, "{:?}", pp.errors);
    }
}
