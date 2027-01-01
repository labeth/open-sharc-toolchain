// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Parser and semantic analysis (translation phase 7): a single pass that
//! builds the typed AST directly, as the C grammar needs scope information
//! to tell typedef names from other identifiers anyway.

mod consteval;
mod decl;
mod expr;
mod init;
mod stmt;
pub mod token;

use std::collections::BTreeMap;

use crate::ast::*;
use crate::diag::{Diags, FileTable, Level, Loc};
use crate::types::{RecordId, Type, TypeKind};
use token::{CTok, Tk};

pub(crate) use consteval::ConstVal;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tag {
    Record(RecordId),
    Enum(u32),
}

#[derive(Default)]
struct Scope {
    ord: BTreeMap<String, SymbolId>,
    tags: BTreeMap<String, Tag>,
    /// Function prototype scope (holds parameter names only).
    proto: bool,
}

struct SwitchCtx {
    ty: Type,
    cases: Vec<(i64, CaseId)>,
    default: Option<CaseId>,
}

struct FuncCtx {
    name: String,
    ret: Type,
    labels: Vec<String>,
    label_defined: Vec<bool>,
    label_uses: Vec<(LabelId, Loc)>,
    switches: Vec<SwitchCtx>,
    loops: u32,
    breakables: u32,
    next_case: CaseId,
    locals: Vec<SymbolId>,
}

/// The parser / semantic analyser state.
pub(crate) struct Parser<'f> {
    toks: Vec<CTok>,
    pos: usize,
    files: &'f FileTable,
    pub diags: Diags,
    target: Target,
    pub tu: TranslationUnit,
    scopes: Vec<Scope>,
    /// Entities with linkage, by name (for block-scope `extern` and
    /// redeclarations).
    linkage: BTreeMap<String, SymbolId>,
    func: Option<FuncCtx>,
    pending_pragmas: Vec<Pragma>,
    pragma_size: Option<bool>,
    /// Records whose body is being parsed (a nested redefinition of one is an error).
    pub(super) defining: Vec<RecordId>,
    compound_count: u32,
    depth: u32,
    /// Operators of the binary, comma and postfix chains being parsed, at every level: each
    /// one deepens the expression tree (REQ-TC-921).
    chain: u32,
    /// By record: its members' deepest [`Parser::type_depth`] plus one, once complete.
    record_nest: Vec<usize>,
    /// Nesting or a chain exceeded its bound: that one error is reported, the rest of the
    /// translation unit is skipped and no further diagnostic is reported (REQ-TC-921).
    fatal: bool,
    /// File-scope objects in tentative-definition state (no initializer yet).
    tentative: Vec<SymbolId>,
    in_globals: std::collections::BTreeSet<SymbolId>,
    /// Set by constant evaluation on signed overflow.
    overflow: std::cell::Cell<bool>,
    /// Overflow locations to report (folding runs with `&self`).
    pending_overflow: std::cell::RefCell<Vec<Loc>>,
    tentative_set: std::collections::BTreeSet<SymbolId>,
}

/// The deepest nesting of expressions, declarators, statements, initializers and struct or
/// union definitions (REQ-TC-921): one parenthesis takes two levels, so the 63 nested
/// parenthesised expressions C17 5.2.4.1 requires fit, and the recursive passes stay well
/// within their stack.
const MAX_DEPTH: u32 = 256;

/// The most pointer, array and function derivations of one type, plus the member nesting of
/// the struct or union it derives from (REQ-TC-921): far above the 12 declarators and 15
/// levels of nested structure C17 5.2.4.1 requires. Typedefs and tags add levels without
/// nesting in the source.
const MAX_DERIVATIONS: usize = 1024;

// TRLC-LINKS: REQ-TC-051
/// The tokens without the pragmas that are not between declarations or statements (`_Pragma`
/// inside an expression), each dropped with a warning.
fn drop_misplaced_pragmas(toks: Vec<CTok>, files: &FileTable, diags: &mut Diags) -> Vec<CTok> {
    let mut kept: Vec<CTok> = Vec::with_capacity(toks.len());
    for t in toks {
        if matches!(t.tk, Tk::Pragma(_)) && !pragma_allowed(&kept) {
            diags.emit(
                files,
                (Level::Warning, t.loc),
                "#pragma ignored inside an expression or declaration",
            );
            continue;
        }
        kept.push(t);
    }
    kept
}

// TRLC-LINKS: REQ-TC-051
/// Whether a pragma may follow `kept`: at the start, or after `;`, a brace, `)`, `:`, `else` or
/// `do` (pragmas before it skipped).
fn pragma_allowed(kept: &[CTok]) -> bool {
    match kept.iter().rev().find(|k| !matches!(k.tk, Tk::Pragma(_))) {
        None => true,
        Some(prev) => match &prev.tk {
            Tk::Punct(p) => matches!(p.as_str(), ";" | "{" | "}" | ")" | ":"),
            Tk::Ident(k) => k == "else" || k == "do",
            _ => false,
        },
    }
}

impl<'f> Parser<'f> {
    // TRLC-LINKS: REQ-TC-051
    pub fn new(
        toks: Vec<CTok>,
        files: &'f FileTable,
        (target, mut diags): (Target, Diags),
    ) -> Self {
        let toks = drop_misplaced_pragmas(toks, files, &mut diags);
        Parser {
            toks,
            pos: 0,
            files,
            diags,
            target,
            tu: TranslationUnit {
                target,
                ..Default::default()
            },
            scopes: vec![Scope::default()],
            linkage: BTreeMap::new(),
            func: None,
            pending_pragmas: Vec::new(),
            pragma_size: None,
            defining: Vec::new(),
            compound_count: 0,
            depth: 0,
            chain: 0,
            record_nest: Vec::new(),
            fatal: false,
            tentative: Vec::new(),
            in_globals: Default::default(),
            overflow: Default::default(),
            pending_overflow: Default::default(),
            tentative_set: Default::default(),
        }
    }

    // ---------------------------------------------------------------
    // Diagnostics.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn error(&mut self, loc: Loc, m: impl Into<String>) {
        if !self.fatal {
            self.diags.emit(self.files, (Level::Error, loc), m);
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn warn(&mut self, loc: Loc, m: impl Into<String>) {
        if !self.fatal {
            self.diags.emit(self.files, (Level::Warning, loc), m);
        }
    }
    // TRLC-LINKS: REQ-TC-921
    /// Nesting or a chain beyond its bound at `loc` (REQ-TC-921): one error `msg`, then the
    /// rest of the translation unit is skipped, so the levels being parsed unwind at the end
    /// of input without further diagnostics.
    fn too_deep(&mut self, loc: Loc, msg: &str) {
        self.error(loc, msg);
        self.fatal = true;
        self.pos = self.toks.len() - 1;
    }
    // TRLC-LINKS: REQ-TC-921
    /// The derivations of `ty` plus the member nesting of a struct or union it derives from:
    /// how deep the later passes may recurse through it (REQ-TC-921).
    fn type_depth(&self, ty: &Type) -> usize {
        let (n, base) = ty.derivations();
        match base.kind {
            TypeKind::Record(id) => n + self.record_nest.get(id as usize).copied().unwrap_or(0),
            _ => n,
        }
    }

    // TRLC-LINKS: REQ-TC-921
    /// One more nesting level (`false`, with the error of [`Self::too_deep`], beyond
    /// [`MAX_DEPTH`]). The caller leaves the level with `self.depth -= 1` either way.
    fn enter(&mut self, what: &str) -> bool {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            let l = self.loc();
            self.too_deep(l, &format!("{what} nested too deeply"));
            return false;
        }
        !self.fatal
    }
    // TRLC-LINKS: REQ-TC-051
    /// Emits queued overflow warnings.
    pub(super) fn flush_overflow(&mut self) {
        let v = std::mem::take(&mut *self.pending_overflow.borrow_mut());
        for l in v {
            self.warn(l, "integer overflow in constant expression");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn too_many_errors(&self) -> bool {
        self.diags.error_count() > 200
    }

    // ---------------------------------------------------------------
    // Token access.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn peek(&self) -> &Tk {
        &self.toks[self.pos].tk
    }
    // TRLC-LINKS: REQ-TC-051
    fn peek_at(&self, n: usize) -> &Tk {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].tk
    }
    // TRLC-LINKS: REQ-TC-051
    fn loc(&self) -> Loc {
        self.toks[self.pos].loc
    }
    // TRLC-LINKS: REQ-TC-051
    fn prev_loc(&self) -> Loc {
        self.toks[self.pos.saturating_sub(1)].loc
    }
    // TRLC-LINKS: REQ-TC-051
    fn bump(&mut self) -> CTok {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }
    // TRLC-LINKS: REQ-TC-051
    fn at_eof(&self) -> bool {
        matches!(self.peek(), Tk::Eof)
    }
    // TRLC-LINKS: REQ-TC-051
    fn is(&self, p: &str) -> bool {
        matches!(self.peek(), Tk::Punct(s) | Tk::Ident(s) if s == p)
    }
    // TRLC-LINKS: REQ-TC-051
    fn is_at(&self, n: usize, p: &str) -> bool {
        matches!(self.peek_at(n), Tk::Punct(s) | Tk::Ident(s) if s == p)
    }
    // TRLC-LINKS: REQ-TC-051
    fn eat(&mut self, p: &str) -> bool {
        if self.is(p) {
            self.bump();
            true
        } else {
            false
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn expect(&mut self, p: &str) -> bool {
        if self.eat(p) {
            return true;
        }
        let l = self.loc();
        let got = self.describe();
        self.error(l, format!("expected '{p}' before {got}"));
        false
    }
    // TRLC-LINKS: REQ-TC-051
    fn describe(&self) -> String {
        match self.peek() {
            Tk::Ident(s) | Tk::Punct(s) => format!("'{s}'"),
            Tk::Int(_) | Tk::Float(..) | Tk::Fixed(..) | Tk::Char(..) => "numeric constant".into(),
            Tk::Str(..) => "string literal".into(),
            Tk::Pragma(_) => "#pragma".into(),
            Tk::Eof => "end of input".into(),
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn ident(&self) -> Option<&str> {
        match self.peek() {
            Tk::Ident(s) if !token::is_keyword(s) => Some(s),
            _ => None,
        }
    }
    // TRLC-LINKS: REQ-TC-051
    fn expect_ident(&mut self) -> Option<(String, Loc)> {
        if let Some(s) = self.ident() {
            let s = s.to_string();
            let l = self.loc();
            self.bump();
            return Some((s, l));
        }
        let l = self.loc();
        let d = self.describe();
        self.error(l, format!("expected identifier before {d}"));
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// Skips tokens up to and including `;` (or to a `}` at depth 0).
    fn skip_to_semi(&mut self) {
        let mut depth = 0i32;
        while !self.at_eof() {
            match self.skip_step(depth) {
                Some(d) => depth = d,
                None => return,
            }
            self.bump();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One token of [`Self::skip_to_semi`]: the depth after it, or `None` at the end (the `;`
    /// consumed, a `}` not).
    fn skip_step(&mut self, depth: i32) -> Option<i32> {
        let p = match self.peek() {
            Tk::Punct(s) | Tk::Ident(s) => s.as_str(),
            _ => return Some(depth),
        };
        match p {
            "(" | "{" | "[" => Some(depth + 1),
            ")" | "]" => Some(depth - 1),
            "}" => (depth > 0).then_some(depth - 1),
            ";" if depth <= 0 => {
                self.bump();
                None
            }
            _ => Some(depth),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Collects pragma tokens at the current position.
    fn take_pragmas(&mut self) {
        while let Tk::Pragma(text) = self.peek().clone() {
            let loc = self.loc();
            self.bump();
            let (name, args) = match text.split_once(' ') {
                Some((n, a)) => (n.to_string(), a.to_string()),
                None => (text.clone(), String::new()),
            };
            self.pending_pragmas.push(Pragma { name, args, loc });
        }
    }

    // ---------------------------------------------------------------
    // Scopes and symbols.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn push_scope(&mut self) {
        self.scopes.push(Scope::default());
    }
    // TRLC-LINKS: REQ-TC-051
    fn pop_scope(&mut self) {
        self.scopes.pop();
    }
    // TRLC-LINKS: REQ-TC-051
    /// Tag namespace of the innermost non-prototype scope.
    fn tag_scope(&mut self) -> &mut BTreeMap<String, Tag> {
        let i = self.scopes.iter().rposition(|s| !s.proto).unwrap_or(0);
        &mut self.scopes[i].tags
    }
    // TRLC-LINKS: REQ-TC-051
    fn tag_scope_ref(&self) -> &BTreeMap<String, Tag> {
        let i = self.scopes.iter().rposition(|s| !s.proto).unwrap_or(0);
        &self.scopes[i].tags
    }

    // TRLC-LINKS: REQ-TC-051
    fn at_file_scope(&self) -> bool {
        self.scopes.len() == 1
    }

    // TRLC-LINKS: REQ-TC-051
    fn lookup(&self, name: &str) -> Option<SymbolId> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.ord.get(name).copied())
    }
    // TRLC-LINKS: REQ-TC-051
    fn lookup_current(&self, name: &str) -> Option<SymbolId> {
        self.scopes.last().unwrap().ord.get(name).copied()
    }
    // TRLC-LINKS: REQ-TC-051
    fn is_typedef_name(&self, name: &str) -> bool {
        if token::is_keyword(name) {
            return false;
        }
        self.lookup(name)
            .is_some_and(|id| self.tu.symbols[id as usize].kind == SymbolKind::Typedef)
    }
    // TRLC-LINKS: REQ-TC-051
    fn lookup_tag(&self, name: &str) -> Option<Tag> {
        self.scopes
            .iter()
            .rev()
            .find_map(|s| s.tags.get(name).copied())
    }

    // TRLC-LINKS: REQ-TC-051
    fn new_symbol(&mut self, name: &str, ty: Type, (kind, loc): (SymbolKind, Loc)) -> SymbolId {
        let id = self.tu.symbols.len() as SymbolId;
        self.tu.symbols.push(Symbol {
            id,
            name: name.to_string(),
            ty,
            kind,
            loc,
            linkage: Linkage::None,
            storage: Storage::None,
            register: false,
            defined: false,
            init: None,
            is_param: false,
            is_inline: false,
            noreturn: false,
            interrupt: false,
            section: None,
            align: None,
            weak: false,
            attrs: vec![],
            pragmas: vec![],
            used: false,
        });
        id
    }

    // TRLC-LINKS: REQ-TC-051
    fn bind(&mut self, name: &str, id: SymbolId) {
        self.scopes
            .last_mut()
            .unwrap()
            .ord
            .insert(name.to_string(), id);
    }

    // TRLC-LINKS: REQ-TC-051
    fn add_global(&mut self, id: SymbolId) {
        if self.in_globals.insert(id) {
            self.tu.globals.push(id);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn sym(&self, id: SymbolId) -> &Symbol {
        &self.tu.symbols[id as usize]
    }
    // TRLC-LINKS: REQ-TC-051
    fn sym_mut(&mut self, id: SymbolId) -> &mut Symbol {
        &mut self.tu.symbols[id as usize]
    }

    // TRLC-LINKS: REQ-TC-051
    fn size_of(&self, ty: &Type) -> Option<u64> {
        size_of(ty, &self.tu.records, self.target)
    }
    // TRLC-LINKS: REQ-TC-1523
    fn align_of(&self, ty: &Type) -> u64 {
        align_of(ty, &self.tu.records, self.target)
    }
    // TRLC-LINKS: REQ-TC-051
    fn is_complete(&self, ty: &Type) -> bool {
        self.size_of(ty).is_some()
    }

    // TRLC-LINKS: REQ-TC-051
    fn add_string(&mut self, vals: Vec<u32>, elem: Type, loc: Loc) -> StringId {
        let mut values = vals;
        values.push(0);
        let id = self.tu.strings.len() as StringId;
        self.tu.strings.push(StringLiteral { values, elem, loc });
        id
    }

    // ---------------------------------------------------------------
    // Translation unit.
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    /// General optimization pragmas set a file default, not a property
    /// of the next symbol (which may only be a prototype).
    fn note_size_pragmas(&mut self) {
        for p in &self.pending_pragmas {
            match p.name.as_str() {
                "optimize_for_space" => self.pragma_size = Some(true),
                "optimize_for_speed" => self.pragma_size = Some(false),
                "optimize_as_cmd_line" => self.pragma_size = None,
                _ => {}
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    pub fn translation_unit(&mut self) {
        while !self.at_eof() && !self.too_many_errors() {
            let start = self.pos;
            self.take_pragmas();
            self.note_size_pragmas();
            if self.at_eof() {
                break;
            }
            if self.eat(";") {
                continue;
            }
            self.external_declaration();
            self.flush_overflow();
            if self.pos == start {
                self.bump();
            }
        }
        let rest = std::mem::take(&mut self.pending_pragmas);
        self.tu.pragmas.extend(rest);
        self.finish();
    }

    // TRLC-LINKS: REQ-TC-051
    fn finish(&mut self) {
        // Tentative definitions (6.9.2p2).
        for id in std::mem::take(&mut self.tentative) {
            let s = &self.tu.symbols[id as usize];
            if s.init.is_some() {
                continue;
            }
            let mut ty = s.ty.clone();
            let loc = s.loc;
            if let TypeKind::Array(e, None) = &ty.kind {
                self.warn(
                    loc,
                    format!("array '{}' assumed to have one element", s.name),
                );
                ty = Type {
                    kind: TypeKind::Array(e.clone(), Some(1)),
                    quals: ty.quals,
                };
            }
            let size = match self.size_of(&ty) {
                Some(s) => s,
                None => {
                    let n = self.tu.symbols[id as usize].name.clone();
                    self.error(loc, format!("storage size of '{n}' isn't known"));
                    0
                }
            };
            let s = &mut self.tu.symbols[id as usize];
            s.ty = ty;
            s.defined = true;
            s.init = Some(StaticInit {
                size,
                items: vec![],
            });
            self.add_global(id);
        }
        self.tu.files = self.files.names().to_vec();
    }
}
