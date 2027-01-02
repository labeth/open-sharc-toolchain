// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Declarations (6.7), declarators, structure/union/enumeration specifiers
//! with layout, and function definitions (6.9.1).

use std::sync::Arc;

use super::token::Tk;
use super::{FuncCtx, Parser, Tag};
use crate::ast::*;
use crate::diag::Loc;
use crate::types::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Sc {
    Typedef,
    Extern,
    Static,
    Auto,
    Register,
}

/// Parsed declaration specifiers.
#[derive(Clone, Debug)]
pub(super) struct DeclSpec {
    pub storage: Option<Sc>,
    pub thread_local: bool,
    pub inline: bool,
    pub noreturn: bool,
    pub ty: Type,
    pub attrs: Vec<Attribute>,
    pub align: Option<u64>,
    /// Alignment of the typedef name that is the type (`typedef .. aligned(n)`).
    pub type_align: Option<u64>,
    pub loc: Loc,
    /// A type specifier was given (otherwise implicit int).
    pub explicit_type: bool,
}

impl DeclSpec {
    // TRLC-LINKS: REQ-TC-051
    /// The alignment these specifiers ask for an object of type `ty` declared with them: a
    /// typedef's holds for objects of its type and arrays of them, not for pointers to it.
    fn object_align(&self, ty: &Type) -> Option<u64> {
        let mut base = ty;
        while let (false, TypeKind::Array(e, _)) = (base.kind == self.ty.kind, &base.kind) {
            base = e;
        }
        let of_type = self.type_align.filter(|_| base.kind == self.ty.kind);
        self.align.max(of_type)
    }
}

/// A parameter in a parameter type list.
#[derive(Clone, Debug)]
pub(super) struct ParamInfo {
    pub name: Option<(String, Loc)>,
    pub ty: Type,
    pub register: bool,
    pub attrs: Vec<Attribute>,
    /// Symbol created in the prototype scope (named parameters).
    pub sym: Option<SymbolId>,
}

/// Result of parsing a declarator.
#[derive(Clone, Debug)]
pub(super) struct Declarator {
    pub name: Option<(String, Loc)>,
    pub ty: Type,
    /// Parameters of the function suffix nearest the name.
    pub params: Option<Vec<ParamInfo>>,
    /// K&R identifier list of that suffix.
    pub knr: Option<Vec<(String, Loc)>>,
    pub attrs: Vec<Attribute>,
    pub loc: Loc,
}

#[derive(Default)]
struct Counts {
    void: u32,
    char: u32,
    short: u32,
    int: u32,
    long: u32,
    float: u32,
    double: u32,
    f40: u32,
    signed: u32,
    unsigned: u32,
    bool_: u32,
    complex: u32,
    fract: u32,
    accum: u32,
    sat: u32,
    other: Option<Type>,
    /// Alignment of the typedef name in `other`.
    align: Option<u64>,
    any: bool,
}

const TYPE_KEYWORDS: &[&str] = &[
    "void",
    "char",
    "short",
    "int",
    "long",
    "float",
    "double",
    "__f40",
    "signed",
    "unsigned",
    "_Bool",
    "_Complex",
    "_Imaginary",
    "_Fract",
    "_Accum",
    "_Sat",
    "struct",
    "union",
    "enum",
    "__signed",
    "__signed__",
    "__builtin_va_list",
    "typeof",
    "__typeof",
    "__typeof__",
];

const QUAL_KEYWORDS: &[&str] = &[
    "const",
    "volatile",
    "restrict",
    "_Atomic",
    "__restrict",
    "__restrict__",
    "__const",
    "__const__",
    "__volatile",
    "__volatile__",
    "__pm",
    "__dm",
    "__pm40",
    "__dm40",
];

const SPEC_KEYWORDS: &[&str] = &[
    "typedef",
    "extern",
    "static",
    "auto",
    "register",
    "_Thread_local",
    "inline",
    "__inline",
    "__inline__",
    "_Noreturn",
    "_Alignas",
    "__attribute__",
    "__attribute",
    "__extension__",
];

impl Parser<'_> {
    // TRLC-LINKS: REQ-TC-051
    /// True if the current token can start a declaration.
    pub(super) fn starts_declaration(&self) -> bool {
        match self.peek() {
            Tk::Ident(s) => {
                let kw = in_lists(&[TYPE_KEYWORDS, QUAL_KEYWORDS, SPEC_KEYWORDS], s);
                kw || s == "_Static_assert" || self.typedef_starts_declaration(s)
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A typedef name `s` that is not a label.
    fn typedef_starts_declaration(&self, s: &str) -> bool {
        self.is_typedef_name(s) && !self.is_at(1, ":")
    }

    // TRLC-LINKS: REQ-TC-051
    /// True if the current token can start a type name.
    pub(super) fn starts_type_name(&self) -> bool {
        match self.peek() {
            Tk::Ident(s) => {
                in_lists(&[TYPE_KEYWORDS, QUAL_KEYWORDS], s)
                    || matches!(s.as_str(), "__attribute__" | "__extension__")
                    || self.is_typedef_name(s)
            }
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn parse_qual(&mut self, q: &mut Quals) -> bool {
        let Tk::Ident(s) = self.peek().clone() else {
            return false;
        };
        let ok = match s.as_str() {
            "__pm" | "__dm" | "__pm40" | "__dm40" => {
                self.space_qual(&s, q);
                true
            }
            "_Atomic" if !self.is_at(1, "(") => {
                q.is_atomic = true;
                true
            }
            _ => set_qual_flag(&s, q),
        };
        if ok {
            self.bump();
        }
        ok
    }

    // TRLC-LINKS: REQ-TC-1526
    /// The constraints of `__dm40` and `__pm40` in type `ty`: on a 40-bit floating type only
    /// (`double` under `-fdouble=40`, `long double` when it is 40 bits wide, `__f40`), and
    /// neither a parameter nor a return value.
    pub(super) fn check_native40(&mut self, ty: &Type, loc: Loc) {
        self.check_native40_type(ty, loc);
        match &ty.kind {
            TypeKind::Pointer(e) | TypeKind::Array(e, _) => self.check_native40(e, loc),
            TypeKind::Function(f) => {
                let tys: Vec<Type> = f.params.iter().chain([&f.ret]).cloned().collect();
                if tys.iter().any(native40_object) {
                    self.error(
                        loc,
                        "a parameter or return value cannot be a native 40-bit object",
                    );
                }
                tys.iter().for_each(|t| self.check_native40(t, loc));
            }
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-1526
    /// `__dm40` and `__pm40` on `ty` itself: a 40-bit floating type, or an array.
    fn check_native40_type(&mut self, ty: &Type, loc: Loc) {
        if !ty.quals.space.native40() {
            return;
        }
        match &ty.kind {
            TypeKind::Float(k) if self.target.float_bits(*k) == 40 => {}
            TypeKind::Float(_) => self.error(
                loc,
                "'__dm40' and '__pm40' need a 40-bit floating type (-fdouble=40 or __f40)",
            ),
            TypeKind::Array(..) => {}
            _ => self.error(
                loc,
                "'__dm40' and '__pm40' apply to a 40-bit floating type only",
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-1526
    /// A native 40-bit object takes no named section: the linker gives 40-bit data a block of
    /// internal memory to itself (SYSCTL IMDW belongs to an internal block), and a named
    /// section, one in external memory above all, is not that block.
    fn check_native40_section(&mut self, id: SymbolId) {
        let s = self.sym(id);
        if s.section.is_some() && native40_object(&s.ty) {
            let (loc, name) = (s.loc, s.name.clone());
            self.error(
                loc,
                format!(
                    "'{name}': a native 40-bit object ('__dm40', '__pm40') cannot be in a named \
                     section: the linker places it in a 40-bit block of internal memory"
                ),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `__pm` or `__dm` (a different space already given is an error).
    fn space_qual(&mut self, s: &str, q: &mut Quals) {
        let sp = match s {
            "__pm" => AddrSpace::Pm,
            "__pm40" => AddrSpace::Pm40,
            "__dm40" => AddrSpace::Dm40,
            _ => AddrSpace::Dm,
        };
        if q.space != AddrSpace::Default && q.space != sp {
            let l = self.loc();
            self.error(l, "conflicting address-space qualifiers");
        }
        q.space = sp;
    }

    /// `__attribute__((...))` sequences.
    pub(super) fn attributes(&mut self, out: &mut Vec<Attribute>) {
        while self.is("__attribute__") || self.is("__attribute") {
            self.bump();
            if !self.expect("(") || !self.expect("(") {
                self.skip_to_semi();
                return;
            }
            self.attribute_list(out);
            self.expect(")");
            self.expect(")");
        }
    }

    /// The comma-separated attributes inside `__attribute__((` `))`.
    fn attribute_list(&mut self, out: &mut Vec<Attribute>) {
        while !self.is(")") {
            let Some(a) = self.attribute() else {
                break;
            };
            out.push(a);
            if !self.eat(",") {
                break;
            }
        }
    }

    /// One attribute `name` or `name(args)` (`None` after an error).
    fn attribute(&mut self) -> Option<Attribute> {
        let loc = self.loc();
        let Tk::Ident(name) = self.peek().clone() else {
            let d = self.describe();
            self.error(loc, format!("expected attribute name before {d}"));
            return None;
        };
        self.bump();
        let name = name
            .trim_start_matches("__")
            .trim_end_matches("__")
            .to_string();
        let args = if self.eat("(") {
            self.attribute_args()
        } else {
            Vec::new()
        };
        if let ("aligned", Some(AttrArg::Int(v))) = (name.as_str(), args.first()) {
            if bad_alignment(*v) {
                self.error(loc, "requested alignment is not a positive power of 2");
            }
        }
        Some(Attribute { name, args, loc })
    }

    /// The arguments of an attribute after the `(`, with the `)`.
    fn attribute_args(&mut self) -> Vec<AttrArg> {
        let mut args = Vec::new();
        while !self.is(")") && !self.at_eof() {
            args.push(self.attribute_arg());
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")");
        args
    }

    /// One attribute argument: a string, a lone identifier (not an enumeration constant) or an
    /// integer constant expression.
    fn attribute_arg(&mut self) -> AttrArg {
        match self.peek().clone() {
            Tk::Str(v, _) => {
                self.bump();
                AttrArg::Str(v.iter().filter_map(|&c| char::from_u32(c)).collect())
            }
            Tk::Ident(s) if self.is_ident_attr_arg(&s) => {
                self.bump();
                AttrArg::Ident(s)
            }
            _ => AttrArg::Int(self.const_int_expr()),
        }
    }

    /// Identifier `s` is a whole attribute argument (not an enumeration constant)?
    fn is_ident_attr_arg(&self, s: &str) -> bool {
        let alone = self.is_at(1, ",") || self.is_at(1, ")");
        alone
            && !self
                .lookup(s)
                .is_some_and(|id| matches!(self.sym(id).kind, SymbolKind::EnumConst(_)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parses declaration specifiers (or a specifier-qualifier list when
    /// `allow_storage` is false). Returns `None` if no specifier is present.
    pub(super) fn decl_spec(&mut self, allow_storage: bool) -> Option<DeclSpec> {
        let loc = self.loc();
        let mut st = SpecParse {
            c: Counts::default(),
            q: Quals::NONE,
            spec: DeclSpec {
                storage: None,
                thread_local: false,
                inline: false,
                noreturn: false,
                ty: Type::int_(),
                attrs: vec![],
                align: None,
                type_align: None,
                loc,
                explicit_type: false,
            },
            allow_storage,
        };
        let mut seen = false;
        while self.decl_spec_item(&mut st) {
            seen = true;
        }
        if !seen {
            return None;
        }
        Some(self.finish_decl_spec(st, loc))
    }

    // TRLC-LINKS: REQ-TC-051
    /// One declaration specifier; false when none follows.
    fn decl_spec_item(&mut self, st: &mut SpecParse) -> bool {
        if self.parse_qual(&mut st.q) {
            return true;
        }
        let Tk::Ident(s) = self.peek().clone() else {
            return false;
        };
        let l = self.loc();
        if let Some(sc) = storage_class(&s) {
            self.storage_spec(st, (sc, &s), l);
            return true;
        }
        if FUNC_SPEC_WORDS.contains(&s.as_str()) {
            self.function_spec(&mut st.spec, &s, l);
            return true;
        }
        if let Some(&(_, slot)) = COUNT_WORDS.iter().find(|(w, _)| *w == s) {
            self.count(&mut st.c, slot);
            return true;
        }
        if let Some(t) = self.other_type_spec(&mut st.q, &s) {
            self.set_other(&mut st.c, t, l);
            return true;
        }
        self.typedef_spec(&mut st.c, &s, l)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A storage-class specifier `s`.
    fn storage_spec(&mut self, st: &mut SpecParse, (sc, s): (Sc, &str), l: Loc) {
        self.bump();
        if !st.allow_storage {
            self.error(l, format!("storage class '{s}' not allowed here"));
        } else if st.spec.storage.is_some() {
            self.error(l, "multiple storage classes in declaration specifiers");
        } else {
            st.spec.storage = Some(sc);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A function specifier, attribute, `_Alignas`, `_Thread_local` or `__extension__`.
    fn function_spec(&mut self, spec: &mut DeclSpec, s: &str, l: Loc) {
        match s {
            "_Thread_local" => {
                self.bump();
                spec.thread_local = true;
                self.warn(l, "_Thread_local has no effect on this target");
            }
            "_Noreturn" => {
                self.bump();
                spec.noreturn = true;
            }
            "__extension__" => {
                self.bump();
            }
            "__attribute__" | "__attribute" => {
                let mut a = Vec::new();
                self.attributes(&mut a);
                spec.attrs.extend(a);
            }
            "_Alignas" => self.alignas_spec(spec, l),
            _ => {
                self.bump();
                spec.inline = true;
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `_Alignas ( type-name | constant-expression )`.
    fn alignas_spec(&mut self, spec: &mut DeclSpec, l: Loc) {
        self.bump();
        self.expect("(");
        let v = if self.starts_type_name() {
            let _ = self.type_name();
            1
        } else {
            let v = self.const_int_expr();
            if bad_alignment(v) {
                self.error(l, "requested alignment is not a positive power of 2");
            }
            v.max(1) as u64
        };
        self.expect(")");
        spec.align = Some(spec.align.unwrap_or(1).max(v));
    }

    // TRLC-LINKS: REQ-TC-051
    /// A type specifier `s` that names a whole type (`va_list`, struct, union, enum,
    /// `_Atomic(T)`, `typeof`); `None` for other words.
    fn other_type_spec(&mut self, q: &mut Quals, s: &str) -> Option<Type> {
        match s {
            "__builtin_va_list" => {
                self.bump();
                Some(Type::new(TypeKind::VaList))
            }
            "struct" | "union" => Some(self.record_specifier()),
            "enum" => Some(self.enum_specifier()),
            "_Atomic" => {
                // _Atomic ( type-name )
                self.bump();
                self.expect("(");
                let t = self.type_name().unwrap_or_else(Type::int_);
                self.expect(")");
                q.is_atomic = true;
                Some(t)
            }
            "typeof" | "__typeof" | "__typeof__" => Some(self.typeof_spec()),
            _ => None,
        }
    }

    /// `typeof ( type-name | expression )`.
    fn typeof_spec(&mut self) -> Type {
        self.bump();
        self.expect("(");
        let t = if self.starts_type_name() {
            self.type_name().unwrap_or_else(Type::int_)
        } else {
            let e = self.expression();
            e.ty.clone()
        };
        self.expect(")");
        t
    }

    // TRLC-LINKS: REQ-TC-051
    /// A typedef name `s` as the type (only before any other type specifier); false otherwise.
    fn typedef_spec(&mut self, c: &mut Counts, s: &str, l: Loc) -> bool {
        if c.any || !self.is_typedef_name(s) {
            return false;
        }
        let id = self.lookup(s).unwrap();
        let (t, align) = (self.sym(id).ty.clone(), self.sym(id).align);
        self.bump();
        self.set_other(c, t, l);
        c.align = align;
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// The specifiers parsed into a [`DeclSpec`] with its type.
    fn finish_decl_spec(&mut self, st: SpecParse, loc: Loc) -> DeclSpec {
        let SpecParse { c, q, mut spec, .. } = st;
        spec.explicit_type = c.any;
        spec.type_align = c.align;
        let mut ty = self.resolve_type(&c, loc);
        ty.quals = ty.quals.union(q);
        if q.is_restrict && !ty.is_pointer() {
            self.error(loc, "restrict requires a pointer type");
        }
        // Qualifiers on an array type apply to the element type (6.7.3p9).
        if matches!(ty.kind, TypeKind::Array(..)) && !q.is_empty() {
            ty = qualify_array_elems(ty.unqual(), q);
        }
        spec.ty = ty;
        spec
    }

    // TRLC-LINKS: REQ-TC-051
    fn count(&mut self, c: &mut Counts, f: CountSlot) {
        self.bump();
        *f(c) += 1;
        c.any = true;
    }

    // TRLC-LINKS: REQ-TC-051
    fn set_other(&mut self, c: &mut Counts, t: Type, l: Loc) {
        let n = c.void
            + c.char
            + c.short
            + c.int
            + c.long
            + c.float
            + c.double
            + c.signed
            + c.unsigned
            + c.bool_
            + c.complex
            + c.fract
            + c.accum
            + c.sat;
        if c.other.is_some() || n > 0 {
            self.error(l, "two or more data types in declaration specifiers");
            return;
        }
        c.other = Some(t);
        c.any = true;
    }

    // TRLC-LINKS: REQ-TC-051
    fn resolve_type(&mut self, c: &Counts, loc: Loc) -> Type {
        if let Some(t) = &c.other {
            return t.clone();
        }
        if !c.any {
            return Type::int_();
        }
        if c.complex > 0 {
            self.error(loc, "complex types are not supported");
            return Type::float(FloatKind::Float);
        }
        self.spec_type(c, loc).unwrap_or_else(|| {
            self.error(loc, "invalid combination of type specifiers");
            Type::int_()
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The type of the counted specifiers (`None`: an invalid combination).
    fn spec_type(&mut self, c: &Counts, loc: Loc) -> Option<Type> {
        if c.signed > 0 && c.unsigned > 0 {
            return None;
        }
        if c.fract + c.accum > 0 {
            return fixed_spec_type(c);
        }
        if c.sat > 0 {
            self.error(loc, "_Sat requires a _Fract or _Accum type");
        }
        plain_spec_type(c)
    }

    // ---------------------------------------------------------------
    // struct / union
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn record_specifier(&mut self) -> Type {
        let kw = self.bump();
        let kind = if matches!(&kw.tk, Tk::Ident(s) if s == "union") {
            RecordKind::Union
        } else {
            RecordKind::Struct
        };
        let mut attrs = Vec::new();
        self.attributes(&mut attrs);
        let tag = self.ident().map(|s| s.to_string());
        let loc = self.loc();
        if tag.is_some() {
            self.bump();
        }
        let has_body = self.is("{");
        let id = match &tag {
            Some(name) => self.record_tag((kind, name), (loc, has_body)),
            None => {
                if !has_body {
                    self.error(loc, "expected '{' or tag name after struct/union");
                }
                self.new_record(kind, None, loc)
            }
        };
        if has_body {
            self.bump();
            self.defining.push(id);
            self.nested_record_body(id);
            self.defining.pop();
            self.attributes(&mut attrs);
            self.align_record(id, &attrs);
        }
        Type::new(TypeKind::Record(id))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `aligned(n)` on the definition of record `id`: the type's alignment and with it its size.
    fn align_record(&mut self, id: RecordId, attrs: &[Attribute]) {
        let r = &mut self.tu.records[id as usize];
        if let Some(n) = aligned_attr(attrs) {
            r.align = r.align.max(n);
            r.size = r.size.next_multiple_of(r.align);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The record that tag `name` of kind `kind` declares, defines or refers to.
    fn record_tag(
        &mut self,
        (kind, name): (RecordKind, &str),
        (loc, has_body): (Loc, bool),
    ) -> RecordId {
        let declares = self.is(";") && !self.is_at(1, "}") && self.forward_decl_ok();
        if !(has_body || declares) {
            return self.use_record_tag((kind, name), loc);
        }
        match self.tag_scope_ref().get(name).copied() {
            Some(Tag::Record(id)) if self.tu.records[id as usize].kind == kind => {
                self.existing_record(id, name, (loc, has_body))
            }
            Some(_) => {
                self.error(loc, format!("'{name}' defined as wrong kind of tag"));
                self.new_record(kind, Some(name.to_string()), loc)
            }
            None => {
                let id = self.new_record(kind, Some(name.to_string()), loc);
                self.tag_scope().insert(name.to_string(), Tag::Record(id));
                id
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A tag `name` of the current scope declared again (a second definition is an error and
    /// gets a fresh record).
    fn existing_record(
        &mut self,
        id: RecordId,
        name: &str,
        (loc, has_body): (Loc, bool),
    ) -> RecordId {
        let kind = self.tu.records[id as usize].kind;
        if has_body && self.defining.contains(&id) {
            // C11 6.7.2.1p? / 6.7.2.3: a type is defined once; inside its
            // own body it is still incomplete (an anonymous member of
            // it would contain itself: the fuzzer's crash-e67bcaab).
            self.error(loc, format!("nested redefinition of '{name}'"));
            return self.new_record(kind, None, loc);
        }
        if has_body && self.tu.records[id as usize].complete {
            self.error(loc, format!("redefinition of '{name}'"));
            return self.new_record(kind, Some(name.to_string()), loc);
        }
        id
    }

    // TRLC-LINKS: REQ-TC-051
    /// A use of tag `name` (an unknown tag declares an incomplete type).
    fn use_record_tag(&mut self, (kind, name): (RecordKind, &str), loc: Loc) -> RecordId {
        match self.lookup_tag(name) {
            Some(Tag::Record(id)) => {
                if self.tu.records[id as usize].kind != kind {
                    self.error(loc, format!("'{name}' defined as wrong kind of tag"));
                }
                id
            }
            Some(Tag::Enum(_)) => {
                self.error(loc, format!("'{name}' defined as wrong kind of tag"));
                self.new_record(kind, Some(name.to_string()), loc)
            }
            None => {
                let id = self.new_record(kind, Some(name.to_string()), loc);
                // An incomplete type declared by use: file scope
                // for simplicity of later completion.
                self.tag_scope().insert(name.to_string(), Tag::Record(id));
                id
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `struct S;` with nothing else is a forward declaration only when no
    /// qualifiers/other specifiers are involved; we accept it generally.
    fn forward_decl_ok(&self) -> bool {
        true
    }

    // TRLC-LINKS: REQ-TC-051
    fn new_record(&mut self, kind: RecordKind, tag: Option<String>, loc: Loc) -> RecordId {
        let id = self.tu.records.len() as RecordId;
        self.tu.records.push(RecordDef {
            kind,
            tag,
            fields: vec![],
            size: 0,
            align: 1,
            complete: false,
            flexible: false,
            loc,
        });
        id
    }

    // TRLC-LINKS: REQ-TC-921
    /// [`Self::record_body`] one nesting level deeper (REQ-TC-921).
    fn nested_record_body(&mut self, id: RecordId) {
        if self.enter("struct or union") {
            self.record_body(id);
        }
        self.depth -= 1;
    }

    // TRLC-LINKS: REQ-TC-051
    fn record_body(&mut self, id: RecordId) {
        let mut lay = Layout::new(self.tu.records[id as usize].kind);
        // The pragmas in front of the record belong to what the whole declaration declares.
        let outer = std::mem::take(&mut self.pending_pragmas);
        while !self.is("}") && !self.at_eof() && !self.too_many_errors() {
            let start = self.pos;
            self.take_pragmas();
            if self.is("_Static_assert") {
                self.static_assert();
            } else if !self.eat(";") {
                self.member_declaration(&mut lay, start);
            }
        }
        self.pending_pragmas.splice(0..0, outer);
        self.expect("}");
        self.finish_record(id, lay);
    }

    // TRLC-LINKS: REQ-TC-051
    /// One struct-declaration (6.7.2.1p1) into `lay`.
    fn member_declaration(&mut self, lay: &mut Layout, start: usize) {
        let Some(spec) = self.decl_spec(false) else {
            let l = self.loc();
            let d = self.describe();
            self.error(l, format!("expected specifier-qualifier-list before {d}"));
            self.skip_to_semi();
            self.progress_from(start);
            return;
        };
        if self.is(";") {
            self.anonymous_member(lay, &spec);
            self.bump();
            return;
        }
        let pragma = self.member_pragma_align();
        loop {
            self.member_declarator(lay, (&spec, pragma));
            if !self.eat(",") {
                break;
            }
        }
        self.expect(";");
        self.progress_from(start);
    }

    // TRLC-LINKS: REQ-TC-051
    /// The `#pragma align n` in front of a member declaration.
    fn member_pragma_align(&mut self) -> Option<u64> {
        let (here, rest) = std::mem::take(&mut self.pending_pragmas)
            .into_iter()
            .partition(|p| p.name == "align");
        self.pending_pragmas = rest;
        let here: Vec<Pragma> = here;
        for p in here.iter().filter(|p| p.align_arg().is_none()) {
            self.error(p.loc, "#pragma align takes a power of two");
        }
        here.iter().filter_map(Pragma::align_arg).max()
    }

    // TRLC-LINKS: REQ-TC-051
    /// Skips a token when nothing was consumed since `start`.
    fn progress_from(&mut self, start: usize) {
        if self.pos == start {
            self.bump();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A specifier without declarator: an anonymous struct/union member (C11 6.7.2.1p13).
    fn anonymous_member(&mut self, lay: &mut Layout, spec: &DeclSpec) {
        let anonymous = matches!(spec.ty.kind, TypeKind::Record(rid) if self.tu.records[rid as usize].tag.is_none());
        if !anonymous {
            self.warn(spec.loc, "declaration does not declare anything");
            return;
        }
        let size = self.size_of(&spec.ty).unwrap_or(0);
        let align = spec.align.max(aligned_attr(&spec.attrs)).unwrap_or(1);
        let off = lay.place_anonymous(size, self.align_of(&spec.ty).max(align));
        lay.fields.push(Field {
            name: None,
            ty: spec.ty.clone(),
            offset: off,
            bitfield: None,
            loc: spec.loc,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// One struct-declarator: a member or a bit-field.
    fn member_declarator(&mut self, lay: &mut Layout, (spec, pragma): (&DeclSpec, Option<u64>)) {
        let d = if self.is(":") {
            Declarator {
                name: None,
                ty: spec.ty.clone(),
                params: None,
                knr: None,
                attrs: vec![],
                loc: self.loc(),
            }
        } else {
            self.declarator(spec.ty.clone(), DeclMode::Concrete)
        };
        let width = if self.eat(":") {
            let l = self.loc();
            Some((self.const_int_expr(), l))
        } else {
            None
        };
        let mut a = d.attrs;
        self.attributes(&mut a);
        let asked = [
            pragma,
            spec.object_align(&d.ty),
            aligned_attr(&spec.attrs),
            aligned_attr(&a),
        ];
        let m = Member {
            loc: d.name.as_ref().map(|n| n.1).unwrap_or(d.loc),
            name: d.name.as_ref().map(|n| n.0.clone()),
            align: asked.into_iter().flatten().max().unwrap_or(1),
            ty: d.ty,
        };
        self.check_member_name(lay, &m);
        if m.ty.is_function() {
            self.error(m.loc, "field declared as a function");
        } else if let Some(w) = width {
            self.bitfield_member(lay, m, w);
        } else {
            self.plain_member(lay, m);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A member after a flexible array member, or a duplicate name, is an error.
    fn check_member_name(&mut self, lay: &mut Layout, m: &Member) {
        if lay.flexible {
            self.error(m.loc, "flexible array member not at end of struct");
            lay.flexible = false;
        }
        let Some(n) = &m.name else {
            return;
        };
        if lay.fields.iter().any(|f| f.name.as_deref() == Some(n)) {
            self.error(m.loc, format!("duplicate member '{n}'"));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A bit-field member of width `w` (at `wl`).
    fn bitfield_member(&mut self, lay: &mut Layout, m: Member, (w, wl): (i64, Loc)) {
        let Some(ik) = m.ty.int_kind() else {
            self.error(wl, "bit-field has invalid type");
            return;
        };
        let maxw = if ik == IntKind::Bool {
            1
        } else {
            ik.bits().min(32) as i64
        };
        if w < 0 || w > maxw {
            self.error(wl, format!("width of bit-field ({w} bits) exceeds its type or is negative (max {maxw}; bit-fields wider than 32 bits are not supported)"));
            return;
        }
        if w == 0 {
            if m.name.is_some() {
                self.error(wl, "named bit-field has zero width");
            }
            lay.close_unit();
            return;
        }
        let w = w as u32;
        lay.align_bits(m.align);
        let (off, bit) = lay.place_bits(w);
        if m.name.is_some() {
            lay.fields.push(Field {
                name: m.name,
                ty: m.ty,
                offset: off,
                bitfield: Some(BitField { bit, width: w }),
                loc: m.loc,
            });
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A member that is not a bit-field (an array of unknown size is a flexible array member).
    fn plain_member(&mut self, lay: &mut Layout, m: Member) {
        let size = match (&m.ty.kind, self.size_of(&m.ty)) {
            (_, Some(s)) => s,
            (TypeKind::Array(el, None), _) if self.is_complete(el) => {
                lay.flexible = true;
                0
            }
            _ => {
                // Not a member: one of the record's own type (it is incomplete in its body)
                // would make the record contain itself, and walking it would not end (the
                // fuzzer's crash-4f3230c4).
                self.error(m.loc, "field has incomplete type");
                return;
            }
        };
        if native40_object(&m.ty) {
            self.error(
                m.loc,
                "a member cannot be a native 40-bit object ('__dm40', '__pm40')",
            );
        }
        let off = lay.place_field(size, self.align_of(&m.ty).max(m.align));
        lay.fields.push(Field {
            name: m.name,
            ty: m.ty,
            offset: off,
            bitfield: None,
            loc: m.loc,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// The flexible array member checks and the completed record `id`.
    fn finish_record(&mut self, id: RecordId, lay: Layout) {
        if lay.flexible && lay.fields.len() == 1 {
            let l = lay.fields[0].loc;
            self.error(l, "flexible array member in otherwise empty struct");
        }
        if lay.flexible && lay.union() {
            let l = lay.fields.last().unwrap().loc;
            self.error(l, "flexible array member in union");
        }
        let size = lay.size();
        if lay.fields.is_empty() {
            let l = self.tu.records[id as usize].loc;
            self.warn(l, "struct or union has no named members");
        }
        self.note_record_nest(id, &lay.fields);
        let r = &mut self.tu.records[id as usize];
        r.fields = lay.fields;
        r.size = size;
        r.align = lay.align;
        r.complete = true;
        r.flexible = lay.flexible;
    }

    // TRLC-LINKS: REQ-TC-921
    /// Records how deep record `id` with `fields` nests (see [`Self::type_depth`]); beyond
    /// the bound the error of [`Self::too_deep`] (REQ-TC-921).
    fn note_record_nest(&mut self, id: RecordId, fields: &[Field]) {
        let nest = 1 + fields
            .iter()
            .map(|f| self.type_depth(&f.ty))
            .max()
            .unwrap_or(0);
        let i = id as usize;
        if nest > super::MAX_DERIVATIONS {
            let l = self.tu.records[i].loc;
            self.too_deep(l, "type derived too deeply");
        }
        if self.record_nest.len() <= i {
            self.record_nest.resize(i + 1, 0);
        }
        self.record_nest[i] = nest;
    }

    // ---------------------------------------------------------------
    // enum
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    fn enum_specifier(&mut self) -> Type {
        self.bump();
        let mut attrs = Vec::new();
        self.attributes(&mut attrs);
        let tag = self.ident().map(|s| s.to_string());
        let loc = self.loc();
        if tag.is_some() {
            self.bump();
        }
        if !self.is("{") {
            return self.enum_reference(tag, loc);
        }
        self.bump();
        let id = self.enum_definition_id(&tag, loc);
        let mut en = EnumBody {
            next: 0,
            consts: Vec::new(),
            syms: Vec::new(),
        };
        while !self.is("}") && !self.at_eof() {
            if !self.enumerator(&mut en) || !self.eat(",") {
                break;
            }
        }
        self.expect("}");
        let underlying = enum_underlying(&en.consts);
        self.widen_enum_constants(&en.syms, underlying);
        let e = &mut self.tu.enums[id as usize];
        e.constants = en.consts;
        e.underlying = underlying;
        e.complete = true;
        let mut a = Vec::new();
        self.attributes(&mut a);
        Type::int(underlying)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `enum tag` without a body: its type (an unknown tag is a forward reference).
    fn enum_reference(&mut self, tag: Option<String>, loc: Loc) -> Type {
        let Some(name) = tag else {
            self.error(loc, "expected '{' or tag name after enum");
            return Type::int_();
        };
        match self.lookup_tag(&name) {
            Some(Tag::Enum(id)) => Type::int(self.tu.enums[id as usize].underlying),
            Some(Tag::Record(_)) => {
                self.error(loc, format!("'{name}' defined as wrong kind of tag"));
                Type::int_()
            }
            None => {
                // Forward reference to an enum (an extension); type int.
                let id = self.tu.enums.len() as u32;
                self.tu.enums.push(EnumDef {
                    tag: Some(name.clone()),
                    constants: vec![],
                    underlying: IntKind::Int,
                    complete: false,
                });
                self.tag_scope().insert(name, Tag::Enum(id));
                Type::int_()
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The enumeration that a body with tag `tag` defines (a new one unless an incomplete
    /// forward reference of the current scope).
    fn enum_definition_id(&mut self, tag: &Option<String>, loc: Loc) -> u32 {
        let id = match tag {
            Some(name) => self.enum_tag_id(name, loc),
            None => self.tu.enums.len() as u32,
        };
        if id as usize == self.tu.enums.len() {
            self.tu.enums.push(EnumDef {
                tag: tag.clone(),
                constants: vec![],
                underlying: IntKind::Int,
                complete: false,
            });
            if let Some(n) = tag {
                self.tag_scope().insert(n.clone(), Tag::Enum(id));
            }
        }
        id
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::enum_definition_id`] of tag `name` (the new id unless a forward reference).
    fn enum_tag_id(&mut self, name: &str, loc: Loc) -> u32 {
        match self.tag_scope_ref().get(name).copied() {
            Some(Tag::Enum(id)) if !self.tu.enums[id as usize].complete => id,
            Some(_) => {
                self.error(loc, format!("redefinition of 'enum {name}'"));
                self.tu.enums.len() as u32
            }
            None => self.tu.enums.len() as u32,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One enumerator into `en`; false when no name follows.
    fn enumerator(&mut self, en: &mut EnumBody) -> bool {
        let Some((name, nl)) = self.expect_ident() else {
            self.skip_to_semi();
            return false;
        };
        let mut a = Vec::new();
        self.attributes(&mut a);
        if self.eat("=") {
            en.next = self.const_int_expr();
        }
        if !fits_i32(en.next) {
            self.warn(nl, "enumerator value exceeds the range of int");
        }
        if self.lookup_current(&name).is_some() {
            self.error(nl, format!("redeclaration of '{name}'"));
        }
        let sid = self.new_symbol(&name, Type::int_(), (SymbolKind::EnumConst(en.next), nl));
        self.bind(&name, sid);
        en.syms.push(sid);
        en.consts.push((name, en.next));
        en.next = en.next.wrapping_add(1);
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// Enumeration constants have type int (6.4.4.3); out-of-range ones
    /// get the underlying type like common compilers.
    fn widen_enum_constants(&mut self, syms: &[SymbolId], underlying: IntKind) {
        for &s in syms {
            if matches!(self.sym(s).kind, SymbolKind::EnumConst(v) if !fits_i32(v)) {
                self.sym_mut(s).ty = Type::int(underlying);
            }
        }
    }

    // ---------------------------------------------------------------
    // Declarators
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn declarator(&mut self, base: Type, mode: DeclMode) -> Declarator {
        if !self.enter("declarator") {
            let l = self.loc();
            self.depth -= 1;
            return Declarator {
                name: None,
                ty: base,
                params: None,
                knr: None,
                attrs: vec![],
                loc: l,
            };
        }
        let d = self.declarator_inner(base, mode);
        if self.type_depth(&d.ty) > super::MAX_DERIVATIONS {
            // Typedefs derive from each other without nesting; the later passes recurse
            // through the type (REQ-TC-921).
            self.too_deep(d.loc, "type derived too deeply");
        }
        self.depth -= 1;
        d
    }

    // TRLC-LINKS: REQ-TC-051
    fn declarator_inner(&mut self, ty: Type, mode: DeclMode) -> Declarator {
        let loc = self.loc();
        let mut attrs = Vec::new();
        self.attributes(&mut attrs);
        let ty = self.pointer_prefix(ty, &mut attrs);
        if self.is("(") && self.is_nested_declarator(mode) {
            return self.nested_declarator((ty, mode), attrs);
        }
        let name = self.declarator_name(mode);
        let (ty, params, knr) = self.type_suffix(ty);
        let mut a = Vec::new();
        self.attributes(&mut a);
        self.skip_asm_label();
        self.attributes(&mut a);
        attrs.extend(a);
        Declarator {
            name,
            ty,
            params,
            knr,
            attrs,
            loc: name_loc(loc, &None),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The `*` qualifiers... prefix of a declarator applied to `ty`.
    fn pointer_prefix(&mut self, mut ty: Type, attrs: &mut Vec<Attribute>) -> Type {
        let mut stars = 0;
        while self.eat("*") {
            stars += 1;
            if stars > super::MAX_DEPTH {
                self.too_many_pointers();
                break;
            }
            let q = self.pointer_quals(attrs);
            ty = Type {
                kind: TypeKind::Pointer(Box::new(ty)),
                quals: q,
            };
        }
        ty
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of too many `*`, which are skipped.
    fn too_many_pointers(&mut self) {
        let l = self.loc();
        self.error(l, "too many levels of pointers");
        while self.eat("*") {}
    }

    // TRLC-LINKS: REQ-TC-051
    /// The qualifiers (and attributes) after a `*`.
    fn pointer_quals(&mut self, attrs: &mut Vec<Attribute>) -> Quals {
        let mut q = Quals::NONE;
        loop {
            if self.parse_qual(&mut q) {
                continue;
            }
            if !(self.is("__attribute__") || self.is("__attribute")) {
                break;
            }
            self.attributes(attrs);
        }
        q
    }

    // TRLC-LINKS: REQ-TC-051
    /// `( declarator )` suffixes: the suffixes after the parentheses apply first.
    fn nested_declarator(
        &mut self,
        (ty, mode): (Type, DeclMode),
        attrs: Vec<Attribute>,
    ) -> Declarator {
        self.bump();
        let start = self.pos;
        // Skip the nested declarator, parse the suffix first.
        self.skip_nested_parens();
        let (ty2, params, knr) = self.type_suffix(ty);
        let end = self.pos;
        self.pos = start;
        let mut d = self.declarator(ty2, mode);
        self.expect(")");
        self.pos = end;
        if d.params.is_none() && d.knr.is_none() {
            d.params = params;
            d.knr = knr;
        }
        let mut a = Vec::new();
        self.attributes(&mut a);
        d.attrs.extend(attrs);
        d.attrs.extend(a);
        d
    }

    // TRLC-LINKS: REQ-TC-051
    /// Skips to after the `)` that closes an open `(`.
    fn skip_nested_parens(&mut self) {
        let mut depth = 1;
        while depth > 0 && !self.at_eof() {
            if self.is("(") {
                depth += 1;
            } else if self.is(")") {
                depth -= 1;
            }
            self.bump();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The declared name (none in an abstract declarator; missing in a concrete one is an
    /// error).
    fn declarator_name(&mut self, mode: DeclMode) -> Option<(String, Loc)> {
        if mode == DeclMode::Abstract {
            return None;
        }
        if let Some(s) = self.ident() {
            let s = s.to_string();
            let l = self.loc();
            self.bump();
            return Some((s, l));
        }
        if mode == DeclMode::Concrete {
            let l = self.loc();
            let d = self.describe();
            self.error(l, format!("expected identifier or '(' before {d}"));
        }
        None
    }

    /// An asm label `asm("name")` (accepted and ignored).
    fn skip_asm_label(&mut self) {
        if !(self.is("asm") || self.is("__asm__") || self.is("__asm")) {
            return;
        }
        self.bump();
        self.expect("(");
        if let Tk::Str(..) = self.peek() {
            self.bump();
        }
        self.expect(")");
    }

    // TRLC-LINKS: REQ-TC-051
    fn is_nested_declarator(&self, mode: DeclMode) -> bool {
        // A concrete declarator cannot start with a parameter list, so
        // `(` always opens a nested declarator (even `int (T);` with a
        // typedef name T).
        if mode == DeclMode::Concrete {
            return true;
        }
        match self.peek_at(1) {
            Tk::Punct(p) => p == "*" || p == "(",
            Tk::Ident(s) => self.ident_opens_declarator(s, mode),
            _ => false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `( s` opens a nested declarator (an attribute, or a name that is not a type)?
    fn ident_opens_declarator(&self, s: &str, mode: DeclMode) -> bool {
        if s == "__attribute__" || s == "__attribute" {
            return true;
        }
        if mode == DeclMode::Abstract {
            return false;
        }
        !token_is_type_start(s) && !self.is_typedef_name(s) && !QUAL_KEYWORDS.contains(&s)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Array and function suffixes. Returns the type and the parameters of
    /// the first function suffix.
    #[allow(clippy::type_complexity)]
    fn type_suffix(
        &mut self,
        ty: Type,
    ) -> (Type, Option<Vec<ParamInfo>>, Option<Vec<(String, Loc)>>) {
        if !(self.is("[") || self.is("(")) {
            return self.type_suffix_inner(ty);
        }
        let r = if self.enter("declarator") {
            self.type_suffix_inner(ty)
        } else {
            (ty, None, None)
        };
        self.depth -= 1;
        r
    }

    // TRLC-LINKS: REQ-TC-051
    #[allow(clippy::type_complexity)]
    fn type_suffix_inner(
        &mut self,
        ty: Type,
    ) -> (Type, Option<Vec<ParamInfo>>, Option<Vec<(String, Loc)>>) {
        if self.is("[") {
            return (self.array_suffix(ty), None, None);
        }
        if self.is("(") {
            return self.function_suffix(ty);
        }
        (ty, None, None)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `[ length ]` and the suffixes after it, applied to element type `ty`.
    fn array_suffix(&mut self, ty: Type) -> Type {
        let l = self.loc();
        self.bump();
        let mut q = Quals::NONE;
        self.eat("static");
        while self.parse_qual(&mut q) {}
        self.eat("static");
        let len = self.array_length(l);
        self.expect("]");
        let (elem, _, _) = self.type_suffix(ty);
        self.check_array_element(&elem, l);
        let len = self.checked_array_length(len, &elem, l);
        let t = Type::array(elem, len);
        // Qualifiers in [] only matter for parameters (applied by adjust_param).
        if q.is_empty() {
            return t;
        }
        Type {
            kind: t.kind,
            quals: q,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The length of an array declarator (`None`: unknown; 1 after an error).
    fn array_length(&mut self, l: Loc) -> Option<u64> {
        if self.is("]") {
            return None;
        }
        if self.is("*") && self.is_at(1, "]") {
            self.bump();
            self.error(l, "variable length arrays are not supported");
            return None;
        }
        Some(self.array_size())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constant size expression of an array declarator (1 after an error).
    fn array_size(&mut self) -> u64 {
        let e = self.assignment_expr();
        let Some(v) = self.eval_int(&e) else {
            self.error(e.loc, "array size is not an integer constant expression (variable length arrays are not supported)");
            return 1;
        };
        if v.1 && v.0 < 0 || !e.ty.is_integer() {
            self.error(e.loc, "size of array is negative or not an integer");
            return 1;
        }
        if v.0 == 0 {
            self.warn(e.loc, "zero-size array");
        }
        v.0 as u64
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constraints on an array element type.
    fn check_array_element(&mut self, elem: &Type, l: Loc) {
        if elem.is_function() {
            self.error(l, "declaration of array of functions");
        } else if !self.is_complete(elem) && !elem.is_void() {
            self.error(l, "array has incomplete element type");
        } else if elem.is_void() {
            self.error(l, "declaration of array of voids");
        } else if self.has_flexible_member(elem) {
            self.error(l, "array of structures with a flexible array member");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A struct with a flexible array member?
    fn has_flexible_member(&self, t: &Type) -> bool {
        matches!(t.kind, TypeKind::Record(rid) if self.tu.records[rid as usize].flexible)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `len` elements of `elem`, or 1 when the array exceeds 32 bits of words (an error).
    fn checked_array_length(&mut self, len: Option<u64>, elem: &Type, l: Loc) -> Option<u64> {
        let (Some(n), Some(es)) = (len, self.size_of(elem)) else {
            return len;
        };
        if n.checked_mul(es).is_none_or(|sz| sz > u32::MAX as u64) {
            self.error(l, "size of array is too large");
            return Some(1);
        }
        len
    }

    // TRLC-LINKS: REQ-TC-051
    /// `( parameters )` and the suffixes after it, applied to return type `ty`.
    #[allow(clippy::type_complexity)]
    fn function_suffix(
        &mut self,
        ty: Type,
    ) -> (Type, Option<Vec<ParamInfo>>, Option<Vec<(String, Loc)>>) {
        let l = self.loc();
        self.bump();
        let (params, variadic, prototype, knr) = self.param_list();
        let (ret, _, _) = self.type_suffix(ty);
        if ret.is_function() {
            self.error(l, "function cannot return a function");
        } else if ret.is_array() {
            self.error(l, "function cannot return an array");
        }
        let ft = FuncType {
            ret: ret.unqual(),
            params: params.iter().map(|p| p.ty.unqual()).collect(),
            variadic,
            prototype,
        };
        (
            Type::new(TypeKind::Function(Arc::new(ft))),
            Some(params),
            knr,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    #[allow(clippy::type_complexity)]
    fn param_list(&mut self) -> (Vec<ParamInfo>, bool, bool, Option<Vec<(String, Loc)>>) {
        if self.eat(")") {
            return (vec![], false, false, None);
        }
        if self.is("void") && self.is_at(1, ")") {
            self.bump();
            self.bump();
            return (vec![], false, true, None);
        }
        if self.starts_identifier_list() {
            return (vec![], false, false, Some(self.identifier_list()));
        }
        let (params, variadic) = self.parameter_type_list();
        (params, variadic, true, None)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A K&R identifier list follows?
    fn starts_identifier_list(&self) -> bool {
        let name = self.ident().is_some_and(|s| !self.is_typedef_name(s));
        name && (self.is_at(1, ",") || self.is_at(1, ")"))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A K&R identifier list with its `)`.
    fn identifier_list(&mut self) -> Vec<(String, Loc)> {
        let mut names = Vec::new();
        while let Some(n) = self.expect_ident() {
            names.push(n);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(")");
        names
    }

    // TRLC-LINKS: REQ-TC-051
    /// A parameter type list with its `)`: the parameters and whether it ends in `...`.
    fn parameter_type_list(&mut self) -> (Vec<ParamInfo>, bool) {
        let mut params = Vec::new();
        let mut variadic = false;
        // Prototype scope for parameter names. Tags first declared in a
        // parameter list go to the enclosing scope instead (avoids the
        // classic "struct declared inside parameter list" mismatch).
        self.push_scope();
        self.scopes.last_mut().unwrap().proto = true;
        loop {
            if self.eat("...") {
                variadic = true;
                self.check_ellipsis(&params);
                break;
            }
            let Some(p) = self.parameter(&params) else {
                break;
            };
            params.push(p);
            if !self.eat(",") {
                break;
            }
        }
        self.pop_scope();
        self.expect(")");
        // `(void)` handled above; a lone `void` parameter after typedef is also void.
        if params.len() == 1 && params[0].name.is_none() && params[0].ty.is_void() {
            params.clear();
        }
        (params, variadic)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `...` needs a parameter before it.
    fn check_ellipsis(&mut self, params: &[ParamInfo]) {
        if params.is_empty() {
            let l = self.prev_loc();
            self.error(l, "ISO C requires a named argument before '...'");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One parameter declaration after `params` (`None` without specifiers).
    fn parameter(&mut self, params: &[ParamInfo]) -> Option<ParamInfo> {
        let l = self.loc();
        let Some(spec) = self.decl_spec(true) else {
            let d = self.describe();
            self.error(
                l,
                format!("expected declaration specifiers or '...' before {d}"),
            );
            return None;
        };
        if matches!(spec.storage, Some(sc) if sc != Sc::Register) {
            self.error(l, "storage class specified for parameter");
        }
        let d = self.declarator(spec.ty.clone(), DeclMode::Either);
        if !d.ty.is_array() && native40_object(&d.ty) {
            let l = self.loc();
            self.error(
                l,
                "a parameter or return value cannot be a native 40-bit object",
            );
        }
        let ty = self.adjust_param(d.ty);
        let named = d.name.is_some();
        let ty = self.non_void_param(ty, (named, params.is_empty()), l);
        let mut attrs = spec.attrs.clone();
        attrs.extend(d.attrs);
        let register = spec.storage == Some(Sc::Register);
        // Named parameters are in scope for the following parameters
        // (6.2.1p4); the symbol is reused by a function definition.
        let sym = self.param_symbol(&d.name, &ty, register);
        if spec.align.is_some() {
            self.error(l, "_Alignas specified for a parameter");
        }
        Some(ParamInfo {
            name: d.name,
            ty,
            register,
            attrs,
            sym,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// A `void` parameter is an error unless it is the lone unnamed one of `(void)`; it
    /// becomes `int`.
    fn non_void_param(&mut self, ty: Type, (named, first): (bool, bool), l: Loc) -> Type {
        if !ty.is_void() {
            return ty;
        }
        if named || !first || !self.is(")") {
            self.error(l, "parameter has void type");
        }
        Type::int_()
    }

    // TRLC-LINKS: REQ-TC-051
    /// The symbol of a named parameter in the prototype scope (a duplicate is an error).
    fn param_symbol(
        &mut self,
        name: &Option<(String, Loc)>,
        ty: &Type,
        register: bool,
    ) -> Option<SymbolId> {
        let (n, nl) = name.as_ref()?;
        if self.lookup_current(n).is_some() {
            self.error(*nl, format!("redefinition of parameter '{n}'"));
            return None;
        }
        let id = self.new_symbol(n, ty.clone(), (SymbolKind::Object, *nl));
        let sm = self.sym_mut(id);
        sm.is_param = true;
        sm.storage = Storage::Auto;
        sm.register = register;
        self.bind(n, id);
        Some(id)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parameter type adjustment (6.7.6.3p7-8).
    pub(super) fn adjust_param(&self, ty: Type) -> Type {
        match &ty.kind {
            TypeKind::Array(e, _) => Type {
                kind: TypeKind::Pointer(e.clone()),
                quals: ty.quals,
            },
            TypeKind::Function(_) => Type::ptr(ty),
            _ => ty,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// type-name (6.7.7).
    pub(super) fn type_name(&mut self) -> Option<Type> {
        let l = self.loc();
        let Some(spec) = self.decl_spec(false) else {
            let d = self.describe();
            self.error(l, format!("expected type name before {d}"));
            return None;
        };
        let d = self.declarator(spec.ty, DeclMode::Abstract);
        Some(d.ty)
    }

    // ---------------------------------------------------------------
    // Declarations
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn static_assert(&mut self) {
        let l = self.loc();
        self.bump();
        self.expect("(");
        let e = self.conditional_expr();
        let v = self.eval_int(&e);
        let mut msg = String::new();
        if self.eat(",") {
            if let Tk::Str(v, _) = self.peek().clone() {
                self.bump();
                msg = v.iter().filter_map(|&c| char::from_u32(c)).collect();
            } else {
                let lc = self.loc();
                self.error(lc, "expected string literal in _Static_assert");
            }
        }
        self.expect(")");
        self.expect(";");
        match v {
            Some((0, _)) => self.error(l, format!("static assertion failed: \"{msg}\"")),
            Some(_) => {}
            None => self.error(
                l,
                "expression in static assertion is not an integer constant expression",
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Implicit-int specifiers (used after errors and for C89 `f() {}`).
    pub(super) fn default_spec(&self, loc: Loc) -> DeclSpec {
        DeclSpec {
            storage: None,
            thread_local: false,
            inline: false,
            noreturn: false,
            ty: Type::int_(),
            attrs: vec![],
            align: None,
            type_align: None,
            loc,
            explicit_type: false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn external_declaration(&mut self) {
        if self.is("_Static_assert") {
            self.static_assert();
            return;
        }
        if self.is("asm") || self.is("__asm__") || self.is("__asm") {
            self.file_scope_asm();
            return;
        }
        let start_loc = self.loc();
        let spec = self
            .decl_spec(true)
            .or_else(|| self.implicit_int_spec(start_loc));
        if let Some(spec) = spec {
            self.declaration_rest(spec, true);
        }
    }

    /// File-scope asm: kept as a pragma-like record.
    fn file_scope_asm(&mut self) {
        let l = self.loc();
        let s = self.asm_statement();
        self.tu.pragmas.push(Pragma {
            name: "asm".into(),
            args: s.template,
            loc: l,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// Implicit int (C89) for things like `main() {}`; otherwise an error (the declaration
    /// skipped).
    fn implicit_int_spec(&mut self, start_loc: Loc) -> Option<DeclSpec> {
        if self.ident().is_some() && self.is_at(1, "(") {
            self.warn(start_loc, "type specifier missing, defaults to 'int'");
            return Some(self.default_spec(start_loc));
        }
        let d = self.describe();
        self.error(start_loc, format!("expected declaration before {d}"));
        self.skip_to_semi();
        if self.is("}") {
            self.bump();
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parses the init-declarator list after the specifiers. At file scope
    /// this may turn out to be a function definition. Returns the local
    /// declarations (block scope).
    pub(super) fn declaration_rest(&mut self, spec: DeclSpec, file_scope: bool) -> Vec<LocalDecl> {
        let mut out = Vec::new();
        if self.eat(";") {
            if !matches!(spec.ty.kind, TypeKind::Record(_)) && !spec.explicit_type {
                self.warn(spec.loc, "declaration does not declare anything");
            }
            return out;
        }
        if !spec.explicit_type {
            self.warn(spec.loc, "type specifier missing, defaults to 'int'");
        }
        self.init_declarator_list(&spec, file_scope, &mut out);
        out
    }

    // TRLC-LINKS: REQ-TC-051
    /// The init-declarators of a declaration with specifiers `spec` (a function definition
    /// ends it).
    fn init_declarator_list(
        &mut self,
        spec: &DeclSpec,
        file_scope: bool,
        out: &mut Vec<LocalDecl>,
    ) {
        let mut first = true;
        loop {
            if !self.init_declarator_step(spec, file_scope && first, out) {
                return;
            }
            first = false;
            if !self.eat(",") {
                break;
            }
        }
        if !self.expect(";") {
            self.skip_to_semi();
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One declarator of the list; false when it ends the declaration (no name, or a function
    /// definition when `may_define`).
    fn init_declarator_step(
        &mut self,
        spec: &DeclSpec,
        may_define: bool,
        out: &mut Vec<LocalDecl>,
    ) -> bool {
        let d = self.declarator(spec.ty.clone(), DeclMode::Concrete);
        if d.name.is_none() {
            self.skip_to_semi();
            return false;
        }
        if may_define && d.ty.is_function() && self.starts_function_body(&d) {
            self.function_definition(spec, d);
            return false;
        }
        self.init_declarator(spec, &d, out);
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// A function body follows the first declarator (pragmas before its `{` are taken)?
    fn starts_function_body(&mut self, d: &Declarator) -> bool {
        let mut k = 0;
        while matches!(self.peek_at(k), Tk::Pragma(_)) {
            k += 1;
        }
        if k > 0 && self.is_at(k, "{") {
            self.take_pragmas();
        }
        let knr_body = d.knr.is_some() && !self.is(";") && !self.is(",");
        self.is("{") || knr_body
    }

    // TRLC-LINKS: REQ-TC-051
    /// Declares `d` and parses its initializer; a block-scope object is added to `out`.
    fn init_declarator(&mut self, spec: &DeclSpec, d: &Declarator, out: &mut Vec<LocalDecl>) {
        let has_init = self.is("=");
        let id = self.declare(spec, d, has_init);
        if self.eat("=") {
            match id {
                Some(id) => out.extend(self.initialize(id)),
                None => {
                    let _ = self.initializer_syntax();
                }
            }
        } else if let Some(id) = id {
            self.uninitialized(id, out);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// An object declared without initializer: an automatic one is a local declaration, a
    /// block-scope static one is zero.
    fn uninitialized(&mut self, id: SymbolId, out: &mut Vec<LocalDecl>) {
        let s = self.sym(id);
        let auto = s.storage == Storage::Auto && s.kind == SymbolKind::Object && !s.is_param;
        let local_static = is_uninit_static_local(s);
        if auto {
            let ty = s.ty.clone();
            if !self.is_complete(&ty) {
                self.storage_size_unknown(id);
            }
            out.push(LocalDecl {
                sym: id,
                init: None,
            });
        } else if local_static {
            self.zero_static_local(id);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The error of an object of unknown size.
    fn storage_size_unknown(&mut self, id: SymbolId) {
        let s = self.sym(id);
        let n = s.name.clone();
        let l = s.loc;
        self.error(l, format!("storage size of '{n}' isn't known"));
    }

    // TRLC-LINKS: REQ-TC-051
    /// Block-scope static without initializer: zero.
    fn zero_static_local(&mut self, id: SymbolId) {
        let ty = self.sym(id).ty.clone();
        let size = self.size_of(&ty);
        if size.is_none() {
            self.storage_size_unknown(id);
        }
        let sm = self.sym_mut(id);
        sm.init = Some(StaticInit {
            size: size.unwrap_or(0),
            items: vec![],
        });
        sm.defined = true;
        self.add_global(id);
    }

    fn apply_attrs(&mut self, id: SymbolId, attrs: &[Attribute]) {
        for a in attrs {
            let s = &mut self.tu.symbols[id as usize];
            apply_attr(s, a);
            if !s.attrs.contains(a) {
                s.attrs.push(a.clone());
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn attach_pragmas(&mut self, id: SymbolId) {
        let pr = std::mem::take(&mut self.pending_pragmas);
        for p in &pr {
            self.attach_pragma(id, p);
        }
        self.sym_mut(id).pragmas.extend(pr);
    }

    // TRLC-LINKS: REQ-TC-051
    /// The pragmas that say what an attribute says: `#pragma interrupt`, `#pragma align n` and
    /// `#pragma section("name")`.
    fn attach_pragma(&mut self, id: SymbolId, p: &Pragma) {
        match p.name.as_str() {
            "interrupt" | "interrupt_complete" => self.sym_mut(id).interrupt = true,
            "align" => match p.align_arg() {
                Some(n) => {
                    let s = self.sym_mut(id);
                    s.align = Some(s.align.unwrap_or(1).max(n));
                }
                None => self.error(p.loc, "#pragma align takes a power of two"),
            },
            "section" => match p.string_arg() {
                Some(name) => self.sym_mut(id).section = Some(name),
                None => self.error(p.loc, "#pragma section takes (\"name\")"),
            },
            _ => {}
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Declares the entity of a declarator; returns its symbol.
    fn declare(&mut self, spec: &DeclSpec, d: &Declarator, has_init: bool) -> Option<SymbolId> {
        let (name, loc) = d.name.clone()?;
        self.check_native40(&d.ty, loc);
        let dt = Decl {
            name: &name,
            ty: d.ty.clone(),
            loc,
            has_init,
        };
        let r = if spec.storage == Some(Sc::Typedef) {
            self.declare_typedef(dt)
        } else if dt.ty.is_function() {
            self.declare_function(spec, dt)
        } else {
            self.declare_object(spec, dt)
        };
        let id = match r {
            Ok(id) => id,
            Err(done) => return done,
        };
        if let Some(a) = spec.object_align(&d.ty) {
            let s = self.sym_mut(id);
            s.align = Some(s.align.unwrap_or(1).max(a));
        }
        self.apply_attrs(id, &spec.attrs);
        self.apply_attrs(id, &d.attrs);
        self.attach_pragmas(id);
        self.check_native40_section(id);
        Some(id)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A typedef (`Err(Some(prev))`: a compatible redefinition of `prev`, nothing more to do).
    fn declare_typedef(&mut self, dt: Decl) -> Declared {
        let (name, nloc) = (dt.name, dt.loc);
        if dt.has_init {
            self.error(nloc, format!("typedef '{name}' is initialized"));
        }
        if let Some(prev) = self.lookup_current(name) {
            let p = self.sym(prev);
            if p.kind == SymbolKind::Typedef && p.ty == dt.ty {
                return Err(Some(prev));
            }
            self.error(
                nloc,
                format!("redefinition of '{name}' as a different kind of symbol or type"),
            );
        }
        let id = self.new_symbol(name, dt.ty, (SymbolKind::Typedef, nloc));
        self.bind(name, id);
        Ok(id)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A function declaration (`Err(None)`: an error).
    fn declare_function(&mut self, spec: &DeclSpec, dt: Decl) -> Declared {
        let (name, nloc) = (dt.name, dt.loc);
        let file = self.at_file_scope();
        if dt.has_init {
            self.error(
                nloc,
                format!("function '{name}' is initialized like a variable"),
            );
        }
        if !file && matches!(spec.storage, Some(Sc::Static | Sc::Auto | Sc::Register)) {
            self.error(nloc, format!("invalid storage class for function '{name}'"));
        }
        let id = self
            .link_entity(LinkReq {
                name,
                ty: dt.ty,
                kind: SymbolKind::Function,
                internal: file && spec.storage == Some(Sc::Static),
                loc: nloc,
                extern_like: spec.storage == Some(Sc::Extern) || spec.storage.is_none(),
            })
            .ok_or(None)?;
        let s = self.sym_mut(id);
        s.is_inline |= spec.inline;
        s.noreturn |= spec.noreturn;
        Ok(id)
    }

    // TRLC-LINKS: REQ-TC-051
    /// An object declaration (`Err(None)`: an error).
    fn declare_object(&mut self, spec: &DeclSpec, dt: Decl) -> Declared {
        let (name, nloc) = (dt.name, dt.loc);
        if dt.ty.is_void() {
            self.error(nloc, format!("variable or field '{name}' declared void"));
        }
        if spec.inline || spec.noreturn {
            self.error(nloc, format!("function specifier used on object '{name}'"));
        }
        if self.at_file_scope() || spec.storage == Some(Sc::Extern) {
            return self.declare_linked_object(spec, dt);
        }
        Ok(self.declare_local_object(spec, dt))
    }

    // TRLC-LINKS: REQ-TC-051
    /// An object with linkage: at file scope or `extern` (`Err(None)`: an error).
    fn declare_linked_object(&mut self, spec: &DeclSpec, dt: Decl) -> Declared {
        let file = self.at_file_scope();
        if file {
            self.check_file_scope_storage(spec, dt.loc);
        } else {
            self.check_block_extern(&dt);
        }
        let is_extern = spec.storage == Some(Sc::Extern);
        let internal = file && spec.storage == Some(Sc::Static);
        let id = self
            .link_entity(LinkReq {
                name: dt.name,
                ty: dt.ty.clone(),
                kind: SymbolKind::Object,
                internal,
                loc: dt.loc,
                extern_like: is_extern,
            })
            .ok_or(None)?;
        self.sym_mut(id).storage = Storage::Static;
        let defines = !is_extern || dt.has_init;
        if file && defines {
            self.file_object_definition(id, &dt);
        }
        Ok(id)
    }

    // TRLC-LINKS: REQ-TC-051
    /// No `auto` or `register` at file scope.
    fn check_file_scope_storage(&mut self, spec: &DeclSpec, loc: Loc) {
        if matches!(spec.storage, Some(Sc::Auto | Sc::Register)) {
            self.error(loc, "file-scope declaration specifies 'auto' or 'register'");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constraints on a block-scope `extern` object declaration.
    fn check_block_extern(&mut self, dt: &Decl) {
        let name = dt.name;
        let no_linkage = self
            .lookup_current(name)
            .is_some_and(|prev| self.sym(prev).linkage == Linkage::None);
        if no_linkage {
            self.error(
                dt.loc,
                format!("extern declaration of '{name}' follows declaration with no linkage"),
            );
        }
        if dt.has_init {
            self.error(
                dt.loc,
                format!("'{name}' has both 'extern' and initializer"),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A file-scope object definition: tentative without initializer, a second initializer is
    /// an error.
    fn file_object_definition(&mut self, id: SymbolId, dt: &Decl) {
        if !dt.has_init && self.tentative_set.insert(id) {
            self.tentative.push(id);
        }
        if dt.has_init && self.sym(id).init.is_some() {
            self.error(dt.loc, format!("redefinition of '{}'", dt.name));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A block-scope object without linkage.
    fn declare_local_object(&mut self, spec: &DeclSpec, dt: Decl) -> SymbolId {
        let name = dt.name;
        if self.lookup_current(name).is_some() {
            self.error(dt.loc, format!("redeclaration of '{name}' with no linkage"));
        }
        let is_static = spec.storage == Some(Sc::Static);
        if !is_static && native40_object(&dt.ty) {
            self.error(
                dt.loc,
                format!("'{name}': a native 40-bit object ('__dm40', '__pm40') has static storage"),
            );
        }
        let id = self.new_symbol(name, dt.ty, (SymbolKind::Object, dt.loc));
        let s = self.sym_mut(id);
        if is_static {
            s.storage = Storage::Static;
        } else {
            s.storage = Storage::Auto;
            s.register = spec.storage == Some(Sc::Register);
        }
        self.bind(name, id);
        if !is_static {
            if let Some(f) = self.func.as_mut() {
                f.locals.push(id);
            }
        }
        id
    }

    // TRLC-LINKS: REQ-TC-051
    /// Declares/merges an entity with linkage (6.2.2, 6.2.7).
    fn link_entity(&mut self, req: LinkReq) -> Option<SymbolId> {
        match self.linked_prior(req.name, req.loc)? {
            Some(p) => self.merge_linked(p, &req),
            None => Some(self.new_linked(req)),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The prior declaration with linkage of `name` (`None`: an error, a symbol without
    /// linkage redeclared).
    fn linked_prior(&mut self, name: &str, loc: Loc) -> Option<Option<SymbolId>> {
        let file = self.at_file_scope();
        // A visible prior declaration determines linkage for extern-like
        // declarations (6.2.2p4).
        let visible = if file {
            self.lookup_current(name)
        } else {
            self.lookup(name)
        };
        let prior = visible
            .or_else(|| self.linkage.get(name).copied())
            .filter(|&p| self.links_with(p, file));
        match prior {
            Some(p) if self.sym(p).linkage == Linkage::None => {
                if file || self.lookup_current(name) == Some(p) {
                    self.error(
                        loc,
                        format!("redeclaration of '{name}' as a different kind of symbol"),
                    );
                    return None;
                }
                // Shadowed local: link through the global linkage table.
                Some(self.linkage.get(name).copied())
            }
            p => Some(p),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Symbol `p` is a prior declaration for linkage (anything at file scope)?
    fn links_with(&self, p: SymbolId, file: bool) -> bool {
        let s = self.sym(p);
        let named = s.kind == SymbolKind::Typedef || matches!(s.kind, SymbolKind::EnumConst(_));
        s.linkage != Linkage::None || named || file
    }

    // TRLC-LINKS: REQ-TC-051
    /// `req` merged into prior declaration `p` (`None`: a different kind of symbol).
    fn merge_linked(&mut self, p: SymbolId, req: &LinkReq) -> Option<SymbolId> {
        let ps = self.sym(p).clone();
        let (name, loc) = (req.name, req.loc);
        if ps.kind != req.kind {
            self.error(
                loc,
                format!("'{name}' redeclared as different kind of symbol"),
            );
            return None;
        }
        self.check_linkage_change(ps.linkage, req);
        if !self.compatible(&ps.ty, &req.ty) {
            self.error(loc, format!("conflicting types for '{name}'"));
        } else {
            let c = self.composite(&ps.ty, &req.ty);
            self.sym_mut(p).ty = c;
        }
        self.bind(name, p);
        Some(p)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A declaration may not change internal to external linkage or back (6.2.2p7).
    fn check_linkage_change(&mut self, prior: Linkage, req: &LinkReq) {
        let (name, loc) = (req.name, req.loc);
        if req.internal && prior == Linkage::External {
            self.error(
                loc,
                format!("static declaration of '{name}' follows non-static declaration"),
            );
        }
        let non_static = !req.internal && !req.extern_like;
        if non_static && prior == Linkage::Internal && req.kind == SymbolKind::Object {
            self.error(
                loc,
                format!("non-static declaration of '{name}' follows static declaration"),
            );
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A new entity with linkage.
    fn new_linked(&mut self, req: LinkReq) -> SymbolId {
        let id = self.new_symbol(req.name, req.ty, (req.kind, req.loc));
        self.sym_mut(id).linkage = if req.internal {
            Linkage::Internal
        } else {
            Linkage::External
        };
        self.bind(req.name, id);
        self.linkage.insert(req.name.to_string(), id);
        id
    }

    // TRLC-LINKS: REQ-TC-051
    fn function_definition(&mut self, spec: &DeclSpec, d: Declarator) {
        let (name, nloc) = d.name.clone().unwrap();
        self.check_definition_header(spec, &d, nloc);
        let (ty, params) = match &d.knr {
            Some(names) => self.knr_parameters(names, &d.ty),
            None => (d.ty.clone(), d.params.clone().unwrap_or_default()),
        };
        let d2 = Declarator {
            ty: ty.clone(),
            ..d
        };
        let Some(id) = self.declare(spec, &d2, false) else {
            self.skip_body();
            return;
        };
        let pragmas = self.start_function(id, (&name, nloc), &ty);
        self.push_scope();
        let psyms: Vec<SymbolId> = params
            .iter()
            .enumerate()
            .map(|(i, p)| self.definition_param((i, p), nloc))
            .collect();
        let (body, end_loc) = self.function_body();
        self.pop_scope();
        let f = self.func.take().unwrap();
        self.check_labels(&f);
        self.tu.functions.push(FunctionDef {
            sym: id,
            pragma_size: self.pragma_size,
            params: psyms,
            body,
            locals: f.locals,
            labels: f.labels,
            pragmas,
            loc: nloc,
            end_loc,
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constraints on the declarator and storage class of a function definition.
    fn check_definition_header(&mut self, spec: &DeclSpec, d: &Declarator, nloc: Loc) {
        if d.params.is_none() && d.knr.is_none() {
            self.error(
                nloc,
                "function definition does not declare parameters (declared through a typedef?)",
            );
        }
        if matches!(spec.storage, Some(Sc::Typedef | Sc::Auto | Sc::Register)) {
            self.error(nloc, "invalid storage class for function definition");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The K&R declaration list: the function type with the promoted parameter types and the
    /// parameters as declared (`int` when not declared).
    fn knr_parameters(&mut self, names: &[(String, Loc)], ty: &Type) -> (Type, Vec<ParamInfo>) {
        let decls = self.knr_declarations(names);
        for (n, l) in names {
            if !decls.iter().any(|d| &d.0 == n) {
                self.warn(*l, format!("type of '{n}' defaults to 'int'"));
            }
        }
        let params: Vec<ParamInfo> = names
            .iter()
            .map(|(n, l)| ParamInfo {
                name: Some((n.clone(), *l)),
                ty: knr_param_type(&decls, n),
                register: false,
                attrs: vec![],
                sym: None,
            })
            .collect();
        (with_param_types(ty, &params), params)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The declarations between a K&R parameter list and the body.
    fn knr_declarations(&mut self, names: &[(String, Loc)]) -> Vec<(String, Type, Loc)> {
        let mut decls = Vec::new();
        while !self.is("{") && !self.at_eof() {
            self.take_pragmas();
            if self.is("{") || !self.knr_declaration(names, &mut decls) {
                break;
            }
        }
        decls
    }

    // TRLC-LINKS: REQ-TC-051
    /// One K&R parameter declaration into `decls`; false after an error.
    fn knr_declaration(
        &mut self,
        names: &[(String, Loc)],
        decls: &mut Vec<(String, Type, Loc)>,
    ) -> bool {
        let l = self.loc();
        let Some(ps) = self.decl_spec(true) else {
            let dd = self.describe();
            self.error(l, format!("expected declaration specifiers before {dd}"));
            self.skip_to_semi();
            return false;
        };
        loop {
            self.knr_declarator(names, &ps, decls);
            if !self.eat(",") {
                break;
            }
        }
        self.expect(";");
        true
    }

    // TRLC-LINKS: REQ-TC-051
    /// One declarator of a K&R parameter declaration.
    fn knr_declarator(
        &mut self,
        names: &[(String, Loc)],
        ps: &DeclSpec,
        decls: &mut Vec<(String, Type, Loc)>,
    ) {
        let pd = self.declarator(ps.ty.clone(), DeclMode::Concrete);
        let Some((n, nl)) = pd.name else {
            return;
        };
        if !names.iter().any(|x| x.0 == n) {
            self.error(
                nl,
                format!("declaration for parameter '{n}' but no such parameter"),
            );
        }
        let t = self.adjust_param(pd.ty);
        decls.push((n, t, nl));
    }

    // TRLC-LINKS: REQ-TC-051
    /// Marks function `id` defined and enters its context; returns its pragmas.
    fn start_function(
        &mut self,
        id: SymbolId,
        (name, nloc): (&str, Loc),
        ty: &Type,
    ) -> Vec<Pragma> {
        if self.sym(id).defined {
            self.error(nloc, format!("redefinition of '{name}'"));
        }
        self.sym_mut(id).defined = true;
        let fty = ty.func().cloned().unwrap();
        if !fty.ret.is_void() && !self.is_complete(&fty.ret) {
            self.error(nloc, "return type is an incomplete type");
        }
        let pragmas = self.sym(id).pragmas.clone();
        self.func = Some(FuncCtx {
            name: name.to_string(),
            ret: fty.ret.clone(),
            labels: vec![],
            label_defined: vec![],
            label_uses: vec![],
            switches: vec![],
            loops: 0,
            breakables: 0,
            next_case: 0,
            locals: vec![],
        });
        pragmas
    }

    // TRLC-LINKS: REQ-TC-051
    /// The symbol of parameter `i` of a definition (unnamed ones get a hidden name).
    fn definition_param(&mut self, (i, p): (usize, &ParamInfo), nloc: Loc) -> SymbolId {
        let (pname, ploc) = p
            .name
            .clone()
            .unwrap_or_else(|| (format!(".param.{i}"), nloc));
        self.check_definition_param(p, (&pname, ploc));
        let sid = match p.sym {
            Some(id) => id,
            None => self.new_symbol(&pname, p.ty.clone(), (SymbolKind::Object, ploc)),
        };
        let s = self.sym_mut(sid);
        s.is_param = true;
        s.storage = Storage::Auto;
        s.register = p.register;
        if p.name.is_some() {
            self.bind(&pname, sid);
        }
        self.apply_attrs(sid, &p.attrs);
        sid
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constraints on a parameter of a function definition.
    fn check_definition_param(&mut self, p: &ParamInfo, (pname, ploc): (&str, Loc)) {
        if !self.is_complete(&p.ty) {
            self.error(ploc, format!("parameter '{pname}' has incomplete type"));
        }
        if p.name.is_some() && self.lookup_current(pname).is_some() {
            self.error(ploc, format!("redefinition of parameter '{pname}'"));
        }
        if p.name.is_none() {
            self.error(ploc, "parameter name omitted in function definition");
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The compound statement of a function body and the location of its `}`.
    fn function_body(&mut self) -> (Stmt, Loc) {
        self.take_pragmas();
        let body_loc = self.loc();
        self.expect("{");
        let items = self.block_items();
        let end_loc = self.loc();
        self.expect("}");
        let body = Stmt {
            kind: StmtKind::Compound(items),
            loc: body_loc,
            pragmas: vec![],
        };
        (body, end_loc)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Every label used in function `f` must be defined.
    fn check_labels(&mut self, f: &FuncCtx) {
        for (lid, l) in &f.label_uses {
            if !f.label_defined[*lid as usize] {
                let n = f.labels[*lid as usize].clone();
                self.error(*l, format!("label '{n}' used but not defined"));
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn skip_body(&mut self) {
        if !self.is("{") {
            return;
        }
        let mut depth = 0;
        while !self.at_eof() {
            let close = self.is("}");
            depth += if self.is("{") {
                1
            } else if close {
                -1
            } else {
                0
            };
            if close && depth == 0 {
                self.bump();
                return;
            }
            self.bump();
        }
    }

    // ---------------------------------------------------------------
    // Type compatibility (6.2.7)
    // ---------------------------------------------------------------

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn compatible(&self, a: &Type, b: &Type) -> bool {
        let quals = |t: &Type| {
            let q = t.quals;
            (q.is_const, q.is_volatile, q.is_restrict, q.space)
        };
        quals(a) == quals(b) && self.compatible_unqual(a, b)
    }

    // TRLC-LINKS: REQ-TC-051
    pub(super) fn compatible_unqual(&self, a: &Type, b: &Type) -> bool {
        match (&a.kind, &b.kind) {
            (TypeKind::Pointer(x), TypeKind::Pointer(y)) => self.compatible(x, y),
            (TypeKind::Array(x, n), TypeKind::Array(y, m)) => {
                self.compatible(x, y) && lengths_compatible(*n, *m)
            }
            (TypeKind::Function(f), TypeKind::Function(g)) => self.compatible_functions(f, g),
            (x, y) => same_basic_kind(x, y),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Compatible function types (6.7.6.3p15).
    fn compatible_functions(&self, f: &FuncType, g: &FuncType) -> bool {
        if !self.compatible(&f.ret, &g.ret) {
            return false;
        }
        match (f.prototype, g.prototype) {
            (true, true) => {
                f.variadic == g.variadic
                    && f.params.len() == g.params.len()
                    && self.compatible_params(&f.params, &g.params)
            }
            (true, false) => self.prototype_fits_old_style(f, g),
            (false, true) => self.prototype_fits_old_style(g, f),
            (false, false) => true,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The parameter types pairwise compatible (unqualified)?
    fn compatible_params(&self, a: &[Type], b: &[Type]) -> bool {
        a.iter()
            .zip(b)
            .all(|(x, y)| self.compatible(&x.unqual(), &y.unqual()))
    }

    // TRLC-LINKS: REQ-TC-051
    /// 6.7.6.3p15: the prototype `p` must not be variadic and its parameters must be
    /// compatible with the default-promoted types (of the K&R definition `o`'s parameters,
    /// if any).
    fn prototype_fits_old_style(&self, p: &FuncType, o: &FuncType) -> bool {
        if p.variadic {
            return false;
        }
        if o.params.is_empty() {
            return p
                .params
                .iter()
                .all(|t| self.compatible_unqual(&t.unqual(), &default_promoted(t)));
        }
        o.params.len() == p.params.len()
            && p.params
                .iter()
                .zip(&o.params)
                .all(|(x, y)| self.compatible_unqual(&x.unqual(), &default_promoted(y)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Composite type (6.2.7p3) of two compatible types.
    pub(super) fn composite(&self, a: &Type, b: &Type) -> Type {
        match (&a.kind, &b.kind) {
            (TypeKind::Array(x, n), TypeKind::Array(y, m)) => Type {
                kind: TypeKind::Array(Box::new(self.composite(x, y)), n.or(*m)),
                quals: a.quals,
            },
            (TypeKind::Pointer(x), TypeKind::Pointer(y)) => Type {
                kind: TypeKind::Pointer(Box::new(self.composite(x, y))),
                quals: a.quals,
            },
            // The prototype wins over an old-style declaration, and the parameters of a K&R
            // definition over an empty list.
            (TypeKind::Function(f), TypeKind::Function(g)) if !f.prototype => {
                let more = g.prototype || f.params.is_empty();
                if more { b } else { a }.clone()
            }
            _ => a.clone(),
        }
    }
}

/// Declarator flavour.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DeclMode {
    /// Must have a name.
    Concrete,
    /// Must not have a name.
    Abstract,
    /// Parameter: either.
    Either,
}

// TRLC-LINKS: REQ-TC-051
fn token_is_type_start(s: &str) -> bool {
    TYPE_KEYWORDS.contains(&s) || SPEC_KEYWORDS.contains(&s)
}

// TRLC-LINKS: REQ-TC-051
fn name_loc(l: Loc, _n: &Option<(String, Loc)>) -> Loc {
    l
}

// TRLC-LINKS: REQ-TC-051
fn qualify_array_elems(t: Type, q: Quals) -> Type {
    match t.kind {
        TypeKind::Array(e, n) => Type::array(qualify_array_elems(*e, q), n),
        _ => t.qualified(q),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Type after the default argument promotions (6.5.2.2p6).
fn default_promoted(t: &Type) -> Type {
    match t.kind {
        TypeKind::Int(k) if k.rank() < IntKind::Int.rank() => {
            Type::int(if k == IntKind::Bool || k.is_signed() {
                IntKind::Int
            } else {
                IntKind::UInt
            })
        }
        TypeKind::Float(FloatKind::Float) => Type::float(FloatKind::Double),
        _ => t.unqual(),
    }
}

// TRLC-LINKS: REQ-TC-051
/// Whether `s` is in one of the keyword lists.
fn in_lists(lists: &[&[&str]], s: &str) -> bool {
    lists.iter().any(|l| l.contains(&s))
}

// TRLC-LINKS: REQ-TC-051
/// Sets the qualifier flag that `s` names (const, volatile, restrict); false for other words.
fn set_qual_flag(s: &str, q: &mut Quals) -> bool {
    match s {
        "const" | "__const" | "__const__" => q.is_const = true,
        "volatile" | "__volatile" | "__volatile__" => q.is_volatile = true,
        "restrict" | "__restrict" | "__restrict__" => q.is_restrict = true,
        _ => return false,
    }
    true
}

/// The specifiers being parsed by [`Parser::decl_spec`].
struct SpecParse {
    c: Counts,
    q: Quals,
    spec: DeclSpec,
    allow_storage: bool,
}

// TRLC-LINKS: REQ-TC-051
/// The storage class that `s` names.
fn storage_class(s: &str) -> Option<Sc> {
    match s {
        "typedef" => Some(Sc::Typedef),
        "extern" => Some(Sc::Extern),
        "static" => Some(Sc::Static),
        "auto" => Some(Sc::Auto),
        "register" => Some(Sc::Register),
        _ => None,
    }
}

/// The words handled by [`Parser::function_spec`].
const FUNC_SPEC_WORDS: &[&str] = &[
    "_Thread_local",
    "inline",
    "__inline",
    "__inline__",
    "_Noreturn",
    "__extension__",
    "__attribute__",
    "__attribute",
    "_Alignas",
];

/// The counter of a type specifier word.
type CountSlot = fn(&mut Counts) -> &mut u32;

/// The type specifier words that are counted, with their counters.
const COUNT_WORDS: &[(&str, CountSlot)] = &[
    ("void", |c| &mut c.void),
    ("char", |c| &mut c.char),
    ("short", |c| &mut c.short),
    ("int", |c| &mut c.int),
    ("long", |c| &mut c.long),
    ("float", |c| &mut c.float),
    ("double", |c| &mut c.double),
    ("__f40", |c| &mut c.f40),
    ("signed", |c| &mut c.signed),
    ("__signed", |c| &mut c.signed),
    ("__signed__", |c| &mut c.signed),
    ("unsigned", |c| &mut c.unsigned),
    ("_Bool", |c| &mut c.bool_),
    ("_Complex", |c| &mut c.complex),
    ("_Imaginary", |c| &mut c.complex),
    ("_Fract", |c| &mut c.fract),
    ("_Accum", |c| &mut c.accum),
    ("_Sat", |c| &mut c.sat),
];

// TRLC-LINKS: REQ-TC-051
/// `_Alignas` of `v` is not a positive power of 2 within the address space (0 is accepted)?
fn bad_alignment(v: i64) -> bool {
    v != 0 && !(u32::try_from(v).is_ok_and(u32::is_power_of_two))
}

// TRLC-LINKS: REQ-TC-051
/// The fixed-point type of the counted specifiers (`None`: an invalid combination).
fn fixed_spec_type(c: &Counts) -> Option<Type> {
    let others = c.void + c.char + c.int + c.float + c.double + c.bool_;
    if c.fract + c.accum > 1 || others > 0 {
        return None;
    }
    if c.short + c.long > 1 || c.short > 0 && c.long > 0 {
        return None;
    }
    Some(Type::new(TypeKind::Fixed(FixedKind {
        accum: c.accum > 0,
        size: fixed_size(c),
        unsigned: c.unsigned > 0,
        sat: c.sat > 0,
    })))
}

// TRLC-LINKS: REQ-TC-051
/// The size of a fixed-point type: `short`, `long` or neither.
fn fixed_size(c: &Counts) -> FixedSize {
    if c.short > 0 {
        FixedSize::Short
    } else if c.long > 0 {
        FixedSize::Long
    } else {
        FixedSize::Normal
    }
}

// TRLC-LINKS: REQ-TC-051
/// The non-fixed-point type of the counted specifiers (`None`: an invalid combination).
fn plain_spec_type(c: &Counts) -> Option<Type> {
    let n_base = c.void + c.char + c.int.min(1) + c.float + c.double + c.bool_;
    if c.void > 0 {
        let n = c.void + c.char + c.short + c.int + c.long;
        let n = n + c.float + c.double + c.signed + c.unsigned + c.bool_;
        return (n <= 1).then(Type::void);
    }
    if c.bool_ > 0 {
        let extra = c.short + c.long + c.signed + c.unsigned > 0;
        return (!(n_base > 1 || extra || c.bool_ > 1)).then(|| Type::int(IntKind::Bool));
    }
    if c.f40 + c.float + c.double > 0 {
        return float_spec_type(c, n_base);
    }
    if c.char > 0 {
        return char_spec_type(c);
    }
    int_spec_type(c)
}

// TRLC-LINKS: REQ-TC-051
/// [`plain_spec_type`] with `__f40`, `float` or `double`.
fn float_spec_type(c: &Counts, n_base: u32) -> Option<Type> {
    let sized = c.short + c.long + c.signed + c.unsigned > 0;
    if c.f40 > 0 {
        return f40_spec_type(c, n_base, sized);
    }
    if c.float > 0 {
        let bad = c.float > 1 || n_base > 1 || sized;
        return (!bad).then(|| Type::float(FloatKind::Float));
    }
    double_spec_type(c, n_base)
}

// TRLC-LINKS: REQ-TC-051
/// [`float_spec_type`] with `__f40` (`sized`: with short, long, signed or unsigned).
fn f40_spec_type(c: &Counts, n_base: u32, sized: bool) -> Option<Type> {
    let bad = c.f40 > 1 || n_base > 1;
    let bad = bad || sized || c.float + c.double > 0;
    (!bad).then(|| Type::float(FloatKind::Ext40))
}

// TRLC-LINKS: REQ-TC-051
/// [`float_spec_type`] with `double` (and `long double`).
fn double_spec_type(c: &Counts, n_base: u32) -> Option<Type> {
    let extra = c.short + c.signed + c.unsigned > 0 || c.long > 1;
    if c.double > 1 || n_base > 1 || extra {
        return None;
    }
    let k = if c.long > 0 {
        FloatKind::LongDouble
    } else {
        FloatKind::Double
    };
    Some(Type::float(k))
}

// TRLC-LINKS: REQ-TC-051
/// [`plain_spec_type`] with `char`.
fn char_spec_type(c: &Counts) -> Option<Type> {
    if c.char > 1 || c.int > 0 || c.short + c.long > 0 {
        return None;
    }
    let k = if c.unsigned > 0 {
        IntKind::UChar
    } else if c.signed > 0 {
        IntKind::SChar
    } else {
        IntKind::Char
    };
    Some(Type::int(k))
}

// TRLC-LINKS: REQ-TC-051
/// [`plain_spec_type`] of the integer types other than `char` and `_Bool`.
fn int_spec_type(c: &Counts) -> Option<Type> {
    let too_many = c.int > 1 || c.short > 1 || c.long > 2;
    if too_many || (c.short > 0 && c.long > 0) {
        return None;
    }
    let (signed, unsigned) = int_spec_kinds(c);
    Some(Type::int(if c.unsigned > 0 { unsigned } else { signed }))
}

// TRLC-LINKS: REQ-TC-051
/// The signed and unsigned kinds of an integer type by its `short` and `long` counts.
fn int_spec_kinds(c: &Counts) -> (IntKind, IntKind) {
    if c.short > 0 {
        return (IntKind::Short, IntKind::UShort);
    }
    match c.long {
        1 => (IntKind::Long, IntKind::ULong),
        2 => (IntKind::LongLong, IntKind::ULongLong),
        _ => (IntKind::Int, IntKind::UInt),
    }
}

/// A member declarator: name, type and location.
struct Member {
    name: Option<String>,
    ty: Type,
    /// The alignment asked for in words (1: none).
    align: u64,
    loc: Loc,
}

/// The layout of a record being defined.
struct Layout {
    kind: RecordKind,
    fields: Vec<Field>,
    /// The next free word (struct).
    next: u64,
    /// The open bit-field unit: (offset, bits used).
    unit: Option<(u64, u32)>,
    /// The union size.
    max: u64,
    /// The largest alignment of a member.
    align: u64,
    flexible: bool,
}

impl Layout {
    // TRLC-LINKS: REQ-TC-051
    fn new(kind: RecordKind) -> Self {
        Layout {
            kind,
            fields: Vec::new(),
            next: 0,
            unit: None,
            max: 0,
            align: 1,
            flexible: false,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn union(&self) -> bool {
        self.kind == RecordKind::Union
    }

    // TRLC-LINKS: REQ-TC-051
    /// Closes the open bit-field unit.
    fn close_unit(&mut self) {
        if let Some((o, _)) = self.unit.take() {
            self.next = self.next.max(o + 1);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The offset of an anonymous member of `size` words aligned to `align`.
    fn place_anonymous(&mut self, size: u64, align: u64) -> u64 {
        self.align = self.align.max(align);
        let off = if self.union() {
            0
        } else {
            self.close_unit();
            let o = self.next.next_multiple_of(align);
            self.next = o + size;
            o
        };
        self.max = self.max.max(size);
        off
    }

    // TRLC-LINKS: REQ-TC-051
    /// A bit-field with an alignment of its own starts a new unit there.
    fn align_bits(&mut self, align: u64) {
        if align > 1 {
            self.align = self.align.max(align);
            self.close_unit();
            self.next = self.next.next_multiple_of(align);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The (offset, bit) of a bit-field of `w` bits: in the open unit when it fits.
    fn place_bits(&mut self, w: u32) -> (u64, u32) {
        if self.union() {
            self.max = self.max.max(1);
            return (0, 0);
        }
        if let Some((o, used)) = self.unit.filter(|&(_, used)| used + w <= 32) {
            self.unit = Some((o, used + w));
            return (o, used);
        }
        self.close_unit();
        let o = self.next;
        self.next += 1;
        self.unit = Some((o, w));
        (o, 0)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The offset of a member of `size` words aligned to `align` (an open bit-field unit is
    /// dropped).
    fn place_field(&mut self, size: u64, align: u64) -> u64 {
        self.unit = None;
        self.align = self.align.max(align);
        let off = if self.union() {
            0
        } else {
            self.next.next_multiple_of(align)
        };
        self.next = if self.union() { 0 } else { off + size };
        self.max = self.max.max(size);
        off
    }

    // TRLC-LINKS: REQ-TC-051
    /// The size of the record: a multiple of its alignment.
    fn size(&self) -> u64 {
        let n = match (self.kind, self.unit) {
            (RecordKind::Struct, Some((o, _))) => self.next.max(o + 1),
            (RecordKind::Struct, None) => self.next,
            (RecordKind::Union, _) => self.max,
        };
        n.next_multiple_of(self.align)
    }
}

/// The enumerators parsed so far.
struct EnumBody {
    /// The value of the next enumerator without `=`.
    next: i64,
    consts: Vec<(String, i64)>,
    syms: Vec<SymbolId>,
}

// TRLC-LINKS: REQ-TC-051
/// In the range of `int`?
fn fits_i32(v: i64) -> bool {
    (i32::MIN as i64..=i32::MAX as i64).contains(&v)
}

// TRLC-LINKS: REQ-TC-051
/// The underlying type of an enumeration with constants `consts`.
fn enum_underlying(consts: &[(String, i64)]) -> IntKind {
    let min = consts.iter().map(|c| c.1).min().unwrap_or(0);
    let maxv = consts.iter().map(|c| c.1).max().unwrap_or(0);
    if fits_i32(min) && fits_i32(maxv) {
        IntKind::Int
    } else if min >= 0 && maxv <= u32::MAX as i64 {
        IntKind::UInt
    } else {
        IntKind::LongLong
    }
}

// TRLC-LINKS: REQ-TC-051
/// A block-scope static object without initializer (yet)?
fn is_uninit_static_local(s: &Symbol) -> bool {
    let local_static = s.storage == Storage::Static && s.linkage == Linkage::None;
    local_static && s.init.is_none() && s.kind == SymbolKind::Object
}

/// The effect of attribute `a` on symbol `s`.
fn apply_attr(s: &mut Symbol, a: &Attribute) {
    match a.name.as_str() {
        "interrupt" => s.interrupt = true,
        "noreturn" => s.noreturn = true,
        "weak" => s.weak = true,
        "section" => {
            if let Some(AttrArg::Str(n)) = a.args.first() {
                s.section = Some(n.clone());
            }
        }
        "aligned" => s.align = Some(s.align.unwrap_or(1).max(attr_alignment(a))),
        _ => {}
    }
}

/// Words of plain `__attribute__((aligned))`, the largest alignment an access asks for: a long
/// word (PGR 6-8).
const LARGEST_ALIGNMENT: u64 = 2;

/// The alignment of `aligned(n)` (1 when `n` is 0 or an error).
fn attr_alignment(a: &Attribute) -> u64 {
    match a.args.first() {
        None => LARGEST_ALIGNMENT,
        Some(AttrArg::Int(v)) if *v > 0 && !bad_alignment(*v) => *v as u64,
        _ => 1,
    }
}

/// The largest `aligned` of `attrs`.
fn aligned_attr(attrs: &[Attribute]) -> Option<u64> {
    let aligned = attrs.iter().filter(|a| a.name == "aligned");
    aligned.map(attr_alignment).max()
}

/// A declarator being declared: name, type, location and whether an initializer follows.
struct Decl<'a> {
    name: &'a str,
    ty: Type,
    loc: Loc,
    has_init: bool,
}

/// The symbol declared (`Ok`), or the result of [`Parser::declare`] when it is already
/// complete (`Err`: an error or a repeated typedef).
type Declared = Result<SymbolId, Option<SymbolId>>;

/// A declaration of an entity with linkage.
struct LinkReq<'a> {
    name: &'a str,
    ty: Type,
    kind: SymbolKind,
    /// `static` at file scope.
    internal: bool,
    loc: Loc,
    /// `extern` or (for a function) no storage class.
    extern_like: bool,
}

// TRLC-LINKS: REQ-TC-051
/// The type of K&R parameter `n` from its declaration (`int` when not declared).
fn knr_param_type(decls: &[(String, Type, Loc)], n: &str) -> Type {
    decls
        .iter()
        .find(|d| d.0 == n)
        .map(|d| d.1.clone())
        .unwrap_or_else(Type::int_)
}

// TRLC-LINKS: REQ-TC-051
/// Function type `ty` of a K&R definition with parameters `params`: a caller passes each in
/// its default-promoted type (6.5.2.2p6, 6.7.6.3p15).
fn with_param_types(ty: &Type, params: &[ParamInfo]) -> Type {
    let TypeKind::Function(f) = &ty.kind else {
        return ty.clone();
    };
    let mut f2 = (**f).clone();
    f2.params = params.iter().map(|p| default_promoted(&p.ty)).collect();
    Type::new(TypeKind::Function(Arc::new(f2)))
}

// TRLC-LINKS: REQ-TC-051
/// Array lengths compatible: equal or one unknown?
fn lengths_compatible(n: Option<u64>, m: Option<u64>) -> bool {
    n.is_none() || m.is_none() || n == m
}

// TRLC-LINKS: REQ-TC-051
/// [`Parser::compatible_unqual`] of the types without components to compare.
fn same_basic_kind(a: &TypeKind, b: &TypeKind) -> bool {
    match (a, b) {
        (TypeKind::Void, TypeKind::Void) | (TypeKind::VaList, TypeKind::VaList) => true,
        (TypeKind::Int(x), TypeKind::Int(y)) => x == y,
        (TypeKind::Float(x), TypeKind::Float(y)) => x == y,
        (TypeKind::Fixed(x), TypeKind::Fixed(y)) => x == y,
        (TypeKind::Record(x), TypeKind::Record(y)) => x == y,
        _ => false,
    }
}

// TRLC-LINKS: REQ-TC-1526
/// An object, or an array of objects, qualified `__dm40` or `__pm40`.
pub(super) fn native40_object(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Array(e, _) => ty.quals.space.native40() || native40_object(e),
        _ => ty.quals.space.native40(),
    }
}
