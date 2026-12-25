// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! The typed AST produced by [`crate::parse`].
//!
//! Every expression carries its C type ([`Expr::ty`]) and value category
//! ([`Expr::lvalue`]). All implicit conversions are explicit [`ExprKind::Cast`]
//! nodes: reading an lvalue is `Cast(LValueToRValue, e)`, array and function
//! designators decay through `ArrayToPointer` / `FunctionToPointer`, and
//! integer promotions and usual arithmetic conversions appear as
//! conversion casts on the operands. Consequently the operands of a
//! [`ExprKind::Binary`] arithmetic operator already have the operator's
//! computation type (with the fixed-point exceptions documented there).
//!
//! Sizes and offsets are in 32-bit words (`sizeof` units).

use std::sync::Arc;

pub use crate::builtins::Builtin;
use crate::diag::{Diag, Loc};
use crate::types::{FloatFormat, FloatKind, IntKind, RecordId, Type, TypeKind};

/// Unique id of a declared entity: index into [`TranslationUnit::symbols`].
pub type SymbolId = u32;
/// Index into [`TranslationUnit::strings`].
pub type StringId = u32;
/// Index into [`FunctionDef::labels`].
pub type LabelId = u32;
/// Id of a `case`/`default` label within its function (unique per function).
pub type CaseId = u32;

/// Target configuration the AST was produced for.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Target {
    /// The format of `double` (`-fdouble=N`).
    pub double: FloatFormat,
    /// The format of `long double` (`-flong-double=N`, else that of `double`); never narrower
    /// than `double` ([`crate::Options::float_formats`]).
    pub long_double: FloatFormat,
    /// Functions are optimised for size unless their attributes say otherwise (`-Os`).
    pub opt_size: bool,
    /// No function goes through the optimiser (sir `FuncAttrs::no_opt`).
    pub no_opt: bool,
    /// File-wide size controls copied to every function (`sir::FuncAttrs`):
    /// `-fno-unroll-loops`, `-fno-version-loops`, `-fno-inline-functions`, `-fno-simd`,
    /// `-fno-modulo-sched`.
    pub no_unroll: bool,
    pub no_version: bool,
    pub no_inline: bool,
    pub no_simd: bool,
    pub no_pipeline: bool,
    /// `-fcircbuf` (sir `ring_idioms`).
    pub circbuf: bool,
    /// `-fsplit-streams` (sir `split_streams`).
    pub split_streams: bool,
    /// `-fno-index-spans` (sir `span`).
    pub no_index_spans: bool,
    /// `-fno-wrapped-rings` (sir `wrapped_rings` off without `-fcircbuf`).
    pub no_wrapped_rings: bool,
    /// `-fwcet-safe` (sir `FuncAttrs::wcet_safe`: no clocked loops).
    pub wcet_safe: bool,
}

impl Target {
    // TRLC-LINKS: REQ-TC-051
    /// Bits of a floating type's representation (32, 40 or 64).
    pub fn float_bits(&self, k: FloatKind) -> u32 {
        match k {
            FloatKind::Float => 32,
            FloatKind::Ext40 => 40,
            FloatKind::Double => self.double.bits(),
            FloatKind::LongDouble => self.long_double.bits(),
        }
    }
    // TRLC-LINKS: REQ-TC-051
    /// Words of a floating type in memory.
    pub fn float_words(&self, k: FloatKind) -> u32 {
        if self.float_bits(k) == 32 {
            1
        } else {
            2
        }
    }
}

/// A whole translation unit.
#[derive(Clone, Debug, Default)]
pub struct TranslationUnit {
    /// File names, indexed by [`Loc::file`].
    pub files: Vec<String>,
    /// Target configuration.
    pub target: Target,
    /// Every declared entity (objects, functions, typedefs, enumeration
    /// constants, parameters, compound literals), indexed by [`SymbolId`].
    /// Redeclarations of the same entity with linkage share one id.
    pub symbols: Vec<Symbol>,
    /// Structure and union definitions.
    pub records: Vec<RecordDef>,
    /// Enumerations (for information; enumerated types are their
    /// compatible integer type in [`Type`]).
    pub enums: Vec<EnumDef>,
    /// All string literals, indexed by [`StringId`].
    pub strings: Vec<StringLiteral>,
    /// Function definitions in source order.
    pub functions: Vec<FunctionDef>,
    /// Objects with static storage duration defined in this unit (file
    /// scope, block-scope `static`, file-scope compound literals), in
    /// definition order. Each has [`Symbol::init`] set (tentative
    /// definitions are zero-initialised).
    pub globals: Vec<SymbolId>,
    /// Pragmas not attached to any declaration or statement.
    pub pragmas: Vec<Pragma>,
    /// Warnings (translation succeeded).
    pub warnings: Vec<Diag>,
}

impl TranslationUnit {
    // TRLC-LINKS: REQ-TC-051
    /// Size in words of a complete object type (0 for void, functions and
    /// incomplete types).
    pub fn size_of(&self, ty: &Type) -> u64 {
        size_of(ty, &self.records, self.target).unwrap_or(0)
    }
    // TRLC-LINKS: REQ-TC-1523
    /// Alignment in words of a type ([`align_of`]).
    pub fn align_of(&self, ty: &Type) -> u64 {
        align_of(ty, &self.records, self.target)
    }
    // TRLC-LINKS: REQ-TC-051
    /// The symbol with an id.
    pub fn sym(&self, id: SymbolId) -> &Symbol {
        &self.symbols[id as usize]
    }
    // TRLC-LINKS: REQ-TC-051
    /// The record definition of a struct/union type.
    pub fn record(&self, id: RecordId) -> &RecordDef {
        &self.records[id as usize]
    }
    // TRLC-LINKS: REQ-TC-051
    /// Symbols with external linkage that are referenced or declared but
    /// not defined here.
    pub fn externs(&self) -> impl Iterator<Item = &Symbol> {
        self.symbols.iter().filter(|s| {
            s.linkage == Linkage::External
                && !s.defined
                && matches!(s.kind, SymbolKind::Object | SymbolKind::Function)
        })
    }
}

// TRLC-LINKS: REQ-TC-1526
/// Size in words of the floating type `ty` of kind `k`: a native 40-bit object is one 48-bit
/// memory word.
fn float_size(ty: &Type, k: FloatKind, target: Target) -> u64 {
    if ty.quals.space.native40() {
        1
    } else {
        target.float_words(k) as u64
    }
}

// TRLC-LINKS: REQ-TC-051
/// Size in words of a type (`None` if incomplete or not an object type).
pub fn size_of(ty: &Type, records: &[RecordDef], target: Target) -> Option<u64> {
    Some(match &ty.kind {
        TypeKind::Void | TypeKind::Function(_) => return None,
        TypeKind::Int(k) => k.words(),
        TypeKind::Float(k) => float_size(ty, *k, target),
        TypeKind::Fixed(k) => k.words(),
        TypeKind::Pointer(_) | TypeKind::VaList => 1,
        TypeKind::Array(e, n) => size_of(e, records, target)?.checked_mul((*n)?)?,
        TypeKind::Record(id) => return record_size(records, *id),
    })
}

// TRLC-LINKS: REQ-TC-1523
/// Alignment in words of a type: 2 for the 40-bit float (its memory image is a long word,
/// which the long-word move of PX reads at an even address only, docs/abi.md), for an array
/// of such elements and for a record with such a member; 1 for every other type.
pub fn align_of(ty: &Type, records: &[RecordDef], target: Target) -> u64 {
    match &ty.kind {
        TypeKind::Float(_) if ty.quals.space.native40() => 1,
        TypeKind::Float(k) if target.float_bits(*k) == 40 => 2,
        TypeKind::Array(e, _) => align_of(e, records, target),
        TypeKind::Record(id) => records.get(*id as usize).map_or(1, |r| r.align.max(1)),
        _ => 1,
    }
}

// TRLC-LINKS: REQ-TC-051
/// Size in words of record `id` (`None` if unknown or incomplete).
fn record_size(records: &[RecordDef], id: RecordId) -> Option<u64> {
    let r = records.get(id as usize)?;
    r.complete.then_some(r.size)
}

/// Linkage of an identifier (6.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Linkage {
    /// External linkage.
    External,
    /// Internal linkage (`static` at file scope).
    Internal,
    /// No linkage (locals, parameters, typedefs, ...).
    None,
}

/// Storage duration of an object (6.2.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Storage {
    /// Static storage duration.
    Static,
    /// Automatic storage duration.
    Auto,
    /// Not an object (function, typedef, enumeration constant).
    None,
}

/// What a symbol denotes.
#[derive(Clone, Debug, PartialEq)]
pub enum SymbolKind {
    /// An object (variable, parameter, compound literal).
    Object,
    /// A function.
    Function,
    /// A typedef name.
    Typedef,
    /// An enumeration constant with its value (type `int`).
    EnumConst(i64),
}

/// A declared entity.
#[derive(Clone, Debug)]
pub struct Symbol {
    /// Its id (index in [`TranslationUnit::symbols`]).
    pub id: SymbolId,
    /// Identifier (synthesised `.compound.N` for compound literals).
    pub name: String,
    /// Declared type (for arrays of unknown size completed by an
    /// initializer, the completed type).
    pub ty: Type,
    /// Kind.
    pub kind: SymbolKind,
    /// Location of the (first) declaration.
    pub loc: Loc,
    /// Linkage.
    pub linkage: Linkage,
    /// Storage duration.
    pub storage: Storage,
    /// Declared `register`.
    pub register: bool,
    /// Defined in this unit (function body, object definition, or
    /// tentative definition).
    pub defined: bool,
    /// Initial value of a static-storage object.
    pub init: Option<StaticInit>,
    /// Is a function parameter.
    pub is_param: bool,
    /// `inline` function.
    pub is_inline: bool,
    /// `_Noreturn` or `__attribute__((noreturn))`.
    pub noreturn: bool,
    /// Interrupt handler (`__attribute__((interrupt))` or `#pragma interrupt`).
    pub interrupt: bool,
    /// `__attribute__((section("x")))`.
    pub section: Option<String>,
    /// Requested alignment in words (`_Alignas`, `aligned(n)` in bytes is
    /// interpreted as words since CHAR_BIT is 32).
    pub align: Option<u64>,
    /// `__attribute__((weak))`.
    pub weak: bool,
    /// All attributes as written.
    pub attrs: Vec<Attribute>,
    /// Pragmas that preceded the declaration.
    pub pragmas: Vec<Pragma>,
    /// The symbol was referenced in an expression.
    pub used: bool,
}

/// A GNU-style attribute: `name` or `name(args)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Attribute {
    /// Attribute name with any `__` prefix/suffix removed.
    pub name: String,
    /// Arguments.
    pub args: Vec<AttrArg>,
    /// Location.
    pub loc: Loc,
}

/// An attribute argument.
#[derive(Clone, Debug, PartialEq)]
pub enum AttrArg {
    /// Integer constant expression.
    Int(i64),
    /// String literal (concatenated, decoded).
    Str(String),
    /// Identifier.
    Ident(String),
}

/// A `#pragma` / `_Pragma`.
#[derive(Clone, Debug, PartialEq)]
pub struct Pragma {
    /// First word (e.g. `interrupt`, `loop_count`).
    pub name: String,
    /// Remaining tokens, separated by single spaces (e.g. `( 4 , 64 , 4 )`).
    pub args: String,
    /// Location of the directive.
    pub loc: Loc,
}

impl Pragma {
    // TRLC-LINKS: REQ-TC-051
    /// Parses `( n, n, ... )` arguments as integers, if they have that form.
    pub fn int_args(&self) -> Option<Vec<i64>> {
        let s = self.args.trim();
        let s = s.strip_prefix('(')?.strip_suffix(')')?;
        if s.trim().is_empty() {
            return Some(vec![]);
        }
        s.split(',')
            .map(|p| {
                let p: String = p.chars().filter(|c| !c.is_whitespace()).collect();
                let (neg, p) = match p.strip_prefix('-') {
                    Some(r) => (true, r.to_string()),
                    None => (false, p),
                };
                let v = crate::literal::parse_int(&p).ok()?.value as i64;
                Some(if neg { -v } else { v })
            })
            .collect()
    }
}

/// Structure or union.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordKind {
    /// `struct`.
    Struct,
    /// `union`.
    Union,
}

/// A structure or union type and its layout.
#[derive(Clone, Debug)]
pub struct RecordDef {
    /// Struct or union.
    pub kind: RecordKind,
    /// Tag, if any.
    pub tag: Option<String>,
    /// Members in declaration order (anonymous struct/union members have
    /// `name == None` and a record type).
    pub fields: Vec<Field>,
    /// Size in words (including a final partial bit-field unit; a flexible
    /// array member adds nothing).
    pub size: u64,
    /// Alignment in words ([`align_of`]): the largest of its members'.
    pub align: u64,
    /// The definition has been seen.
    pub complete: bool,
    /// Last member is a flexible array member.
    pub flexible: bool,
    /// Location of the tag/definition.
    pub loc: Loc,
}

/// Bit-field placement: bits `bit .. bit+width` (LSB = bit 0) of the
/// 32-bit word at the field's offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitField {
    /// First bit (0 = least significant).
    pub bit: u32,
    /// Width in bits (1..=32; 0-width bit-fields are not members).
    pub width: u32,
}

/// A structure/union member.
#[derive(Clone, Debug)]
pub struct Field {
    /// Name (`None` for anonymous struct/union members).
    pub name: Option<String>,
    /// Declared type.
    pub ty: Type,
    /// Offset in words from the start of the record.
    pub offset: u64,
    /// Bit-field placement, if a bit-field.
    pub bitfield: Option<BitField>,
    /// Location.
    pub loc: Loc,
}

/// An enumeration.
#[derive(Clone, Debug)]
pub struct EnumDef {
    /// Tag, if any.
    pub tag: Option<String>,
    /// Constants and values.
    pub constants: Vec<(String, i64)>,
    /// Compatible integer type (`int`, or `unsigned int` / `long long` when
    /// the values require it).
    pub underlying: IntKind,
    /// Definition seen.
    pub complete: bool,
}

/// A string literal (after concatenation), stored as an array object.
#[derive(Clone, Debug, PartialEq)]
pub struct StringLiteral {
    /// Element values, one 32-bit word each, including the terminating 0.
    pub values: Vec<u32>,
    /// Element type (`char` for plain and `u8`, `unsigned int` for `u`/`U`,
    /// `int` for `L`).
    pub elem: Type,
    /// Location.
    pub loc: Loc,
}

/// Initial value of a static-storage object: the object is zero-filled,
/// then each item stores one word.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct StaticInit {
    /// Object size in words.
    pub size: u64,
    /// Non-zero words sorted by offset (offsets are unique). Multi-word
    /// scalars are split with the least significant word first; bit-fields
    /// are merged into their word.
    pub items: Vec<StaticItem>,
}

/// One initialised word of a static object.
#[derive(Clone, Debug, PartialEq)]
pub struct StaticItem {
    /// Word offset within the object.
    pub offset: u64,
    /// Value.
    pub value: StaticValue,
}

/// A word value in a static initializer.
#[derive(Clone, Debug, PartialEq)]
pub enum StaticValue {
    /// A plain 32-bit word.
    Word(u32),
    /// The 40-bit word of a native 40-bit object (`__dm40`, `__pm40`).
    Wide(u64),
    /// The address of an object/function/string plus a word offset.
    Addr {
        /// What is addressed.
        target: AddrTarget,
        /// Offset in words.
        offset: i64,
    },
}

/// Base of an address constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddrTarget {
    /// An object or function symbol.
    Symbol(SymbolId),
    /// A string literal.
    String(StringId),
}

/// A function definition.
#[derive(Clone, Debug)]
pub struct FunctionDef {
    /// The function symbol.
    pub sym: SymbolId,
    /// Parameter symbols in order (unnamed parameters get synthesised
    /// symbols named `.param.N`).
    pub params: Vec<SymbolId>,
    /// Body (a [`StmtKind::Compound`]).
    pub body: Stmt,
    /// All automatic local objects (including automatic compound
    /// literals), excluding parameters.
    pub locals: Vec<SymbolId>,
    /// Label names, indexed by [`LabelId`].
    pub labels: Vec<String>,
    /// Pragmas preceding the definition.
    pub pragmas: Vec<Pragma>,
    /// Location of the declarator.
    pub loc: Loc,
    /// Location of the closing brace.
    pub end_loc: Loc,
}

/// A statement.
#[derive(Clone, Debug)]
pub struct Stmt {
    /// What it is.
    pub kind: StmtKind,
    /// Location.
    pub loc: Loc,
    /// Pragmas immediately preceding the statement (e.g. `loop_count`).
    pub pragmas: Vec<Pragma>,
}

/// An automatic object declaration inside a block.
#[derive(Clone, Debug)]
pub struct LocalDecl {
    /// The object.
    pub sym: SymbolId,
    /// Initializer, if any.
    pub init: Option<Init>,
}

/// Statement kinds. Conditions (`if`, loops, `?:`, `&&`, `||`, `!`)
/// are scalar rvalues compared against zero.
#[derive(Clone, Debug)]
pub enum StmtKind {
    /// `{ ... }`.
    Compound(Vec<Stmt>),
    /// Declarations of automatic objects (in order); typedefs, static and
    /// extern block-scope declarations produce no statement.
    Decl(Vec<LocalDecl>),
    /// Expression statement.
    Expr(Expr),
    /// `;`.
    Null,
    /// `if`.
    If {
        /// Condition.
        cond: Expr,
        /// Then branch.
        then: Box<Stmt>,
        /// Else branch.
        els: Option<Box<Stmt>>,
    },
    /// `while`.
    While {
        /// Condition.
        cond: Expr,
        /// Body.
        body: Box<Stmt>,
    },
    /// `do ... while`.
    DoWhile {
        /// Body.
        body: Box<Stmt>,
        /// Condition.
        cond: Expr,
    },
    /// `for` (the init clause, if a declaration, is a `Decl` statement).
    For {
        /// Init clause.
        init: Option<Box<Stmt>>,
        /// Condition (absent = true).
        cond: Option<Expr>,
        /// Step expression.
        step: Option<Expr>,
        /// Body.
        body: Box<Stmt>,
    },
    /// `switch`. `cond` is already promoted; case values are converted
    /// to its type.
    Switch {
        /// Controlling expression.
        cond: Expr,
        /// Body.
        body: Box<Stmt>,
        /// All `case` labels of this switch: value and id.
        cases: Vec<(i64, CaseId)>,
        /// The `default` label, if any.
        default: Option<CaseId>,
    },
    /// `case value:` label.
    Case {
        /// Id (matches the switch's `cases`).
        id: CaseId,
        /// Converted value.
        value: i64,
        /// Labelled statement.
        body: Box<Stmt>,
    },
    /// `default:` label.
    Default {
        /// Id (matches the switch's `default`).
        id: CaseId,
        /// Labelled statement.
        body: Box<Stmt>,
    },
    /// `break`.
    Break,
    /// `continue`.
    Continue,
    /// `return`, with the value converted to the return type.
    Return(Option<Expr>),
    /// `goto label`.
    Goto(LabelId),
    /// `label: stmt`.
    Label {
        /// Label.
        label: LabelId,
        /// Labelled statement.
        body: Box<Stmt>,
    },
    /// `asm("...")` / `__asm__ volatile ("..." : outputs : inputs : clobbers)`.
    Asm(AsmStmt),
}

/// An inline assembly statement.
#[derive(Clone, Debug)]
pub struct AsmStmt {
    /// The template string (decoded).
    pub template: String,
    /// `volatile` was given.
    pub volatile: bool,
    /// Output operands: constraint and lvalue.
    pub outputs: Vec<(String, Expr)>,
    /// Input operands: constraint and rvalue.
    pub inputs: Vec<(String, Expr)>,
    /// Clobber list.
    pub clobbers: Vec<String>,
}

/// An initializer for an automatic object (or an automatic compound
/// literal): if `zero_fill`, the whole object is first set to zero, then
/// each item is stored in order (later items may overwrite earlier ones).
#[derive(Clone, Debug)]
pub struct Init {
    /// Zero the object first (brace-enclosed initializers).
    pub zero_fill: bool,
    /// Stores.
    pub items: Vec<InitItem>,
}

/// One store of an [`Init`].
#[derive(Clone, Debug)]
pub struct InitItem {
    /// Word offset in the object.
    pub offset: u64,
    /// Type of the stored sub-object (a scalar, or a struct/union for a
    /// copy from a struct-typed expression).
    pub ty: Type,
    /// Bit-field placement, if storing to a bit-field.
    pub bitfield: Option<BitField>,
    /// Value, already converted to `ty`.
    pub value: Expr,
}

/// A typed expression.
#[derive(Clone, Debug)]
pub struct Expr {
    /// What it is.
    pub kind: ExprKind,
    /// Its C type (for lvalues, the qualified object type; for rvalues,
    /// unqualified).
    pub ty: Type,
    /// Designates an object or function (6.3.2.1).
    pub lvalue: bool,
    /// Location.
    pub loc: Loc,
}

/// Implicit or explicit conversion kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CastKind {
    /// Read the value of an lvalue (6.3.2.1p2). For a bit-field member the
    /// lowering extracts the field.
    LValueToRValue,
    /// Array designator to pointer to its first element.
    ArrayToPointer,
    /// Function designator to pointer to function.
    FunctionToPointer,
    /// Integer to integer of a different kind (promotions, conversions):
    /// truncate or sign/zero-extend per the source type.
    IntCast,
    /// Scalar to `_Bool`: `x != 0`.
    ToBool,
    /// Integer to floating.
    IntToFloat,
    /// Floating to integer (truncation toward zero).
    FloatToInt,
    /// Floating to floating.
    FloatCast,
    /// Integer to fixed-point (saturating if the target is `_Sat`).
    IntToFixed,
    /// Fixed-point to integer (rounds toward zero).
    FixedToInt,
    /// Fixed-point to fixed-point.
    FixedCast,
    /// Fixed-point to floating.
    FixedToFloat,
    /// Floating to fixed-point.
    FloatToFixed,
    /// Pointer to pointer (no change of representation).
    PtrCast,
    /// Integer to pointer.
    IntToPtr,
    /// Pointer to integer.
    PtrToInt,
    /// A null pointer constant to a pointer type.
    NullToPtr,
    /// Any expression to `void` (value discarded).
    ToVoid,
    /// No representation change (e.g. qualifier change, enum to int,
    /// same-representation integer kinds such as `int`/`long`).
    NoOp,
}

/// Unary operators on rvalues.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    /// `-x` (operand promoted).
    Neg,
    /// `~x` (operand promoted).
    BitNot,
    /// `!x` (scalar operand, result `int`).
    LogNot,
}

/// Binary operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `%`
    Rem,
    /// `+` (arithmetic only; pointer arithmetic uses [`ExprKind::PtrAdd`])
    Add,
    /// `-` (arithmetic only)
    Sub,
    /// `<<` (each operand promoted separately; result has the left type)
    Shl,
    /// `>>` (arithmetic shift for signed left operands)
    Shr,
    /// `<` (result `int`; operands converted to a common type, or both pointers)
    Lt,
    /// `>`
    Gt,
    /// `<=`
    Le,
    /// `>=`
    Ge,
    /// `==`
    Eq,
    /// `!=`
    Ne,
    /// `&`
    BitAnd,
    /// `^`
    BitXor,
    /// `|`
    BitOr,
    /// `&&` (scalar operands, short-circuit, result `int`)
    LogAnd,
    /// `||`
    LogOr,
}

impl BinOp {
    // TRLC-LINKS: REQ-TC-051
    /// Comparison operator?
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne
        )
    }
}

/// Increment/decrement forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IncDec {
    /// `++x`
    PreInc,
    /// `--x`
    PreDec,
    /// `x++`
    PostInc,
    /// `x--`
    PostDec,
}

/// Expression kinds.
#[derive(Clone, Debug)]
pub enum ExprKind {
    /// Integer constant: the value as a 64-bit two's-complement pattern
    /// (sign-extended for signed types, zero-extended for unsigned).
    IntConst(i64),
    /// Floating constant (already rounded to `float` precision when the
    /// type is 32-bit).
    FloatConst(f64),
    /// Fixed-point constant: raw bits (value × 2^fbits), saturated.
    FixedConst(i128),
    /// A string literal (lvalue of array type).
    StringLit(StringId),
    /// Reference to an object, function or parameter (lvalue).
    Var(SymbolId),
    /// Conversion of the operand to [`Expr::ty`].
    Cast(CastKind, Box<Expr>),
    /// Unary arithmetic.
    Unary(UnaryOp, Box<Expr>),
    /// `&lvalue` (result: pointer rvalue).
    AddrOf(Box<Expr>),
    /// `*pointer` (result: lvalue of the pointed-to type).
    Deref(Box<Expr>),
    /// `++`/`--` on a modifiable scalar lvalue; for pointers the step is
    /// the pointee size, for floating/fixed it is 1 converted.
    IncDec(IncDec, Box<Expr>),
    /// Binary operator on converted operands. For fixed-point op integer
    /// the integer operand keeps its promoted integer type and the result
    /// has the fixed-point type (TR 18037 4.1.4 is exact for such mixes);
    /// comparisons of such operands yield `int`.
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// `pointer + index` (index is an `int`-or-wider integer rvalue;
    /// scaled by the pointee size in words by the lowering). Also produced
    /// for `index + pointer`, `pointer - index` (index negated) and `a[i]`
    /// (as `Deref(PtrAdd)`).
    PtrAdd(Box<Expr>, Box<Expr>),
    /// `pointer - pointer`: difference in elements (`ptrdiff_t`).
    PtrDiff(Box<Expr>, Box<Expr>),
    /// `lvalue = value` (value converted to the lvalue's unqualified type).
    Assign(Box<Expr>, Box<Expr>),
    /// `lvalue op= value`: computes `(T)((C)lvalue op value)` where `C` is
    /// `op_ty` and `T` the lvalue type. When `op_ty` is a pointer type, `op`
    /// is `Add`/`Sub` with an integer `value` (pointer arithmetic).
    CompoundAssign {
        /// The arithmetic operator.
        op: BinOp,
        /// Target lvalue.
        lhs: Box<Expr>,
        /// Right operand (converted to `op_ty`, except shift counts,
        /// pointer offsets and fixed-point/integer mixes).
        rhs: Box<Expr>,
        /// Computation type.
        op_ty: Type,
    },
    /// `c ? a : b` (`a`, `b` converted to the result type).
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `a, b`.
    Comma(Box<Expr>, Box<Expr>),
    /// Function call: `callee` is a pointer-to-function rvalue; arguments
    /// are converted to the parameter types (default argument promotions
    /// for variadic / unprototyped arguments).
    Call(Box<Expr>, Vec<Expr>),
    /// Member access `base.field` (`p->f` is `Member(Deref(p))`). `base`
    /// has record type; the result is an lvalue if `base` is.
    Member {
        /// The record-typed operand.
        base: Box<Expr>,
        /// Record id.
        record: RecordId,
        /// Field index in [`RecordDef::fields`].
        field: usize,
        /// Copy of the field offset in words.
        offset: u64,
        /// Copy of the bit-field placement.
        bitfield: Option<BitField>,
    },
    /// A compound literal object (lvalue). `init` is present for automatic
    /// compound literals (to be performed when evaluated); static ones are
    /// initialised through [`Symbol::init`].
    CompoundLit(SymbolId, Option<Box<Init>>),
    /// A call of a compiler builtin with type-checked, converted arguments.
    /// `ty_arg` holds the type operand of `__builtin_va_arg`.
    Builtin(Builtin, Vec<Expr>, Option<Type>),
}

impl Expr {
    // TRLC-LINKS: REQ-TC-051
    /// Strips `NoOp` casts.
    pub fn skip_noop(&self) -> &Expr {
        match &self.kind {
            ExprKind::Cast(CastKind::NoOp, e) => e.skip_noop(),
            _ => self,
        }
    }
}

/// Shared handle to a function type (re-export for convenience).
pub type FuncTypeRef = Arc<crate::types::FuncType>;
