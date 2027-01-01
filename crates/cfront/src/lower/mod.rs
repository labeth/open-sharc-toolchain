// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Lowering of the typed AST to `sir`.
//!
//! Every automatic object (including parameters) gets a stack slot; reads and writes are
//! loads and stores, which `sir::opt::mem2reg` later turns into SSA values when the
//! address is never taken. Aggregates (structures, unions, arrays) live only in memory and
//! are handled through their addresses.
//!
//! Symbol names: every C identifier with linkage gets the prefix `_` in `sir` and in the
//! assembly (`main` is `_main`), so C names never collide with assembler register names or
//! keywords such as `R0`, `PC` or `DM`. Internal-linkage objects and block-scope statics get a
//! unique suffix (`.N`).

use crate::ast::*;
use crate::types::{FixedKind, FloatKind, IntKind, Type as CType, TypeKind};
use sir::build::{Builder, InstHead};
use sir::{Block, Cond, Flags, Imm, InitWord, Opcode, Sig, Space, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

mod fixed;
mod floatabi;

/// A lowering error (construct not supported yet).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowerError {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub msg: String,
}

impl std::fmt::Display for LowerError {
    // TRLC-LINKS: REQ-TC-051
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(
            f,
            "{}:{}:{}: error: {}",
            self.file, self.line, self.col, self.msg
        )
    }
}

impl std::error::Error for LowerError {}

type R<T> = Result<T, LowerError>;

// TRLC-LINKS: REQ-TC-051
/// The assembly-level name of a C identifier with linkage.
pub fn c_name(name: &str) -> String {
    format!("_{}", name)
}

/// Lowers a translation unit to a `sir` module.
// TRLC-LINKS: REQ-TC-051
pub fn lower(tu: &TranslationUnit) -> R<sir::Module> {
    lower_with(tu, false)
}

// TRLC-LINKS: REQ-TC-051
/// Like [`lower`]; with `debug_locs`, every statement starts with an `intrin
/// "loc:<line>:<col>:<file>"` marker that the backend turns into a `.loc` directive.
pub fn lower_with(tu: &TranslationUnit, debug_locs: bool) -> R<sir::Module> {
    lower_opts(tu, debug_locs, false)
}

// TRLC-LINKS: REQ-TC-051
/// Lowering with options: `fast_math` makes `float` division `div.fast` (RECIPS and two
/// Newton steps, at most 3 ulp from correct rounding, sir::arith::fdiv_fast) and `float`
/// addition and subtraction `add.fast`/`sub.fast` (reassociable in reductions).
/// Size or speed for one function: `__attribute__((optimize("Os")))` (also `"s"`, `"Oz"`,
/// `"z"`) and `cold` ask for size, `optimize("O2")` (any other level: `"O1"`, `"O3"`,
/// `"2"`, ...) and `hot` for speed; the last such attribute wins; otherwise the file default
/// (`-Os` / `-O2`).
fn opt_size_of(attrs: &[Attribute], default: bool) -> bool {
    attrs.iter().fold(default, |size, a| match a.name.as_str() {
        "hot" => false,
        "cold" => true,
        "optimize" => optimize_size(&a.args, size),
        _ => size,
    })
}

// TRLC-LINKS: REQ-TC-051
/// The size choice of `optimize(...)` arguments: the last level given wins.
fn optimize_size(args: &[AttrArg], size: bool) -> bool {
    args.iter().fold(size, |size, x| match x {
        AttrArg::Str(s) | AttrArg::Ident(s) => {
            let l = s.trim_start_matches('-').trim_start_matches('O');
            matches!(l, "s" | "z")
        }
        AttrArg::Int(_) => size,
    })
}

// ENGMODEL-LINKS: IF-TC-CFRONT-API, DO-TC-SIR-MODULE
// TRLC-LINKS: REQ-TC-051
pub fn lower_opts(tu: &TranslationUnit, debug_locs: bool, fast_math: bool) -> R<sir::Module> {
    let how = Lowering {
        debug_locs,
        fast_math,
        ..Default::default()
    };
    lower_as(tu, how)
}

/// How a translation unit is lowered.
#[derive(Clone, Copy, Debug, Default)]
pub struct Lowering {
    /// Statements start with a `loc:` marker ([`lower_with`]).
    pub debug_locs: bool,
    /// An array inside another object becomes a pointer through `bitcast.<words>`, whose value is
    /// its argument: for a check that a pointer stays in the array it came from (sir-bounds).
    pub array_marks: bool,
    /// As in [`lower_opts`].
    pub fast_math: bool,
}

// TRLC-LINKS: REQ-TC-051
/// Lowers a translation unit as `how` says.
pub fn lower_as(tu: &TranslationUnit, how: Lowering) -> R<sir::Module> {
    let mut cx = Cx {
        tu,
        m: sir::Module::default(),
        names: BTreeMap::new(),
        how,
    };
    cx.assign_names();
    cx.add_strings();
    cx.section_conflicts()?;
    for g in &tu.globals {
        cx.global(*g)?;
    }
    // A busy call site can keep state live across all paths of a branchy
    // helper. Reserve the larger inline budget there for constant arguments
    // (e.g. a channel selector) that can prune those paths. Explicit
    // always_inline attributes and the ordinary small-call budget still apply.
    let mut busy = BTreeSet::new();
    for f in &tu.functions {
        let func = FnLower::lower(&mut cx, f)?;
        for block in func.blocks.iter().filter(|b| b.insts.len() > 16) {
            let mut constants = BTreeSet::new();
            for i in &block.insts {
                if i.op == Opcode::Const {
                    constants.insert(i.result.unwrap());
                } else if let (Opcode::Call, Imm::Sym(name, _)) = (i.op, &i.imm) {
                    if !i.args.iter().any(|v| constants.contains(v)) {
                        busy.insert(name.clone());
                    }
                }
            }
        }
        cx.m.funcs.push(func);
    }
    for (f, def) in cx.m.funcs.iter_mut().zip(&tu.functions) {
        let sym = tu.sym(def.sym);
        if sym.is_inline && sym.linkage == Linkage::Internal {
            f.attrs.always_inline |= f.blocks.len() <= 16 || !busy.contains(&f.name);
        }
    }
    // File-scope `asm("...")`, verbatim, in source order.
    let asm = tu.pragmas.iter().filter(|p| p.name == "asm");
    cx.m.asm.extend(asm.map(|p| p.args.clone()));
    cx.add_externs()?;
    cx.note_symbols_float_abi();
    // Calls to functions declared (with linkage) but neither defined nor external, e.g.
    // `static` declarations without a body, are reported by the verifier.
    Ok(cx.m)
}

/// Largest object (words) that is zeroed or copied by a straight line of word accesses;
/// larger ones get a loop ([`FnLower::for_words`]).
const STRAIGHT_WORDS: u32 = 256;

struct Cx<'a> {
    tu: &'a TranslationUnit,
    m: sir::Module,
    names: BTreeMap<SymbolId, String>,
    how: Lowering,
}

// TRLC-LINKS: REQ-TC-051
/// The space of an object: `__pm` on the object or, for arrays, on the element type
/// (`float __pm h[N]` qualifies the elements).
fn space_of(t: &CType) -> Space {
    if let TypeKind::Array(e, _) = &t.kind {
        if !t.quals.space.is_pm() {
            return space_of(e);
        }
    }
    if t.quals.space.is_pm() {
        Space::Pm
    } else {
        Space::Dm
    }
}

impl<'a> Cx<'a> {
    // TRLC-LINKS: REQ-TC-051
    fn err(&self, loc: crate::Loc, msg: &str) -> LowerError {
        LowerError {
            file: self
                .tu
                .files
                .get(loc.file as usize)
                .cloned()
                .unwrap_or_default(),
            line: loc.line,
            col: loc.col,
            msg: msg.to_string(),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn assign_names(&mut self) {
        for s in &self.tu.symbols {
            let n = match (s.linkage, &s.kind) {
                (Linkage::External, _) => c_name(&s.name),
                (Linkage::Internal, SymbolKind::Function) => c_name(&s.name),
                (Linkage::Internal, _) => format!("{}.{}", c_name(&s.name), s.id),
                // Block-scope statics and compound literals.
                (Linkage::None, _) => {
                    format!("{}.{}", c_name(s.name.trim_start_matches('.')), s.id)
                }
            };
            self.names.insert(s.id, n);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The string literals, as read-only globals `.str.<k>`.
    fn add_strings(&mut self) {
        for (k, s) in self.tu.strings.iter().enumerate() {
            self.m.globals.push(sir::Global {
                name: format!(".str.{}", k),
                space: Space::Dm,
                words: s.values.len() as u32,
                align: 1,
                wide: false,
                init: Some(s.values.iter().map(|v| InitWord::Word(*v)).collect()),
                readonly: true,
                export: false,
                section: None,
                facts: Default::default(),
            });
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Externals: referenced functions/objects defined elsewhere.
    fn add_externs(&mut self) -> R<()> {
        let tu = self.tu;
        for s in tu.externs() {
            let name = self.names[&s.id].clone();
            if self.m.sig_of(&name).is_some() || self.m.global(&name).is_some() {
                continue;
            }
            let ext = match s.kind {
                SymbolKind::Function => {
                    let sig = self.sig_of(&s.ty).map_err(|e| self.err(s.loc, &e))?;
                    sir::Extern::Func(name, sig)
                }
                _ => sir::Extern::Data(name, space_of(&s.ty)),
            };
            self.m.externs.push(ext);
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The `sir` scalar type of a C type, if it is a scalar.
    fn scalar(&self, t: &CType) -> Option<Type> {
        Some(match &t.kind {
            TypeKind::Int(k) => int_type(*k),
            TypeKind::Float(k) => self.float_type(*k),
            TypeKind::Fixed(f) => fixed_type(f),
            TypeKind::Pointer(p) => pointer_type(p),
            TypeKind::VaList => Type::Ptr(Space::Dm),
            _ => return None,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    fn float_type(&self, k: FloatKind) -> Type {
        match self.tu.target.float_bits(k) {
            64 => Type::F64,
            40 => Type::F40,
            _ => Type::F32,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn size(&self, t: &CType) -> u32 {
        self.tu.size_of(t) as u32
    }

    // TRLC-LINKS: REQ-TC-051
    /// Whether `t` is volatile, or a member or an element of it is.
    fn volatile_inside(&self, t: &CType) -> bool {
        t.quals.is_volatile
            || match &t.kind {
                TypeKind::Array(elem, _) => self.volatile_inside(elem),
                TypeKind::Record(id) => {
                    let mut members = self.tu.record(*id).fields.iter();
                    members.any(|f| self.volatile_inside(&f.ty))
                }
                _ => false,
            }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The `sir` signature of a function type. Aggregate parameters are passed by address,
    /// an aggregate result through a hidden first pointer parameter.
    fn sig_of(&self, t: &CType) -> Result<Sig, String> {
        let ft = t.func().ok_or("not a function type")?;
        let mut params = Vec::new();
        let ret = if ft.ret.is_void() {
            None
        } else if let Some(s) = self.scalar(&ft.ret) {
            Some(s)
        } else {
            params.push(Type::Ptr(Space::Dm));
            None
        };
        for p in &ft.params {
            params.push(match self.scalar(p) {
                Some(s) => s,
                None => Type::Ptr(Space::Dm),
            });
        }
        Ok(Sig {
            params,
            ret,
            variadic: ft.variadic,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// A section named by `__attribute__((section("x")))` holds code or data, not both (GCC:
    /// "section type conflict"): the assembler gives a section one kind.
    fn section_conflicts(&self) -> R<()> {
        for f in &self.tu.functions {
            let fs = self.tu.sym(f.sym);
            let Some(sec) = &fs.section else { continue };
            let clash = self
                .tu
                .globals
                .iter()
                .map(|g| self.tu.sym(*g))
                .find(|g| g.section.as_ref() == Some(sec));
            if let Some(g) = clash {
                return Err(self.err(
                    fs.loc,
                    &format!(
                        "section type conflict: function '{}' and object '{}' are both in section \"{}\"",
                        fs.name, g.name, sec
                    ),
                ));
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn global(&mut self, id: SymbolId) -> R<()> {
        let s = self.tu.sym(id);
        let name = self.names[&id].clone();
        let words = self.size(&s.ty).max(1);
        let wide = native40(&s.ty);
        let zero = if wide {
            InitWord::Wide(0)
        } else {
            InitWord::Word(0)
        };
        let fill = |w: InitWord| {
            if wide && w == InitWord::Word(0) {
                InitWord::Wide(0)
            } else {
                w
            }
        };
        let init = s.init.as_ref().map(|si| self.init_words(si, words));
        let init = init.map(|w| w.into_iter().map(fill).collect::<Vec<_>>());
        let all_zero = init.as_ref().is_none_or(|w| w.iter().all(|x| *x == zero));
        // Array declarators put const on the element, not the array. Stop at
        // pointers: an array of pointers to const still has writable entries.
        let mut ty = &s.ty;
        while let TypeKind::Array(elem, _) = &ty.kind {
            if ty.quals.is_const {
                break;
            }
            ty = elem;
        }
        let readonly = ty.quals.is_const;
        self.m.globals.push(sir::Global {
            name,
            space: space_of(&s.ty),
            words,
            align: self.tu.align_of(&s.ty).max(s.align.unwrap_or(1)) as u32,
            wide,
            init: if all_zero && !readonly {
                None
            } else {
                init.or(Some(vec![zero; words as usize]))
            },
            readonly,
            export: s.linkage == Linkage::External,
            section: s.section.clone(),
            facts: Default::default(),
        });
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The `words` initial words of a static object (items beyond it are dropped).
    fn init_words(&self, si: &StaticInit, words: u32) -> Vec<InitWord> {
        let mut w = vec![InitWord::Word(0); words as usize];
        for it in &si.items {
            if let Some(slot) = w.get_mut(it.offset as usize) {
                *slot = self.init_word(&it.value);
            }
        }
        w
    }

    // TRLC-LINKS: REQ-TC-051
    fn init_word(&self, v: &StaticValue) -> InitWord {
        match v {
            StaticValue::Word(v) => InitWord::Word(*v),
            StaticValue::Wide(v) => InitWord::Wide(*v),
            StaticValue::Addr {
                target: AddrTarget::Symbol(t),
                offset,
            } => InitWord::Addr(self.names[t].clone(), *offset),
            StaticValue::Addr {
                target: AddrTarget::String(k),
                offset,
            } => InitWord::Addr(format!(".str.{}", k), *offset),
        }
    }
}

// TRLC-LINKS: REQ-TC-051
/// The `sir` type of a C integer type.
fn int_type(k: IntKind) -> Type {
    match k {
        IntKind::LongLong => Type::I64,
        IntKind::ULongLong => Type::U64,
        k if k.is_signed() => Type::I32,
        _ => Type::U32,
    }
}

// TRLC-LINKS: REQ-TC-051
/// The `sir` type of a fixed-point type.
fn fixed_type(f: &FixedKind) -> Type {
    if f.accum {
        Type::Acc
    } else if f.unsigned {
        Type::UQ32
    } else {
        Type::Q31
    }
}

// TRLC-LINKS: REQ-TC-1526
/// A native 40-bit object (`__dm40`, `__pm40`), or an array of them.
fn native40(t: &CType) -> bool {
    match &t.kind {
        TypeKind::Array(e, _) => t.quals.space.native40() || native40(e),
        _ => t.quals.space.native40(),
    }
}

// TRLC-LINKS: REQ-TC-051
/// The `sir` type of a pointer to `p` (function pointers point into PM).
fn pointer_type(p: &CType) -> Type {
    if p.is_function() {
        Type::Ptr(Space::Pm)
    } else {
        Type::Ptr(space_of(p))
    }
}

// TRLC-LINKS: REQ-TC-051
/// Whether a function is a fast interrupt handler: `__attribute__((interrupt("fast")))`
/// or `#pragma interrupt fast`.
fn fast_interrupt(fsym: &Symbol) -> bool {
    let attr = fsym.attrs.iter().any(|a| {
        a.name == "interrupt"
            && a.args
                .iter()
                .any(|x| matches!(x, AttrArg::Str(s) | AttrArg::Ident(s) if s == "fast"))
    });
    let pragma = fsym
        .pragmas
        .iter()
        .any(|p| p.name == "interrupt" && p.args.split([' ', '(', ')', '"']).any(|w| w == "fast"));
    fsym.interrupt && (attr || pragma)
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-053
/// The attributes of the function `fsym` from its declaration and the target options.
fn set_fn_attrs(attrs: &mut sir::FuncAttrs, fsym: &Symbol, t: &Target) {
    attrs.export = fsym.linkage == Linkage::External;
    attrs.interrupt = fsym.interrupt;
    attrs.fast_interrupt = fast_interrupt(fsym);
    attrs.noreturn = fsym.noreturn;
    attrs.opt_size = opt_size_of(&fsym.attrs, t.opt_size);
    attrs.no_opt = t.no_opt;
    attrs.no_unroll = t.no_unroll;
    attrs.no_version = t.no_version;
    attrs.no_inline = t.no_inline;
    attrs.no_simd = t.no_simd;
    attrs.no_pipeline = t.no_pipeline;
    attrs.circbuf = t.circbuf && !attrs.opt_size;
    attrs.split_streams = t.split_streams && !attrs.opt_size;
    attrs.internal_pointers = t.internal_pointers;
    attrs.no_index_spans = t.no_index_spans;
    attrs.no_wrapped_rings = t.no_wrapped_rings;
    attrs.wcet_safe = t.wcet_safe;
    // `__attribute__((noinline))` (GCC spelling; `__noinline__` too): calls stay calls.
    attrs.noinline = fsym
        .attrs
        .iter()
        .any(|a| matches!(a.name.trim_matches('_'), "noinline"));
    attrs.always_inline = fsym.pragmas.iter().any(|p| p.name == "always_inline")
        || fsym
            .attrs
            .iter()
            .any(|a| a.name.trim_matches('_') == "always_inline");
    attrs.section = fsym.section.clone();
}

/// The `init; cond; step` of a `for` statement.
type ForHead<'s> = (Option<&'s Stmt>, Option<&'s Expr>, Option<&'s Expr>);

/// The `case` values and labels and the `default` label of a `switch`.
type SwitchCases<'s> = (&'s [(i64, CaseId)], Option<CaseId>);

/// The constraints and arguments of an `asm` with operands.
#[derive(Default)]
struct AsmOps {
    cons: Vec<String>,
    args: Vec<Value>,
}

/// The left operand, right operand and computation type of a compound assignment.
type Operands<'e> = (&'e Expr, &'e Expr, &'e CType);

/// The arguments and the type argument of a builtin.
type BuiltinArgs<'e> = (&'e [Expr], Option<&'e CType>);

/// The arithmetic operators and their `sir` opcodes.
const ARITH_OPS: [(BinOp, Opcode); 10] = [
    (BinOp::Mul, Opcode::Mul),
    (BinOp::Div, Opcode::Div),
    (BinOp::Rem, Opcode::Rem),
    (BinOp::Add, Opcode::Add),
    (BinOp::Sub, Opcode::Sub),
    (BinOp::Shl, Opcode::Shl),
    (BinOp::Shr, Opcode::Shr),
    (BinOp::BitAnd, Opcode::And),
    (BinOp::BitXor, Opcode::Xor),
    (BinOp::BitOr, Opcode::Or),
];

// TRLC-LINKS: REQ-TC-051
/// The condition that the comparison `op` tests.
fn cond_of(op: BinOp) -> Cond {
    match op {
        BinOp::Lt => Cond::Lt,
        BinOp::Gt => Cond::Gt,
        BinOp::Le => Cond::Le,
        BinOp::Ge => Cond::Ge,
        BinOp::Eq => Cond::Eq,
        _ => Cond::Ne,
    }
}

// TRLC-LINKS: REQ-TC-051
/// A lowering error without a location (the caller's expression is not at hand).
fn unsupported(msg: String) -> LowerError {
    LowerError {
        file: String::new(),
        line: 0,
        col: 0,
        msg,
    }
}

// TRLC-LINKS: REQ-TC-051
/// `a` is a fract type and `b` an integer type.
fn fract_and_int(a: Type, b: Type) -> bool {
    matches!(a, Type::Q31 | Type::UQ32) && b.is_int()
}

// TRLC-LINKS: REQ-TC-051
/// The intrinsic of a system register write or bit builtin.
fn sysreg_intrinsic(bi: Builtin) -> &'static str {
    match bi {
        Builtin::SysregWrite => "sysreg.write",
        Builtin::SysregBitSet => "sysreg.set",
        Builtin::SysregBitClr => "sysreg.clr",
        _ => "sysreg.tgl",
    }
}

/// An lvalue: address plus optional bit-field placement.
#[derive(Clone, Copy)]
struct LVal {
    addr: Value,
    bf: Option<BitField>,
    vol: bool,
}

/// An rvalue: a scalar value, or the address of an aggregate.
#[derive(Clone, Copy)]
enum RVal {
    Scalar(Value),
    Agg(Agg),
    Void,
}

/// The flags of a memory access that is volatile or not.
// TRLC-LINKS: REQ-TC-051
fn volatile(vol: bool) -> Flags {
    Flags {
        vol,
        ..Default::default()
    }
}

/// An aggregate in memory. The accesses of a copy are volatile if the object is, or a member is.
#[derive(Clone, Copy)]
struct Agg {
    addr: Value,
    vol: bool,
}

impl Agg {
    /// An object of the compiler's own, or one whose words are not volatile.
    // TRLC-LINKS: REQ-TC-051
    fn plain(addr: Value) -> Agg {
        Agg { addr, vol: false }
    }
}

struct FnLower<'c, 'a> {
    cx: &'c mut Cx<'a>,
    b: Builder,
    locals: BTreeMap<SymbolId, Value>,
    restricted: Vec<SymbolId>,
    labels: BTreeMap<LabelId, Block>,
    cases: BTreeMap<CaseId, Block>,
    brk: Vec<Block>,
    cont: Vec<Block>,
    sret: Option<Value>,
    ret_ty: Option<Type>,
    is_main: bool,
    entry_slots: Vec<sir::Inst>,
    va_area: Option<Value>,
}

impl<'c, 'a> FnLower<'c, 'a> {
    // TRLC-LINKS: REQ-TC-051
    fn lower(cx: &'c mut Cx<'a>, f: &FunctionDef) -> R<sir::Function> {
        let fsym = cx.tu.sym(f.sym);
        let sig = cx.sig_of(&fsym.ty).map_err(|e| cx.err(f.loc, &e))?;
        let name = cx.names[&f.sym].clone();
        let mut b = Builder::new(&name, sig.clone());
        let mut target = cx.tu.target;
        if let Some(size) = f.pragma_size {
            if !size && target.opt_size {
                b.func.attrs.compact_calls = true;
                target.no_unroll = true;
                target.no_version = true;
                target.no_inline = true;
            }
            target.opt_size = size;
            target.no_opt = false;
        }
        set_fn_attrs(&mut b.func.attrs, fsym, &target);
        let body_block = b.block();
        let ft = fsym.ty.func().unwrap().clone();
        let mut me = FnLower {
            cx,
            b,
            locals: BTreeMap::new(),
            restricted: Vec::new(),
            labels: BTreeMap::new(),
            cases: BTreeMap::new(),
            brk: Vec::new(),
            cont: Vec::new(),
            sret: None,
            ret_ty: sig.ret,
            is_main: fsym.name == "main",
            entry_slots: Vec::new(),
            va_area: None,
        };
        me.params(f, &ft.ret);
        if sig.variadic {
            let v =
                me.b.intrin("va.start", Some(Type::Ptr(Space::Dm)), &[])
                    .unwrap();
            me.va_area = Some(v);
        }
        for l in &f.locals {
            let s = me.cx.tu.sym(*l);
            let align = me.cx.tu.align_of(&s.ty).max(s.align.unwrap_or(1));
            let slot = me.slot_aligned(me.cx.size(&s.ty), align);
            me.locals.insert(*l, slot);
        }
        me.b.br(body_block, &[]);
        me.b.switch_to(body_block);
        me.stmt(&f.body)?;
        me.fall_off_end();
        let mut func = me.b.finish();
        // Stack slots were appended at the end of the entry block's instruction list before
        // the `br`; move them to the front so they dominate everything.
        let _ = &me.entry_slots;
        func.attrs.variadic = sig.variadic;
        Ok(func)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Parameters: aggregates arrive by address (callee owns the copy made by the caller);
    /// scalars are stored into slots. An aggregate result `ret` takes a hidden first one.
    fn params(&mut self, f: &FunctionDef, ret: &CType) {
        let mut k = 0;
        if !ret.is_void() && self.cx.scalar(ret).is_none() {
            self.sret = Some(self.b.param(0));
            k = 1;
        }
        for p in &f.params {
            let ps = self.cx.tu.sym(*p);
            let v = self.b.param(k);
            k += 1;
            let local = if self.cx.scalar(&ps.ty).is_some() {
                let slot = self.slot_of(&ps.ty);
                // The slot of a 40-bit parameter is aligned: one long-word store.
                let flags = Flags {
                    al: self.b.ty(v) == Type::F40,
                    ..Default::default()
                };
                let store = InstHead::new(Opcode::Store, None).flags(flags);
                self.b.inst(store, &[slot, v]);
                slot
            } else {
                v
            };
            self.locals.insert(*p, local);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The return at the end of a body that does not end in one.
    fn fall_off_end(&mut self) {
        if self.b.is_terminated() {
            return;
        }
        let v = match self.ret_ty {
            None => None,
            Some(t) => {
                // Falling off main returns 0 (C11 5.1.2.2.3); elsewhere the value is
                // undefined, we return 0.
                let _ = self.is_main;
                Some(self.zero(t))
            }
        };
        self.b.ret(v);
    }

    // TRLC-LINKS: REQ-TC-051
    fn err(&self, e: &Expr, msg: &str) -> LowerError {
        self.cx.err(e.loc, msg)
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-112
    /// `#pragma loop_count(max)`, `loop_count(min, max)` or `loop_count(min, max, modulo)`
    /// (the modulo is ignored) before a loop: (max, min) iterations of its body, put on the
    /// loop's header block for the `.wcet.loops` section.
    fn loop_count(&self, s: &Stmt) -> R<Option<(u32, u32)>> {
        let Some(p) = s.pragmas.iter().rev().find(|p| p.name == "loop_count") else {
            return Ok(None);
        };
        let bad = || {
            self.cx.err(
                p.loc,
                "#pragma loop_count takes (max), (min, max) or (min, max, modulo) with 0 <= min <= max",
            )
        };
        let a = p.int_args().ok_or_else(bad)?;
        let (min, max) = match a.as_slice() {
            [n] => (0, *n),
            [lo, hi] | [lo, hi, _] => (*lo, *hi),
            _ => return Err(bad()),
        };
        if min < 0 || max < min || max > u32::MAX as i64 {
            return Err(bad());
        }
        Ok(Some((max as u32, min as u32)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A stack slot allocated in the entry block.
    fn slot(&mut self, words: u32) -> Value {
        let cur = self.b.cur;
        self.b.switch_to(Block(0));
        let v = self.b.stack(words.max(1));
        self.b.switch_to(cur);
        v
    }

    // TRLC-LINKS: REQ-TC-1523
    /// The stack slot of an object of type `ty`.
    fn slot_of(&mut self, ty: &CType) -> Value {
        self.slot_aligned(self.cx.size(ty), self.cx.tu.align_of(ty))
    }

    // TRLC-LINKS: REQ-TC-1523
    /// A stack slot of `words` words at a multiple of `align`: an even address (`stack.al`) for
    /// 2, as the lvalues of a 40-bit float are read as long words. The stack keeps no larger
    /// alignment, so the slot for one has room to round its address up.
    fn slot_aligned(&mut self, words: u32, align: u64) -> Value {
        let words = words.max(1);
        if align < 2 {
            return self.slot(words);
        }
        if align > 2 {
            return self.slot_rounded(words, align as i64);
        }
        let cur = self.b.cur;
        self.b.switch_to(Block(0));
        let head = InstHead::new(Opcode::Stack, Some(Type::Ptr(Space::Dm)))
            .imm(Imm::Int(words as i64))
            .flags(Flags {
                al: true,
                ..Default::default()
            });
        let v = self.b.inst(head, &[]).unwrap();
        self.b.switch_to(cur);
        v
    }

    // TRLC-LINKS: REQ-TC-051
    /// [`Self::slot_aligned`] for an `align` above 2: the first multiple in a larger slot.
    fn slot_rounded(&mut self, words: u32, align: i64) -> Value {
        let cur = self.b.cur;
        self.b.switch_to(Block(0));
        let p = self.b.stack(words.saturating_add(align as u32 - 1));
        let at = self.b.bitcast(p, Type::U32);
        let zero = self.b.iconst(Type::U32, 0);
        let mask = self.b.iconst(Type::U32, align - 1);
        let below = self.b.bin(Opcode::Sub, zero, at);
        let up = self.b.bin(Opcode::And, below, mask);
        let up = self.b.bitcast(up, Type::I32);
        let v = self.b.ptradd(p, up);
        self.b.switch_to(cur);
        v
    }

    // TRLC-LINKS: REQ-TC-051
    fn zero(&mut self, t: Type) -> Value {
        match t {
            Type::Acc => self
                .b
                .inst(InstHead::new(Opcode::AccZero, Some(Type::Acc)), &[])
                .unwrap(),
            Type::Ptr(_) => {
                let z = self.b.iconst(Type::U32, 0);
                self.b.bitcast(z, t)
            }
            _ => self.b.iconst(t, 0),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn i32c(&mut self, n: i64) -> Value {
        self.b.iconst(Type::I32, n)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Starts a fresh (unreachable) block after a jump, so later statements have a home.
    fn dead_block(&mut self) {
        let b = self.b.block();
        self.b.switch_to(b);
    }

    // TRLC-LINKS: REQ-TC-051
    fn jump(&mut self, to: Block) {
        if !self.b.is_terminated() {
            self.b.br(to, &[]);
        }
    }

    // ---------------------------------------------------------------- statements

    // TRLC-LINKS: REQ-TC-051
    fn stmt(&mut self, s: &Stmt) -> R<()> {
        if self.b.is_terminated() {
            // Code after return/break/goto: may still be reached through labels.
            self.dead_block();
        }
        self.debug_loc(s);
        match &s.kind {
            StmtKind::Compound(v) => {
                let outer = std::mem::take(&mut self.restricted);
                for x in v {
                    self.stmt(x)?;
                    if let StmtKind::Decl(ds) = &x.kind {
                        self.restricted.extend(
                            ds.iter()
                                .map(|d| d.sym)
                                .filter(|&id| self.cx.tu.sym(id).ty.quals.is_restrict),
                        );
                    }
                }
                self.restricted = outer;
                Ok(())
            }
            StmtKind::Decl(ds) => self.decl(ds),
            StmtKind::Expr(e) => self.rvalue(e).map(drop),
            StmtKind::Null => Ok(()),
            _ => self.control_stmt(s),
        }
    }

    /// With debug locations: the `loc:<line>:<col>:<file>` marker of a statement.
    fn debug_loc(&mut self, s: &Stmt) {
        let marked = !matches!(s.kind, StmtKind::Compound(_) | StmtKind::Null) && s.loc.line > 0;
        if !(self.cx.how.debug_locs && marked) {
            return;
        }
        let file = self
            .cx
            .tu
            .files
            .get(s.loc.file as usize)
            .cloned()
            .unwrap_or_default();
        self.b.intrin(
            &format!("loc:{}:{}:{}", s.loc.line, s.loc.col, file),
            None,
            &[],
        );
    }

    // TRLC-LINKS: REQ-TC-051
    fn decl(&mut self, ds: &[LocalDecl]) -> R<()> {
        for d in ds {
            if let Some(init) = &d.init {
                let addr = self.locals[&d.sym];
                self.init(addr, &self.cx.tu.sym(d.sym).ty, init)?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// Selection and iteration statements.
    fn control_stmt(&mut self, s: &Stmt) -> R<()> {
        match &s.kind {
            StmtKind::If { cond, then, els } => self.if_stmt(cond, then, els.as_deref()),
            StmtKind::While { cond, body } => self.while_stmt(s, cond, body),
            StmtKind::DoWhile { body, cond } => self.do_while(s, body, cond),
            StmtKind::For {
                init,
                cond,
                step,
                body,
            } => self.for_stmt(s, (init.as_deref(), cond.as_ref(), step.as_ref()), body),
            StmtKind::Switch {
                cond,
                body,
                cases,
                default,
            } => self.switch_stmt(cond, body, (cases, *default)),
            _ => self.jump_stmt(s),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Jump statements, `case`/`default` and labels.
    fn jump_stmt(&mut self, s: &Stmt) -> R<()> {
        match &s.kind {
            StmtKind::Case { id, body, .. } | StmtKind::Default { id, body } => {
                let blk = self.cases[id];
                self.enter_block(blk, body)
            }
            StmtKind::Break => self.exit_to(s, false),
            StmtKind::Continue => self.exit_to(s, true),
            StmtKind::Return(e) => self.return_stmt(e.as_ref()),
            StmtKind::Goto(l) => {
                let blk = self.label(*l);
                self.b.br(blk, &[]);
                Ok(())
            }
            _ => self.label_or_asm(s),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn label_or_asm(&mut self, s: &Stmt) -> R<()> {
        match &s.kind {
            StmtKind::Label { label, body } => {
                let blk = self.label(*label);
                self.enter_block(blk, body)
            }
            StmtKind::Asm(a) => self.asm(s, a),
            _ => unreachable!("every statement kind is lowered above"),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Falls into (or jumps to) `blk` and lowers `body` there.
    fn enter_block(&mut self, blk: Block, body: &Stmt) -> R<()> {
        self.jump(blk);
        self.b.switch_to(blk);
        self.stmt(body)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `break` (or with `cont`, `continue`).
    fn exit_to(&mut self, s: &Stmt, cont: bool) -> R<()> {
        let (targets, what) = if cont {
            (&self.cont, "continue outside a loop")
        } else {
            (&self.brk, "break outside a loop")
        };
        let t = *targets.last().ok_or_else(|| self.cx.err(s.loc, what))?;
        self.b.br(t, &[]);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn if_stmt(&mut self, cond: &Expr, then: &Stmt, els: Option<&Stmt>) -> R<()> {
        let (t, e, j) = (self.b.block(), self.b.block(), self.b.block());
        self.branch(cond, t, if els.is_some() { e } else { j })?;
        self.b.switch_to(t);
        self.stmt(then)?;
        self.jump(j);
        self.b.switch_to(e);
        match els {
            Some(x) => {
                self.stmt(x)?;
                self.jump(j);
            }
            None => self.b.br(j, &[]),
        }
        self.b.switch_to(j);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-112
    /// Puts the `loop_count` pragma of loop `s` on its body's first block `bd`: it stays
    /// inside the loop when the header's test becomes a guard in front of a hardware loop.
    /// `#pragma no_vectorization` holds for the whole function: passes copy, split and join
    /// loops, and none of them may lose it.
    fn set_loop_count(&mut self, bd: Block, s: &Stmt) -> R<()> {
        self.b.func.blocks[bd.0 as usize].loop_count = self.loop_count(s)?;
        self.b.func.attrs.no_simd |= s.pragmas.iter().any(|p| p.name == "no_vectorization");
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// A loop body with its `break` and `continue` targets.
    fn loop_body(&mut self, body: &Stmt, (brk, cont): (Block, Block)) -> R<()> {
        self.brk.push(brk);
        self.cont.push(cont);
        self.stmt(body)?;
        self.brk.pop();
        self.cont.pop();
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn while_stmt(&mut self, s: &Stmt, cond: &Expr, body: &Stmt) -> R<()> {
        let (h, bd, x) = (self.b.block(), self.b.block(), self.b.block());
        self.set_loop_count(bd, s)?;
        self.b.br(h, &[]);
        self.b.switch_to(h);
        self.branch(cond, bd, x)?;
        self.b.switch_to(bd);
        self.loop_body(body, (x, h))?;
        self.jump(h);
        self.b.switch_to(x);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn do_while(&mut self, s: &Stmt, body: &Stmt, cond: &Expr) -> R<()> {
        let (bd, c, x) = (self.b.block(), self.b.block(), self.b.block());
        self.set_loop_count(bd, s)?;
        self.b.br(bd, &[]);
        self.b.switch_to(bd);
        self.loop_body(body, (x, c))?;
        self.jump(c);
        self.b.switch_to(c);
        self.branch(cond, bd, x)?;
        self.b.switch_to(x);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// Interleave or deinterleave restricted streams: copy between frame[k]
    /// and row[i], then frame += width. Only use restrict declarations
    /// from the same block: a nested restricted pointer may derive from an outer one.
    fn separate_streams(&self, cond: Option<&Expr>, step: Option<&Expr>, body: &Stmt) -> bool {
        use ExprKind::*;
        fn bare(mut e: &Expr) -> &ExprKind {
            while let Cast(_, inner) = &e.kind {
                e = inner;
            }
            &e.kind
        }
        fn indexed(e: &Expr) -> Option<(SymbolId, &ExprKind)> {
            let Deref(ptr) = bare(e) else { return None };
            let PtrAdd(base, index) = &ptr.kind else {
                return None;
            };
            let Var(id) = bare(base) else { return None };
            Some((*id, bare(index)))
        }
        // The scheduler applies this fact to the entire hardware loop, so
        // neither the test nor the latch may introduce another memory stream.
        let Some(Binary(BinOp::Lt, iv, bound)) = cond.map(bare) else {
            return false;
        };
        let Some(IncDec(crate::ast::IncDec::PostInc | crate::ast::IncDec::PreInc, counter)) =
            step.map(|e| &e.kind)
        else {
            return false;
        };
        let Var(index) = &counter.kind else {
            return false;
        };
        if !matches!(bare(iv), Var(i) if i == index)
            || !matches!(bare(bound), IntConst(_))
            || counter.ty.quals.is_volatile
            || self.restricted.contains(index)
        {
            return false;
        }
        let StmtKind::Compound(stmts) = &body.kind else {
            return false;
        };
        let Some((last, lanes)) = stmts.split_last() else {
            return false;
        };
        let StmtKind::Expr(step) = &last.kind else {
            return false;
        };
        let CompoundAssign {
            op: BinOp::Add,
            lhs,
            rhs,
            ..
        } = &step.kind
        else {
            return false;
        };
        let Var(frame) = &lhs.kind else { return false };
        if !self.restricted.contains(frame)
            || !matches!(bare(rhs), IntConst(n) if *n == lanes.len() as i64)
        {
            return false;
        }
        [false, true].into_iter().any(|split| {
            let mut written = Vec::new();
            for (k, stmt) in lanes.iter().enumerate() {
                let StmtKind::Expr(e) = &stmt.kind else { return false };
                let Assign(to, from) = &e.kind else { return false };
                let (packed, planar) = if split { (from, to) } else { (to, from) };
                let Some((row, Var(i))) = indexed(planar) else { return false };
                if i != index || row == *frame || !self.restricted.contains(&row)
                    || !matches!(indexed(packed), Some((p, IntConst(off))) if p == *frame && *off == k as i64)
                {
                    return false;
                }
                // Only read-only rows can occur more than once.
                if split {
                    if written.contains(&row) || to.ty.quals.is_volatile || from.ty.quals.is_volatile {
                        return false;
                    }
                    written.push(row);
                }
            }
            true
        })
    }

    // TRLC-LINKS: REQ-TC-051
    fn for_stmt(&mut self, s: &Stmt, (init, cond, step): ForHead, body: &Stmt) -> R<()> {
        if let Some(i) = init {
            self.stmt(i)?;
        }
        let (h, bd, st, x) = (
            self.b.block(),
            self.b.block(),
            self.b.block(),
            self.b.block(),
        );
        self.set_loop_count(bd, s)?;
        self.jump(h);
        self.b.switch_to(h);
        match cond {
            Some(c) => self.branch(c, bd, x)?,
            None => self.b.br(bd, &[]),
        }
        // CCES vector_for(n) only permits n concurrent iterations. Ignore
        // bounded forms rather than promising unrestricted independence.
        let streams = self.restricted.len() >= 2 && self.separate_streams(cond, step, body);
        let vector = s
            .pragmas
            .iter()
            .any(|p| p.name == "vector_for" && p.args.is_empty());
        if vector || streams {
            let header = &mut self.b.func.blocks[h.0 as usize];
            if let sir::Term::CondBr(c, yes, no) = &header.term {
                if yes.block == bd && no.block == x {
                    if let Some(cmp) = header
                        .insts
                        .iter_mut()
                        .find(|i| i.result == Some(*c) && i.op == Opcode::Cmp)
                    {
                        cmp.flags.vector_for = vector;
                        cmp.flags.streams = streams;
                    }
                }
            }
        }
        self.b.switch_to(bd);
        self.loop_body(body, (x, st))?;
        self.jump(st);
        self.b.switch_to(st);
        if let Some(e) = step {
            self.rvalue(e)?;
        }
        self.jump(h);
        self.b.switch_to(x);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn switch_stmt(&mut self, cond: &Expr, body: &Stmt, (cases, default): SwitchCases) -> R<()> {
        let v = self.scalar(cond)?;
        if !matches!(self.b.ty(v), Type::I32 | Type::U32) {
            return Err(self.err(cond, "switch on a 64-bit value is not supported yet"));
        }
        let x = self.b.block();
        let targets: Vec<(i64, sir::Target)> = cases
            .iter()
            .map(|(val, id)| (*val as i32 as i64, self.case_block(*id)))
            .collect();
        let def = match default {
            Some(id) => self.case_block(id).block,
            None => x,
        };
        self.b.term(sir::Term::Switch(
            v,
            sir::Target {
                block: def,
                args: vec![],
            },
            targets,
        ));
        self.dead_block();
        self.brk.push(x);
        self.stmt(body)?;
        self.brk.pop();
        self.jump(x);
        self.b.switch_to(x);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// A new block for a `case` or `default` label, as a switch target.
    fn case_block(&mut self, id: CaseId) -> sir::Target {
        let blk = self.b.block();
        self.cases.insert(id, blk);
        sir::Target {
            block: blk,
            args: vec![],
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn return_stmt(&mut self, e: Option<&Expr>) -> R<()> {
        let v = match e {
            None => None,
            Some(e) => self.return_value(e)?,
        };
        let v = match (v, self.ret_ty) {
            (None, Some(t)) => Some(self.zero(t)),
            (v, Some(_)) => v,
            (_, None) => None,
        };
        self.b.ret(v);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The value returned by `return e;` (an aggregate is copied to the result slot).
    fn return_value(&mut self, e: &Expr) -> R<Option<Value>> {
        match self.rvalue(e)? {
            RVal::Scalar(v) => Ok(Some(v)),
            RVal::Agg(a) => {
                let dst = self
                    .sret
                    .ok_or_else(|| self.err(e, "aggregate return without result slot"))?;
                let n = self.cx.size(&e.ty);
                self.copy(Agg::plain(dst), a, n);
                Ok(None)
            }
            RVal::Void => Ok(None),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn asm(&mut self, s: &Stmt, a: &AsmStmt) -> R<()> {
        let operands = !a.outputs.is_empty() || !a.inputs.is_empty() || !a.clobbers.is_empty();
        if operands {
            return self.asm_operands(s.loc, a);
        }
        for line in a.template.split(['\n', ';']) {
            let t = line.trim();
            if !t.is_empty() {
                self.b.intrin(&format!("asm:{}", t), None, &[]);
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// `asm` with operands: intrinsic `asmop:<constraints>:<clobbers>:<template>` (sharc-cc
    /// isel documents the constraints): arguments are the `+` outputs' old values and the
    /// inputs. Two data-register results travel as the low and high words of a U64.
    fn asm_operands(&mut self, loc: crate::Loc, a: &AsmStmt) -> R<()> {
        if a.outputs.len() > 2
            || (a.outputs.len() == 2 && a.outputs.iter().any(|(c, _)| !c.trim().ends_with('r')))
        {
            return Err(self
                .cx
                .err(loc, "asm: expected one output or two data-register outputs"));
        }
        let mut ops = AsmOps::default();
        let mut outputs = Vec::new();
        for (c, e) in &a.outputs {
            outputs.push(self.asm_output(loc, (c, e), &mut ops)?);
        }
        for (c, e) in &a.inputs {
            self.asm_input(loc, (c, e), &mut ops)?;
        }
        let clob: Vec<&str> = a.clobbers.iter().map(|c| c.trim()).collect();
        let name = format!(
            "asmop:{}:{}:{}",
            ops.cons.join(","),
            clob.join(","),
            a.template.replace('\n', ";")
        );
        let pair = outputs.len() == 2;
        if pair
            && outputs
                .iter()
                .any(|o| !sir::verify::bitcast_ok(Type::U32, o.2))
        {
            return Err(self
                .cx
                .err(loc, "asm: paired outputs must be 32-bit scalars"));
        }
        let result = outputs.first().map(|o| if pair { Type::U64 } else { o.2 });
        if let Some(r) = self.b.intrin(&name, result, &ops.args) {
            for (i, (lv, ty, t)) in outputs.into_iter().enumerate() {
                let word = if i == 0 {
                    r
                } else {
                    let shift = self.b.iconst(Type::I32, 32);
                    self.b.bin(Opcode::Shr, r, shift)
                };
                let value = if pair {
                    let bits = self.b.conv(word, Type::U32);
                    self.b.bitcast(bits, t)
                } else {
                    word
                };
                self.store_lval(lv, value, &ty)?;
            }
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn one_word_only(&self, loc: crate::Loc) -> LowerError {
        self.cx.err(loc, "asm: operands must be one-word scalars")
    }

    // TRLC-LINKS: REQ-TC-051
    /// An output operand: its lvalue, C type and `sir` type.
    fn asm_output(
        &mut self,
        loc: crate::Loc,
        (c, e): (&String, &Expr),
        ops: &mut AsmOps,
    ) -> R<(LVal, CType, Type)> {
        let c = c.trim();
        if !matches!(c, "=r" | "+r" | "=i" | "+i") {
            return Err(self.cx.err(
                loc,
                &format!("asm: unsupported output constraint \"{}\"", c),
            ));
        }
        let st = match self.cx.scalar(&e.ty) {
            Some(t) if t.words() == 1 => t,
            _ => return Err(self.one_word_only(loc)),
        };
        let lv = self.lvalue(e)?;
        if c.starts_with('+') {
            let RVal::Scalar(v) = self.load_lval(lv, &e.ty)? else {
                return Err(self.one_word_only(loc));
            };
            ops.args.push(v);
        }
        ops.cons.push(c.to_string());
        Ok((lv, e.ty.clone(), st))
    }

    // TRLC-LINKS: REQ-TC-051
    fn asm_input(&mut self, loc: crate::Loc, (c, e): (&String, &Expr), ops: &mut AsmOps) -> R<()> {
        let c = c.trim();
        if !matches!(c, "r" | "i" | "n") {
            return Err(self
                .cx
                .err(loc, &format!("asm: unsupported input constraint \"{}\"", c)));
        }
        let v = self.scalar(e)?;
        if self.b.ty(v).words() != 1 {
            return Err(self.one_word_only(loc));
        }
        ops.cons.push(c.to_string());
        ops.args.push(v);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn label(&mut self, l: LabelId) -> Block {
        if let Some(b) = self.labels.get(&l) {
            return *b;
        }
        let b = self.b.block();
        self.labels.insert(l, b);
        b
    }

    // TRLC-LINKS: REQ-TC-051
    /// Performs an automatic initializer into the object of type `ty` at `addr`.
    fn init(&mut self, addr: Value, ty: &CType, init: &Init) -> R<()> {
        let vol = self.cx.volatile_inside(ty);
        let to = Agg { addr, vol };
        if init.zero_fill {
            self.zero_words(to, self.cx.size(ty));
        }
        for it in &init.items {
            self.init_item(to, it)?;
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    fn zero_words(&mut self, to: Agg, size: u32) {
        let z = self.b.iconst(Type::I32, 0);
        self.fill_words(to, z, size, STRAIGHT_WORDS);
    }

    // TRLC-LINKS: REQ-TC-051
    fn fill_words(&mut self, to: Agg, z: Value, size: u32, straight: u32) {
        let store = InstHead::new(Opcode::Store, None).flags(volatile(to.vol));
        self.for_words(size, straight, |me, o| {
            let p = me.b.ptradd(to.addr, o);
            me.b.inst(store.clone(), &[p, z]);
        });
    }

    // TRLC-LINKS: REQ-TC-051
    /// `body(word offset)` for each word of an object of `n` words: unrolled up to
    /// `straight`, beyond that one counted loop (a straight line of stores grows the code and
    /// the compile time with the object: 16K words took 12 s and as many instructions).
    fn for_words(&mut self, n: u32, straight: u32, mut body: impl FnMut(&mut Self, Value)) {
        if n <= straight {
            for k in 0..n {
                let o = self.i32c(k as i64);
                body(self, o);
            }
            return;
        }
        let head = self.b.block();
        let k = self.b.block_param(head, Type::I32);
        let work = self.b.block();
        let done = self.b.block();
        let zero = self.i32c(0);
        self.b.br(head, &[zero]);
        self.b.switch_to(head);
        // Match an ordinary for loop so instruction selection can use LCNTR and DAGs.
        let end = self.i32c(n as i64);
        let more = self.b.cmp(Cond::Lt, k, end);
        self.b.cbr(more, (work, &[]), (done, &[]));
        self.b.switch_to(work);
        body(self, k);
        let one = self.i32c(1);
        let next = self.b.bin(Opcode::Add, k, one);
        self.b.br(head, &[next]);
        self.b.switch_to(done);
    }

    // TRLC-LINKS: REQ-TC-051
    /// One store of an automatic initializer of the object `to`.
    fn init_item(&mut self, Agg { addr, vol }: Agg, it: &InitItem) -> R<()> {
        let o = self.i32c(it.offset as i64);
        let p = self.b.ptradd(addr, o);
        let lv = LVal {
            addr: p,
            bf: it.bitfield,
            vol,
        };
        match self.rvalue(&it.value)? {
            RVal::Scalar(v) => self.store_lval(lv, v, &it.ty)?,
            RVal::Agg(a) => {
                let n = self.cx.size(&it.ty);
                self.copy(Agg { addr: p, vol }, a, n);
            }
            RVal::Void => {}
        }
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// Word-by-word copy of `n` words (a loop for large objects, [`FnLower::for_words`]).
    fn copy(&mut self, dst: Agg, src: Agg, n: u32) {
        self.copy_words(dst, src, n, STRAIGHT_WORDS);
    }

    // TRLC-LINKS: REQ-TC-051
    fn copy_words(&mut self, dst: Agg, src: Agg, n: u32, straight: u32) {
        let load = InstHead::new(Opcode::Load, Some(Type::U32)).flags(volatile(src.vol));
        let store = InstHead::new(Opcode::Store, None).flags(volatile(dst.vol));
        self.for_words(n, straight, |me, o| {
            let s = me.b.ptradd(src.addr, o);
            let d = me.b.ptradd(dst.addr, o);
            let w = me.b.inst(load.clone(), &[s]).unwrap();
            me.b.inst(store.clone(), &[d, w]);
        });
    }

    // ---------------------------------------------------------------- conditions

    // TRLC-LINKS: REQ-TC-051
    /// Branches to `t` if the scalar `e` is nonzero, else to `f`.
    fn branch(&mut self, e: &Expr, t: Block, f: Block) -> R<()> {
        match &e.kind {
            ExprKind::Binary(BinOp::LogAnd, a, b) => {
                let mid = self.b.block();
                self.branch(a, mid, f)?;
                self.b.switch_to(mid);
                self.branch(b, t, f)
            }
            ExprKind::Binary(BinOp::LogOr, a, b) => {
                let mid = self.b.block();
                self.branch(a, t, mid)?;
                self.b.switch_to(mid);
                self.branch(b, t, f)
            }
            ExprKind::Unary(UnaryOp::LogNot, a) => self.branch(a, f, t),
            _ => {
                let c = self.cond(e)?;
                self.b.cbr(c, (t, &[]), (f, &[]));
                Ok(())
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The truth value of a scalar expression as an i1.
    fn cond(&mut self, e: &Expr) -> R<Value> {
        if let ExprKind::Binary(op, a, b) = &e.kind {
            if op.is_comparison() {
                return self.compare(*op, a, b);
            }
        }
        if let ExprKind::Cast(CastKind::NoOp, x) = &e.kind {
            return self.cond(x);
        }
        let v = self.scalar(e)?;
        self.nonzero(v)
    }

    // TRLC-LINKS: REQ-TC-051
    fn nonzero(&mut self, v: Value) -> R<Value> {
        let t = self.b.ty(v);
        Ok(match t {
            Type::I1 => v,
            Type::Ptr(_) => {
                let w = self.b.bitcast(v, Type::U32);
                let z = self.b.iconst(Type::U32, 0);
                self.b.cmp(Cond::Ne, w, z)
            }
            Type::Acc => {
                let lo = self.acc_part_or(v);
                let z = self.b.iconst(Type::U32, 0);
                self.b.cmp(Cond::Ne, lo, z)
            }
            _ => {
                let z = self.zero(t);
                self.b.cmp(Cond::Ne, v, z)
            }
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// OR of the three accumulator words (as u32), for truth tests.
    fn acc_part_or(&mut self, v: Value) -> Value {
        let slot = self.slot(3);
        self.b.store(slot, v);
        let mut acc = self.b.load(Type::U32, slot);
        for k in 1..3 {
            let o = self.i32c(k);
            let p = self.b.ptradd(slot, o);
            let w = self.b.load(Type::U32, p);
            acc = self.b.bin(Opcode::Or, acc, w);
        }
        acc
    }

    // TRLC-LINKS: REQ-TC-051
    fn compare(&mut self, op: BinOp, a: &Expr, b: &Expr) -> R<Value> {
        let x = self.scalar(a)?;
        let y = self.scalar(b)?;
        let c = cond_of(op);
        let (tx, ty) = (self.b.ty(x), self.b.ty(y));
        if tx == Type::Acc || ty == Type::Acc {
            return Err(self.err(a, "comparison of _Accum values is not supported yet"));
        }
        if tx != ty && (tx.is_fract() || ty.is_fract()) {
            return Ok(self.compare_fract(c, (x, y)));
        }
        let (x, y) = self.same_ty(x, y);
        Ok(self.b.cmp(c, x, y))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Makes two operands the same sir type (pointer spaces).
    fn same_ty(&mut self, x: Value, y: Value) -> (Value, Value) {
        let (tx, ty) = (self.b.ty(x), self.b.ty(y));
        if tx == ty {
            return (x, y);
        }
        match (tx, ty) {
            (Type::Ptr(_), Type::Ptr(_)) => (x, self.b.bitcast(y, tx)),
            (Type::Ptr(_), _) => {
                let y2 = self.b.conv(y, Type::U32);
                (x, self.b.bitcast(y2, tx))
            }
            (_, Type::Ptr(_)) => {
                let x2 = self.b.conv(x, Type::U32);
                (self.b.bitcast(x2, ty), y)
            }
            _ => (x, self.b.conv(y, tx)),
        }
    }

    // ---------------------------------------------------------------- expressions

    // TRLC-LINKS: REQ-TC-051
    /// Evaluates a scalar rvalue.
    fn scalar(&mut self, e: &Expr) -> R<Value> {
        match self.rvalue(e)? {
            RVal::Scalar(v) => Ok(v),
            _ => Err(self.err(e, "expected a scalar value")),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn lvalue(&mut self, e: &Expr) -> R<LVal> {
        let vol = e.ty.quals.is_volatile;
        match &e.kind {
            ExprKind::StringLit(k) => Ok(LVal {
                addr: self.b.addr(Space::Dm, &format!(".str.{}", k), 0),
                bf: None,
                vol: false,
            }),
            ExprKind::Member {
                base,
                offset,
                bitfield,
                ..
            } => {
                let b = self.lvalue(base)?;
                let o = self.i32c(*offset as i64);
                let a = self.b.ptradd(b.addr, o);
                Ok(LVal {
                    addr: a,
                    bf: *bitfield,
                    vol: vol || b.vol,
                })
            }
            ExprKind::Cast(CastKind::NoOp, x) => self.lvalue(x),
            ExprKind::Comma(a, b) => {
                self.rvalue(a)?;
                self.lvalue(b)
            }
            _ => Ok(LVal {
                addr: self.object_addr(e)?,
                bf: None,
                vol,
            }),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The address of a variable, a dereferenced pointer, a compound literal or (e.g.
    /// `f().x`) an aggregate rvalue used as an object.
    fn object_addr(&mut self, e: &Expr) -> R<Value> {
        match &e.kind {
            ExprKind::Var(id) => Ok(self.var_addr(*id)),
            ExprKind::Deref(p) => self.deref_addr(p),
            ExprKind::CompoundLit(id, init) => self.compound_lit(e, *id, init.as_deref()),
            _ => match self.rvalue(e)? {
                RVal::Agg(a) => Ok(a.addr),
                _ => Err(self.err(e, "expression is not an lvalue")),
            },
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn var_addr(&mut self, id: SymbolId) -> Value {
        if let Some(a) = self.locals.get(&id) {
            return *a;
        }
        let s = self.cx.tu.sym(id);
        let name = self.cx.names[&id].clone();
        let sp = if s.ty.is_function() {
            Space::Pm
        } else {
            space_of(&s.ty)
        };
        self.b.addr(sp, &name, 0)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The pointer `p` as an address (of its own pointer type, DM for a non-pointer).
    fn deref_addr(&mut self, p: &Expr) -> R<Value> {
        let a = self.scalar(p)?;
        let want = match self.cx.scalar(&p.ty) {
            Some(t @ Type::Ptr(_)) => t,
            _ => Type::Ptr(Space::Dm),
        };
        Ok(if self.b.ty(a) != want {
            self.b.bitcast(a, want)
        } else {
            a
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The object of compound literal `e` (symbol `id`), initialized here when it has an
    /// initializer.
    fn compound_lit(&mut self, e: &Expr, id: SymbolId, init: Option<&Init>) -> R<Value> {
        let a = match self.locals.get(&id) {
            Some(a) => *a,
            None => {
                let name = self.cx.names[&id].clone();
                self.b.addr(space_of(&e.ty), &name, 0)
            }
        };
        if let Some(i) = init {
            self.init(a, &e.ty, i)?;
        }
        Ok(a)
    }

    // TRLC-LINKS: REQ-TC-051
    /// The aggregate of type `ty` at `lv`.
    fn agg(&self, lv: LVal, ty: &CType) -> Agg {
        Agg {
            addr: lv.addr,
            vol: lv.vol || self.cx.volatile_inside(ty),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn load_lval(&mut self, lv: LVal, ty: &CType) -> R<RVal> {
        let st = match self.cx.scalar(ty) {
            Some(t) => t,
            None => return Ok(RVal::Agg(self.agg(lv, ty))),
        };
        if ty.quals.space.native40() {
            return Ok(RVal::Scalar(self.load_native40(&lv)));
        }
        // A C lvalue of the 40-bit type is aligned (docs/abi.md): one long word.
        let flags = Flags {
            vol: lv.vol,
            al: st == Type::F40 && lv.bf.is_none(),
            ..Default::default()
        };
        let wt = if lv.bf.is_some() { Type::U32 } else { st };
        let head = InstHead::new(Opcode::Load, Some(wt)).flags(flags);
        let w = self.b.inst(head, &[lv.addr]).unwrap();
        if let Some(bf) = lv.bf {
            // Extract: shift the field to the top, then back down (sign- or zero-extending).
            let signed = ty.int_kind().is_some_and(|k| k.is_signed());
            let up = self.i32c((32 - bf.bit - bf.width) as i64);
            let dn = self.i32c((32 - bf.width) as i64);
            let t = if signed { Type::I32 } else { Type::U32 };
            let w = self.b.bitcast(w, t);
            let x = self.b.bin(Opcode::Shl, w, up);
            let x = self.b.bin(Opcode::Shr, x, dn);
            // A `long long` bit-field (at most 32 bits wide) widens like its 32-bit value.
            return Ok(RVal::Scalar(self.coerce(x, st)));
        }
        Ok(RVal::Scalar(w))
    }

    // TRLC-LINKS: REQ-TC-1526
    /// The value of a native 40-bit object: one memory word holds it, so the load of the
    /// word (`n40`), then its float.
    fn load_native40(&mut self, lv: &LVal) -> Value {
        let flags = volatile(lv.vol);
        let head = InstHead::new(Opcode::Load, Some(Type::N40)).flags(flags);
        let w = self.b.inst(head, &[lv.addr]).unwrap();
        self.b.conv(w, Type::F40)
    }

    // TRLC-LINKS: REQ-TC-1526
    /// Stores `v` to a native 40-bit object: its word, then the store of the word.
    fn store_native40(&mut self, lv: &LVal, v: Value) {
        let flags = volatile(lv.vol);
        let w = self.b.conv(v, Type::N40);
        let head = InstHead::new(Opcode::Store, None).flags(flags);
        self.b.inst(head, &[lv.addr, w]);
    }

    // TRLC-LINKS: REQ-TC-051
    fn store_lval(&mut self, lv: LVal, v: Value, ty: &CType) -> R<()> {
        if ty.quals.space.native40() {
            self.store_native40(&lv, v);
            return Ok(());
        }
        let flags = Flags {
            vol: lv.vol,
            al: lv.bf.is_none() && self.cx.scalar(ty) == Some(Type::F40),
            ..Default::default()
        };
        let store = InstHead::new(Opcode::Store, None).flags(flags);
        let v = match lv.bf {
            Some(bf) => {
                let load = InstHead::new(Opcode::Load, Some(Type::U32)).flags(flags);
                let old = self.b.inst(load, &[lv.addr]).unwrap();
                self.bitfield_word(old, bf, v)
            }
            None => v,
        };
        self.b.inst(store, &[lv.addr, v]);
        Ok(())
    }

    // TRLC-LINKS: REQ-TC-051
    /// The word `old` with its bit-field `bf` set to `v`.
    fn bitfield_word(&mut self, old: Value, bf: BitField, v: Value) -> Value {
        // The field holds at most 32 bits: a `long long` value is reduced modulo 2^32.
        let v = match self.b.ty(v) {
            Type::I64 | Type::U64 => self.coerce(v, Type::U32),
            _ => v,
        };
        let w = self.b.bitcast(v, Type::U32);
        let mask = if bf.width == 32 {
            u32::MAX
        } else {
            ((1u32 << bf.width) - 1) << bf.bit
        };
        let sh = self.i32c(bf.bit as i64);
        let f = self.b.bin(Opcode::Shl, w, sh);
        let m = self.b.iconst(Type::U32, mask as i64);
        let f = self.b.bin(Opcode::And, f, m);
        let nm = self.b.iconst(Type::U32, !mask as i64);
        let o = self.b.bin(Opcode::And, old, nm);
        self.b.bin(Opcode::Or, o, f)
    }

    // TRLC-LINKS: REQ-TC-051
    fn rvalue(&mut self, e: &Expr) -> R<RVal> {
        match &e.kind {
            ExprKind::IntConst(_) | ExprKind::FloatConst(_) | ExprKind::FixedConst(_) => {
                self.constant(e).map(RVal::Scalar)
            }
            // A scalar member of an aggregate rvalue (`f().x`) is not an lvalue, so no
            // LValueToRValue reads it: read it from the rvalue's temporary here.
            ExprKind::Member { .. } if self.cx.scalar(&e.ty).is_some() => {
                let lv = self.lvalue(e)?;
                self.load_lval(lv, &e.ty)
            }
            // An lvalue in rvalue position only happens for aggregates; scalars are read
            // through LValueToRValue.
            ExprKind::StringLit(_)
            | ExprKind::Var(_)
            | ExprKind::Deref(_)
            | ExprKind::Member { .. }
            | ExprKind::CompoundLit(..) => {
                let lv = self.lvalue(e)?;
                Ok(RVal::Agg(self.agg(lv, &e.ty)))
            }
            ExprKind::Cast(k, x) => self.cast(e, *k, x),
            ExprKind::Unary(..) | ExprKind::AddrOf(_) | ExprKind::IncDec(..) => self.unary_expr(e),
            ExprKind::Binary(..) | ExprKind::PtrAdd(..) | ExprKind::PtrDiff(..) => {
                self.binary_expr(e)
            }
            _ => self.other_expr(e),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn constant(&mut self, e: &Expr) -> R<Value> {
        let st = self.cx.scalar(&e.ty);
        Ok(match &e.kind {
            ExprKind::IntConst(n) => self.b.iconst(st.unwrap_or(Type::I32), *n),
            ExprKind::FloatConst(x) => self.float_const(st.unwrap(), *x),
            ExprKind::FixedConst(bits) => self.fixed_const(st.unwrap(), *bits),
            _ => unreachable!("not a constant"),
        })
    }

    // TRLC-LINKS: REQ-TC-051
    fn float_const(&mut self, t: Type, x: f64) -> Value {
        match t {
            Type::F64 => self.b.iconst(Type::F64, x.to_bits() as i64),
            Type::F40 => self
                .b
                .iconst(Type::F40, crate::types::f64_to_f40_bits(x) as i64),
            _ => self.b.iconst(Type::F32, (x as f32).to_bits() as i64),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn fixed_const(&mut self, t: Type, bits: i128) -> Value {
        match t {
            Type::Acc if bits == 0 => self.zero(Type::Acc),
            Type::Acc => self.acc_const(bits),
            _ => self.b.iconst(t, bits as u32 as i64),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A non-zero accumulator constant, built in a three-word slot.
    fn acc_const(&mut self, bits: i128) -> Value {
        let slot = self.slot(3);
        for k in 0..3u32 {
            let w = (bits >> (32 * k)) as u32;
            let wv = self.b.iconst(Type::U32, w as i64);
            let o = self.i32c(k as i64);
            let p = self.b.ptradd(slot, o);
            self.b.store(p, wv);
        }
        self.b.load(Type::Acc, slot)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Unary operators, `&` and `++`/`--`.
    fn unary_expr(&mut self, e: &Expr) -> R<RVal> {
        match &e.kind {
            ExprKind::Unary(op, x) => self.unary(e, *op, x).map(RVal::Scalar),
            ExprKind::AddrOf(x) => {
                let lv = self.lvalue(x)?;
                let first = self.array_mark(x, lv.addr);
                Ok(RVal::Scalar(self.retype_ptr(first, self.cx.scalar(&e.ty))))
            }
            ExprKind::IncDec(k, x) => self.inc_dec(e, *k, x),
            _ => unreachable!("not a unary expression"),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn unary(&mut self, e: &Expr, op: UnaryOp, x: &Expr) -> R<Value> {
        let v = self.scalar(x)?;
        Ok(match op {
            UnaryOp::Neg => self.negate(e, v),
            UnaryOp::BitNot => self.b.un(Opcode::Not, v),
            UnaryOp::LogNot => {
                let c = self.nonzero(v)?;
                let one = self.b.iconst(Type::I1, 1);
                let n = self.b.bin(Opcode::Xor, c, one);
                self.b.conv(n, Type::I32)
            }
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// `-v` (saturating for a `_Sat` type; `0 - v` for an unsigned one).
    fn negate(&mut self, e: &Expr, v: Value) -> Value {
        let t = self.b.ty(v);
        let sat = e.ty.fixed_kind().is_some_and(|f| f.sat);
        if matches!(t, Type::U32 | Type::U64 | Type::UQ32) {
            let z = self.zero(t);
            return self.b.bin(Opcode::Sub, z, v);
        }
        self.b
            .inst(
                InstHead::new(Opcode::Neg, Some(t)).flags(Flags {
                    sat,
                    ..Default::default()
                }),
                &[v],
            )
            .unwrap()
    }

    // TRLC-LINKS: REQ-TC-051
    fn inc_dec(&mut self, e: &Expr, k: IncDec, x: &Expr) -> R<RVal> {
        let lv = self.lvalue(x)?;
        let RVal::Scalar(old) = self.load_lval(lv, &x.ty)? else {
            return Err(self.err(e, "++/-- on an aggregate"));
        };
        let t = self.b.ty(old);
        let inc = matches!(k, IncDec::PreInc | IncDec::PostInc);
        let new = self.stepped(e, x, (old, inc))?;
        let new = if x.ty.is_bool() {
            let c = self.nonzero(new)?;
            self.b.conv(c, t)
        } else {
            new
        };
        self.store_lval(lv, new, &x.ty)?;
        Ok(RVal::Scalar(
            if matches!(k, IncDec::PreInc | IncDec::PreDec) {
                self.stored_value(lv, new, &x.ty)
            } else {
                old
            },
        ))
    }

    // TRLC-LINKS: REQ-TC-051
    /// The value an lvalue holds after `v` was stored to it: `v` itself, or for a bit-field `v`
    /// reduced to the field's width, zero- or sign-extended like a read of the field (C11
    /// 6.5.16p3: the value of an assignment is that of the left operand after the store).
    /// Computed in registers, so a volatile field is not read again.
    fn stored_value(&mut self, lv: LVal, v: Value, ty: &CType) -> Value {
        let (Some(bf), Some(st)) = (lv.bf, self.cx.scalar(ty)) else {
            return v;
        };
        let signed = ty.int_kind().is_some_and(|k| k.is_signed());
        let t = if signed { Type::I32 } else { Type::U32 };
        // As stored: a `long long` value modulo 2^32, then the low `width` bits.
        let w = self.coerce(v, t);
        let x = if bf.width < 32 {
            let k = self.i32c((32 - bf.width) as i64);
            let x = self.b.bin(Opcode::Shl, w, k);
            self.b.bin(Opcode::Shr, x, k)
        } else {
            w
        };
        // A `long long` bit-field (at most 32 bits wide) widens like its 32-bit value.
        self.coerce(x, st)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `old` of operand `x` plus (`inc`) or minus one (one element for a pointer).
    fn stepped(&mut self, e: &Expr, x: &Expr, (old, inc): (Value, bool)) -> R<Value> {
        let t = self.b.ty(old);
        let op = if inc { Opcode::Add } else { Opcode::Sub };
        match t {
            Type::Ptr(_) => {
                let step = self.cx.size(x.ty.pointee().unwrap()).max(1) as i64;
                let s = self.i32c(if inc { step } else { -step });
                Ok(self.b.ptradd(old, s))
            }
            Type::Q31 | Type::UQ32 | Type::Acc => Err(self.err(e, "++/-- on a fixed-point value")),
            _ => {
                let one = self.one(t);
                Ok(self.b.bin(op, old, one))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The constant 1 of an integer or floating type.
    fn one(&mut self, t: Type) -> Value {
        match t {
            Type::F32 => self.b.iconst(t, 1f32.to_bits() as i64),
            Type::F40 => self.b.iconst(t, (1f32.to_bits() as i64) << 8),
            Type::F64 => self.b.iconst(t, 1f64.to_bits() as i64),
            _ => self.b.iconst(t, 1),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Binary operators and pointer arithmetic.
    fn binary_expr(&mut self, e: &Expr) -> R<RVal> {
        match &e.kind {
            ExprKind::Binary(op, a, b) => self.binary(e, *op, (a, b)),
            ExprKind::PtrAdd(p, i) => self.ptr_add(e, p, i),
            ExprKind::PtrDiff(a, b) => self.ptr_diff(a, b),
            _ => unreachable!("not a binary expression"),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `index` times `n` (words per element).
    fn scale_index(&mut self, index: Value, n: u32) -> Value {
        if n == 1 {
            index
        } else {
            let k = self.i32c(n as i64);
            self.b.bin(Opcode::Mul, index, k)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn ptr_add(&mut self, e: &Expr, p: &Expr, i: &Expr) -> R<RVal> {
        let st = self.cx.scalar(&e.ty);
        let pv = self.scalar(p)?;
        let iv = self.scalar(i)?;
        let iv = self.b.conv(iv, Type::I32);
        let n = self.cx.size(p.ty.pointee().unwrap()).max(1);
        let off = self.scale_index(iv, n);
        let r = self.b.ptradd(pv, off);
        Ok(RVal::Scalar(self.retype_ptr(r, st)))
    }

    // TRLC-LINKS: REQ-TC-051
    fn ptr_diff(&mut self, a: &Expr, b: &Expr) -> R<RVal> {
        let x = self.scalar(a)?;
        let y = self.scalar(b)?;
        let (x, y) = self.same_ty(x, y);
        let d = self.op(Opcode::PtrDiff, Type::I32, &[x, y]);
        let n = self.cx.size(a.ty.pointee().unwrap()).max(1);
        Ok(RVal::Scalar(if n == 1 {
            d
        } else {
            let k = self.i32c(n as i64);
            self.b.bin(Opcode::Div, d, k)
        }))
    }

    // TRLC-LINKS: REQ-TC-051
    /// An instruction of result type `t` without flags or immediate.
    fn op(&mut self, opc: Opcode, t: Type, args: &[Value]) -> Value {
        self.b.inst(InstHead::new(opc, Some(t)), args).unwrap()
    }

    // TRLC-LINKS: REQ-TC-051
    /// Assignments, `?:`, `,`, calls and builtins.
    fn other_expr(&mut self, e: &Expr) -> R<RVal> {
        match &e.kind {
            ExprKind::Assign(l, r) => self.assign(l, r),
            ExprKind::CompoundAssign {
                op,
                lhs,
                rhs,
                op_ty,
            } => self.compound_assign(e, *op, (lhs, rhs, op_ty)),
            ExprKind::Cond(c, a, b) => self.cond_expr(e, c, (a, b)),
            ExprKind::Comma(a, b) => {
                self.rvalue(a)?;
                self.rvalue(b)
            }
            ExprKind::Call(callee, args) => self.call(e, callee, args),
            ExprKind::Builtin(bi, args, tyarg) => self.builtin(e, *bi, (args, tyarg.as_ref())),
            _ => unreachable!("every expression kind is lowered"),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn assign(&mut self, l: &Expr, r: &Expr) -> R<RVal> {
        let lv = self.lvalue(l)?;
        match self.rvalue(r)? {
            RVal::Scalar(v) => {
                self.store_lval(lv, v, &l.ty)?;
                Ok(RVal::Scalar(self.stored_value(lv, v, &l.ty)))
            }
            RVal::Agg(a) => {
                let n = self.cx.size(&l.ty);
                let to = self.agg(lv, &l.ty);
                self.copy(to, a, n);
                Ok(RVal::Agg(to))
            }
            RVal::Void => Ok(RVal::Void),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `lhs op= rhs`, computed in `op_ty`.
    fn compound_assign(&mut self, e: &Expr, op: BinOp, (lhs, rhs, op_ty): Operands) -> R<RVal> {
        let lv = self.lvalue(lhs)?;
        let RVal::Scalar(old) = self.load_lval(lv, &lhs.ty)? else {
            return Err(self.err(e, "compound assignment to an aggregate"));
        };
        let r = self.scalar(rhs)?;
        let new = if op_ty.is_pointer() {
            let r = self.b.conv(r, Type::I32);
            let n = self.cx.size(op_ty.pointee().unwrap()).max(1) as i64;
            let k = self.i32c(if op == BinOp::Sub { -n } else { n });
            let off = self.b.bin(Opcode::Mul, r, k);
            self.b.ptradd(old, off)
        } else {
            let _ = self.cx.scalar(op_ty).unwrap();
            let a = self.convert_val(old, op_ty)?;
            let v = self.arith(e, (op, op_ty), (a, r))?;
            self.convert_val(v, &lhs.ty)?
        };
        self.store_lval(lv, new, &lhs.ty)?;
        Ok(RVal::Scalar(self.stored_value(lv, new, &lhs.ty)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `c ? a : b`: the value arrives as a parameter of the join block.
    fn cond_expr(&mut self, e: &Expr, c: &Expr, (a, b): (&Expr, &Expr)) -> R<RVal> {
        let st = self.cx.scalar(&e.ty);
        let (t, f, j) = (self.b.block(), self.b.block(), self.b.block());
        self.branch(c, t, f)?;
        let pt = match st {
            Some(s) => Some(s),
            None if e.ty.is_void() => None,
            None => Some(Type::Ptr(Space::Dm)),
        };
        let p = pt.map(|t| self.b.block_param(j, t));
        let mut vol = false;
        for (blk, x) in [(t, a), (f, b)] {
            vol |= self.cond_arm(blk, x, (j, pt))?;
        }
        self.b.switch_to(j);
        Ok(match (p, st) {
            (Some(p), Some(_)) => RVal::Scalar(p),
            (Some(p), None) => RVal::Agg(Agg { addr: p, vol }),
            _ => RVal::Void,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// One arm of `?:`: evaluates `x` in `blk` and jumps to `j` with it (of type `pt`). Says
    /// whether it is a volatile aggregate.
    fn cond_arm(&mut self, blk: Block, x: &Expr, (j, pt): (Block, Option<Type>)) -> R<bool> {
        self.b.switch_to(blk);
        let v = self.rvalue(x)?;
        let arg = match (v, pt) {
            (RVal::Scalar(v), Some(t)) => vec![self.coerce(v, t)],
            (RVal::Agg(a), Some(_)) => vec![a.addr],
            _ => vec![],
        };
        let arg = match pt {
            Some(t) if arg.is_empty() => vec![self.zero(t)],
            _ => arg,
        };
        self.b.br(j, &arg);
        Ok(matches!(v, RVal::Agg(a) if a.vol))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Gives a pointer value the sir pointer type of `want` (if any).
    fn retype_ptr(&mut self, v: Value, want: Option<Type>) -> Value {
        match want {
            Some(t @ Type::Ptr(_)) if self.b.ty(v) != t => self.b.bitcast(v, t),
            _ => v,
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Bit-level coercion between same-sized sir types (pointer spaces).
    fn coerce(&mut self, v: Value, t: Type) -> Value {
        if self.b.ty(v) == t {
            v
        } else if sir::verify::bitcast_ok(self.b.ty(v), t) {
            self.b.bitcast(v, t)
        } else {
            self.b.conv(v, t)
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// A private, nonvolatile unsigned lookup. Check element qualifiers here:
    /// the outer array type need not carry the element's const qualifier.
    fn unsigned_lookup<'e>(&self, x: &'e Expr) -> Option<(&sir::Global, &'e Expr)> {
        use ExprKind::{Cast, Deref, PtrAdd, Var};
        if self.b.func.attrs.no_opt || self.b.func.attrs.opt_size || self.cx.how.array_marks {
            return None;
        }
        let Deref(p) = &x.kind else { return None };
        let PtrAdd(base, index) = &p.kind else {
            return None;
        };
        let Cast(CastKind::ArrayToPointer, array) = &base.kind else {
            return None;
        };
        let Var(outer) = array.kind else { return None };
        let g = self.cx.m.global(self.cx.names.get(&outer)?)?;
        (matches!(x.ty.kind, TypeKind::Int(IntKind::UInt))
            && x.ty.quals.is_const
            && !x.ty.quals.is_volatile
            && !g.export
            && !g.wide
            && g.space == Space::Dm
            && g.section.is_none())
        .then_some((g, index))
    }

    // TRLC-LINKS: REQ-TC-051
    /// A regular sequence needs no table cursor. Work modulo 2^32 so a
    /// descending or wrapping progression is exact for every valid index.
    fn linear_lookup<'e>(&self, x: &'e Expr) -> Option<(&'e Expr, u32, u32)> {
        let (g, index) = self.unsigned_lookup(x)?;
        let data = g.init.as_deref()?;
        let [InitWord::Word(a), InitWord::Word(b), _, ..] = data else {
            return None;
        };
        let step = b.wrapping_sub(*a);
        (data.len() == g.words as usize
            && data
                .iter()
                .enumerate()
                .all(|(k, w)| *w == InitWord::Word(a.wrapping_add(step.wrapping_mul(k as u32)))))
        .then_some((index, *a, step))
    }

    // TRLC-LINKS: REQ-TC-051
    /// Compose `values[indices[i][j]]` while the declared row strides and
    /// element qualifiers are still available. Only the two reads disappear:
    /// the original index expressions still run once each, in order.
    fn composed_lookup<'e>(&mut self, x: &'e Expr) -> Option<(String, Vec<(&'e Expr, u32)>)> {
        use ExprKind::{Cast, Deref, PtrAdd, Var};
        let (values, index) = self.unsigned_lookup(x)?;
        let Cast(CastKind::LValueToRValue, item) = &index.kind else {
            return None;
        };
        if !matches!(item.ty.kind, TypeKind::Int(IntKind::UInt))
            || !item.ty.quals.is_const
            || item.ty.quals.is_volatile
        {
            return None;
        }
        let mut offsets = vec![];
        let mut cursor = item.as_ref();
        while let Deref(p) = &cursor.kind {
            let PtrAdd(base, sub) = &p.kind else {
                return None;
            };
            let Cast(CastKind::ArrayToPointer, a) = &base.kind else {
                return None;
            };
            offsets.push((sub.as_ref(), self.cx.size(&cursor.ty)));
            cursor = a;
        }
        let Var(inner) = cursor.kind else { return None };
        if offsets.is_empty() {
            return None;
        }
        let table = |id| {
            let g = self.cx.m.global(self.cx.names.get(&id)?)?;
            (!g.export && !g.wide && g.space == Space::Dm && g.section.is_none()).then_some(g)
        };
        let indices = table(inner)?;
        if indices.words > 256 {
            return None;
        }
        let name = format!("{}.via.{}", values.name, indices.name);
        if self.cx.m.global(&name).is_none() {
            let data = values.init.as_ref()?;
            let init = indices
                .init
                .as_ref()?
                .iter()
                .map(|i| {
                    let InitWord::Word(n) = i else { return None };
                    let InitWord::Word(bits) = data.get(*n as usize)? else {
                        return None;
                    };
                    Some(InitWord::Word(*bits))
                })
                .collect::<Option<Vec<_>>>()?;
            self.cx.m.globals.push(sir::Global {
                name: name.clone(),
                init: Some(init),
                readonly: true,
                facts: Default::default(),
                ..indices.clone()
            });
        }
        Some((name, offsets))
    }

    // TRLC-LINKS: REQ-TC-051
    fn cast(&mut self, e: &Expr, k: CastKind, x: &Expr) -> R<RVal> {
        let st = self.cx.scalar(&e.ty);
        match k {
            CastKind::LValueToRValue => {
                if let Some((name, offsets)) = self.composed_lookup(x) {
                    let mut p = self.b.addr(Space::Dm, &name, 0);
                    for (sub, stride) in offsets.into_iter().rev() {
                        let v = self.scalar(sub)?;
                        let i = self.b.conv(v, Type::I32);
                        let off = self.scale_index(i, stride);
                        p = self.b.ptradd(p, off);
                    }
                    return Ok(RVal::Scalar(self.b.load(Type::U32, p)));
                }
                if let Some((index, first, step)) = self.linear_lookup(x) {
                    let i = self.scalar(index)?;
                    let i = self.b.conv(i, Type::U32);
                    let stride = self.b.iconst(Type::U32, i64::from(step));
                    let offset = self.b.bin(Opcode::Mul, i, stride);
                    let start = self.b.iconst(Type::U32, i64::from(first));
                    return Ok(RVal::Scalar(self.b.bin(Opcode::Add, offset, start)));
                }
                let lv = self.lvalue(x)?;
                self.load_lval(lv, &x.ty)
            }
            CastKind::ArrayToPointer | CastKind::FunctionToPointer => {
                let lv = self.lvalue(x)?;
                let first = self.array_mark(x, lv.addr);
                Ok(RVal::Scalar(self.retype_ptr(first, st)))
            }
            CastKind::ToVoid => {
                self.rvalue(x)?;
                Ok(RVal::Void)
            }
            CastKind::NoOp => self.noop_cast(x, st),
            _ => self.value_cast(e, k, x).map(RVal::Scalar),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// With `array_marks`: the address `first` of the array `x` marked with its size, unless the
    /// array is an object of its own (or its size is not known here).
    fn array_mark(&mut self, x: &Expr, first: Value) -> Value {
        let whole = matches!(x.kind, ExprKind::Var(_) | ExprKind::StringLit(_));
        let sized = matches!(&x.ty.kind, TypeKind::Array(..)) && self.cx.size(&x.ty) > 0;
        if whole || !sized || !self.cx.how.array_marks {
            return first;
        }
        let words = Imm::Int(self.cx.size(&x.ty) as i64);
        let mark = InstHead::new(Opcode::Bitcast, Some(self.b.ty(first))).imm(words);
        self.b.inst(mark, &[first]).unwrap_or(first)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A cast that changes no value (a scalar may change its `sir` type, `st`).
    fn noop_cast(&mut self, x: &Expr, st: Option<Type>) -> R<RVal> {
        let r = self.rvalue(x)?;
        Ok(match (r, st) {
            (RVal::Scalar(v), Some(t)) => RVal::Scalar(self.coerce(v, t)),
            (r, _) => r,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The casts that convert a scalar value.
    fn value_cast(&mut self, e: &Expr, k: CastKind, x: &Expr) -> R<Value> {
        let st = self.cx.scalar(&e.ty);
        let v = self.scalar(x)?;
        Ok(match k {
            CastKind::ToBool => {
                let c = self.nonzero(v)?;
                self.b.conv(c, st.unwrap())
            }
            CastKind::PtrCast | CastKind::IntToPtr | CastKind::PtrToInt | CastKind::NullToPtr => {
                self.ptr_conv(v, st.unwrap())
            }
            _ => self.convert_val(v, &e.ty)?,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// A conversion to or from a pointer (through `U32` between a pointer and a number).
    fn ptr_conv(&mut self, v: Value, t: Type) -> Value {
        match (self.b.ty(v), t) {
            (Type::Ptr(_), Type::Ptr(_)) => self.coerce(v, t),
            (Type::Ptr(_), _) => {
                let w = self.b.bitcast(v, Type::U32);
                self.b.conv(w, t)
            }
            (_, Type::Ptr(_)) => {
                let w = self.b.conv(v, Type::U32);
                self.b.bitcast(w, t)
            }
            _ => self.b.conv(v, t),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Arithmetic conversion of a value to C type `to`.
    fn convert_val(&mut self, v: Value, to: &CType) -> R<Value> {
        let Some(tt) = self.cx.scalar(to) else {
            return Ok(v);
        };
        if to.is_bool() {
            let c = self.nonzero(v)?;
            return Ok(self.b.conv(c, tt));
        }
        if let (Type::Acc, Some(k)) = (tt, to.fixed_kind().filter(|k| k.sat)) {
            return self.sat_acc(v, k.unsigned);
        }
        if self.b.ty(v) == tt {
            return Ok(v);
        }
        self.convert_scalar(v, tt)
    }

    // TRLC-LINKS: REQ-TC-051
    /// Conversion of `v` to the different `sir` type `tt`.
    fn convert_scalar(&mut self, v: Value, tt: Type) -> R<Value> {
        let ft = self.b.ty(v);
        match (ft, tt) {
            (Type::Ptr(_), _) | (_, Type::Ptr(_)) => Ok(self.coerce(v, tt)),
            // accum -> fract: saturate to the fract range (the result is exact or the
            // limit) and take bits 63..32.
            (Type::Acc, Type::Q31) => Ok(self.acc_sat_get(v, (sir::arith::MulFmt::SSF, Type::Q31))),
            (Type::Q31, Type::Acc) => Ok(self.fract_to_acc(v)),
            (Type::I32 | Type::U32, Type::Acc) => Ok(self.int_to_acc(v)),
            (Type::Acc, _) | (_, Type::Acc) => Err(unsupported(format!(
                "conversion between {} and _Accum is not supported yet",
                ft
            ))),
            _ => self.plain_conv(v, ft, tt),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// Saturates accumulator `a` (`AccSat`) and reads it as `t` (`AccGet`) in format `f`.
    fn acc_sat_get(&mut self, a: Value, (f, t): (sir::arith::MulFmt, Type)) -> Value {
        let a = self
            .b
            .inst(
                InstHead::new(Opcode::AccSat, Some(Type::Acc)).imm(Imm::Mul(f)),
                &[a],
            )
            .unwrap();
        self.b
            .inst(
                InstHead::new(Opcode::AccGet, Some(t)).imm(Imm::Mul(f)),
                &[a],
            )
            .unwrap()
    }

    // TRLC-LINKS: REQ-TC-051
    /// fract -> accum: MR1 = x (sign-extends into MR2), MR0 = 0.
    fn fract_to_acc(&mut self, v: Value) -> Value {
        let slot = self.slot(3);
        let z = self.b.iconst(Type::U32, 0);
        self.b.store(slot, z);
        let o = self.i32c(1);
        let p = self.b.ptradd(slot, o);
        self.b.store(p, v);
        let sign = {
            let w = self.b.bitcast(v, Type::I32);
            let k = self.i32c(31);
            self.b.bin(Opcode::Shr, w, k)
        };
        let o2 = self.i32c(2);
        let p2 = self.b.ptradd(slot, o2);
        self.b.store(p2, sign);
        self.b.load(Type::Acc, slot)
    }

    // TRLC-LINKS: REQ-TC-051
    /// n -> n.0 in s16.63: MR0 = 0, MR1 = n << 31, MR2 = n >> 1 (sign).
    fn int_to_acc(&mut self, v: Value) -> Value {
        let n = self.b.conv(v, Type::I32);
        let slot = self.slot(3);
        let z = self.b.iconst(Type::I32, 0);
        self.b.store(slot, z);
        let k31 = self.i32c(31);
        let lo = self.b.bin(Opcode::Shl, n, k31);
        let o = self.i32c(1);
        let p = self.b.ptradd(slot, o);
        self.b.store(p, lo);
        let k1 = self.i32c(1);
        let hi = self.b.bin(Opcode::Shr, n, k1);
        let o2 = self.i32c(2);
        let p2 = self.b.ptradd(slot, o2);
        self.b.store(p2, hi);
        self.b.load(Type::Acc, slot)
    }

    // TRLC-LINKS: REQ-TC-051
    /// A conversion between non-pointer, non-accumulator types (fract and integer go
    /// through `I32`).
    fn plain_conv(&mut self, v: Value, ft: Type, tt: Type) -> R<Value> {
        if sir::verify::conv_ok(ft, tt) {
            return Ok(self.b.conv(v, tt));
        }
        if tt.is_fract() && ft.is_int() {
            let near = self.clamped(v, (-1, 1));
            let near = self.b.conv(near, Type::I32);
            return Ok(self.b.conv(near, tt));
        }
        if fract_and_int(ft, tt) {
            let w = self.b.conv(v, Type::I32);
            return Ok(self.b.conv(w, tt));
        }
        Err(unsupported(format!("no conversion from {} to {}", ft, tt)))
    }

    // TRLC-LINKS: REQ-TC-051
    fn binary(&mut self, e: &Expr, op: BinOp, (a, b): (&Expr, &Expr)) -> R<RVal> {
        match op {
            BinOp::LogAnd | BinOp::LogOr => self.logical(e),
            o if o.is_comparison() => {
                let c = self.compare(op, a, b)?;
                let st = self.cx.scalar(&e.ty).unwrap();
                Ok(RVal::Scalar(self.b.conv(c, st)))
            }
            _ => {
                let x = self.scalar(a)?;
                let y = self.scalar(b)?;
                Ok(RVal::Scalar(self.arith(e, (op, &e.ty), (x, y))?))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `&&` or `||` as a value: 1 or 0 joined after the branch.
    fn logical(&mut self, e: &Expr) -> R<RVal> {
        let (t, f, j) = (self.b.block(), self.b.block(), self.b.block());
        let p = self.b.block_param(j, Type::I32);
        self.branch(e, t, f)?;
        self.b.switch_to(t);
        let one = self.i32c(1);
        self.b.br(j, &[one]);
        self.b.switch_to(f);
        let zero = self.i32c(0);
        self.b.br(j, &[zero]);
        self.b.switch_to(j);
        let st = self.cx.scalar(&e.ty).unwrap();
        Ok(RVal::Scalar(self.b.conv(p, st)))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x op y` computed in the C type `ty`.
    fn arith(&mut self, e: &Expr, (op, ty): (BinOp, &CType), (x, y): (Value, Value)) -> R<Value> {
        let t = self.cx.scalar(ty).unwrap();
        let sat = ty.fixed_kind().is_some_and(|f| f.sat);
        let opc = ARITH_OPS
            .iter()
            .find(|(b, _)| *b == op)
            .map(|&(_, o)| o)
            .ok_or_else(|| self.err(e, "unexpected operator"))?;
        if t == Type::Acc {
            return Err(self.err(
                e,
                "_Accum arithmetic is not supported yet (use the multiply-accumulate builtins)",
            ));
        }
        if matches!(opc, Opcode::Shl | Opcode::Shr) {
            return Ok(self.shift((opc, t, sat), (x, y)));
        }
        if let Some(r) = self.fract_and_whole((opc, t, sat), (x, y)) {
            return Ok(r);
        }
        self.same_type_op(e, (opc, t, sat), (x, y))
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x` in type `t`, shifted by `y`.
    fn shift(&mut self, (opc, t, sat): (Opcode, Type, bool), (x, y): (Value, Value)) -> Value {
        let amt = self.b.conv(y, Type::I32);
        let x = if self.b.ty(x) != t {
            self.b.conv(x, t)
        } else {
            x
        };
        if sat && opc == Opcode::Shl {
            return self.sat_shl((x, amt));
        }
        self.b.bin(opc, x, amt)
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x op y` in fract type `t` when one of them is an integer: computed from the values of
    /// both (lower/fixed.rs).
    fn fract_and_whole(
        &mut self,
        (opc, t, sat): (Opcode, Type, bool),
        (x, y): (Value, Value),
    ) -> Option<Value> {
        if !t.is_fract() {
            return None;
        }
        if self.b.ty(y).is_int() {
            return self.fract_whole(opc, (x, y), sat);
        }
        if self.b.ty(x).is_int() {
            return self.whole_fract(opc, (x, y), sat);
        }
        None
    }

    // TRLC-LINKS: REQ-TC-051
    /// `x op y` with both operands converted to `t`.
    fn same_type_op(
        &mut self,
        e: &Expr,
        (opc, t, sat): (Opcode, Type, bool),
        (x, y): (Value, Value),
    ) -> R<Value> {
        let (x, y) = (self.coerce(x, t), self.coerce(y, t));
        if t.is_fract() && opc == Opcode::Div {
            return Err(self.err(e, "fixed-point division is not supported yet"));
        }
        if t.is_fract() && opc == Opcode::Rem {
            return Err(self.err(e, "% on fixed-point values"));
        }
        let flags = self.arith_flags(opc, t, sat);
        Ok(self.b.bin_flags(opc, flags, [x, y]))
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-1597
    /// _Sat fract: saturating; plain fract: add/sub wrap, mul truncates (hardware default
    /// (SSF)), as permitted by TR 18037 for non-saturating types.
    fn arith_flags(&self, opc: Opcode, t: Type, sat: bool) -> Flags {
        let sat_op = matches!(opc, Opcode::Add | Opcode::Sub | Opcode::Mul);
        // -ffast-math: `float` division by a reciprocal iteration, and sums of `float` and
        // of 40-bit floats in any order (a 40-bit division stays correctly rounded).
        let fast_op = match t {
            Type::F32 => matches!(opc, Opcode::Div | Opcode::Add | Opcode::Sub),
            Type::F40 => matches!(opc, Opcode::Add | Opcode::Sub),
            _ => false,
        };
        let flags = Flags {
            sat: sat && sat_op,
            fast: self.cx.how.fast_math && fast_op,
            ..Default::default()
        };
        // -1.0 * -1.0 overflows: plain fract multiply saturates there too, as the
        // multiplier's SAT does (values are otherwise exact or truncated).
        if t.is_fract() && opc == Opcode::Mul {
            Flags { sat: true, ..flags }
        } else {
            flags
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn call(&mut self, e: &Expr, callee: &Expr, args: &[Expr]) -> R<RVal> {
        let fty = callee
            .ty
            .pointee()
            .cloned()
            .unwrap_or_else(|| callee.ty.clone());
        let sig = self.cx.sig_of(&fty).map_err(|m| self.err(e, &m))?;
        let ret_scalar = self.cx.scalar(&e.ty);
        let mut argv = Vec::new();
        let sret = if !e.ty.is_void() && ret_scalar.is_none() {
            let s = self.slot_of(&e.ty);
            argv.push(s);
            Some(s)
        } else {
            None
        };
        self.note_variadic_float_abi(&fty, args);
        for (k, a) in args.iter().enumerate() {
            let want = sig.params.get(k + sret.is_some() as usize).copied();
            let v = self.call_arg(a, want)?;
            argv.push(v);
        }
        let r = match callee.direct_callee() {
            Some(id) => {
                let sym = self.cx.tu.sym(id);
                if !sym.defined && sym.attrs.iter().any(|a| a.name == "sharc_block") {
                    if let ([dst, src, _], Some(ExprKind::IntConst(n @ 0..=32))) =
                        (argv.as_slice(), args.get(2).map(|a| &a.kind))
                    {
                        // Keep a whole local object's fill out of line when
                        // expanding it would add a loop to the caller.
                        let local_fill = sym.name == "memset"
                            && *n > 3
                            && self.b.func.blocks[0].insts.iter().any(|i| {
                                i.op == Opcode::Stack
                                    && i.result == Some(*dst)
                                    && i.imm == Imm::Int(*n)
                            });
                        if !local_fill {
                            let to = Agg::plain(*dst);
                            match sym.name.as_str() {
                                "memcpy" => {
                                    // sharc-lower represents C++ pointers as unsigned word
                                    // addresses. Only the copy needs pointers; the expression
                                    // still returns the original destination value.
                                    let d = self.coerce(*dst, Type::Ptr(Space::Dm));
                                    let s = self.coerce(*src, Type::Ptr(Space::Dm));
                                    self.copy_words(Agg::plain(d), Agg::plain(s), *n as u32, 3);
                                }
                                "memset" => self.fill_words(to, *src, *n as u32, 3),
                                _ => return Err(self.err(e, "unknown block operation")),
                            }
                            return Ok(RVal::Scalar(*dst));
                        }
                    }
                }
                self.direct_call(id, (&fty, sig), &argv)
            }
            None => {
                let f = self.scalar(callee)?;
                let f = self.coerce(f, Type::Ptr(Space::Pm));
                let mut all = vec![f];
                all.extend(argv);
                self.b.inst(InstHead::new(Opcode::CallInd, sig.ret), &all)
            }
        };
        Ok(match (r, sret) {
            (_, Some(s)) => RVal::Agg(Agg::plain(s)),
            (Some(v), _) => RVal::Scalar(v),
            _ => RVal::Void,
        })
    }

    // TRLC-LINKS: REQ-TC-1465
    /// Notes the floating formats of the variadic arguments of a call of type `fty`: they are
    /// part of the call's interface.
    fn note_variadic_float_abi(&mut self, fty: &CType, args: &[Expr]) {
        let fixed = fty.func().map_or(usize::MAX, |f| f.params.len());
        for a in args.iter().skip(fixed) {
            self.cx.note_float_abi(&a.ty);
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// One call argument (of parameter type `want`); an aggregate is passed by value as the
    /// address of a copy.
    fn call_arg(&mut self, a: &Expr, want: Option<Type>) -> R<Value> {
        match self.rvalue(a)? {
            RVal::Scalar(v) => Ok(match want {
                Some(t) => self.coerce(v, t),
                None => v,
            }),
            RVal::Agg(p) => {
                let n = self.cx.size(&a.ty);
                let s = self.slot_of(&a.ty);
                self.copy(Agg::plain(s), p, n);
                Ok(s)
            }
            RVal::Void => Err(self.err(a, "void argument")),
        }
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-143
    /// A call of the function `id` of type `fty` and signature `sig` with arguments `argv`.
    fn direct_call(
        &mut self,
        id: SymbolId,
        (fty, sig): (&CType, Sig),
        argv: &[Value],
    ) -> Option<Value> {
        let name = self.cx.names[&id].clone();
        let sig = if fty.func().is_some_and(|f| !f.prototype) {
            self.unprototyped_sig(&name, &sig, argv)
        } else {
            sig
        };
        self.ensure_declared(&name, &sig);
        // `__attribute__((const))` (`__const__` too): the callee touches no memory the
        // program can see (the `<math.h>` functions: no errno, no exception flags).
        let nomem = self.cx.tu.sym(id).attrs.iter().any(|a| a.name == "const");
        let flags = Flags {
            nomem,
            ..Flags::default()
        };
        let imm = Imm::Sym(name, 0);
        self.b.inst(
            InstHead::new(Opcode::Call, sig.ret).flags(flags).imm(imm),
            argv,
        )
    }

    // TRLC-LINKS: REQ-TC-051
    /// The signature of a call to a function declared without a prototype (`int f();` or an
    /// implicit declaration): the types of its (promoted, C11 6.5.2.2p6) arguments. A module
    /// extern declared from the unprototyped type has no parameters; it takes this signature,
    /// so the call is well formed. The behaviour is defined only if the definition's
    /// parameters have these types (6.5.2.2p6), which is the definition's business.
    fn unprototyped_sig(&mut self, name: &str, sig: &Sig, argv: &[Value]) -> Sig {
        let full = Sig {
            params: argv.iter().map(|v| self.b.ty(*v)).collect(),
            ret: sig.ret,
            variadic: false,
        };
        for e in &mut self.cx.m.externs {
            match e {
                sir::Extern::Func(n, s) if n == name && s.params.is_empty() && !s.variadic => {
                    *s = full.clone();
                }
                _ => {}
            }
        }
        full
    }

    // TRLC-LINKS: REQ-TC-051
    /// Calls to functions defined later or only declared need a signature in the module.
    fn ensure_declared(&mut self, name: &str, sig: &Sig) {
        if self.cx.m.sig_of(name).is_none()
            && !self
                .cx
                .tu
                .functions
                .iter()
                .any(|f| self.cx.names[&f.sym] == name)
        {
            self.cx
                .m
                .externs
                .push(sir::Extern::Func(name.to_string(), sig.clone()));
        }
    }

    // TRLC-LINKS: REQ-TC-051
    fn builtin(&mut self, e: &Expr, bi: Builtin, (args, tyarg): BuiltinArgs) -> R<RVal> {
        if matches!(
            bi,
            Builtin::VaStart | Builtin::VaArg | Builtin::VaEnd | Builtin::VaCopy
        ) {
            return self.va_builtin(e, bi, (args, tyarg));
        }
        let mut vals = Vec::new();
        for a in args {
            vals.push(self.scalar(a)?);
        }
        let st = self.cx.scalar(&e.ty);
        let r = self.value_builtin(e, bi, &vals)?;
        Ok(match (r, st) {
            (Some(v), Some(t)) => RVal::Scalar(self.coerce(v, t)),
            _ => RVal::Void,
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The builtins taking scalar arguments.
    fn value_builtin(&mut self, e: &Expr, bi: Builtin, vals: &[Value]) -> R<Option<Value>> {
        Ok(match bi {
            Builtin::Abs
            | Builtin::Fabsf
            | Builtin::Fabsf40
            | Builtin::Sqrtf
            | Builtin::Sqrtf40
            | Builtin::Min
            | Builtin::Fmin
            | Builtin::Max
            | Builtin::Fmax
            | Builtin::Fclipf
            | Builtin::SatAdd
            | Builtin::MulFractRnd
            | Builtin::Copysignf
            | Builtin::Scalbnf
            | Builtin::FdivFast
            | Builtin::Expect => Some(self.math_builtin(bi, vals)),
            Builtin::Unreachable
            | Builtin::Idle
            | Builtin::Nop
            | Builtin::SysregRead
            | Builtin::SysregWrite
            | Builtin::SysregBitSet
            | Builtin::SysregBitClr
            | Builtin::SysregBitTgl => self.system_builtin(bi, vals),
            Builtin::CircIndex => Some(self.circ_index(vals)),
            Builtin::CircPtr => Some(self.circ_ptr(e, vals)),
            Builtin::Mac | Builtin::Msub => Some(self.b.mac(
                [vals[0], vals[1], vals[2]],
                sir::arith::MulFmt::SSF,
                bi == Builtin::Msub,
            )),
            Builtin::AccSatFract => {
                Some(self.acc_sat_get(vals[0], (sir::arith::MulFmt::SSF, Type::Q31)))
            }
            #[allow(unreachable_patterns)]
            _ => return Err(self.err(e, "builtin not supported by the lowering yet")),
        })
    }

    // TRLC-LINKS: REQ-TC-051
    /// The arithmetic builtins (`__builtin_expect` is its first argument).
    fn math_builtin(&mut self, bi: Builtin, vals: &[Value]) -> Value {
        match bi {
            Builtin::Abs | Builtin::Fabsf | Builtin::Fabsf40 => self.b.un(Opcode::Abs, vals[0]),
            Builtin::Sqrtf | Builtin::Sqrtf40 => self.b.un(Opcode::Sqrt, vals[0]),
            Builtin::Min | Builtin::Fmin => self.b.bin(Opcode::Min, vals[0], vals[1]),
            Builtin::Max | Builtin::Fmax => self.b.bin(Opcode::Max, vals[0], vals[1]),
            Builtin::Fclipf => self.b.bin(Opcode::Clip, vals[0], vals[1]),
            Builtin::Copysignf | Builtin::Scalbnf | Builtin::FdivFast => {
                self.float_builtin(bi, vals)
            }
            _ => self.flag_builtin(bi, vals),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// The saturating and rounding builtins (`__builtin_expect` is its first argument).
    fn flag_builtin(&mut self, bi: Builtin, vals: &[Value]) -> Value {
        match bi {
            Builtin::SatAdd => self.b.bin_flags(
                Opcode::Add,
                Flags {
                    sat: true,
                    ..Default::default()
                },
                [vals[0], vals[1]],
            ),
            Builtin::MulFractRnd => self.b.bin_flags(
                Opcode::Mul,
                Flags {
                    sat: true,
                    rnd: true,
                    ..Default::default()
                },
                [vals[0], vals[1]],
            ),
            _ => vals[0],
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `__builtin_copysignf`, `__builtin_scalbnf` and `__builtin_fdiv_fast`.
    fn float_builtin(&mut self, bi: Builtin, vals: &[Value]) -> Value {
        match bi {
            Builtin::Copysignf => self.b.bin(Opcode::Copysign, vals[0], vals[1]),
            Builtin::Scalbnf => self.b.bin(Opcode::Scalb, vals[0], vals[1]),
            _ => self.b.bin_flags(
                Opcode::Div,
                Flags {
                    fast: true,
                    ..Default::default()
                },
                [vals[0], vals[1]],
            ),
        }
    }

    // TRLC-LINKS: REQ-TC-051
    /// `__builtin_unreachable`, `idle`, `nop` and the system register builtins.
    fn system_builtin(&mut self, bi: Builtin, vals: &[Value]) -> Option<Value> {
        match bi {
            Builtin::Unreachable => {
                self.b.term(sir::Term::Unreachable);
                None
            }
            Builtin::Idle | Builtin::Nop => {
                let n = if bi == Builtin::Idle { "idle" } else { "nop" };
                self.b.intrin(n, None, &[]);
                None
            }
            Builtin::SysregRead => self.b.intrin("sysreg.read", Some(Type::U32), vals),
            _ => {
                self.b.intrin(sysreg_intrinsic(bi), None, vals);
                None
            }
        }
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-053
    /// (index + incr) wrapped into [0, len) per PGR 6-22 with base 0.
    fn circ_index(&mut self, vals: &[Value]) -> Value {
        let (i, inc, len) = (vals[0], vals[1], vals[2]);
        let len = self.b.conv(len, Type::I32);
        let n = self.b.bin(Opcode::Add, i, inc);
        let ge = self.b.cmp(Cond::Ge, n, len);
        let sub = self.b.bin(Opcode::Sub, n, len);
        let n1 = self.b.select(ge, sub, n);
        let z = self.i32c(0);
        let lt = self.b.cmp(Cond::Lt, n1, z);
        let add = self.b.bin(Opcode::Add, n1, len);
        self.b.select(lt, add, n1)
    }

    // TRLC-LINKS: REQ-TC-051, REQ-TC-053
    /// `circptr(p, incr, base, len)`: `p` advanced by `incr` elements in the circular
    /// buffer at `base` of `len` elements.
    fn circ_ptr(&mut self, e: &Expr, vals: &[Value]) -> Value {
        let pt = self.cx.scalar(&e.ty).unwrap();
        let p = self.coerce(vals[0], pt);
        let base = self.coerce(vals[2], pt);
        let elem = self.cx.size(e.ty.pointee().unwrap()).max(1) as i64;
        let inc = self.b.conv(vals[1], Type::I32);
        let len = self.b.conv(vals[3], Type::I32);
        let ct = match pt {
            Type::Ptr(s) => Type::Circ(s),
            _ => unreachable!(),
        };
        // Length and increment are in elements in the builtin, words in the IR.
        let (inc, len) = if elem == 1 {
            (inc, len)
        } else {
            let k = self.i32c(elem);
            (
                self.b.bin(Opcode::Mul, inc, k),
                self.b.bin(Opcode::Mul, len, k),
            )
        };
        let c = self.op(Opcode::CircNew, ct, &[base, len, p]);
        let c = self.op(Opcode::CircAdd, ct, &[c, inc]);
        self.op(Opcode::CircPtr, pt, &[c])
    }

    // TRLC-LINKS: REQ-TC-051
    /// `va_start`, `va_end`, `va_copy` and `va_arg` (whose first argument is a `va_list`
    /// object).
    fn va_builtin(&mut self, e: &Expr, bi: Builtin, (args, tyarg): BuiltinArgs) -> R<RVal> {
        match bi {
            Builtin::VaStart => {
                let lv = self.lvalue(&args[0])?;
                let a = self
                    .va_area
                    .ok_or_else(|| self.err(e, "va_start outside a variadic function"))?;
                self.b.store(lv.addr, a);
            }
            Builtin::VaEnd => {
                self.lvalue(&args[0])?;
            }
            Builtin::VaCopy => {
                let d = self.lvalue(&args[0])?;
                let s = self.scalar(&args[1])?;
                self.b.store(d.addr, s);
            }
            _ => return self.va_arg(e, &args[0], tyarg),
        }
        Ok(RVal::Void)
    }

    // TRLC-LINKS: REQ-TC-051
    fn va_arg(&mut self, e: &Expr, ap_obj: &Expr, tyarg: Option<&CType>) -> R<RVal> {
        let lv = self.lvalue(ap_obj)?;
        let ap = self.b.load(Type::Ptr(Space::Dm), lv.addr);
        let t = tyarg.ok_or_else(|| self.err(e, "va_arg without a type"))?;
        self.cx.note_float_abi(t);
        // A structure or union argument is the address of the caller's copy, one word
        // (docs/abi.md), variadic or not.
        let n = match self.cx.scalar(t) {
            Some(_) => self.cx.size(t).max(1),
            None => 1,
        };
        let k = self.i32c(n as i64);
        let next = self.b.ptradd(ap, k);
        self.b.store(lv.addr, next);
        Ok(match self.cx.scalar(t) {
            Some(stt) => {
                let p = self.retype_ptr(ap, Some(Type::Ptr(Space::Dm)));
                RVal::Scalar(self.b.load(stt, p))
            }
            None => RVal::Agg(Agg::plain(self.b.load(Type::Ptr(Space::Dm), ap))),
        })
    }
}
