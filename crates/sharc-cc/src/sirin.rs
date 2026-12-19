// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `.sir` inputs get what the command line gives C inputs.
//!
//! A `.sir` file written by a front end other than cfront (tools/faust-sir) states its program
//! in C terms: floats are C `float`, and calls of C library functions (`@_fminf`, `@_floorf`)
//! mean what `<math.h>` makes them mean. sharc-cc compiles it as it would compile the same
//! program written in C:
//!
//! - the code-generation options (`-Os`, `-fno-unroll-loops`, ..., `-fcircbuf`) are added to
//!   every function's attributes, as cfront sets them on C functions;
//! - `-ffast-math` marks `f32` division, addition and subtraction `.fast`, as cfront does
//!   (`cfront::lower`, `arith_flags`);
//! - each call of a C library function goes through a wrapper compiled by cfront from
//!   `<math.h>` with the same options, so a function the headers define inline or
//!   as a builtin (`fminf`, `fmaxf`, `floorf`, `fabsf`, `sqrtf`) has exactly its C meaning, and
//!   one they only declare stays a library call. The optimiser inlines the wrappers.
//!
//! So a Faust program compiled to sir gives the same results as its C output (docs/faust.md).

use crate::driver::Opts;
use sir::{Extern, Flags, FuncAttrs, Function, Imm, InitWord, Inst, Module, Opcode, Type};
use std::collections::{BTreeMap, BTreeSet};

/// C library functions a `.sir` input may call by their C names.
const LIBC: &[&str] = &[
    "fabsf",
    "fminf",
    "fmaxf",
    "floorf",
    "ceilf",
    "truncf",
    "roundf",
    "rintf",
    "nearbyintf",
    "sqrtf",
    "fmodf",
    "remainderf",
    "copysignf",
    "expf",
    "exp2f",
    "exp10f",
    "expm1f",
    "logf",
    "log2f",
    "log10f",
    "log1pf",
    "powf",
    "sinf",
    "cosf",
    "tanf",
    "asinf",
    "acosf",
    "atanf",
    "atan2f",
    "sinhf",
    "coshf",
    "tanhf",
    "asinhf",
    "acoshf",
    "atanhf",
    "hypotf",
    "cbrtf",
    "fdimf",
    "ldexpf",
    "scalbnf",
    "lrintf",
    "lroundf",
];

// TRLC-LINKS: REQ-TC-151
/// The C spelling of a scalar sir type, if it has one.
fn c_type(t: Type) -> Option<&'static str> {
    Some(match t {
        Type::I32 => "int",
        Type::U32 => "unsigned",
        Type::F32 => "float",
        Type::F64 => "double",
        Type::I64 => "long long",
        _ => return None,
    })
}

// TRLC-LINKS: REQ-TC-151
/// Applies the driver's options to a `.sir` module before it is optimised (module docs).
pub fn apply(m: &mut Module, o: &Opts) -> Result<(), String> {
    for f in &mut m.funcs {
        set_attrs(&mut f.attrs, o);
    }
    if o.fast_math {
        m.funcs.iter_mut().for_each(mark_fast);
    }
    libc_wrappers(m, o)
}

// TRLC-LINKS: REQ-TC-151
/// The code-generation options of the command line, as cfront sets them on C functions.
fn set_attrs(a: &mut FuncAttrs, o: &Opts) {
    a.opt_size |= o.opt_size;
    a.no_unroll |= o.no_unroll;
    a.no_version |= o.no_version;
    a.no_inline |= o.no_inline;
    a.no_simd |= o.no_simd;
    a.no_pipeline |= o.no_pipeline;
    a.wcet_safe |= o.wcet_safe;
    a.circbuf |= o.circbuf && !a.opt_size;
    a.split_streams |= o.split_streams && !a.opt_size;
    a.pair_streams |= o.pair_streams && !a.opt_size;
}

// TRLC-LINKS: REQ-TC-151
/// `-ffast-math`: `f32` division, addition and subtraction become `.fast`, as in cfront.
fn mark_fast(f: &mut Function) {
    let insts = f.blocks.iter_mut().flat_map(|b| &mut b.insts);
    for i in insts.filter(|i| fast_op(i)) {
        i.flags = Flags {
            fast: true,
            ..i.flags
        };
    }
}

// TRLC-LINKS: REQ-TC-151
/// Whether `-ffast-math` relaxes `i`.
fn fast_op(i: &Inst) -> bool {
    matches!(i.op, Opcode::Div | Opcode::Add | Opcode::Sub) && i.ty == Some(Type::F32)
}

/// A C library function a `.sir` module calls, and the C wrapper that gives it its C meaning.
struct Wrapper {
    /// The symbol the module calls (`_fminf`).
    name: String,
    /// The wrapper's symbol (`___sir_c_fminf`).
    wrapper: String,
    /// The wrapper's C definition.
    c: String,
}

// TRLC-LINKS: REQ-TC-151
/// Routes calls of C library functions through wrappers compiled from the C headers.
fn libc_wrappers(m: &mut Module, o: &Opts) -> Result<(), String> {
    let wraps: Vec<Wrapper> = m.externs.iter().filter_map(|e| wrapper(m, e)).collect();
    if wraps.is_empty() {
        return Ok(());
    }
    let src: String = std::iter::once("#include <math.h>\n".to_string())
        .chain(wraps.iter().map(|x| x.c.clone()))
        .collect();
    let w = crate::c_lower(&src, "<sir libc wrappers>", o)?;
    let renamed: BTreeMap<String, String> =
        wraps.into_iter().map(|x| (x.name, x.wrapper)).collect();
    check_clash(m, &w, &renamed)?;
    rename_calls(m, &renamed);
    merge(m, w);
    sir::verify_module(m).map_err(|e| format!("C library wrappers: {}", e))
}

// TRLC-LINKS: REQ-TC-151
/// The wrapper for extern `e`, if it is a C library function with C scalar types that the
/// module does not already wrap.
fn wrapper(m: &Module, e: &Extern) -> Option<Wrapper> {
    let Extern::Func(name, sig) = e else {
        return None;
    };
    let c = name.strip_prefix('_').filter(|c| LIBC.contains(c))?;
    let ret = sig.ret.and_then(c_type)?;
    let params: Vec<&str> = sig
        .params
        .iter()
        .map(|t| c_type(*t))
        .collect::<Option<_>>()?;
    let wrapper = format!("___sir_c_{}", c);
    if sig.variadic || m.func(&wrapper).is_some() {
        return None;
    }
    let decl: Vec<String> = params
        .iter()
        .enumerate()
        .map(|(k, t)| format!("{} a{}", t, k))
        .collect();
    let args: Vec<String> = (0..params.len()).map(|k| format!("a{}", k)).collect();
    let c = format!(
        "{} __sir_c_{}({}) {{ return {}({}); }}\n",
        ret,
        c,
        decl.join(", "),
        c,
        args.join(", ")
    );
    Some(Wrapper {
        name: name.clone(),
        wrapper,
        c,
    })
}

// TRLC-LINKS: REQ-TC-151
/// The symbols `m` calls directly.
fn calls(m: &Module) -> impl Iterator<Item = &String> {
    m.funcs
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .filter_map(|i| match (i.op, &i.imm) {
            (Opcode::Call, Imm::Sym(s, _)) => Some(s),
            _ => None,
        })
}

// TRLC-LINKS: REQ-TC-151
/// Err if the wrappers' module `w` defines a function the module calls by itself.
fn check_clash(m: &Module, w: &Module, renamed: &BTreeMap<String, String>) -> Result<(), String> {
    let clash = calls(m).find(|s| w.func(s).is_some() && !renamed.values().any(|r| r == *s));
    match clash {
        Some(s) => Err(format!(
            "the C library wrappers define @{}, which the module also uses",
            s
        )),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-151
/// Calls of the wrapped functions call their wrappers.
fn rename_calls(m: &mut Module, renamed: &BTreeMap<String, String>) {
    let insts = m
        .funcs
        .iter_mut()
        .flat_map(|f| &mut f.blocks)
        .flat_map(|b| &mut b.insts);
    for i in insts {
        let new = match (i.op, &i.imm) {
            (Opcode::Call, Imm::Sym(s, _)) => renamed.get(s).cloned(),
            _ => None,
        };
        if let (Some(r), Imm::Sym(s, _)) = (new, &mut i.imm) {
            *s = r;
        }
    }
}

// TRLC-LINKS: REQ-TC-151
/// Adds the wrappers and what they need; externs the module no longer refers to go.
fn merge(m: &mut Module, w: Module) {
    let funcs: Vec<Function> = w
        .funcs
        .into_iter()
        .filter(|f| m.func(&f.name).is_none())
        .map(|mut f| {
            f.attrs.export = false;
            f
        })
        .collect();
    m.funcs.extend(funcs);
    let globals: Vec<_> = w
        .globals
        .into_iter()
        .filter(|g| m.global(&g.name).is_none())
        .collect();
    m.globals.extend(globals);
    let mut externs = std::mem::take(&mut m.externs);
    externs.extend(w.externs);
    let mut seen = BTreeSet::new();
    for e in externs {
        let n = match &e {
            Extern::Func(n, _) | Extern::Data(n, _) => n.clone(),
        };
        if needs_extern(m, &n) && seen.insert(n) {
            m.externs.push(e);
        }
    }
}

// TRLC-LINKS: REQ-TC-151
/// Whether `n` is referred to in `m` and not defined there.
fn needs_extern(m: &Module, n: &str) -> bool {
    let defined = m.func(n).is_some() || m.global(n).is_some();
    let in_code = m
        .funcs
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.insts)
        .any(|i| matches!(&i.imm, Imm::Sym(s, _) if s == n));
    let in_data = m
        .globals
        .iter()
        .flat_map(|g| g.init.iter().flatten())
        .any(|x| matches!(x, InitWord::Addr(s, _) if s == n));
    !defined && (in_code || in_data)
}
