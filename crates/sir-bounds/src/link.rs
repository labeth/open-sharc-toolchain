// ENGMODEL-OWNER-UNIT: FU-TC-SIR-BOUNDS
//! Whole-program `sir`: compiles every C source of a program with the flags of its build and
//! merges the modules into one, renaming each file's local (non-exported) symbols to
//! `name@file` so that `static` objects of different files stay distinct.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use sir::{Extern, Imm, InitWord, Module};

/// One translation unit of the program.
#[derive(Clone, Debug)]
pub struct Source {
    pub path: String,
    /// sharc-cc options (`-I`, `-D`, `-O2`, `-Os`, ...).
    pub flags: Vec<String>,
}

// ENGMODEL-LINKS: IF-TC-CC-DRIVER, FLOW-TC-BOUNDS, DO-TC-C-SOURCE, DO-TC-SIR-MODULE
// TRLC-LINKS: REQ-TC-120
/// Compiles one source to optimised `sir` with statement markers (`intrin "loc:..."`).
pub fn compile(src: &Source) -> Result<Module, String> {
    let mut args = src.flags.clone();
    args.push(src.path.clone());
    let mut o = sharc_cc::driver::parse_args(&args)?;
    o.debug = true;
    o.array_marks = true;
    let text = std::fs::read_to_string(&src.path).map_err(|e| format!("{}: {}", src.path, e))?;
    if src.path.ends_with(".sir") {
        sharc_cc::driver::to_sir(&text, &src.path, &o)
    } else {
        sharc_cc::c_to_sir(&text, &src.path, &o)
    }
}

// TRLC-LINKS: REQ-TC-120
fn short(path: &str) -> String {
    Path::new(path)
        .file_stem()
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| path.to_string())
}

// TRLC-LINKS: REQ-TC-120
/// The stem of a file, numbered when an earlier file had the same stem.
fn unique_stem(path: &str, stems: &mut BTreeMap<String, u32>) -> String {
    let stem = short(path);
    let k = stems.entry(stem.clone()).or_insert(0);
    *k += 1;
    if *k > 1 {
        format!("{}{}", stem, k)
    } else {
        stem
    }
}

// TRLC-LINKS: REQ-TC-120
/// The names of a module's local (not exported) globals and functions.
fn local_names(m: &Module) -> BTreeSet<String> {
    let globals = m
        .globals
        .iter()
        .filter(|g| !g.export)
        .map(|g| g.name.clone());
    let funcs = m
        .funcs
        .iter()
        .filter(|f| !f.attrs.export)
        .map(|f| f.name.clone());
    globals.chain(funcs).collect()
}

// TRLC-LINKS: REQ-TC-120
/// Renames the addresses in a global's initial words.
fn rename_init(g: &mut sir::Global, ren: &dyn Fn(&str) -> String) {
    for w in g.init.iter_mut().flatten() {
        if let InitWord::Addr(s, _) = w {
            *s = ren(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// Renames the symbols a function's instructions refer to.
fn rename_refs(f: &mut sir::Function, ren: &dyn Fn(&str) -> String) {
    for i in f.blocks.iter_mut().flat_map(|b| b.insts.iter_mut()) {
        if let Imm::Sym(s, _) = &mut i.imm {
            *s = ren(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-120
/// Renames a module's local symbols `name@stem` (definitions and references).
fn rename_locals(m: &mut Module, stem: &str) {
    let local = local_names(m);
    let ren = |n: &str| -> String {
        if local.contains(n) {
            format!("{}@{}", n, stem)
        } else {
            n.to_string()
        }
    };
    for g in &mut m.globals {
        g.name = ren(&g.name);
        rename_init(g, &ren);
    }
    for f in &mut m.funcs {
        f.name = ren(&f.name);
        rename_refs(f, &ren);
    }
}

// TRLC-LINKS: REQ-TC-120
/// Records a module's exported symbols; an error when one is already defined.
fn claim_exports(
    m: &Module,
    path: &str,
    exported: &mut BTreeMap<String, String>,
) -> Result<(), String> {
    let globals = m.globals.iter().filter(|g| g.export).map(|g| &g.name);
    let funcs = m.funcs.iter().filter(|f| f.attrs.export).map(|f| &f.name);
    for n in globals.chain(funcs) {
        if let Some(p) = exported.insert(n.clone(), path.to_string()) {
            return Err(format!("{} defined in {} and {}", n, p, path));
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-120
fn extern_name(e: &Extern) -> String {
    match e {
        Extern::Func(n, _) | Extern::Data(n, _) => n.clone(),
    }
}

// TRLC-LINKS: REQ-TC-120
/// Merges modules. Exported symbols must be unique; local ones are renamed `name@file`
/// (with a counter when two files share a stem).
pub fn merge(mods: Vec<(String, Module)>) -> Result<Module, String> {
    let mut out = Module::default();
    let mut exported: BTreeMap<String, String> = BTreeMap::new();
    let mut stems: BTreeMap<String, u32> = BTreeMap::new();
    let mut externs: BTreeMap<String, Extern> = BTreeMap::new();
    for (path, mut m) in mods {
        let stem = unique_stem(&path, &mut stems);
        rename_locals(&mut m, &stem);
        claim_exports(&m, &path, &mut exported)?;
        for e in m.externs.drain(..) {
            externs.entry(extern_name(&e)).or_insert(e);
        }
        out.globals.append(&mut m.globals);
        out.funcs.append(&mut m.funcs);
        out.asm.append(&mut m.asm);
    }
    add_externs(&mut out, externs);
    Ok(out)
}

// TRLC-LINKS: REQ-TC-120
/// The external symbols no merged module defines.
fn add_externs(out: &mut Module, externs: BTreeMap<String, Extern>) {
    for (n, e) in externs {
        if out.func(&n).is_none() && out.global(&n).is_none() {
            out.externs.push(e);
        }
    }
}

// TRLC-LINKS: REQ-TC-121
/// The symbols a function's instructions refer to.
fn sym_refs(f: &sir::Function) -> Vec<String> {
    let insts = f.blocks.iter().flat_map(|b| b.insts.iter());
    insts
        .filter_map(|i| match &i.imm {
            Imm::Sym(s, _) => Some(s.clone()),
            _ => None,
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-121
/// The functions and objects `want` reach (themselves included).
fn reachable(m: &Module, want: &BTreeSet<String>) -> BTreeSet<String> {
    let mut keep: BTreeSet<String> = want.clone();
    let mut work: Vec<String> = want.iter().cloned().collect();
    while let Some(n) = work.pop() {
        let Some(f) = m.func(&n) else { continue };
        push_new(&mut keep, &mut work, sym_refs(f));
    }
    keep
}

// TRLC-LINKS: REQ-TC-121
/// Queues the symbols not seen before.
fn push_new(keep: &mut BTreeSet<String>, work: &mut Vec<String>, refs: Vec<String>) {
    for s in refs {
        if keep.insert(s.clone()) {
            work.push(s);
        }
    }
}

// TRLC-LINKS: REQ-TC-121
/// The reference functions `names` of a module (and the functions and objects they reach),
/// exported under their names; everything else is dropped.
pub fn extract_refs(mut m: Module, names: &[String]) -> Result<Module, String> {
    let want: BTreeSet<String> = names.iter().map(|n| format!("_{}", n)).collect();
    if let Some(n) = want.iter().find(|n| m.func(n).is_none()) {
        return Err(format!("reference {} not defined", n));
    }
    let keep = reachable(&m, &want);
    m.funcs.retain(|f| keep.contains(&f.name));
    for f in &mut m.funcs {
        f.attrs.export = want.contains(&f.name);
    }
    // objects the references use: private copies (the image's own are separate symbols)
    m.globals.retain(|g| keep.contains(&g.name));
    for g in &mut m.globals {
        g.export = false;
    }
    m.asm.clear();
    Ok(m)
}

// TRLC-LINKS: REQ-TC-120
/// The `file:line` of each instruction: the last statement marker before it in its block
/// (or in the nearest block that dominates it in layout order).
pub fn loc_of(f: &sir::Function, block: usize, inst: usize) -> Option<String> {
    let scan = |b: &sir::BlockData, upto: usize| -> Option<String> {
        b.insts[..upto].iter().rev().find_map(|i| match &i.imm {
            Imm::Name(n) if n.starts_with("loc:") => {
                let mut it = n[4..].splitn(3, ':');
                let line = it.next()?;
                let _col = it.next()?;
                let file = it.next().unwrap_or("");
                Some(format!("{}:{}", short_path(file), line))
            }
            _ => None,
        })
    };
    if let Some(l) = scan(&f.blocks[block], inst) {
        return Some(l);
    }
    // nearest earlier block with a marker (usually the loop header or the block before)
    (0..block)
        .rev()
        .find_map(|b| scan(&f.blocks[b], f.blocks[b].insts.len()))
}

// TRLC-LINKS: REQ-TC-120
fn short_path(p: &str) -> String {
    // keep the last two components (dir/file.c)
    let parts: Vec<&str> = p.rsplitn(3, '/').collect();
    match parts.len() {
        0 => p.to_string(),
        1 => parts[0].to_string(),
        _ => format!("{}/{}", parts[1], parts[0]),
    }
}

// TRLC-LINKS: REQ-TC-120
/// The C name of a symbol (`_foo@file` -> `foo`, a static's `_buf.253@file` -> `buf`).
pub fn c_name(s: &str) -> String {
    let s = s.split('@').next().unwrap_or(s);
    let s = s.strip_prefix('_').unwrap_or(s);
    match s.rsplit_once('.') {
        Some((a, n)) if !a.is_empty() && !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => {
            a.to_string()
        }
        _ => s.to_string(),
    }
}
