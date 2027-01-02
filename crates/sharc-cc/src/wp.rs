// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Whole-program compilation (`--whole-program`, `--units FILE`): several C files compiled in
//! one run, so that small functions of one file can be inlined into the others.
//!
//! ```text
//! sharc-cc -S --whole-program [options] a.c b.c ...     a.s, b.s (or -c: objects; neither: link)
//! sharc-cc -S --units units.txt [options]               one unit per line:
//!                                                       [unit options] input.c [-o output.s]
//! ```
//!
//! Every file (a *unit*) keeps its own options, symbols, sections and output file, so a
//! build that renames sections per file or moves functions by name works unchanged:
//!
//! 1. every unit is lowered to `sir` (cfront), not yet optimised;
//! 2. each unit is optimised with copies of the small exported functions of the other units
//!    that it calls, directly or through such a copy, added to its module. `inline_calls`
//!    inlines them like functions of the same file (and the translation validation of
//!    `inline_calls` checks them the same way: calls to functions defined in the module are
//!    expanded). The copies are removed again after the `sir` passes, before the module-level
//!    hooks run; the unit keeps its own externs, plus the ones the inlined code needs;
//! 3. each unit goes through the backend as in a per-file build, except that the functions
//!    of all units are compiled callees first and each caller knows which caller-saved
//!    registers its callees write (crate::ipra; `-fno-ipa-ra` turns this off).
//!
//! A function is copied only when inlining it is what inlining at link time would be: it is
//! exported, not variadic, not an interrupt handler and not `noinline`; it has at most
//! [`sir::opt::INLINE_MAX`] instructions (`-fwhole-program-inline=N`: N) after the clean-ups
//! that run before inlining; it
//! refers to no symbol local to its own file; no other unit exports the same name; and the
//! importing unit neither defines that name nor declares it with another signature. Inlining
//! keeps every operation as it is (float results do not change), so a whole-program build
//! computes what the per-file build computes.

use crate::driver::{self, Opts};
use crate::hooks;
use sir::{Cond, Extern, Function, Imm, InitWord, Inst, Module, Opcode, Type, Value};
use std::collections::{BTreeMap, BTreeSet};

/// One file of a whole-program build.
#[derive(Clone, Debug)]
pub struct Unit {
    pub input: String,
    /// `-o` of the unit; `None`: the input's name with the output's extension.
    pub output: Option<String>,
    pub opts: Opts,
}

// TRLC-LINKS: REQ-TC-457
/// Symbols a function refers to (call targets and addresses).
pub fn refs(f: &Function) -> BTreeSet<String> {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| match &i.imm {
            Imm::Sym(s, _) => Some(s.clone()),
            _ => None,
        })
        .collect()
}

/// Symbols a module refers to (functions and global initializers).
// TRLC-LINKS: REQ-TC-226
fn module_refs(m: &Module) -> BTreeSet<String> {
    let mut s: BTreeSet<String> = m.funcs.iter().flat_map(refs).collect();
    let addrs = m
        .globals
        .iter()
        .flat_map(|g| g.init.iter().flatten())
        .filter_map(|w| match w {
            InitWord::Addr(n, _) => Some(n.clone()),
            _ => None,
        });
    s.extend(addrs);
    s
}

// TRLC-LINKS: REQ-TC-457
fn size(f: &Function) -> usize {
    f.blocks.iter().map(|b| b.insts.len()).sum()
}

// TRLC-LINKS: REQ-TC-457
/// Apply the clean-ups before measuring candidates for cross-unit inlining.
fn clean(g: &mut Function) {
    if g.attrs.no_opt {
        return;
    }
    sir::opt::remove_unreachable(g);
    sir::opt::fold_constants(g);
    sir::opt::simplify(g);
    sir::opt::mem2reg(g);
    sir::opt::dce(g);
}

// TRLC-LINKS: REQ-TC-457
fn defines(m: &Module, n: &str) -> bool {
    m.func(n).is_some() || m.global(n).is_some()
}

// TRLC-LINKS: REQ-TC-457
/// How a module would declare symbol `n`: from its definition or its own extern.
fn decl_of(m: &Module, n: &str) -> Option<Extern> {
    if let Some(f) = m.func(n) {
        return Some(Extern::Func(n.to_string(), f.sig.clone()));
    }
    if let Some(g) = m.global(n) {
        return Some(Extern::Data(n.to_string(), g.space));
    }
    m.externs
        .iter()
        .find(|e| matches!(e, Extern::Func(x, _) | Extern::Data(x, _) if x == n))
        .cloned()
}

// TRLC-LINKS: REQ-TC-457
fn extern_name(e: &Extern) -> &str {
    match e {
        Extern::Func(n, _) | Extern::Data(n, _) => n,
    }
}

/// A function other units may copy: its unit, the function as lowered, and its size after
/// the clean-ups.
struct Provider {
    unit: usize,
    func: Function,
    size: usize,
}

/// How many units export each name (functions and globals).
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn export_counts(lowered: &[Module]) -> BTreeMap<&str, usize> {
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    let names = lowered.iter().flat_map(|m| {
        let funcs = m.funcs.iter().filter(|f| f.attrs.export);
        let globals = m.globals.iter().filter(|g| g.export);
        funcs
            .map(|f| f.name.as_str())
            .chain(globals.map(|g| g.name.as_str()))
    });
    for n in names {
        *count.entry(n).or_default() += 1;
    }
    count
}

/// The names a module defines without exporting them.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn local_names(m: &Module) -> BTreeSet<&str> {
    let funcs = m.funcs.iter().filter(|f| !f.attrs.export);
    let globals = m.globals.iter().filter(|g| !g.export);
    funcs
        .map(|f| f.name.as_str())
        .chain(globals.map(|g| g.name.as_str()))
        .collect()
}

/// Exported and neither variadic, an interrupt handler nor `noinline`.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn inlinable_attrs(f: &Function) -> bool {
    let a = &f.attrs;
    let blocked = [
        f.sig.variadic,
        a.interrupt,
        a.fast_interrupt,
        a.noinline,
        a.no_opt,
    ];
    a.export && !blocked.contains(&true)
}

/// Whether a function calls `va.start`.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn uses_va_start(f: &Function) -> bool {
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .any(|i| matches!(&i.imm, Imm::Name(n) if n == "va.start"))
}

/// One lowered unit as the providers see it: the module, its local names and the export
/// counts of all units.
struct ProviderScope<'a> {
    m: &'a Module,
    local: BTreeSet<&'a str>,
    count: &'a BTreeMap<&'a str, usize>,
}

impl ProviderScope<'_> {
    /// A symbol `r` that `f` refers to means the same in any unit: not local, declared (or
    /// `f` itself) and exported by at most one unit.
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn ref_ok(&self, f: &Function, r: &str) -> bool {
        let declared = r == f.name || decl_of(self.m, r).is_some();
        !self.local.contains(r) && declared && self.count.get(r).copied().unwrap_or(0) <= 1
    }

    /// Other units may copy `f` (before the size limit).
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn copyable(&self, f: &Function) -> bool {
        if !inlinable_attrs(f) || self.count[f.name.as_str()] != 1 {
            return false;
        }
        !uses_va_start(f) && refs(f).iter().all(|r| self.ref_ok(f, r))
    }
}

/// The provider entry of function `f` of unit `unit` when its cleaned size is at most `max`.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn provider(unit: usize, f: &Function, max: usize) -> Option<(String, Provider)> {
    let mut g = f.clone();
    clean(&mut g);
    let size = size(&g);
    let p = Provider {
        unit,
        func: f.clone(),
        size,
    };
    (size <= max).then(|| (f.name.clone(), p))
}

/// The exported functions of every unit that other units may copy (at most `max`
/// instructions), by name.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn providers(lowered: &[Module], max: usize) -> BTreeMap<String, Provider> {
    let count = export_counts(lowered);
    let mut out = BTreeMap::new();
    for (j, m) in lowered.iter().enumerate() {
        let sc = ProviderScope {
            m,
            local: local_names(m),
            count: &count,
        };
        let expanded = sc.without_helpers(max);
        let funcs = m.funcs.iter().chain(&expanded);
        let copies = funcs.filter(|f| sc.copyable(f));
        out.extend(copies.filter_map(|f| provider(j, f, max)));
    }
    out
}

impl ProviderScope<'_> {
    /// Whether `f` is exported and could be copied but for the private functions it calls.
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn held_by_helpers(&self, f: &Function) -> bool {
        let helper = |r: &String| self.local.contains(r.as_str()) && self.m.func(r).is_some();
        let held = f.attrs.export && !self.copyable(f);
        held && inlinable_attrs(f) && refs(f).iter().any(helper)
    }

    /// The functions of the unit that only private helpers keep from being copied, with these
    /// inlined. A private helper can disappear before import. Recheck every
    /// reference afterwards: private data and residual calls must stay
    /// in the defining unit. Never change that unit's own code.
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn without_helpers(&self, max: usize) -> Vec<Function> {
        let funcs = self.m.funcs.iter();
        let funcs = funcs.filter(|f| !f.attrs.export || self.held_by_helpers(f));
        let mut candidates = Module {
            funcs: funcs.cloned().collect(),
            ..Module::default()
        };
        if !candidates.funcs.iter().any(|f| f.attrs.export) {
            return Vec::new();
        }
        candidates.funcs.iter_mut().for_each(clean);
        sir::opt::inline_calls(&mut candidates, max);
        candidates.funcs
    }
}

/// Whether `f` refers to a symbol local to module `m` (it would mean something else there).
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn refers_to_local(m: &Module, f: &Function) -> bool {
    refs(f).iter().any(|r| {
        m.func(r).is_some_and(|g| !g.attrs.export) || m.global(r).is_some_and(|g| !g.export)
    })
}

/// Module `m`'s own declaration of `n` (if any) agrees with the definition `f`.
// TRLC-LINKS: REQ-TC-205, REQ-TC-457
fn decl_agrees(m: &Module, n: &str, f: &Function) -> bool {
    match m.externs.iter().find(|e| extern_name(e) == n) {
        Some(Extern::Func(_, s)) => *s == f.sig,
        Some(Extern::Data(..)) => false,
        None => true,
    }
}

/// Adds `d` to `list` unless a declaration of its name is there.
// TRLC-LINKS: REQ-TC-226, REQ-TC-457
fn declare(list: &mut Vec<Extern>, d: Extern) {
    if !list.iter().any(|e| extern_name(e) == extern_name(&d)) {
        list.push(d);
    }
}

/// What one unit may import: its index, all lowered units, the providers and its size limit.
struct ImportScope<'a> {
    unit: usize,
    lowered: &'a [Module],
    prov: &'a BTreeMap<String, Provider>,
    max: usize,
}

/// The copies added to a unit: their names, the externs to keep after they are removed again
/// (the module's own, then the ones the copies need) and the number of the module's own.
struct Imported {
    names: BTreeSet<String>,
    keep: Vec<Extern>,
    orig_len: usize,
}

impl<'a> ImportScope<'a> {
    /// The provider of `n` when module `m` can use a copy of it.
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn importable(&self, m: &Module, n: &str) -> Option<&'a Function> {
        let p = self.prov.get(n)?;
        if p.unit == self.unit || p.size > self.max {
            return None;
        }
        let f = &p.func;
        // What the copy refers to must mean the same here: not a local symbol of this unit;
        // and the importing unit's own declaration must agree with the definition.
        if refers_to_local(m, f) || !decl_agrees(m, n, f) {
            return None;
        }
        Some(f)
    }

    /// The copies module `m` uses, directly or through another copy, by name.
    // TRLC-LINKS: REQ-TC-205, REQ-TC-457
    fn choose(&self, m: &Module) -> BTreeMap<String, Function> {
        let mut chosen: BTreeMap<String, Function> = BTreeMap::new();
        let mut work: Vec<String> = module_refs(m).into_iter().collect();
        while let Some(n) = work.pop() {
            if chosen.contains_key(&n) || defines(m, &n) {
                continue;
            }
            if let Some(f) = self.importable(m, &n) {
                work.extend(refs(f));
                chosen.insert(n, f.clone());
            }
        }
        chosen
    }

    /// Declarations for what the copies refer to, as their own unit declares it.
    // TRLC-LINKS: REQ-TC-226, REQ-TC-457
    fn copy_decls(
        &self,
        m: &Module,
        chosen: &BTreeMap<String, Function>,
    ) -> BTreeMap<String, Extern> {
        let mut decls: BTreeMap<String, Extern> = BTreeMap::new();
        for f in chosen.values() {
            let home = &self.lowered[self.prov[&f.name].unit];
            let outside = refs(f)
                .into_iter()
                .filter(|r| !chosen.contains_key(r) && !defines(m, r));
            for (r, d) in outside.filter_map(|r| decl_of(home, &r).map(|d| (r, d))) {
                decls.entry(r).or_insert(d);
            }
        }
        decls
    }
}

/// Adds to a unit's module the copies it can use (see [`Imported`]).
// TRLC-LINKS: REQ-TC-205, REQ-TC-226, REQ-TC-457
fn add_imports(m: &mut Module, cx: &ImportScope) -> Imported {
    let orig = m.externs.clone();
    let orig_len = orig.len();
    let chosen = cx.choose(m);
    if chosen.is_empty() {
        return Imported {
            names: BTreeSet::new(),
            keep: orig,
            orig_len,
        };
    }
    let decls = cx.copy_decls(m, &chosen);
    m.externs.retain(|e| !chosen.contains_key(extern_name(e)));
    for d in decls.values() {
        declare(&mut m.externs, d.clone());
    }
    let names: BTreeSet<String> = chosen.keys().cloned().collect();
    let mut keep = orig;
    for d in decls.into_values() {
        declare(&mut keep, d);
    }
    // Functions the copies call that a copy defines now need a declaration once the copy
    // is removed (only if a call to them remains; see `drop_imports`).
    for f in chosen.values() {
        declare(&mut keep, Extern::Func(f.name.clone(), f.sig.clone()));
    }
    m.funcs.extend(chosen.into_values());
    Imported {
        names,
        keep,
        orig_len,
    }
}

/// Removes the copies again and restores the unit's externs: its own (in their order) and
/// those that code from the copies still needs.
// TRLC-LINKS: REQ-TC-226, REQ-TC-457
fn drop_imports(m: &mut Module, imp: Imported) {
    if imp.names.is_empty() {
        return;
    }
    m.funcs.retain(|f| !imp.names.contains(&f.name));
    let used = module_refs(m);
    m.externs = imp
        .keep
        .into_iter()
        .enumerate()
        .filter(|(k, e)| *k < imp.orig_len || used.contains(extern_name(e)))
        .map(|(_, e)| e)
        .collect();
}

// TRLC-LINKS: REQ-TC-150, REQ-TC-151
/// Lowers a unit (C or `.sir`) without optimising it.
fn lower(u: &Unit) -> Result<Module, String> {
    let src = driver::read_text(&u.input, &u.opts)?;
    if u.input.ends_with(".sir") {
        let mut m = sir::parse_module(&src).map_err(|e| format!("{}: {}", u.input, e))?;
        sir::verify_module(&m).map_err(|e| format!("{}: {}", u.input, e))?;
        if sir::facts::uses_prec(&m) {
            return Err(format!(
                "{}: `prec` is reserved and not implemented yet",
                u.input
            ));
        }
        crate::sirin::apply(&mut m, &u.opts).map_err(|e| format!("{}: {}", u.input, e))?;
        Ok(m)
    } else {
        crate::c_lower(&src, &u.input, &u.opts)
    }
}

/// What is known of the values of a function.
struct Known<'a> {
    /// The size of each object that has one.
    sizes: &'a BTreeMap<String, i64>,
    constants: BTreeMap<Value, i64>,
    /// Addresses inside an object: offset and size.
    addresses: BTreeMap<Value, (i64, i64)>,
}

impl Known<'_> {
    // TRLC-LINKS: REQ-TC-457
    /// The place in an object that the result of `i` is the address of.
    fn place(&self, i: &Inst) -> Option<(i64, i64)> {
        let (off, size) = match (&i.op, &i.imm) {
            (Opcode::Addr, Imm::Sym(name, off)) => (*off, *self.sizes.get(name)?),
            // C pointer truth tests compare the address bits as a word.
            (Opcode::Bitcast, _) if matches!(i.ty, Some(Type::U32 | Type::I32)) => {
                *self.addresses.get(&i.args[0])?
            }
            (Opcode::PtrAdd, _) => {
                let (off, size) = self.addresses.get(&i.args[0])?;
                let step = *self.constants.get(&i.args[1])?;
                (off + i64::from(step as i32), *size)
            }
            _ => return None,
        };
        (0..size).contains(&off).then_some((off, size))
    }

    // TRLC-LINKS: REQ-TC-457
    /// The result of a comparison of an object's address with zero.
    fn test(&self, i: &Inst) -> Option<bool> {
        let (Opcode::Cmp, Imm::Cond(c @ (Cond::Eq | Cond::Ne))) = (&i.op, &i.imm) else {
            return None;
        };
        let object = i.args.iter().any(|a| self.addresses.contains_key(a));
        let zero = i.args.iter().any(|a| self.constants.get(a) == Some(&0));
        (object && zero).then_some(*c == Cond::Ne)
    }

    // TRLC-LINKS: REQ-TC-457
    /// Notes the result of `i`, a constant afterwards if it tests an object's address;
    /// whether it does.
    fn step(&mut self, i: &mut Inst) -> bool {
        let Some(v) = i.result else { return false };
        if let Some(holds) = self.test(i) {
            i.imm = Imm::Int(i64::from(holds));
            i.op = Opcode::Const;
            i.args.clear();
            i.flags = Default::default();
            return true;
        }
        if let (Opcode::Const, Imm::Int(x)) = (&i.op, &i.imm) {
            self.constants.insert(v, *x);
        }
        let place = self.place(i);
        self.addresses.extend(place.map(|p| (v, p)));
        false
    }
}

// TRLC-LINKS: REQ-TC-457
/// Folds the tests of the addresses of objects with the given sizes in `f`; whether there
/// are any.
fn fold_tests(f: &mut Function, sizes: &BTreeMap<String, i64>) -> bool {
    let mut known = Known {
        sizes,
        constants: BTreeMap::new(),
        addresses: BTreeMap::new(),
    };
    let mut changed = false;
    for b in f.rpo() {
        for i in &mut f.block_mut(b).insts {
            changed |= known.step(i);
        }
    }
    changed
}

// TRLC-LINKS: REQ-TC-457
/// After inlining a C wrapper, a nullable parameter can be the address of
/// a defined object or one of its members (C11 6.3.2.3p3). Do not infer this
/// for arbitrary addresses, linker symbols or offsets outside the object.
fn fold_object_tests(m: &mut Module) {
    let sizes: BTreeMap<_, _> = m
        .globals
        .iter()
        .filter(|g| g.section.is_none() && !g.wide)
        .map(|g| (g.name.clone(), i64::from(g.words)))
        .collect();
    for f in m.funcs.iter_mut().filter(|f| !f.attrs.no_opt) {
        if fold_tests(f, &sizes) {
            sir::opt::fold_branches(f);
            sir::opt::remove_unreachable(f);
            sir::opt::remove_dead_params(f);
            sir::opt::dce(f);
        }
    }
}

/// The `sir` of every unit after whole-program optimisation (phases 1 and 2 above).
// TRLC-LINKS: REQ-TC-226, REQ-TC-457
pub fn to_sir(units: &[Unit]) -> Result<Vec<Module>, String> {
    let lowered: Vec<Module> = units.iter().map(lower).collect::<Result<_, _>>()?;
    let max = units.iter().map(inline_limit).max().unwrap_or(0);
    let mut prov = providers(&lowered, max);
    if max > sir::opt::INLINE_MAX {
        for (name, p) in expanded_providers(&lowered, max)? {
            prov.entry(name).or_insert(p);
        }
    }
    units
        .iter()
        .enumerate()
        .map(|(unit, u)| {
            let cx = ImportScope {
                unit,
                lowered: &lowered,
                prov: &prov,
                max: inline_limit(u),
            };
            unit_sir(u, &cx)
        })
        .collect()
}

/// The largest function the unit inlines.
// TRLC-LINKS: REQ-TC-457
fn inline_limit(u: &Unit) -> usize {
    u.opts.wp_inline_max.unwrap_or(sir::opt::INLINE_MAX)
}

/// The large functions that other units may copy once their calls are inlined. A wrapper may
/// become self-contained after folding in its private
/// helpers. Recheck all references before allowing the copy to escape.
// TRLC-LINKS: REQ-TC-226, REQ-TC-457
fn expanded_providers(
    lowered: &[Module],
    max: usize,
) -> Result<BTreeMap<String, Provider>, String> {
    let mut expanded = lowered.to_vec();
    for m in &mut expanded {
        m.funcs.iter_mut().for_each(clean);
        sir::opt::inline_calls(m, sir::opt::INLINE_MAX);
        sir::verify_module(m).map_err(|e| format!("invalid expanded provider: {e}"))?;
    }
    let mut prov = providers(&expanded, max);
    prov.retain(|_, p| p.size > sir::opt::INLINE_MAX);
    Ok(prov)
}

/// Unit `u`, the one `cx` is about, optimised with its imports.
// TRLC-LINKS: REQ-TC-226, REQ-TC-457
fn unit_sir(u: &Unit, cx: &ImportScope) -> Result<Module, String> {
    let mut m = cx.lowered[cx.unit].clone();
    let imp = add_imports(&mut m, cx);
    sir::verify_module(&m)
        .map_err(|e| format!("{}: internal error with imported functions: {}", u.input, e))?;
    let hk = hooks::Active::for_opts(&u.opts);
    // No clocked loop in a whole-program build: the gain decision (crate::clockgain)
    // needs the single-file driver's two compiles (docs/design/clocking.md 4.25).
    sir::clock::settings::with("SIR_CLOCK", "0", || {
        sir::laneinterleave::with_wide_simd(!u.opts.cpu.has_dp(), || {
            crate::optimize_sir_with_imports(&mut m, &hk, Some((&imp.names, cx.max)))
        })
    })
    .map_err(|e| format!("{}: {}", u.input, e))?;
    drop_imports(&mut m, imp);
    if !u.input.ends_with(".sir") {
        fold_object_tests(&mut m);
    }
    sir::verify_module(&m).map_err(|e| format!("{}: internal error: {}", u.input, e))?;
    hk.run_ir(hooks::Point::AfterSirOpt, &mut m, &u.opts)
        .map_err(|e| format!("{}: {}", u.input, e))?;
    sir::verify_module(&m).map_err(|e| format!("{}: internal error: {}", u.input, e))?;
    Ok(m)
}

// TRLC-LINKS: REQ-TC-457
/// Assembly text of every unit. With per-callee clobber sets (`-fipa-ra`, the default
/// here; `-fno-ipa-ra` on any unit turns them off for the run) the functions of all units
/// are compiled callees first, each with its own unit's options (crate::ipra).
pub fn to_asm(units: &[Unit]) -> Result<Vec<String>, String> {
    Ok(to_asm_abi(units)?.into_iter().map(|(a, _)| a).collect())
}

// TRLC-LINKS: REQ-TC-457, REQ-TC-1465
/// [`to_asm`] with the floating formats of each unit's interface (`sir::FloatAbi`), which
/// the driver records in the unit's object.
pub fn to_asm_abi(units: &[Unit]) -> Result<Vec<(String, sir::FloatAbi)>, String> {
    let ms = to_sir(units)?;
    let abis: Vec<sir::FloatAbi> = ms.iter().map(|m| m.float_abi).collect();
    Ok(asm_of(units, &ms)?.into_iter().zip(abis).collect())
}

// TRLC-LINKS: REQ-TC-457
/// The assembly text of every unit from its `sir` ([`to_asm`]).
fn asm_of(units: &[Unit], ms: &[Module]) -> Result<Vec<String>, String> {
    if units.iter().any(|u| u.opts.ipa_ra == Some(false)) {
        return units
            .iter()
            .zip(ms)
            .map(|(u, m)| {
                crate::compile_opts(m, &u.opts).map_err(|e| format!("{}: {}", u.input, e))
            })
            .collect();
    }
    let hks: Vec<hooks::Active> = units
        .iter()
        .map(|u| hooks::Active::for_opts(&u.opts))
        .collect();
    let mut lms: Vec<Module> = units
        .iter()
        .zip(ms)
        .zip(&hks)
        .map(|((u, m), hk)| {
            crate::with_settings(&u.opts, || crate::legalize_module(m, hk))
                .map_err(|e| format!("{}: {}", u.input, e))
        })
        .collect::<Result<_, _>>()?;
    let refs: Vec<&Module> = lms.iter().collect();
    let mut fcs: Vec<crate::FnCompiler> = lms
        .iter()
        .zip(&hks)
        .map(|(lm, hk)| crate::FnCompiler::new(lm, hk))
        .collect();
    let funcs = crate::ipra::compile_program(&refs, &mut |k, f, cl| {
        crate::with_settings(&units[k].opts, || fcs[k].compile(f, cl))
            .map_err(|e| crate::legalize::Unsupported(format!("{}: {}", units[k].input, e)))
    })
    .map_err(|e| e.0)?;
    let pools: Vec<crate::Pools> = fcs.into_iter().map(|fc| fc.pools).collect();
    for ((lm, fs), p) in lms.iter_mut().zip(&funcs).zip(pools) {
        crate::add_pools(lm, fs, p);
    }
    Ok(units
        .iter()
        .zip(&lms)
        .zip(&funcs)
        .map(|((u, lm), fs)| crate::finish_asm(lm, fs, &u.opts))
        .collect())
}

// TRLC-LINKS: REQ-TC-457
/// Reads a units file: one unit per line (`#` starts a comment line), the command's options
/// followed by the line's, which name exactly one input and optionally `-o`. Words are
/// separated by white space (no quoting).
pub fn read_units(path: &str, common: &[String]) -> Result<Vec<Unit>, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
    let mut out = Vec::new();
    for (k, l) in text.lines().enumerate() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let words: Vec<String> = l.split_whitespace().map(str::to_string).collect();
        let lo = driver::parse_args(&words).map_err(|e| format!("{}:{}: {}", path, k + 1, e))?;
        if lo.inputs.len() != 1 {
            return Err(format!(
                "{}:{}: a unit names exactly one input file",
                path,
                k + 1
            ));
        }
        let mut all = common.to_vec();
        all.extend(words);
        let mut uo = driver::parse_args(&all).map_err(|e| format!("{}:{}: {}", path, k + 1, e))?;
        uo.inputs = lo.inputs.clone();
        uo.output = lo.output.clone();
        uo.units = None;
        out.push(Unit {
            input: lo.inputs[0].clone(),
            output: lo.output,
            opts: uo,
        });
    }
    Ok(out)
}

// TRLC-LINKS: REQ-TC-457
/// Whether an input is compiled as a unit (C or `.sir`), not passed through.
pub fn is_unit_input(p: &str) -> bool {
    !(p.ends_with(".o") || p.ends_with(".s") || p.ends_with(".asm"))
}
