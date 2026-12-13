// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Per-callee clobber sets (`-fipa-ra`, on by default with `--whole-program`): a caller
//! knows which caller-saved registers each of its compiled callees really writes, so it
//! may keep values in the others across the call instead of in callee-saved registers
//! (which it would have to save and restore) or on the stack.
//!
//! The functions of all units are compiled callees first (post-order of the call graph).
//! When a function is finished, [`clobbers_of`] scans its final machine code for the
//! caller-saved registers (docs/abi.md) it may write, itself or through its calls; its
//! callers then get that set in [`MFunc::call_clobbers`], which the register allocator and
//! its checker (`regalloc::clobbered_by`, `racheck`) both use.
//!
//! The calling convention does not change: every function still preserves the callee-saved
//! registers and may be called from hand-written assembly or through a pointer as before.
//! Only a direct call from code compiled in the same run relies on the narrower set. A
//! callee has no set (its callers assume the whole caller-saved set) when it:
//! - is an interrupt handler, or contains inline or verbatim assembly (`MI::Asm`,
//!   `MI::Raw`: what the text writes is not modelled);
//! - makes an indirect call (before or after the frame pass expands it), or calls a function without a set: assembly, run-time helpers,
//!   functions of other files outside the run, and callees in a cycle of the call graph
//!   that were not finished first.
//!
//! A call symbol is resolved as the linker resolves it: to the function of the caller's own
//! unit with that name (static or exported), else to the one unit that exports it. Every
//! unit of the run must be linked into the program (a unit left out could leave a call
//! bound to another definition of the name).

use crate::legalize::Unsupported;
use crate::mir::{MFunc, Reg, MI};
use crate::regalloc::caller_saved;
use sir::{Function, Module};
use std::collections::{BTreeMap, BTreeSet};

/// Registers a call may write, by callee symbol (as the caller names it).
pub type Clobbers = BTreeMap<String, BTreeSet<Reg>>;

/// A function of the program: (unit, index in its module).
type Key = (usize, usize);

// TRLC-LINKS: REQ-TC-432
/// The caller-saved registers the allocator hands out (docs/abi.md): what a call to an
/// unknown function may write.
pub fn abi_set() -> BTreeSet<Reg> {
    [0, 1, 2, 4, 8, 12]
        .map(Reg::R)
        .into_iter()
        .chain([4, 12, 13].map(Reg::I))
        .chain([4, 12].map(Reg::M))
        .chain([Reg::Mr(false), Reg::Mr(true)])
        .collect()
}

// TRLC-LINKS: REQ-TC-432
/// The caller-saved registers a direct call to the finished function `mf` may write, as
/// seen by its caller: R2 (the caller's own `CJUMP` writes it, PGR 4-119), every caller-saved
/// register an instruction of `mf` writes (`MI::defs_uses`, which includes the shared
/// save/restore routines and the return's I12), and the sets of its callees (`known`, by
/// symbol as `mf` names them). `None` where that is not known (module doc); never more than
/// [`abi_set`].
pub fn clobbers_of(mf: &MFunc, known: &Clobbers) -> Option<BTreeSet<Reg>> {
    if mf.interrupt || mf.fast_interrupt {
        return None;
    }
    let mut s = BTreeSet::from([Reg::R(2)]);
    for mi in &mf.insts {
        scan(mi, known, &mut s)?;
    }
    // Not expected (caller_saved and abi_set agree); a register outside the set would mean
    // the two lists differ, so claim nothing then.
    s.is_subset(&abi_set()).then_some(s)
}

// TRLC-LINKS: REQ-TC-432
/// Adds what `mi` writes to `s`; `None` when that is not known.
fn scan(mi: &MI, known: &Clobbers, s: &mut BTreeSet<Reg>) -> Option<()> {
    match mi {
        MI::Raw(_) | MI::Asm(_) | MI::CallInd(_) | MI::Rti => None,
        // The frame pass expands an indirect call into `R2 = I6; I6 = I7;
        // JUMP (M13, Ix) (DB)`; the only other indirect jump is the return.
        MI::JumpInd(Reg::M(14), Reg::I(12), _) => Some(()),
        MI::JumpInd(..) => None,
        MI::Call(g) => {
            s.extend(known.get(g)?.iter().copied());
            Some(())
        }
        // The return sequence loads I12 (docs/abi.md); after the frame pass it is an
        // explicit load, but a `Ret` left in place still writes it.
        MI::Ret => {
            s.insert(Reg::I(12));
            Some(())
        }
        MI::Multi(v) => v.iter().try_for_each(|p| scan(p, known, s)),
        m => add_defs(m, s),
    }
}

// TRLC-LINKS: REQ-TC-432
/// Adds the caller-saved registers `m` defines; `None` if one is still virtual.
fn add_defs(m: &MI, s: &mut BTreeSet<Reg>) -> Option<()> {
    for r in m.defs_uses().0 {
        if matches!(r, Reg::V(_)) {
            return None;
        }
        if caller_saved(r) {
            s.insert(r);
        }
    }
    Some(())
}

/// The units of one program, with call symbols resolved as the linker resolves them.
struct Program<'a> {
    mods: &'a [&'a Module],
    /// Units exporting each name (functions and data).
    exporters: BTreeMap<&'a str, Vec<usize>>,
}

impl<'a> Program<'a> {
    // TRLC-LINKS: REQ-TC-432
    fn new(mods: &'a [&'a Module]) -> Self {
        let mut exporters: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (u, m) in mods.iter().enumerate() {
            let funcs = m.funcs.iter().filter(|f| f.attrs.export).map(|f| &f.name);
            let data = m.globals.iter().filter(|g| g.export).map(|g| &g.name);
            for n in funcs.chain(data) {
                exporters.entry(n).or_default().push(u);
            }
        }
        Program { mods, exporters }
    }

    // TRLC-LINKS: REQ-TC-432
    /// The function a reference `n` in unit `u` binds to: the unit's own, else the one
    /// unit exporting it.
    fn resolve(&self, u: usize, n: &str) -> Option<Key> {
        let own = &self.mods[u];
        if let Some(k) = own.funcs.iter().position(|f| f.name == n) {
            return Some((u, k));
        }
        if own.global(n).is_some() {
            return None;
        }
        let [v] = self.exporters.get(n).map(Vec::as_slice)? else {
            return None;
        };
        let k = self.mods[*v]
            .funcs
            .iter()
            .position(|f| f.name == n && f.attrs.export)?;
        Some((*v, k))
    }

    // TRLC-LINKS: REQ-TC-432
    /// Functions `key` refers to (a superset of its direct calls; only the order depends on
    /// the difference).
    fn edges(&self, key: Key) -> Vec<Key> {
        crate::wp::refs(&self.mods[key.0].funcs[key.1])
            .iter()
            .filter_map(|n| self.resolve(key.0, n))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-432
    /// Every function, callees before callers (post-order from each function in module
    /// order; within a cycle, the first one reached comes last).
    fn post_order(&self) -> Vec<Key> {
        let mut order = Vec::new();
        let mut seen: BTreeSet<Key> = BTreeSet::new();
        let roots = self
            .mods
            .iter()
            .enumerate()
            .flat_map(|(u, m)| (0..m.funcs.len()).map(move |k| (u, k)));
        for root in roots {
            if seen.insert(root) {
                self.visit(root, &mut seen, &mut order);
            }
        }
        order
    }

    // TRLC-LINKS: REQ-TC-432
    /// Iterative depth-first walk from `root` appending finished functions to `order`.
    fn visit(&self, root: Key, seen: &mut BTreeSet<Key>, order: &mut Vec<Key>) {
        let mut stack: Vec<(Key, Vec<Key>)> = vec![(root, self.edges(root))];
        while let Some((node, succ)) = stack.last_mut() {
            match succ.pop() {
                Some(n) if seen.insert(n) => {
                    let e = self.edges(n);
                    stack.push((n, e));
                }
                Some(_) => {}
                None => {
                    order.push(*node);
                    stack.pop();
                }
            }
        }
    }

    // TRLC-LINKS: REQ-TC-432
    /// The sets known so far for the references of `key`'s function, by symbol.
    fn known_for(&self, key: Key, sets: &BTreeMap<Key, BTreeSet<Reg>>) -> Clobbers {
        crate::wp::refs(&self.mods[key.0].funcs[key.1])
            .into_iter()
            .filter_map(|n| {
                let s = sets.get(&self.resolve(key.0, &n)?)?.clone();
                Some((n, s))
            })
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-432
/// Compiles the functions of several legalized modules (the units of one program), callees
/// first, giving each function the clobber sets of its callees finished before it.
/// `compile(unit, function, clobbers)` compiles one function. The result holds each
/// module's functions in module order.
pub fn compile_program(
    mods: &[&Module],
    compile: &mut dyn FnMut(usize, &Function, &Clobbers) -> Result<MFunc, Unsupported>,
) -> Result<Vec<Vec<MFunc>>, Unsupported> {
    let prog = Program::new(mods);
    let mut done: BTreeMap<Key, MFunc> = BTreeMap::new();
    let mut sets: BTreeMap<Key, BTreeSet<Reg>> = BTreeMap::new();
    for key in prog.post_order() {
        let cl = prog.known_for(key, &sets);
        let mf = compile(key.0, &mods[key.0].funcs[key.1], &cl)?;
        if let Some(s) = clobbers_of(&mf, &cl) {
            sets.insert(key, s);
        }
        done.insert(key, mf);
    }
    let mut out: Vec<Vec<MFunc>> = mods.iter().map(|_| Vec::new()).collect();
    // Keys iterate in (unit, index) order: each unit's functions in module order.
    for ((u, _), mf) in done {
        out[u].push(mf);
    }
    Ok(out)
}
