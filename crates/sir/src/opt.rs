// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! IR optimisations: promotion of stack slots to SSA values (mem2reg), constant folding,
//! dead-code elimination and removal of unreachable blocks. Every pass preserves the
//! interpreter semantics.

#[cfg(test)]
mod address_tests;
mod cleanup;
mod condsum;
mod div;
mod guards;
mod inline;
mod ipcp;
mod iv;
mod licm;
mod loadearly;
mod mem;
mod offsets;
mod onepointer;
mod promote;
mod ptradd;
mod rem;
mod round;
mod sure;
mod unroll;
mod util;
mod version;

use crate::ir::*;
use crate::volorder::guarded;
use crate::witness::Witness;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

pub use cleanup::{
    dce, fold_branches, fold_constants, hoist_loop_constants, merge_blocks, remove_dead_params,
    remove_unreachable, simplify,
};
pub use div::{div_const, div_pow2, magic_i32, magic_u32, magic_u32_short};
pub use inline::{inline_calls, remove_unused_functions, INLINE_MAX, INLINE_MAX_SIZE};
pub use ipcp::{fold_object_casts, specialize_calls};
pub use iv::{merge_pointer_ivs, strength_reduce};
pub use licm::licm;
pub use mem::{load_cse, mem2reg};
pub use promote::{promote_loop_memory, promote_loop_memory_witnessed};
pub use rem::rem_counters;
pub use unroll::{unroll_small_loops, UNROLL_TRIPS};
pub use version::version_loop_bounds;

pub(crate) use iv::linear;
pub(crate) use mem::{address_keys, Root};
pub(crate) use promote::{distinct_objects, loop_mem, object_of, AddrFacts, LoopMem, Obj};
pub(crate) use sure::{SureWords, When};
pub(crate) use util::{apply_subst, const_of, def_of, int_consts};
pub(crate) use version::Assumed;

use promote::promote_with;
use version::version_loops;

/// Test-only switches that re-introduce fixed bugs, to show that the checkers (translation
/// validation, the differential tests) catch them. Thread-local, off by default.
#[doc(hidden)]
pub mod inject {
    use std::cell::RefCell;
    thread_local! {
        static ON: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    }
    // TRLC-LINKS: REQ-TC-201
    /// Turns a bug on or off for this thread: `promote_f40_store` (promote f40 words the loop
    /// stores, and write every word back also where the loop may not store it, open question 22), `clock_drop_row` (the clocking guard without its first row).
    pub fn set(name: &str, on: bool) {
        ON.with(|v| {
            let mut v = v.borrow_mut();
            v.retain(|x| x != name);
            if on {
                v.push(name.to_string());
            }
        });
    }
    // TRLC-LINKS: REQ-TC-201
    pub fn on(name: &str) -> bool {
        ON.with(|v| v.borrow().iter().any(|x| x == name))
    }
    // TRLC-LINKS: REQ-TC-201, REQ-TC-1390
    /// The bugs turned on for this thread, in the order they were turned on.
    pub fn all() -> Vec<String> {
        ON.with(|v| v.borrow().clone())
    }
}

/// One step of [`optimize_observed`], for observers (translation validation, tracing).
#[derive(Debug)]
pub enum OptEvent<'a> {
    /// A pass on one function: name, the function before and after it, and the module as it
    /// was when `optimize` started (globals, externs, signatures).
    Function {
        pass: &'a str,
        before: &'a Function,
        after: &'a Function,
        module: &'a Module,
        /// The pass's hints for the validator, if it gives any (untrusted).
        witness: Option<&'a Witness>,
    },
    /// A module-level pass (`inline_calls`): the module before and after.
    Module {
        pass: &'a str,
        before: &'a Module,
        after: &'a Module,
    },
}

// TRLC-LINKS: REQ-TC-200
/// Runs the standard pipeline on every function.
pub fn optimize(m: &mut Module) {
    optimize_observed(m, None);
}

// TRLC-LINKS: REQ-TC-834
/// Runs the function passes of the pipeline on the functions of `m` from index `first` on:
/// functions a pass added to the module after [`optimize`] ran (the exact iteration of a
/// loop bound to a kernel, [`crate::clock`]). No module-level pass runs again.
pub fn optimize_added(m: &mut Module, first: usize) {
    let mut st = Steps {
        obs: None,
        ctx: None,
    };
    for f in &mut m.funcs[first..] {
        guarded(f, |f| st.early(f));
    }
    for f in &mut m.funcs[first..] {
        guarded(f, |f| st.function(f, &BTreeMap::new()));
    }
}

// TRLC-LINKS: REQ-TC-1619
/// Whether the pass `name` is switched off: `SIR_PASSES_OFF=canon_loops,licm`.
fn off(name: &str) -> bool {
    static OFF: OnceLock<Vec<String>> = OnceLock::new();
    let names = OFF.get_or_init(|| {
        let set = std::env::var("SIR_PASSES_OFF").unwrap_or_default();
        set.split(',').map(String::from).collect()
    });
    names.iter().any(|n| n == name)
}

/// Runs passes on one function and reports each to the observer, if any (then with copies
/// of the function before the pass and the module as the last pass over it left it).
struct Steps<'o> {
    obs: Option<&'o mut dyn FnMut(&OptEvent)>,
    ctx: Option<Module>,
}

impl Steps<'_> {
    // TRLC-LINKS: REQ-TC-053, REQ-TC-696
    /// Versioning and promotion ([`Self::memory`]), unswitching, then the pointers that
    /// call-site specialisation rebuilt from their global as they were (before strength
    /// reduction, which wants the plain pointers).
    fn memory_and_unswitch(
        &mut self,
        f: &mut Function,
        done: &mut BTreeSet<usize>,
        assume: &mut Assumed,
    ) {
        self.memory(f, done, assume);
        // Promotion can make a mode test invariant even when its load was in the loop.
        self.run(f, "licm", licm);
        self.unswitch(f, done, assume);
        if self.run(f, "fold_object_casts", fold_object_casts) {
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-740
    /// The lane-paired layout of the object the interleaver paired words of
    /// ([`crate::pairlayout`]), reported as a module pass.
    fn pair_layout(&mut self, m: &mut Module) {
        match self.obs.as_mut() {
            Some(o) => {
                let before = m.clone();
                if crate::pairlayout::apply(m) {
                    o(&OptEvent::Module {
                        pass: "pair_layout",
                        before: &before,
                        after: m,
                    });
                }
            }
            None => {
                crate::pairlayout::apply(m);
            }
        }
    }

    // TRLC-LINKS: REQ-TC-203
    /// Runs `pass` on `f` and reports it as `name`; returns the pass's value.
    fn run<R: Default>(
        &mut self,
        f: &mut Function,
        name: &str,
        pass: impl FnOnce(&mut Function) -> R,
    ) -> R {
        self.run_with(f, name, |f| (pass(f), Witness::default()))
    }

    // TRLC-LINKS: REQ-TC-203
    /// [`Steps::run`] for a pass that returns a [`Witness`], which the observer receives.
    fn run_witnessed(
        &mut self,
        f: &mut Function,
        name: &str,
        pass: impl FnOnce(&mut Function) -> Witness,
    ) {
        self.run_with(f, name, |f| ((), pass(f)));
    }

    // ENGMODEL-LINKS: DO-TC-PASS-STEP
    // TRLC-LINKS: REQ-TC-203
    /// Runs `pass` on `f` and reports it as `name` with its witness; returns its value. A pass
    /// that is switched off ([`off`]) does nothing, and none does anything on a function compiled
    /// without the optimiser.
    fn run_with<R: Default>(
        &mut self,
        f: &mut Function,
        name: &str,
        pass: impl FnOnce(&mut Function) -> (R, Witness),
    ) -> R {
        if f.attrs.no_opt || off(name) {
            return R::default();
        }
        match (self.obs.as_mut(), self.ctx.as_ref()) {
            (Some(o), Some(cx)) => {
                let before = f.clone();
                let (r, w) = pass(f);
                o(&OptEvent::Function {
                    pass: name,
                    before: &before,
                    after: f,
                    module: cx,
                    witness: (!w.is_empty()).then_some(&w),
                });
                r
            }
            _ => pass(f).0,
        }
    }

    // ENGMODEL-LINKS: DO-TC-PASS-STEP
    // TRLC-LINKS: REQ-TC-203
    /// Runs `pass` on the module and reports it as `name`.
    fn module(&mut self, m: &mut Module, name: &str, pass: impl FnOnce(&mut Module)) {
        let Some(o) = self.obs.as_mut() else {
            return pass(m);
        };
        let before = m.clone();
        pass(m);
        o(&OptEvent::Module {
            pass: name,
            before: &before,
            after: m,
        });
    }

    // TRLC-LINKS: REQ-TC-207
    /// `if_convert` and, if it changed anything, the cleanup after it.
    fn if_convert(&mut self, f: &mut Function, simplify_after: bool) {
        if self.run(f, "if_convert", crate::ifconv::if_convert) {
            self.run(f, "remove_unreachable", remove_unreachable);
            self.run(f, "merge_blocks", merge_blocks);
            if simplify_after {
                self.run(f, "simplify", simplify);
            }
            self.run(f, "dce", dce);
        }
        if self.run(f, "conditional_sums", condsum::conditional_sums) {
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-204
    // ENGMODEL-LINKS: STATE-SIROPT-EARLY
    /// Before inlining.
    fn early(&mut self, f: &mut Function) {
        self.run(f, "remove_unreachable", remove_unreachable);
        self.run(f, "fold_constants", fold_constants);
        self.run(f, "simplify", simplify);
        self.run(f, "mem2reg", mem2reg);
        self.run(f, "dce", dce);
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-204
    // ENGMODEL-LINKS: STATE-SIROPT-CLEANUP, TR-SIROPT-ROUND, TR-SIROPT-LAST-ROUND, EVT-SM-SIROPT-ROUND-DONE
    /// After inlining: cleanup, if-conversion, divisions, counted loops.
    fn cleanup(&mut self, f: &mut Function) {
        self.run(f, "mem2reg", mem2reg);
        self.run(f, "one_pointer", onepointer::one_pointer);
        for _ in 0..3 {
            self.run(f, "fold_constants", fold_constants);
            self.run(f, "combine_offsets", crate::reassoc::combine_offsets);
            self.run(f, "simplify", simplify);
            self.run(f, "bool_range", crate::boolrange::bool_range);
            self.run(f, "bool_arith", crate::boolarith::bool_arith);
            self.run(f, "fold_neg_mul", crate::negmul::fold_neg_mul);
            self.run(f, "fold_branches", fold_branches);
            self.run(f, "remove_unreachable", remove_unreachable);
            self.run(f, "remove_dead_params", remove_dead_params);
            self.run(f, "dce", dce);
        }
        self.if_convert(f, true);
        if self.run(f, "simplify_fminmax", crate::fminmax::simplify_fminmax) {
            self.run(f, "dce", dce);
        }
        self.run(f, "load_cse", load_cse);
        self.run(f, "div_pow2", div_pow2);
        self.run(f, "div_const", div_const);
        self.run(f, "dce", dce);
        self.run(f, "hoist_loop_constants", hoist_loop_constants);
        self.run(f, "canon_loops", crate::canon::canon_loops);
    }

    // TRLC-LINKS: REQ-TC-1220, REQ-TC-1227
    /// Independent recurrences of a loop nest in nests of their own (`-fsplit-streams`, off
    /// by default; crate::streams), before complete unrolling would take their section loop.
    fn split_streams(&mut self, f: &mut Function) {
        if !(f.attrs.split_streams && f.attrs.version()) {
            return;
        }
        if self.run(f, "split_streams", crate::streams::split_streams) {
            self.run(f, "remove_unreachable", remove_unreachable);
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-209
    // ENGMODEL-LINKS: STATE-SIROPT-LOOPS
    /// Complete unrolling (after the split of independent recurrences, whose section loops it
    /// keeps) and the cleanup after it.
    fn unroll(&mut self, f: &mut Function) {
        self.split_streams(f);
        if !f.attrs.unroll() {
            return;
        }
        let small = self.run(f, "unroll_small_loops", unroll_small_loops);
        // Nested and multi-block loops with constant trips, outer loops first.
        let full = self.run(f, "full_unroll", crate::unroll::full_unroll);
        if small || full {
            self.run(f, "remove_unreachable", remove_unreachable);
            self.run(f, "fold_constants", fold_constants);
            self.run(f, "simplify", simplify);
            self.run(f, "dce", dce);
        }
        // Inlining can expose constant field offsets even when the loop stays rolled.
        if self.run(f, "split_slots", crate::unroll::split_slots) {
            self.run(f, "mem2reg", mem2reg);
            self.run(f, "dce", dce);
        } else if !(small || full) {
            return;
        }
        // Unrolled copies of a loop body may leave diamonds behind each other.
        self.if_convert(f, true);
        self.run(f, "hoist_loop_constants", hoist_loop_constants);
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-211, REQ-TC-212, REQ-TC-213
    // ENGMODEL-LINKS: STATE-SIROPT-MEMORY, DO-TC-LOOP-FACTS
    /// Interchange of filter cascades, versioning and promotion (first round).
    fn memory(&mut self, f: &mut Function, done: &mut BTreeSet<usize>, assume: &mut Assumed) {
        // Filter cascades section-major (before versioning and promotion, which then keep
        // each section's state in registers under the facts its run-time test proved).
        if f.attrs.version() && !inject::on("no_interchange") {
            let facts = self.run(f, "interchange_cascades", crate::interchange::interchange);
            done.extend(facts.headers);
            assume.extend(facts.assume.into_iter().flat_map(|(h, w, p)| {
                (w.lo..=w.hi).map(move |off| (h, (Root::Val(w.base), off), p))
            }));
        }
        // Fields read through pointers (after interchange, whose loops are in `done`),
        // versioned on their entry values (crate::fieldver).
        if f.attrs.version() && !inject::on("no_field_version") {
            self.run(f, "version_field_loops", |f| {
                crate::fieldver::version_field_loops(f, done)
            });
        }
        if f.attrs.version() {
            self.run(f, "version_loops", |f| version_loops(f, done, assume));
        }
        self.run_witnessed(f, "promote_loop_memory", |f| promote_with(f, assume));
    }

    // TRLC-LINKS: REQ-TC-177, REQ-TC-694
    /// Loop unswitching and steady-state versioning (of parameters and of memory words), after promotion (each copy keeps the
    /// promoted words in registers); copies inherit their original's versioning facts. Only
    /// folding follows: block numbers stay (`done` and `assume` name headers).
    fn unswitch(&mut self, f: &mut Function, done: &mut BTreeSet<usize>, assume: &mut Assumed) {
        let mut copied = self.run(f, "unswitch_loops", crate::unswitch::unswitch_loops);
        inherit_facts(&copied, done, assume);
        let steady = self.run(f, "version_steady_words", |f| {
            crate::steadymem::version_steady_words(f, assume)
        });
        inherit_facts(&steady, done, assume);
        let hoist = !steady.is_empty();
        copied.extend(steady);
        if copied.is_empty() {
            return;
        }
        self.run(f, "fold_selects", crate::unswitch::fold_selects);
        self.run(f, "fold_constants", fold_constants);
        self.run(f, "fold_selects", crate::unswitch::fold_selects);
        self.run(f, "fold_branches", fold_branches);
        self.run(f, "dce", dce);
        // The constants a steady copy folded to, out of the loop, so that licm hoists the
        // computations that became invariant.
        if hoist {
            self.run(f, "hoist_loop_constants", hoist_loop_constants);
        }
    }

    // TRLC-LINKS: REQ-TC-793, REQ-TC-945
    /// Clocked sample bodies (crate::clock, on by default; never in a `wcet_safe` or
    /// size-optimised function) and the cleanup after them.
    fn clock(&mut self, f: &mut Function) {
        if self.run(f, "clock_loops", crate::clock::pipeline) {
            self.run(f, "remove_dead_params", remove_dead_params);
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-178
    /// Late select passes on large loop bodies (after promotion):
    /// memoisation of held-state values, then regions for the work only selects use.
    fn sink(&mut self, f: &mut Function) {
        if self.run(f, "memo_held", crate::memo::memo_held) {
            self.run(f, "dce", dce);
        }
        if self.run(f, "sink_selects", crate::sink::sink_selects) {
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-240, REQ-TC-200, REQ-TC-210, REQ-TC-216
    // ENGMODEL-LINKS: STATE-SIROPT-INDUCTION
    /// Remainder counters, strength reduction, pointer merging and unroll-and-jam.
    fn induction(&mut self, f: &mut Function) {
        self.run(f, "rem_counters", rem_counters);
        self.run(f, "licm", licm);
        // Index chains `i + c1 - c2` that unrolling and promotion left, as `i + c`.
        self.run(f, "combine_offsets", crate::reassoc::combine_offsets);
        if self.run(f, "int_offsets", offsets::int_offsets) {
            self.run(f, "dce", dce);
            self.run(f, "licm", licm);
        }
        self.run(f, "load_early", loadearly::load_early);
        self.run(f, "strength_reduce", strength_reduce);
        // Fold separate unsigned-to-offset conversions of the same constant
        // start before comparing streams, or each looks like a distinct root.
        self.run(f, "fold_constants", fold_constants);
        self.run(f, "merge_pointer_ivs", merge_pointer_ivs);
        self.run(f, "remove_dead_params", remove_dead_params);
        self.run(f, "simplify", simplify);
        // Two outer iterations per pass, then their streams merged again (one pointer for
        // both lanes' accesses).
        let jam = f.attrs.simd() && f.attrs.unroll() && !inject::on("no_jam");
        // A Post chain entered with the inner loop's result as a block argument
        // (`br bb16(%acc)`) is one block for the jam (crate::jam::find wants plain chains).
        if jam {
            self.run(f, "merge_blocks", merge_blocks);
        }
        if jam && self.run(f, "jam_outer_pairs", crate::jam::jam_outer_pairs) {
            self.run(f, "merge_pointer_ivs", merge_pointer_ivs);
            self.run(f, "remove_dead_params", remove_dead_params);
            self.run(f, "simplify", simplify);
        }
        self.run(f, "load_cse", load_cse);
        self.run(f, "dce", dce);
    }

    // TRLC-LINKS: REQ-TC-303, REQ-TC-611, REQ-TC-612, REQ-TC-613
    /// Event-held hoisting, counter rebasing, and event guard merging.
    fn late_events(&mut self, f: &mut Function) {
        if self.run(f, "hoist_event_held", crate::evhoist::hoist_event_held) {
            self.run(f, "dce", dce);
        }
        if self.run(f, "rebase_counters", crate::cntrebase::rebase_counters) {
            self.run(f, "dce", dce);
        }
        if self.run(f, "merge_event_guards", crate::evchain::merge_event_guards) {
            self.post_evchain_cleanup(f);
        }
        // The merged test's flags gated on their held factors; their work leaves the
        // common path.
        if self.run(f, "gate_event_guards", crate::evgate::gate_event_guards) {
            self.run(f, "remove_dead_params", remove_dead_params);
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-303, REQ-TC-612
    /// Cleanup after `merge_event_guards`.
    fn post_evchain_cleanup(&mut self, f: &mut Function) {
        self.run(f, "fold_constants", fold_constants);
        self.run(f, "simplify", simplify);
        self.run(f, "bool_arith", crate::boolarith::bool_arith);
        self.run(f, "fold_branches", fold_branches);
        self.run(f, "remove_unreachable", remove_unreachable);
        self.run(f, "merge_blocks", merge_blocks);
        self.run(f, "remove_dead_params", remove_dead_params);
        self.run(f, "dce", dce);
    }

    // ENGMODEL-LINKS: STATE-SIROPT-LATE, TR-SIROPT-LOOPS-DONE, TR-SIROPT-FIRST-MEMORY-DONE, TR-SIROPT-REVERSION, TR-SIROPT-NO-VERSION, TR-SIROPT-SECOND-MEMORY-DONE, EVT-SM-SIROPT-LOOPS-DONE, EVT-SM-SIROPT-MEMORY-DONE, EVT-SM-SIROPT-REVERSION, EVT-SM-SIROPT-NO-VERSION
    // TRLC-LINKS: REQ-TC-053, REQ-TC-177, REQ-TC-178, REQ-TC-303, REQ-TC-200
    /// The per-function pipeline after inlining.
    fn function(&mut self, f: &mut Function, tables: &ConstTables) {
        self.coefficients(f, tables, 1);
        self.cleanup(f);
        self.unroll(f);
        // Section indices become constant only after unrolling a cascade.
        // Keep short tap tables in memory: materializing two or three
        // constants here costs more than the bundled loads it replaces.
        if self.coefficients(f, tables, 4) {
            self.run(f, "simplify", simplify);
            self.run(f, "dce", dce);
        }
        let assume = self.loops_and_memory(f);
        self.scalars(f);
        self.late(f, &assume);
    }

    // TRLC-LINKS: REQ-TC-204
    /// Reads of constant tables of at least `min_words` words as constants.
    fn coefficients(&mut self, f: &mut Function, tables: &ConstTables, min_words: usize) -> bool {
        !tables.is_empty()
            && self.run(f, "fold_coefficients", |f| {
                mem::fold_coefficients(f, tables, min_words)
            })
    }

    // TRLC-LINKS: REQ-TC-053, REQ-TC-177, REQ-TC-178, REQ-TC-200
    /// Loop-invariant code, loop versioning, promotion, rings and induction variables. Returns
    /// what the tests of the versioned loops proved.
    fn loops_and_memory(&mut self, f: &mut Function) -> Assumed {
        self.run(f, "licm", licm);
        // Bounds that licm made loop-invariant (`k <= f->n`).
        self.run(f, "canon_loops", crate::canon::canon_loops);
        self.clock(f);
        let mut assume = Assumed::new();
        let mut done: BTreeSet<usize> = BTreeSet::new();
        self.memory_and_unswitch(f, &mut done, &mut assume);
        // Ring idioms of the promoted positions (`-fcircbuf`).
        self.run(f, "ring_idioms", crate::ring::ring_idioms);
        // Wrapped positions, once (the loop is versioned on the position's start).
        self.run(f, "wrapped_rings", crate::ring::wrapped_rings);
        self.induction(f);
        // Again with the induction pointers that strength reduction made (versioning for
        // words that only accesses through them may hit).
        if f.attrs.version() {
            self.run(f, "version_loops", |f| {
                version_loops(f, &mut done, &mut assume)
            });
            self.run_witnessed(f, "promote_loop_memory", |f| promote_with(f, &assume));
            // Ring positions this promotion freed (`d->iota` beside stores through output
            // pointers).
            self.run(f, "ring_idioms", crate::ring::ring_idioms);
        }
        assume
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-412, REQ-TC-610
    /// Delay-line taps, selects and flags that promotion exposed.
    fn scalars(&mut self, f: &mut Function) {
        // Delay-line taps of the promoted positions: masked indices without inner masks,
        // mirrored lines read from one anchor (ADR-TC-DELAYTAP-MIRROR); with
        // `SIR_SHARE_OFFSETS=1`, one `x + c` for the taps `(x - y) + c` of one position.
        if self.run(f, "delay_taps", crate::reassoc::delay_taps_shared) {
            self.run(f, "dce", dce);
        }
        self.run(f, "share_wrap_length", mem::share_wrap_length);
        // Diamonds whose arms loaded words that promotion moved into registers.
        self.if_convert(f, false);
        if self.run(f, "simplify_fminmax", crate::fminmax::simplify_fminmax) {
            self.run(f, "dce", dce);
        }
        // Products of the compares that if-conversion and promotion left (0/1 values), and
        // of the flags that range facts show (REQ-TC-412).
        let ranged = self.run(f, "bool_range", crate::boolrange::bool_range);
        if self.run(f, "bool_arith", crate::boolarith::bool_arith) | ranged {
            self.run(f, "dce", dce);
        }
    }

    // TRLC-LINKS: REQ-TC-200, REQ-TC-303, REQ-TC-512
    /// The last passes: loops in their final form, words that stay in memory, event branches
    /// and compares.
    fn late(&mut self, f: &mut Function, assume: &Assumed) {
        // Bounds that promotion and versioning made loop-invariant.
        self.run(f, "canon_loops", crate::canon::canon_loops);
        // Old counters that a trip counter replaced and strength reduction emptied.
        self.run(f, "remove_dead_cycles", crate::canon::remove_dead_cycles);
        self.run(f, "hoist_loop_constants", hoist_loop_constants);
        self.run(f, "forward_local_words", mem::forward_local_words);
        self.sink(f);
        self.run(f, "share_guarded_address", mem::share_guarded_address);
        self.run(f, "dce", dce);
        self.run(f, "fold_store_reset", mem::fold_store_reset);
        // Two-slot recursions kept in registers: one header parameter each (REQ-TC-512).
        self.run(f, "merge_dup_carried", crate::dupcarry::merge_dup_carried);
        // Two-slot recursions that stay in memory: one home each (Faust's latch copies).
        self.run(f, "coalesce_latches", crate::latch::coalesce_latches);
        self.late_events(f);
        // Loop copies that unswitching made dead.
        self.run(f, "remove_unreachable", remove_unreachable);
        // Interleave matched isomorphic independent lane chains before compare remat/isel.
        if f.attrs.simd() && !crate::laneinterleave::disabled() {
            self.run(f, "lane_interleave", |f| {
                crate::laneinterleave::interleave_lanes_assuming(f, assume)
            });
        }
        // Flags that cross blocks as compares at their uses (sharc-cc defers them there).
        self.run(f, "remat_compares", crate::cmpremat::remat_compares);
        self.run(f, "thread_equal_guards", guards::thread_equal_guards);
    }
}

/// The words of constant global tables by name.
type ConstTables<'a> = BTreeMap<&'a str, &'a [InitWord]>;

// TRLC-LINKS: REQ-TC-204
/// The tables whose words nothing outside the module can read, place or change.
fn const_tables(globals: &[Global]) -> ConstTables<'_> {
    globals
        .iter()
        .filter(|g| g.readonly && !g.export)
        .filter(|g| !g.wide && g.section.is_none())
        .filter_map(|g| Some((g.name.as_str(), g.init.as_deref()?)))
        .collect()
}

// ENGMODEL-LINKS: DO-TC-LOOP-FACTS
// TRLC-LINKS: REQ-TC-177
/// Versioning facts of each unswitched loop for its copy: `done` and the assumptions of
/// the original header hold for the copy header, with its renamed values.
fn inherit_facts(
    copied: &[crate::unswitch::Copied],
    done: &mut BTreeSet<usize>,
    assume: &mut Assumed,
) {
    for (h, hc, vm) in copied {
        if done.contains(h) {
            done.insert(*hc);
        }
        let mine: Vec<(usize, (Root, i64), Value)> = assume
            .iter()
            .filter(|(x, ..)| x == h)
            .map(|(_, w, v)| (*hc, w.clone(), *vm.get(v).unwrap_or(v)))
            .collect();
        assume.extend(mine);
    }
}

// TRLC-LINKS: REQ-TC-200, REQ-TC-205
// ENGMODEL-LINKS: SM-TC-SIR-PIPELINE, TR-SIROPT-INLINED, EVT-SM-SIROPT-EARLY-DONE, DO-TC-PASS-STEP
/// [`optimize`], calling `obs` after every pass (per function, and once for the
/// module-level `inline_calls`) with the state before and after it. Without an observer
/// nothing is copied.
pub fn optimize_observed(m: &mut Module, obs: Option<&mut dyn FnMut(&OptEvent)>) {
    optimize_with_imports(m, obs, None);
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-457
/// Run the observed pipeline with an optional larger limit for imports and marked helpers.
pub fn optimize_with_imports(
    m: &mut Module,
    obs: Option<&mut dyn FnMut(&OptEvent)>,
    imports: Option<(&BTreeSet<String>, usize)>,
) {
    let ctx = obs.as_ref().map(|_| m.clone());
    let mut st = Steps { obs, ctx };
    crate::pairlayout::reset();
    crate::laneinterleave::reset_plans();
    for f in &mut m.funcs {
        guarded(f, |f| st.early(f));
    }
    // A broken function may be inlined, and its body then no longer be found.
    if let Some(why) = m.funcs.iter().find_map(|f| f.attrs.broken.clone()) {
        for f in &mut m.funcs {
            f.attrs.broken = Some(why.clone());
        }
    }
    st.module(m, "inline_calls", |m| {
        if let Some((names, limit)) = imports {
            inline::inline_with_limits(m, limit.max(INLINE_MAX), |name| names.contains(name));
        } else {
            inline::inline_with_limits(m, inline::INLINE_MARKED_MAX, |_| false);
        }
    });
    st.module(m, "specialize_calls", |m| {
        specialize_calls(m);
    });
    // The functions now call copies that the module did not have.
    st.ctx = st.obs.as_ref().map(|_| m.clone());
    let tables = const_tables(&m.globals);
    for f in &mut m.funcs {
        guarded(f, |f| st.function(f, &tables));
    }
    st.pair_layout(m);
}
