// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! The settings of the clocking pipeline and their defaults, in one table
//! (docs/design/clocking.md 4.25, REQ-TC-943).
//!
//! Every setting is an environment variable of the compiler's process; one that is not set
//! has the default of [`SETTINGS`]. The master switches `SIR_CLOCK` and `SIR_CLOCK_KERNEL`
//! are on by default (clocking.md 4.25, 4.34): a loop is bound to a kernel only when the
//! gain decision keeps it (4.27), and without a clocking profile only when every sample
//! firing costs at most `SIR_CLOCK_UNPROFILED` times the plain loop (4.30). Kept words
//! and lazy shadows (`SIR_CLOCK_HOME`, `SIR_CLOCK_LAZY_SHADOWS`, 4.31) are off by default:
//! they ask code outside the module to call an `init` function before it reads an
//! instance word, which existing programs do not (4.34). A variable set to `0` turns its
//! stage off; `SIR_CLOCK=0` gives the build without the pass. The engine's
//! budgets are efforts (attempts, stages, spill rounds), never times, so a kernel does not
//! depend on the machine.
//!
//! A function whose attributes say `wcet_safe` (`sharc-cc -fwcet-safe`) or `opt_size`
//! (`-Os`) is never clocked, whatever the settings say ([`super::enabled_for`],
//! REQ-TC-945).
//!
//! A setting may have its own default on a CPU ([`Setting::cpu`], REQ-TC-1180): code that
//! knows the CPU it compiles for reads it with [`value_on`] or [`number_on`].
//!
//! Diagnostics and files are not settings of the code and are not in the table:
//! `SIR_CLOCK_TRACE`, `SIR_CLOCK_DUMP`, `SIR_CLOCK_KSD`, `SIR_CLOCK_KSD_DIR`, `SIR_CLOCK_CACHE`
//! (the kernel search cache file, `0` none; sharc-cc's `clockk`).

use sharc_isa::target::{Core, Cpu};
use std::borrow::Cow;
use std::collections::BTreeMap;
use std::sync::OnceLock;

/// One setting: its variable, its default and what it does.
#[derive(Clone, Copy, Debug)]
pub struct Setting {
    /// The environment variable.
    pub name: &'static str,
    /// The value when the variable is not set (on a core of [`Setting::core`], that core's).
    pub default: &'static str,
    /// The defaults on particular cores, over [`Setting::default`] (REQ-TC-1180).
    pub core: &'static [(Core, &'static str)],
    /// What the setting does (with the section of docs/design/clocking.md, or of ksyn.md).
    pub what: &'static str,
}

// TRLC-LINKS: REQ-TC-943
/// Shorthand for the table.
const fn s(name: &'static str, default: &'static str, what: &'static str) -> Setting {
    Setting {
        name,
        default,
        core: &[],
        what,
    }
}

impl Setting {
    // TRLC-LINKS: REQ-TC-1180
    /// The value when the variable is not set, on `cpu` when one is given.
    pub fn default_on(&self, cpu: Option<Cpu>) -> &'static str {
        let own = cpu.and_then(|c| self.core.iter().find(|x| x.0 == c.core()));
        own.map_or(self.default, |x| x.1)
    }
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1035, REQ-TC-1063
/// Every setting of the clocking pipeline with its default: the pass and its stages
/// (crate `sir`), then the kernel engine's search as `sharc-cc` asks for it. The call
/// guard, the record, the swing times, pruned compares and pinned constants are on by default
/// (REQ-TC-1035).
pub const SETTINGS: &[Setting] = &[
    s(
        "SIR_CLOCK",
        "1",
        "the clocking pass in the pipeline (2); the master switch, on by default (4.25, 4.34)",
    ),
    s(
        "SIR_CLOCK_KERNEL",
        "1",
        "clocked loops bound to kernels (4.7); on by default (4.34)",
    ),
    s(
        "SIR_CLOCK_GUARD",
        "call",
        "exit: the guard leaves before the hot stores (4.7); else a call after them (4.8); \
         call by default (4.31)",
    ),
    s(
        "SIR_CLOCK_FORCE",
        "1",
        "rows of an active mode forced (4.9)",
    ),
    s(
        "SIR_CLOCK_FREEZE",
        "1",
        "levels frozen, with the force (4.14)",
    ),
    s(
        "SIR_CLOCK_HOIST",
        "1",
        "values that change at edges only computed there (4.19)",
    ),
    s(
        "SIR_CLOCK_DEADLINE",
        "1",
        "counter compares as one deadline test (4.20)",
    ),
    s(
        "SIR_CLOCK_LAZY",
        "1",
        "lazy counters and latches, a carried budget (4.22)",
    ),
    s("SIR_CLOCK_FAST_FIRE", "1", "the fast fire path (4.21)"),
    s(
        "SIR_CLOCK_SLICE",
        "1",
        "sliced fires: proved change masks, the budget and table refill by the bands that changed (4.24; with the fast fire path)",
    ),
    s(
        "SIR_CLOCK_REST",
        "1",
        "a call guard's rest from the equations: the hot iteration's values read where it stored them, groups and sliced refill (4.28; with the fast fire path)",
    ),
    s(
        "SIR_CLOCK_WATCH",
        "1",
        "resident table words read a shadow's home, and those of words other code may change are watched: refilled when one changed (4.28)",
    ),
    s(
        "SIR_CLOCK_COPYIN",
        "1",
        "the kernel's record words are not cleared before the call's copy in stores them (4.28)",
    ),
    s(
        "SIR_CLOCK_RECORD",
        "1",
        "the hot path's instance words as a record (4.17); on by default (4.31)",
    ),
    s(
        "SIR_CLOCK_HOME",
        "0",
        "the record's words kept in the kernel's instance from call to call: no copy in or \
         back on a call; the fallback loop and the `init` functions take them back first (4.31); \
         off by default: code outside the module would read stale words (4.34)",
    ),
    s(
        "SIR_CLOCK_WRITE_THROUGH",
        "1",
        "the record's words kept in the kernel's instance from call to call and written \
         through: copied in where the kernel refills, the ones the loop stores copied back \
         after every call, so the program's words stay current (4.40); on by default (REQ-TC-1174)",
    ),
    s(
        "SIR_CLOCK_LAZY_SHADOWS",
        "0",
        "shadows not stored after every call: the fallback loop and the `init` functions \
         store them first (4.31); off by default, as `SIR_CLOCK_HOME` (4.34)",
    ),
    s(
        "SIR_CLOCK_PM",
        "0",
        "record and tables on the PM bus (4.18; a measuring aid)",
    ),
    s(
        "SIR_CLOCK_TABLE",
        "1",
        "0: exact rows, no difference tests (2.4)",
    ),
    s("SIR_CLOCK_ROWS", "0", "1: one compare a row (2.4)"),
    s(
        "SIR_CLOCK_FIRE",
        "0",
        "1: the guard fires on every sample (the factory WCET, 4.15)",
    ),
    s(
        "SIR_CLOCK_GAIN",
        "1",
        "a kernel kept only when its cost estimate beats today's loop (4.25); 0: always",
    ),
    s(
        "SIR_CLOCK_FIRE_RATE",
        "call",
        "the fires a sample the gain decision assumes, per mille; `call`: one fire a call of SIR_CLOCK_BLOCK samples (4.27)",
    ),
    s(
        "SIR_CLOCK_FIRE_RATES",
        "",
        "per loop: `func=rate,..` (per mille) over SIR_CLOCK_FIRE_RATE for the loop of `func` (4.27)",
    ),
    s(
        "SIR_CLOCK_UNPROFILED",
        "2",
        "a kernel at the default rate (none given, none measured) kept only when every sample \
         firing costs at most this many times the plain loop; `call`: no bound (4.30)",
    ),
    s(
        "SIR_CLOCK_PRESEARCH",
        "1",
        "the gain decision weighs what it can before the kernel search and skips the search of \
         a loop it would refuse whatever kernel is found (4.35); 0: every loop searched first",
    ),
    s(
        "SIR_CLOCK_BLOCK",
        "32",
        "the gain decision's samples a call of the loop's function (4.27: the block of the Faust harnesses)",
    ),
    s("SIR_CLOCK_ATTEMPTS", "40", "the engine's attempts a II"),
    s("SIR_CLOCK_STAGES", "3", "the stages an iteration may span"),
    s("SIR_CLOCK_SPILLS", "0", "the engine's spill rounds"),
    s(
        "SIR_CLOCK_CORE",
        "2",
        "the constructive core: 0 off, 1 before the searches, 2 alone (ksyn.md 5.5)",
    ),
    s(
        "SIR_CLOCK_EXACT",
        "0",
        "the exact times' effort in SAT conflicts (0 off)",
    ),
    s(
        "SIR_CLOCK_TF",
        "1",
        "lane stores as one conditional store on BTF",
    ),
    s(
        "SIR_CLOCK_MIN_II",
        "0",
        "the II the search starts at when above the bound",
    ),
    s(
        "SIR_CLOCK_WARM",
        "0",
        "the core's runs warm-started from the exact times",
    ),
    s(
        "SIR_CLOCK_CHAINS",
        "1",
        "index registers counted, laid out and addressed by the chains' steps",
    ),
    s(
        "SIR_CLOCK_CHOOSE",
        "0",
        "the core's register repairs as choices of the exact times",
    ),
    s("SIR_CLOCK_LEVELS", "0", "with the chains: level chains"),
    s(
        "SIR_CLOCK_SKEW",
        "0",
        "skew pairs in the kernel description: 1 the tail-1 form, 2 the tail-2 form (4.23)",
    ),
    s(
        "SIR_CLOCK_SKEW_LAZY",
        "0",
        "skew pairs also on plans with lazy words (a measurement setting, 4.23)",
    ),
    s(
        "SIR_CLOCK_PIN",
        "1",
        "float constants read by many statements pinned to registers in the kernel description \
         (4.32); on by default (4.31)",
    ),
    s(
        "SIR_CLOCK_PRUNE",
        "1",
        "a test's compare of a word's previous value dropped where the previous hot iteration \
         implies it (4.32); on by default (4.31)",
    ),
    s(
        "SIR_CLOCK_MODES",
        "1",
        "one kernel per mode: 1 a second kernel without the level tests, run while no \
         level is on at a call's entry (4.33, the default since 4.37); 2 that kernel alone (a \
         measuring setting)",
    ),
    s(
        "SIR_CLOCK_LEAVE",
        "1",
        "with SIR_CLOCK_MODES=1: the quiet kernel leaves after a fire that turns a mode on, \
         and the loop goes on in the plan's kernel from the next sample (4.36)",
    ),
    s(
        "SIR_CLOCK_JOBS",
        "4",
        "the IIs the engine's core searches at once, on as many threads; the kernel is the same \
         at any count (ksyn.md 5.8)",
    ),
    s(
        "SIR_CLOCK_AHEAD",
        "1",
        "a loop's quiet kernel searched ahead, on the threads its first kernel's search leaves \
         free; the kernel is the same either way (ksyn.md 5.13)",
    ),
    s(
        "SIR_CLOCK_EARLY",
        "1",
        "the kernel searches the gain decision's first compile asks for start then, in the \
         background on the threads the compiles before the search leave free; the kernel is \
         the same either way (ksyn.md 5.14)",
    ),
    s(
        "SIR_CLOCK_EFFORT",
        "6000",
        "the core's effort budget over the IIs from the bound, in millions of engine steps (0: \
         none); once spent the search keeps what it found (ksyn.md 5.8)",
    ),
    s(
        "SIR_CLOCK_SWING",
        "1",
        "the core's times from the swing scheduler (ksyn.md 5.5); on by default since its \
         kernels keep a guard's CALL out of a SHARC+ loop's last five instructions (4.31)",
    ),
    s(
        "SIR_CLOCK_REGP",
        "0",
        "with the swing times: planned second loads, every free one taken at once when the \
         pilot is far over the register file and the ops placed afresh (ksyn.md 5.9)",
    ),
    s(
        "SIR_CLOCK_DESCENT",
        "0",
        "with the swing times: the II descent, the IIs below the best schedule run again seeded \
         with its times placed again at the lower II, at most this many below it at a time \
         (ksyn.md 5.10, clocking.md 4.42); 0 off",
    ),
    Setting {
        core: &[(Core::SharcPlus, "1")],
        ..s(
            "SIR_CLOCK_UNPIN",
            "0",
            "also search each kernel's description with its pinned constants loaded from their \
             table entries, and keep the kernel with the shorter iteration (clocking.md 4.38); \
             on by default on the adsp-2156x only (REQ-TC-1180)",
        )
    },
    s(
        "SIR_CLOCK_LEAN_FIRE",
        "1",
        "with the fast fire path: a re-entering kernel's exact iteration keeps no callee-saved \
         data register, and the guard's shim saves a DAG register only where the compiled \
         routine writes it (clocking.md 4.39)",
    ),
    s(
        "SIR_CLOCK_LEAN_CALL",
        "1",
        "a kernel does not save a callee-saved register that every caller's frame saves and \
         no caller needs after the call (clocking.md 4.41); on by default (REQ-TC-1175)",
    ),
];

/// Switches of code generation outside the clocking pipeline whose defaults may differ per
/// CPU, in the same form (REQ-TC-1334): read with [`switch_on`], which takes the CPU of
/// [`with_cpu`]. Each is on at `1`.
pub const CODEGEN: &[Setting] = &[
    s(
        "SHARC_CC_COST_SIM",
        "1",
        "the cost estimate counts what the simulator charges: issued words, mode writes, \
         whole-instruction hazards, taken branches, the SHARC+ conflicting fetch \
         (docs/perf.md, REQ-TC-1311)",
    ),
    s(
        "SHARC_CC_PAR_FUNCS",
        "1",
        "the functions of a module compiled at once, on up to SIR_CLOCK_JOBS threads; the \
         output is the one of one thread (REQ-TC-1390)",
    ),
    s(
        "SHARC_CC_PAR_ORDERS",
        "1",
        "a function's second register order compiled on a thread of its own while the first \
         goes on, when a place among SIR_CLOCK_JOBS is free; the output is the same \
         (REQ-TC-1392)",
    ),
    s(
        "SHARC_CC_PAR_TRIALS",
        "1",
        "a variant choice's independent finishes (the close rotations, the finishing orders) \
         of a function of 400 instructions and more on the free places among SIR_CLOCK_JOBS; \
         the output is the same (REQ-TC-1394)",
    ),
    s(
        "SHARC_CC_ROT_CLOSE",
        "1",
        "close rotation choices are finished both ways (REQ-TC-1332)",
    ),
    s(
        "SHARC_CC_MUL_DIST",
        "0",
        "the post-pack reorder and the modulo scheduler keep a multiplication away from the \
         instruction that wrote both its operands (REQ-TC-1333)",
    ),
    s(
        "SIR_LOOP_TRIPS",
        "1",
        "the cycle estimate counts a loop's expected trips and entry share from the branch \
         hints; steady copies' entry and re-entry tests get such hints (REQ-TC-1351); on by \
         default (REQ-TC-1353)",
    ),
    s(
        "SHARC_CC_IMM_FLOW",
        "1",
        "a repeated immediate load is dropped when its register holds the value on every path \
         to it, not only in straight-line code (REQ-TC-1350); on by default (REQ-TC-1353)",
    ),
    s(
        "SHARC_CC_IMM_REUSE",
        "0",
        "with SHARC_CC_IMM_FLOW, an immediate load whose value another data register holds \
         goes, and its readers read that register (REQ-TC-1350)",
    ),
    s(
        "SHARC_CC_COST_FIXUP",
        "0",
        "the cycle estimate counts a division fix-up's conditional call behind a compute as the \
         conditional branch it is (REQ-TC-1352)",
    ),
    Setting {
        core: &[(Core::Sharc214xx, "1"), (Core::Sharc2137x, "1")],
        ..s(
            "SHARC_CC_PM_ENTRY",
            "0",
            "the cycle estimate counts the first miss of a PM-bus conflict the instruction cache \
             holds once per entry of the outermost loop that holds it (REQ-TC-1370); on by \
             default on classic SHARC (REQ-TC-1372)",
        )
    },
    Setting {
        core: &[(Core::Sharc214xx, "1"), (Core::Sharc2137x, "1")],
        ..s(
            "SHARC_CC_WINDOW_LOOP",
            "0",
            "an index window may take a register other code of the function uses when its loop \
             leaves it free (REQ-TC-1371); on by default on classic SHARC (REQ-TC-1372)",
        )
    },
    s(
        "SHARC_CC_MODE_FILL",
        "1",
        "a DAG MODIFY fills the slot after a SIMD toggle (REQ-TC-1280)",
    ),
    s(
        "SHARC_CC_POSTMOD_PAST",
        "1",
        "post-modify folding past other pointer steps (REQ-TC-1281)",
    ),
    s(
        "SIR_SHARE_OFFSETS",
        "1",
        "delay-line taps of one write position share `x + c` (REQ-TC-1282)",
    ),
    Setting {
        core: &[
            (Core::SharcPlus, "1"),
            (Core::Sharc214xx, "1"),
            (Core::Sharc2137x, "1"),
        ],
        ..s(
            "SIR_STEADY_REENTRY",
            "0",
            "a steady-state copy is entered after the first iterations (REQ-TC-1283); on by \
             default on the adsp-2156x (REQ-TC-1335) and, with loop-local index windows, on the \
             classic SHARC cores (REQ-TC-1372)",
        )
    },
];

// TRLC-LINKS: REQ-TC-943, REQ-TC-1334
/// The setting `name` of [`SETTINGS`] or [`CODEGEN`].
fn find(name: &str) -> Option<&'static Setting> {
    // Passes ask for a switch per instruction: the table is searched once.
    static BY_NAME: OnceLock<BTreeMap<&'static str, &'static Setting>> = OnceLock::new();
    let table = || SETTINGS.iter().chain(CODEGEN).rev();
    let by_name = BY_NAME.get_or_init(|| table().map(|x| (x.name, x)).collect());
    by_name.get(name).copied()
}

thread_local! {
    /// The CPU of the compilation on this thread ([`with_cpu`]).
    static CPU: std::cell::Cell<Option<Cpu>> = const { std::cell::Cell::new(None) };
}

// TRLC-LINKS: REQ-TC-1334
/// Runs `f` compiling for `cpu` on this thread: [`switch_on`] takes its defaults (sharc-cc
/// sets it with its target).
pub fn with_cpu<T>(cpu: Cpu, f: impl FnOnce() -> T) -> T {
    let old = CPU.with(|c| c.replace(Some(cpu)));
    let r = f();
    CPU.with(|c| c.set(old));
    r
}

// TRLC-LINKS: REQ-TC-1334
/// Whether switch `name` ([`SETTINGS`] or [`CODEGEN`]) is on, `1`, for the CPU of
/// [`with_cpu`] (its default when the variable is not set).
///
/// # Panics
///
/// When `name` is in neither table.
pub fn switch_on(name: &str) -> bool {
    text_in(name, CPU.with(std::cell::Cell::get)) == "1"
}

thread_local! {
    /// Values set for this thread by [`with`], over the environment and the defaults.
    static OVER: std::cell::RefCell<Vec<(&'static str, &'static str)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-949
/// Runs `f` with setting `name` at `value` on this thread, whatever the environment says
/// (a driver's second compile without the pass, sharc-cc `clockgain`).
///
/// # Panics
///
/// When `name` is not in [`SETTINGS`] or [`CODEGEN`].
pub fn with<T>(name: &'static str, value: &'static str, f: impl FnOnce() -> T) -> T {
    assert!(find(name).is_some(), "{name} is not a setting");
    OVER.with(|o| o.borrow_mut().push((name, value)));
    struct Pop;
    impl Drop for Pop {
        // TRLC-LINKS: REQ-TC-943
        fn drop(&mut self) {
            OVER.with(|o| o.borrow_mut().pop());
        }
    }
    let _pop = Pop;
    f()
}

/// What this thread's settings are besides the environment: the CPU of [`with_cpu`] and the
/// values of [`with`], innermost last ([`scope`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scope {
    cpu: Option<Cpu>,
    over: Vec<(&'static str, &'static str)>,
}

// TRLC-LINKS: REQ-TC-1390
/// This thread's [`Scope`], for work on another thread that must read the settings this one
/// reads ([`with_scope`]).
pub fn scope() -> Scope {
    Scope {
        cpu: CPU.with(std::cell::Cell::get),
        over: OVER.with(|o| o.borrow().clone()),
    }
}

// TRLC-LINKS: REQ-TC-1390
/// Runs `f` with the settings of `s` ([`scope`]) on this thread, as the thread it was taken on
/// had them.
pub fn with_scope<T>(s: &Scope, f: impl FnOnce() -> T) -> T {
    let cpu = CPU.with(|c| c.replace(s.cpu));
    let over = OVER.with(|o| std::mem::replace(&mut *o.borrow_mut(), s.over.clone()));
    struct Back(Option<Cpu>, Vec<(&'static str, &'static str)>);
    impl Drop for Back {
        // TRLC-LINKS: REQ-TC-1390
        fn drop(&mut self) {
            CPU.with(|c| c.set(self.0));
            OVER.with(|o| *o.borrow_mut() = std::mem::take(&mut self.1));
        }
    }
    let _back = Back(cpu, over);
    f()
}

// TRLC-LINKS: REQ-TC-943
/// The value of setting `name`: a value [`with`] set on this thread, else its environment
/// variable, else its default (the one of no particular CPU: see [`value_on`]).
///
/// # Panics
///
/// When `name` is not in [`SETTINGS`] or [`CODEGEN`] (a programming error: every setting has a default).
pub fn value(name: &str) -> String {
    value_in(name, None)
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1180
/// The value of setting `name` when compiling for `cpu`: as [`value`], with the default
/// of `cpu` where the table gives one.
///
/// # Panics
///
/// When `name` is not in [`SETTINGS`] or [`CODEGEN`].
pub fn value_on(name: &str, cpu: Cpu) -> String {
    value_in(name, Some(cpu))
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1180
/// The value of setting `name`, with the default of `cpu` if one is given.
fn value_in(name: &str, cpu: Option<Cpu>) -> String {
    text_in(name, cpu).into_owned()
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1180
/// [`value_in`] without a copy of a default or of a value set by [`with`].
fn text_in(name: &str, cpu: Option<Cpu>) -> Cow<'static, str> {
    let Some(d) = find(name) else {
        panic!("{name} is not a setting");
    };
    let over = OVER.with(|o| o.borrow().iter().rev().find(|x| x.0 == name).map(|x| x.1));
    if let Some(v) = over {
        return Cow::Borrowed(v);
    }
    std::env::var(name).map_or_else(|_| Cow::Borrowed(d.default_on(cpu)), Cow::Owned)
}

// TRLC-LINKS: REQ-TC-943
/// Whether switch `name` is on: its value is `1`.
pub fn on(name: &str) -> bool {
    text_in(name, None) == "1"
}

// TRLC-LINKS: REQ-TC-943
/// Whether switch `name` is not off: its value is not `0` (a switch that is on unless
/// turned off).
pub fn not_off(name: &str) -> bool {
    text_in(name, None) != "0"
}

// TRLC-LINKS: REQ-TC-943
/// Number `name`: its value, else its default when the value is not a number.
pub fn number(name: &str) -> u32 {
    number_in(name, None)
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1180
/// Number `name` when compiling for `cpu`: as [`number`], with the default of `cpu`
/// where the table gives one.
pub fn number_on(name: &str, cpu: Cpu) -> u32 {
    number_in(name, Some(cpu))
}

// TRLC-LINKS: REQ-TC-943, REQ-TC-1180
/// Number `name`, with the default of `cpu` if one is given.
fn number_in(name: &str, cpu: Option<Cpu>) -> u32 {
    let d = find(name);
    let default = d.and_then(|d| d.default_on(cpu).parse().ok()).unwrap_or(0);
    value_in(name, cpu).parse().unwrap_or(default)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The default of setting `name` in the table.
    fn default(name: &str) -> &'static str {
        SETTINGS.iter().find(|x| x.name == name).unwrap().default
    }

    // TRLC-LINKS: REQ-TC-944, REQ-TC-1080, REQ-TC-1092, REQ-TC-1120, REQ-TC-1152, REQ-TC-1174, REQ-TC-1175
    /// The flip (clocking.md 4.34): the master switch on, kept words and lazy shadows off,
    /// the unprofiled bound at 2; the decision before the search on (4.35); two kernels for a
    /// loop with level tests (4.37); the lean fire (4.39).
    #[test]
    fn the_defaults_are_the_flip() {
        let want = [
            ("SIR_CLOCK", "1"),
            ("SIR_CLOCK_KERNEL", "1"),
            ("SIR_CLOCK_HOME", "0"),
            ("SIR_CLOCK_LAZY_SHADOWS", "0"),
            ("SIR_CLOCK_UNPROFILED", "2"),
            ("SIR_CLOCK_MODES", "1"),
            ("SIR_CLOCK_LEAVE", "1"),
            ("SIR_CLOCK_PRESEARCH", "1"),
            ("SIR_CLOCK_LEAN_FIRE", "1"),
            ("SIR_CLOCK_WRITE_THROUGH", "1"),
            ("SIR_CLOCK_LEAN_CALL", "1"),
        ];
        for (name, value) in want {
            assert_eq!(default(name), value, "{name}");
        }
    }

    // TRLC-LINKS: REQ-TC-1335
    /// The code-generation defaults: the cost terms the simulator charges, close rotation
    /// choices, filled toggles, post-modify past pointer steps and shared offsets on every
    /// CPU, steady re-entry on the adsp-2156x only, the multiplier-operand distance off.
    #[test]
    fn the_codegen_defaults() {
        let at = |name: &str, cpu| {
            let d = CODEGEN.iter().find(|x| x.name == name).unwrap();
            d.default_on(Some(cpu))
        };
        for cpu in Cpu::ALL {
            for name in [
                "SHARC_CC_COST_SIM",
                "SHARC_CC_ROT_CLOSE",
                "SHARC_CC_MODE_FILL",
                "SHARC_CC_POSTMOD_PAST",
                "SIR_SHARE_OFFSETS",
            ] {
                assert_eq!(at(name, cpu), "1", "{name} {cpu:?}");
            }
            assert_eq!(at("SHARC_CC_MUL_DIST", cpu), "0", "{cpu:?}");
        }
        assert_eq!(at("SIR_STEADY_REENTRY", Cpu::Adsp2156x), "1");
    }

    // TRLC-LINKS: REQ-TC-1372
    /// Re-entry, loop-local index windows and the first misses of cached PM conflicts are on
    /// on the adsp-2146x; on the adsp-2156x the two compiler switches stay off.
    #[test]
    fn the_2146x_reentry_window_and_first_miss_defaults() {
        let at = |name: &str, cpu| {
            let d = CODEGEN.iter().find(|x| x.name == name).unwrap();
            d.default_on(Some(cpu))
        };
        for name in [
            "SIR_STEADY_REENTRY",
            "SHARC_CC_WINDOW_LOOP",
            "SHARC_CC_PM_ENTRY",
        ] {
            for cpu in [Cpu::Adsp2146x, Cpu::Adsp2137x, Cpu::Adsp21489] {
                assert_eq!(at(name, cpu), "1", "{cpu}: {name}");
            }
        }
        assert_eq!(at("SIR_STEADY_REENTRY", Cpu::Adsp2156x), "1");
        assert_eq!(at("SHARC_CC_WINDOW_LOOP", Cpu::Adsp2156x), "0");
        assert_eq!(at("SHARC_CC_PM_ENTRY", Cpu::Adsp2156x), "0");
    }

    // TRLC-LINKS: REQ-TC-1353
    /// The control-flow immediates and the loop hints in the estimate are on on every CPU;
    /// immediate reuse across registers stays off.
    #[test]
    fn the_immediate_and_loop_trip_defaults() {
        let at = |name: &str, cpu| {
            let d = CODEGEN.iter().find(|x| x.name == name).unwrap();
            d.default_on(Some(cpu))
        };
        for cpu in Cpu::ALL {
            assert_eq!(at("SHARC_CC_IMM_FLOW", cpu), "1", "{cpu:?}");
            assert_eq!(at("SIR_LOOP_TRIPS", cpu), "1", "{cpu:?}");
            assert_eq!(at("SHARC_CC_IMM_REUSE", cpu), "0", "{cpu:?}");
        }
    }

    // TRLC-LINKS: REQ-TC-1334
    /// A code-generation switch reads its table default, gives way to a set value on this
    /// thread, and takes the CPU of `with_cpu`.
    #[test]
    fn a_codegen_switch_reads_the_table() {
        let name = "SHARC_CC_ROT_CLOSE";
        let d = CODEGEN.iter().find(|x| x.name == name).unwrap();
        if std::env::var_os(name).is_none() {
            for cpu in Cpu::ALL {
                let want = d.default_on(Some(cpu)) == "1";
                assert_eq!(with_cpu(cpu, || switch_on(name)), want, "{cpu:?}");
            }
        }
        with(name, "1", || assert!(switch_on(name)));
        with(name, "0", || assert!(!switch_on(name)));
        assert!(CODEGEN
            .iter()
            .all(|x| !SETTINGS.iter().any(|y| y.name == x.name)));
    }

    // TRLC-LINKS: REQ-TC-1180
    /// The unpinned second search is on by default on the adsp-2156x only (clocking.md 4.38).
    #[test]
    fn unpin_is_on_by_default_on_the_2156x_only() {
        let x = SETTINGS
            .iter()
            .find(|x| x.name == "SIR_CLOCK_UNPIN")
            .unwrap();
        assert_eq!(x.default_on(Some(Cpu::Adsp2156x)), "1");
        assert_eq!(x.default_on(Some(Cpu::Adsp2146x)), "0");
        assert_eq!(x.default_on(None), "0");
    }

    // TRLC-LINKS: REQ-TC-1180
    /// A CPU's default gives way to a value set (here on the thread, as the environment),
    /// and a setting without CPU defaults reads the same on every CPU.
    #[test]
    fn a_cpu_default_gives_way_to_a_set_value() {
        for cpu in Cpu::ALL {
            with("SIR_CLOCK_UNPIN", "0", || {
                assert_eq!(number_on("SIR_CLOCK_UNPIN", cpu), 0);
            });
            with("SIR_CLOCK_UNPIN", "1", || {
                assert_eq!(value_on("SIR_CLOCK_UNPIN", cpu), "1");
            });
            assert_eq!(
                value_on("SIR_CLOCK_LEAN_CALL", cpu),
                value("SIR_CLOCK_LEAN_CALL")
            );
        }
        if std::env::var_os("SIR_CLOCK_UNPIN").is_none() {
            assert_eq!(number_on("SIR_CLOCK_UNPIN", Cpu::Adsp2156x), 1);
            assert_eq!(number_on("SIR_CLOCK_UNPIN", Cpu::Adsp2146x), 0);
            assert_eq!(number("SIR_CLOCK_UNPIN"), 0);
        }
    }
}
