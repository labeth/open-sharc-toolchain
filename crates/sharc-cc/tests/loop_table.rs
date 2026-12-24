// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Counted loops over the whole table of what decides their number of rounds: comparison, sign,
//! step, first value and bound (arguments or constants at the edges of the value range), a bound
//! that the loop changes, what uses the counter, and the ways into and round the test
//! (`looptab`). Every loop runs in the simulator with values around its edges and gives what the
//! interpreter gives on the unoptimised IR; a loop of thousands of millions of rounds is stopped
//! early, and the count of its hardware loop is compared with the arithmetic one.
//!
//! `SHARC_CC_LOOP_SEEDS=n` runs n tables (default 1), `SHARC_CC_LOOP_SEED0` sets the first.

#[path = "looptab/mod.rs"]
mod looptab;
#[path = "rgen/mod.rs"]
mod rgen;
mod simrun;

use looptab::{table, Case, Loop};
use sharc_cc::driver::{parse_args, runtime_opts, to_asm, Opts};
use sir::interp::Val;
use std::sync::OnceLock;

/// Loops of one program.
const UNIT: usize = 120;
/// Instructions after which a loop that never seems to end is stopped.
const STEPS: u32 = 700;
/// Instructions of the interpreter that every loop of few rounds needs less than.
const FUEL: u64 = 20_000;

/// The program of `loops`: one function each, and `entry(k, a, n, m, d)`, which calls number k.
fn program(loops: &[Loop]) -> String {
    let functions: String = loops
        .iter()
        .enumerate()
        .map(|(k, l)| l.function(k))
        .collect();
    let names: Vec<String> = (0..loops.len()).map(|k| format!("f{k}")).collect();
    format!(
        "typedef unsigned int u;\nvolatile u seen;\nu p[8];\n\
         __attribute__((noinline)) static void stop(void) {{ for (;;) seen; }}\n{functions}\
         static u (*const all[])(u, u, u, u) = {{ {} }};\n\
         u entry(u k, u a, u n, u m, u d)\n{{\nfor (u j = 0; j < 8; j++) p[j] = 0;\n\
         u h = all[k](a, n, m, d);\nfor (u j = 0; j < 8; j++) h = h * 33u + p[j];\nreturn h;\n}}\n",
        names.join(", ")
    )
}

/// What the interpreter gives for case `c` of loop `k`; `None`: it runs on and on.
fn expected(m: &sir::Module, k: usize, c: &Case) -> Option<u32> {
    let mut it = sir::Interp::new(m);
    it.fuel = FUEL;
    let args = c.args(k as u32).map(Val::W);
    match it.call("_entry", &args) {
        Ok(Some(Val::W(h))) => Some(h),
        Err(_) if it.fuel == 0 => None,
        other => panic!("interpreter: {other:?}"),
    }
}

/// A compiled program and the simulator that holds it.
struct Machine {
    linked: simrun::Linked,
    sim: sharc::Sharc,
    ready: bool,
}

/// How a call in the simulator went.
#[derive(Debug, PartialEq)]
enum Ran {
    Returned(u32),
    /// Still running; with the count of the hardware loop it got into, if it did.
    RunsOn(Option<u32>),
}

impl Machine {
    fn new(asm: &str, o: &Opts) -> Machine {
        let linked = simrun::build_for(asm, "_entry", o.cpu).unwrap();
        let sim = simrun::load(&linked.exe).unwrap();
        Machine {
            linked,
            sim,
            ready: true,
        }
    }

    /// Calls loop `k` with the values of `c` and stops after `most` instructions.
    fn call(&mut self, k: usize, c: &Case, most: u32) -> Ran {
        if !self.ready {
            self.sim = simrun::load(&self.linked.exe).unwrap();
        }
        let (args, stack) = simrun::layout(&c.args(k as u32).map(Val::W), &[sir::Type::U32; 5], 5);
        let at = |name: &str| self.linked.sym(name);
        self.sim.write_dm32(at("__t_args"), &args).unwrap();
        self.sim
            .write_dm32(at("__t_nstack"), &[stack as u32])
            .unwrap();
        self.sim.core.pc = at("_start");
        self.sim.core.idle = false;
        let (mut steps, mut long) = (0, None);
        while !self.sim.core.idle && steps < most {
            self.sim.step(&mut sharc::NullBus).unwrap();
            steps += 1;
            long = long.or(self.long_count());
        }
        self.ready = self.sim.core.idle;
        if !self.ready {
            return Ran::RunsOn(long);
        }
        Ran::Returned(self.sim.read_dm32(at("__t_ret")).unwrap())
    }

    /// The count of the hardware loop just entered, if it is not one of the few rounds that
    /// `entry` itself makes.
    fn long_count(&self) -> Option<u32> {
        let top = self.sim.core.loop_top()?;
        (top.count > looptab::MOST).then_some(top.count)
    }
}

/// The run-time helpers for the processor of `o`, as the driver builds them.
fn helpers(o: &Opts) -> &'static str {
    static TEXTS: [OnceLock<String>; 2] = [OnceLock::new(), OnceLock::new()];
    TEXTS[usize::from(o.cpu.has_dp())].get_or_init(|| {
        let o = Opts {
            cpu: o.cpu,
            ..runtime_opts()
        };
        to_asm(libsharc_rt::RT_C, "rt.c", &o).unwrap()
    })
}

/// Compiled loops with what they are compared with.
struct Unit<'a> {
    loops: &'a [Loop],
    reference: sir::Module,
    machine: Machine,
}

/// How many cases ran: of few rounds, of many, and those of many that hardware counted.
type Ran3 = [usize; 3];

impl Unit<'_> {
    fn new<'a>(loops: &'a [Loop], o: &Opts) -> Unit<'a> {
        let src = program(loops);
        let asm = to_asm(&src, "loops.c", o).unwrap();
        Unit {
            loops,
            reference: sharc_cc::c_lower(&src, "loops.c", o).unwrap(),
            machine: Machine::new(&format!("{asm}\n{}", helpers(o)), o),
        }
    }

    /// Runs loop `k` with the values of `c`, which must go as in the interpreter.
    fn check(&mut self, k: usize, c: &Case) -> Ran3 {
        let l = &self.loops[k];
        let want = expected(&self.reference, k, c);
        let most = if want.is_some() { 100 * STEPS } else { STEPS };
        let got = self.machine.call(k, c, most);
        let right = match (want, &got) {
            (Some(w), Ran::Returned(g)) => w == *g,
            (None, Ran::RunsOn(count)) => l.may_count(c, *count),
            _ => false,
        };
        assert!(
            right,
            "want {want:?}, {:?}, got {got:?} for {c:x?} of\n{}",
            c.rounds,
            l.function(k)
        );
        let counted = matches!(got, Ran::RunsOn(Some(_)));
        [want.is_some(), want.is_none(), counted].map(usize::from)
    }
}

/// Runs every loop of table `seed` compiled with `o`.
fn check_table(seed: u64, o: &Opts) -> Ran3 {
    let mut ran = [0; 3];
    for loops in table(seed).chunks(UNIT) {
        let mut unit = Unit::new(loops, o);
        let cases = loops.iter().enumerate();
        for (k, c) in cases.flat_map(|(k, l)| l.cases.iter().map(move |c| (k, c))) {
            let one = unit.check(k, c);
            ran = std::array::from_fn(|j| ran[j] + one[j]);
        }
    }
    ran
}

/// Every table with the options `flags`.
fn check_tables(flags: &[&str]) {
    let get = |name: &str, or: u64| std::env::var(name).map_or(or, |s| s.parse().unwrap());
    let first = get("SHARC_CC_LOOP_SEED0", 1);
    let args = [&["-S", "loops.c"], flags].concat();
    let o = parse_args(&args.iter().map(|a| a.to_string()).collect::<Vec<_>>()).unwrap();
    for seed in first..first + get("SHARC_CC_LOOP_SEEDS", 1) {
        let ran = check_table(seed, &o);
        println!("table {seed} {flags:?}: few, many, many counted by hardware: {ran:?}");
        let enough = [8000, 1000, 180].iter().zip(ran).all(|(l, n)| n >= *l);
        assert!(enough, "too few cases");
    }
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-621
#[test]
fn every_kind_of_counted_loop_for_speed() {
    check_tables(&["-O2"]);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-621
#[test]
fn every_kind_of_counted_loop_for_size() {
    check_tables(&["-Os"]);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-621
#[test]
fn every_kind_of_counted_loop_for_speed_on_the_2156x() {
    check_tables(&["-O2", "-mcpu=adsp-2156x"]);
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-621
#[test]
fn every_kind_of_counted_loop_for_size_on_the_2156x() {
    check_tables(&["-Os", "-mcpu=adsp-2156x"]);
}
