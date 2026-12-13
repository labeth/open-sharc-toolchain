// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Exact timing of an emitted kernel (docs/design/ksyn.md section 4): the function's words,
//! assembled and decoded, run through an issue model along the executed path (straight code,
//! the hardware loop `loops` times, the guard call not taken, the return). Every instruction
//! takes one cycle plus its stalls (ADSP-2146x: `sharc_wcet::pipe`, PGR 4-109..4-120; SHARC+:
//! [`crate::timing_plus`], PRM tables 4-36..4-43), the PM-bus conflict with the fetch of a
//! later instruction and the conflict cache (`Machine::pm_conflict`), mode register writes,
//! the flush of a delayed branch and of a loop exit. Stall values come from
//! `sharc_isa::machine`; the per-instruction cycles are the simulator's per-address cycles
//! (the differential test, REQ-TC-783).

use sharc_isa::machine::Machine;
use sharc_isa::target::{Core, Cpu, PlusOp, TInsn};
use sharc_isa::{Kind, Space};
use sharc_wcet::pipe::{self, PipeState};

use crate::timing_plus::Hist;
use sharc_isa::btb::{Branch, Btb};

/// A function's decoded instructions at their addresses.
#[derive(Clone, Debug)]
pub struct Code {
    pub cpu: Cpu,
    /// Address of the first instruction.
    pub base: u32,
    pub insns: Vec<TInsn>,
}

/// Where code runs: its CPU and the address of its first instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct At {
    pub cpu: Cpu,
    pub base: u32,
}

/// How a run goes: the hardware loop's passes, the k-th conditional call taken when
/// `taken[k]` (returning to the next instruction), and the address the function returns to
/// (the fetch after the return's delay slots).
#[derive(Clone, Copy, Debug)]
pub struct Course<'a> {
    pub loops: u32,
    pub taken: &'a [bool],
    pub ret: u32,
}

/// The cycles of one run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Run {
    /// Per executed instruction: (address, cycles).
    pub trace: Vec<(u32, u32)>,
    pub cycles: u64,
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-784
/// Assemble kernel text `asm` for `cpu` (loop rules checked) and decode the function `sym`
/// (to the end of `.text`), placed at `at`.
pub fn code(asm: &str, sym: &str, at: At) -> Result<Code, String> {
    let opts = sharc_as::Options {
        cpu: at.cpu,
        ..Default::default()
    };
    let (obj, diag) = sharc_as::assemble_str("kernel.s", asm, &opts);
    let obj = obj.ok_or_else(|| diag.errors.join("\n"))?;
    let (k, sec) = obj
        .sections
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == ".text")
        .ok_or("no .text section")?;
    let start = obj
        .symbols
        .iter()
        .find(|s| s.name == sym && s.section == sharc_obj::SymSection::Sec(k))
        .ok_or_else(|| format!("no function {sym}"))?
        .value as usize;
    let mut c = decode(&sec.data[start..], at)?;
    for t in &mut c.insns {
        unlinked_data(&mut t.insn);
    }
    Ok(c)
}

// TRLC-LINKS: REQ-TC-783
/// Decode linked instruction words placed at `at`.
pub fn decode(words: &[u64], at: At) -> Result<Code, String> {
    let insns = words
        .iter()
        .map(|w| sharc_isa::target::decode(*w, Space::Isa, at.cpu).map_err(|e| format!("{e:?}")))
        .collect::<Result<_, _>>()?;
    Ok(Code {
        cpu: at.cpu,
        base: at.base,
        insns,
    })
}

/// Where unlinked absolute data addresses are taken to be: internal memory, as the
/// kernel's blocks are placed (an unrelocated address is a section offset, which would read
/// as a peripheral register).
const DATA_BASE: u32 = 0x8_0000;

// TRLC-LINKS: REQ-TC-783
/// Move the unrelocated absolute data addresses of `insn` into internal memory.
fn unlinked_data(insn: &mut sharc_isa::Insn) {
    for mv in insn.mv.iter_mut().flatten() {
        if let sharc_isa::Addr::Abs(a) = &mut mv.addr {
            *a += DATA_BASE;
        }
    }
}

/// One executed instruction of a path given from outside (the symbolic run's trace,
/// [`crate::symx::Ctl::trace`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    /// Instruction index in the function.
    pub idx: usize,
    /// A branch taken there.
    pub taken: bool,
    /// The counter loop that terminates there: its DO's index and passes.
    pub exit: Option<(usize, u32)>,
    /// In the last three instructions of a running loop.
    pub tail3: bool,
}

/// The executed path: instruction indexes in order.
#[derive(Default)]
struct Path {
    steps: Vec<usize>,
    /// Per step: the counter loop that terminates there (its DO's index and passes).
    exits: Vec<Option<(usize, u32)>>,
    /// Per step: a conditional branch taken there.
    called: Vec<bool>,
    /// Per step: in the last three instructions of a running loop.
    tail3: Vec<bool>,
    /// Per step: the passes of the counter loop a DO there starts.
    dos: Vec<Option<u32>>,
}

impl Path {
    // TRLC-LINKS: REQ-TC-783, REQ-TC-820
    /// The path of `steps`.
    fn of(steps: &[Step]) -> Path {
        let exits: Vec<Option<(usize, u32)>> = steps.iter().map(|s| s.exit).collect();
        // a DO's passes: those of the next exit of its loop
        let dos = (0..steps.len())
            .map(|k| {
                exits[k..]
                    .iter()
                    .flatten()
                    .find(|e| e.0 == steps[k].idx)
                    .map(|e| e.1)
            })
            .collect();
        Path {
            steps: steps.iter().map(|s| s.idx).collect(),
            exits,
            called: steps.iter().map(|s| s.taken).collect(),
            tail3: steps.iter().map(|s| s.tail3).collect(),
            dos,
        }
    }
}

/// Steps beyond which a path is refused (a kernel that does not return).
const MAX_STEPS: usize = 4_000_000;

/// A running counter loop: DO index, top, end, passes left.
type Loop = (usize, usize, usize, u32);

// TRLC-LINKS: REQ-TC-783
/// The path of `code` along course `c`: sequential, the hardware loop, the taken calls,
/// ending after the unconditional (return) branch and its delay slots.
fn path(code: &Code, c: Course) -> Result<Path, String> {
    let mut p = Path::default();
    let (mut pc, mut lp, mut tail, mut calls) = (0usize, None::<Loop>, None::<u32>, 0usize);
    loop {
        let insn = &code
            .insns
            .get(pc)
            .ok_or("the path leaves the function")?
            .insn;
        if p.steps.len() == MAX_STEPS {
            return Err("no return".into());
        }
        p.steps.push(pc);
        tail = return_tail(tail, insn);
        let call = matches!(insn.kind, Kind::Branch { call: true, .. }) && !insn.cond.is_true();
        p.called.push(call && c.taken.get(calls) == Some(&true));
        calls += usize::from(call);
        let started = loop_start(insn, pc, c.loops);
        p.dos.push(started.map(|_| c.loops));
        lp = started.or(lp);
        p.tail3
            .push(lp.is_some_and(|l| (pc..pc + 3).contains(&l.2)));
        let (next, exit) = loop_step(pc, &mut lp);
        p.exits.push(exit.map(|d| (d, c.loops)));
        if tail == Some(0) {
            return Ok(p);
        }
        pc = next;
    }
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-784
/// The delay slots left after the return when `insn` runs, `tail` before it: counting
/// down once the return (an unconditional indirect jump) has run, else 2 at a delayed one,
/// 0 at another.
pub(crate) fn return_tail(tail: Option<u32>, insn: &sharc_isa::Insn) -> Option<u32> {
    match (tail, insn.kind) {
        (Some(n), _) => Some(n.saturating_sub(1)),
        (
            None,
            Kind::Branch {
                db,
                call: false,
                target: sharc_isa::Target::Indirect { .. },
                ..
            },
        ) if insn.cond.is_true() => Some(2 * u32::from(db)),
        (None, _) => None,
    }
}

// TRLC-LINKS: REQ-TC-783
/// The counter loop the DO `insn` at `pc` starts, running `loops` passes.
fn loop_start(insn: &sharc_isa::Insn, pc: usize, loops: u32) -> Option<Loop> {
    let Kind::Do { rel, .. } = insn.kind else {
        return None;
    };
    Some((pc, pc + 1, pc.wrapping_add_signed(rel as isize), loops))
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-841
/// The cycles a counter loop's DO `insn` adds, the loop running `loops` passes: the set-up of
/// a body of 1, 2 or 4 instructions and a short body below its minimum count (PGR 4-119,
/// 4-59 table 4-16; `Extra::ShortCounterLoopSetup`, `Machine::short_loop_extra`, as
/// sharc-wcet's `do_cost` and the simulator's `exec_do`).
fn do_setup(m: &dyn Machine, insn: &sharc_isa::Insn, loops: u32) -> u32 {
    let Kind::Do { rel, .. } = insn.kind else {
        return 0;
    };
    let len = i64::from(rel);
    let setup = if matches!(len, 1 | 2 | 4) {
        m.extra(sharc_isa::machine::Extra::ShortCounterLoopSetup)
    } else {
        0
    };
    setup + m.short_loop_extra(len, i64::from(loops))
}

// TRLC-LINKS: REQ-TC-783
/// The instruction after `pc` with the running loop `lp` (updated), and the DO of the loop
/// that terminates at `pc`.
fn loop_step(pc: usize, lp: &mut Option<Loop>) -> (usize, Option<usize>) {
    match *lp {
        Some((d, top, end, left)) if pc == end && left > 1 => {
            *lp = Some((d, top, end, left - 1));
            (top, None)
        }
        Some((d, _, end, _)) if pc == end => {
            *lp = None;
            (pc + 1, Some(d))
        }
        _ => (pc + 1, None),
    }
}

/// The PM-bus conflict cache (sets by address bits, LRU ways).
struct ConflictCache {
    sets: Vec<Vec<u32>>,
    ways: usize,
}

impl ConflictCache {
    // TRLC-LINKS: REQ-TC-783
    fn new(m: &dyn Machine) -> Self {
        let c = m.pm_conflict();
        ConflictCache {
            sets: vec![Vec::new(); c.sets as usize],
            ways: c.ways as usize,
        }
    }

    // TRLC-LINKS: REQ-TC-783
    /// The stall of a conflicting fetch at `addr`: 0 on a hit (now most recent), else 1 and
    /// `addr` replaces the least recent entry.
    fn fetch(&mut self, addr: u32) -> u32 {
        let n = self.sets.len() as u32;
        let set = &mut self.sets[(addr % n) as usize];
        if let Some(k) = set.iter().position(|&a| a == addr) {
            set.remove(k);
            set.push(addr);
            return 0;
        }
        if set.len() == self.ways {
            set.remove(0);
        }
        set.push(addr);
        1
    }
}

// TRLC-LINKS: REQ-TC-783
/// Run `code` along course `c` (the called routine's own cycles not counted).
pub fn run(code: &Code, c: Course) -> Result<Run, String> {
    let p = path(code, c)?;
    Ok(time(code, &p, c.ret))
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// Run `code` along the executed `steps` (a path with re-entries and taken branches, from
/// the symbolic run), returning to `ret` (the routine's own cycles not counted).
pub fn run_steps(code: &Code, steps: &[Step], ret: u32) -> Run {
    time(code, &Path::of(steps), ret)
}

// TRLC-LINKS: REQ-TC-783
/// The cycles of path `p` of `code`, returning to `ret`.
fn time(code: &Code, p: &Path, ret: u32) -> Run {
    let mut t = Timer::new(code, ret);
    let mut out = Run::default();
    for (k, &i) in p.steps.iter().enumerate() {
        let cycles = t.cycles(p, k, out.cycles);
        out.cycles += u64::from(cycles);
        out.trace.push((code.base + i as u32, cycles));
    }
    out
}

/// The issue model along a path.
struct Timer<'c> {
    code: &'c Code,
    /// Where the function returns to.
    ret: u32,
    m: &'static dyn Machine,
    plus: bool,
    cache: ConflictCache,
    pipe: PipeState,
    hist: Hist,
    btb: Btb,
}

impl<'c> Timer<'c> {
    // TRLC-LINKS: REQ-TC-783
    fn new(code: &'c Code, ret: u32) -> Self {
        let m = code.cpu.machine();
        Timer {
            code,
            ret,
            m,
            plus: code.cpu.core() == Core::SharcPlus,
            cache: ConflictCache::new(m),
            pipe: PipeState::default(),
            hist: Hist::default(),
            btb: Btb::new(m),
        }
    }

    // TRLC-LINKS: REQ-TC-783
    /// The cycles of step `k` of path `p`, issued at cycle `now`.
    fn cycles(&mut self, p: &Path, k: usize, now: u64) -> u32 {
        let i = p.steps[k];
        let insn = &self.code.insns[i].insn;
        let stall = self.stall(insn, now);
        let mode = sharc_isa::machine::mode_write_extra(self.m, insn);
        let exit = p.exits[k].map_or(0, |(d, loops)| {
            loop_exit(self.code, (d, i), (loops, self.plus))
        });
        let setup = p.dos[k].map_or(0, |loops| do_setup(self.m, insn, loops));
        let cycles = 1 + stall + self.pm_stall(p, k) + mode + self.flow(p, k) + exit + setup;
        if self.plus {
            self.hist.record(insn, now + u64::from(stall));
        }
        cycles
    }

    // TRLC-LINKS: REQ-TC-783
    /// The data stalls of `insn` issued at cycle `now` (and the model's state after it).
    fn stall(&mut self, insn: &sharc_isa::Insn, now: u64) -> u32 {
        if self.plus {
            return self.hist.stall(insn, now);
        }
        let s = pipe::stalls_on(self.m, (insn, &self.pipe), false);
        self.pipe = self
            .pipe
            .push_on(self.m, pipe::info_on(self.m, insn, false));
        s
    }

    // TRLC-LINKS: REQ-TC-783
    /// The PM-bus conflict of step `k`: its fetch `distance` instructions later (along the
    /// path, or sequential) through the conflict cache.
    fn pm_stall(&mut self, p: &Path, k: usize) -> u32 {
        let i = p.steps[k];
        if !self.code.insns[i].insn.mv.iter().flatten().any(|mv| mv.pm) {
            return 0;
        }
        let conflict = self.m.pm_conflict();
        let d = conflict.distance as usize;
        let fetch = if conflict.follows_loop {
            self.fetch_ahead(p, k, d)
        } else {
            self.code.base + (i + d) as u32
        };
        self.cache.fetch(fetch)
    }

    // TRLC-LINKS: REQ-TC-783, REQ-TC-820
    /// The address the sequencer fetches `d` instructions after step `k`: along the path
    /// (loop wraps, delay slots, the return) up to a taken branch that is not delayed, then
    /// sequentially (it resolves later than the fetch, as the simulator's `conflict_fetch`).
    fn fetch_ahead(&self, p: &Path, k: usize, d: usize) -> u32 {
        let at = |j: usize| match p.steps.get(j) {
            Some(&x) => self.code.base + x as u32,
            None => self.ret + (j - p.steps.len()) as u32,
        };
        let jumped = |j: usize| {
            p.called.get(j) == Some(&true)
                && matches!(
                    self.code.insns[p.steps[j]].insn.kind,
                    Kind::Branch { db: false, .. }
                )
        };
        match (k + 1..k + d).find(|&j| jumped(j)) {
            Some(j) => at(j) + (k + d - j) as u32,
            None => at(k + d),
        }
    }

    // TRLC-LINKS: REQ-TC-783
    /// The lost cycles of step `k`'s branch through the machine's branch predictor
    /// (`sharc_isa::btb`; none on the 2146x: the taken branch's cost).
    fn flow(&mut self, p: &Path, k: usize) -> u32 {
        let i = p.steps[k];
        let pc = self.code.base + i as u32;
        btb_cost(
            &mut self.btb,
            &self.code.insns[i].insn,
            (pc, p.called[k], p.tail3[k]),
        )
    }
}

// TRLC-LINKS: REQ-TC-783
/// The lost cycles of a branch at `pc` through the branch predictor `btb`; `called`: a
/// conditional branch taken; `tail3`: in the last three instructions of a loop (not predicted,
/// PRM 4-13). A kernel's branch targets are fixed (target 0).
fn btb_cost(btb: &mut Btb, insn: &sharc_isa::Insn, (pc, called, tail3): (u32, bool, bool)) -> u32 {
    let Kind::Branch { db, ci, .. } = insn.kind else {
        return 0;
    };
    let conditional = !insn.cond.is_true();
    btb.resolve(&Branch {
        pc,
        taken: !conditional || called,
        target: 0,
        conditional,
        delayed: db,
        masked: ci || tail3,
    })
}

/// SHARC+: the flush of an E2-active counter loop's termination (PRM 4-35, table 4-41).
const E2_EXIT_FLUSH: u32 = 11;

// TRLC-LINKS: REQ-TC-783
/// The cycles of the termination of the counter loop of DO `d` ending at `end`, after
/// `loops` passes. ADSP-2146x: none; SHARC+: the E2 flush unless the loop runs F1-active
/// (mode bit `(F)`, at least eleven instructions fully unrolled, PRM 4-37).
fn loop_exit(code: &Code, (d, end): (usize, usize), (loops, plus): (u32, bool)) -> u32 {
    let len = (end - d) as u64;
    let f1 = code.insns[d].ext.op == PlusOp::F1Loop && len * u64::from(loops) >= 11;
    if plus && !f1 {
        E2_EXIT_FLUSH
    } else {
        0
    }
}

/// Iterations of the two calls [`steady`] times.
const STEADY_CALLS: [u32; 2] = [32, 64];

// TRLC-LINKS: REQ-TC-783
/// The cycles of a call of `n` iterations of kernel `k` of `cx` (guard not taken).
pub fn call_cycles(cx: &crate::prep::Ctx, k: &crate::emit::Kernel, n: u32) -> Result<u64, String> {
    let at = At {
        cpu: cx.m.cpu,
        base: 0,
    };
    let code = code(&k.asm, &format!("_{}", cx.d.name), at)?;
    let course = Course {
        loops: k.loops(n),
        taken: &[],
        ret: code.insns.len() as u32,
    };
    run(&code, course).map(|r| r.cycles)
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820, REQ-TC-859
/// The cycles of a call of `n` iterations of kernel `k` (schedule `s`) whose guard fires in
/// every iteration: an exit leaves the loop, calls the routine and enters again through the
/// prologue (docs/design/ksyn.md 3.6); a guard call calls the routine in place (3.7). The
/// routine's own cycles are not counted, nor its saving of the live registers
/// ([`save_cycles`]).
pub fn fire_cycles(
    cx: &crate::prep::Ctx,
    (s, k): (&crate::sched::Schedule, &crate::emit::Kernel),
    n: u32,
) -> Result<u64, String> {
    let steps = crate::validate::path(cx, (s, k), (n, &vec![true; n as usize]))?;
    let at = At {
        cpu: cx.m.cpu,
        base: 0,
    };
    let code = code(&k.asm, &format!("_{}", cx.d.name), at)?;
    Ok(run_steps(&code, &steps, code.insns.len() as u32).cycles)
}

// TRLC-LINKS: REQ-TC-859
/// The cycles a fired guard call's routine spends keeping kernel `k`'s live registers
/// (docs/design/ksyn.md 3.7): one store and one load per register of `Kernel::live`, one
/// instruction each (no pairing assumed). An exit has none live.
pub fn save_cycles(k: &crate::emit::Kernel) -> u64 {
    2 * u64::from(k.live.count_ones())
}

// TRLC-LINKS: REQ-TC-783
/// The cycles per iteration of kernel `k`'s loop: the difference of two calls over the
/// difference of their counts (whole cycles; `Err` when it is not whole).
pub fn steady(cx: &crate::prep::Ctx, k: &crate::emit::Kernel) -> Result<i64, String> {
    let [a, b] = STEADY_CALLS;
    let d = call_cycles(cx, k, b)? as i64 - call_cycles(cx, k, a)? as i64;
    let n = i64::from(b - a);
    if d % n == 0 {
        Ok(d / n)
    } else {
        Err(format!("{d} cycles for {n} iterations"))
    }
}
