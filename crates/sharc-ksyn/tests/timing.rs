// SPDX-License-Identifier: GPL-3.0-or-later
//! Differential timing test (REQ-TC-783): emitted kernels run on the `sharc` simulator, and the
//! engine's evaluator must give the simulator's cycles for every executed instruction of the
//! kernel function. Kernels: small descriptions of each statement class and seeded random
//! descriptions, on the ADSP-2146x and the ADSP-2156x. `KSYN_DIFF_KSD=a.ksd,b.ksd` adds
//! descriptions from files (e.g. the G1 kernels), searched with `KSYN_DIFF_ATTEMPTS`,
//! `KSYN_DIFF_SEED`, `KSYN_DIFF_SPAN` and `KSYN_DIFF_FIX` (knobs, as `KSYN_FIX`).
//! `KSYN_DIFF_TRACE=1` prints the first 60 steps of every compared run (address, simulator
//! and evaluator cycles, instruction).

use sharc::NullBus;
mod common;
#[path = "common/sim.rs"]
mod sim;

use common::{descriptions, failures, EXIT, EXIT1, RESID, RESID1};
use sharc_isa::target::Cpu;
use sharc_ksyn::emit::{emit, Kernel};
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search, timing, validate};
use sim::{link, link_routine, loaded, sym};

/// Iterations of each run.
const COUNT: u32 = 24;
/// A simulated call of the kernel function.
struct Sim {
    /// Per executed instruction of the function: (address, cycles).
    trace: Vec<(u32, u32)>,
    /// The address it returned to.
    ret: u32,
    /// Per execution of a guard branch (at the addresses `guards`): taken.
    taken: Vec<bool>,
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// Runs the program with the first stream's words `input` (else all 1.0); the function is
/// `[lo, hi)`, its guard branches at `guards`.
fn simulate(
    (exe, k): (&sharc_obj::Object, &Kernel),
    ((lo, hi), guards): ((u32, u32), &[u32]),
    input: Option<&[f32]>,
) -> Sim {
    let mut s = loaded(exe, k, COUNT);
    if let Some(words) = input {
        let bits: Vec<u32> = words.iter().map(|x| x.to_bits()).collect();
        s.write_dm32(sym(exe, "_buf0"), &bits).expect("input");
    }
    let mut sim = Sim {
        trace: Vec::new(),
        ret: 0,
        taken: Vec::new(),
    };
    let mut bus = NullBus;
    while !s.core.idle {
        let pc = s.core.pc;
        let c = s
            .step(&mut bus)
            .unwrap_or_else(|e| panic!("{e:?} at function + {}\n{}", pc.wrapping_sub(lo), k.asm));
        if guards.contains(&pc) {
            sim.taken.push(taken(k, (pc, s.core.pc), (lo, hi)));
        }
        if (lo..hi).contains(&pc) {
            sim.trace.push((pc, c));
            sim.ret = s.core.pc;
        }
    }
    sim
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-871
/// Whether the guard branch at `pc` of kernel `k` (function `lo..hi`) was taken, going to
/// `next`: an exit branches within the function, a guard call leaves it (not taken at a
/// loop's end, it goes back to the loop's top).
fn taken(k: &Kernel, (pc, next): (u32, u32), (lo, hi): (u32, u32)) -> bool {
    if k.exit {
        next != pc + 1
    } else {
        !(lo..hi).contains(&next)
    }
}

// TRLC-LINKS: REQ-TC-783
/// The instruction lines of function `func` of kernel `k` (labels alone left out).
fn insn_lines<'a>(k: &'a Kernel, func: &str) -> Vec<&'a str> {
    k.asm
        .split(&format!("{func}:\n"))
        .nth(1)
        .unwrap_or("")
        .lines()
        .filter(|l| !l.trim_end().ends_with(':'))
        .collect()
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// Indexes of the guard branches of function `func`: its conditional calls, and an exit
/// guard's branches to its fire code.
fn guard_lines(k: &Kernel, func: &str) -> Vec<u32> {
    (0..)
        .zip(insn_lines(k, func))
        .filter(|(_, l)| {
            let l = l.trim();
            l.starts_with("IF ") && (l.contains(" CALL ") || l.contains("_fire_"))
        })
        .map(|(n, _)| n)
        .collect()
}

// TRLC-LINKS: REQ-TC-783
/// The search budget of the differential runs (`KSYN_DIFF_*`).
fn budget() -> search::Budget {
    let env = |k: &str, v: u64| {
        std::env::var(k)
            .ok()
            .and_then(|x| x.parse().ok())
            .unwrap_or(v)
    };
    search::Budget {
        attempts: env("KSYN_DIFF_ATTEMPTS", 20) as u32,
        ii_span: env("KSYN_DIFF_SPAN", 16) as i32,
        seed: env("KSYN_DIFF_SEED", 3),
        stages: 1,
        climb: 0,
        fix: search::parse_fix(&std::env::var("KSYN_DIFF_FIX").unwrap_or_default()),
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-783
/// The guard routine's symbol of description `d` (empty without a guard).
fn guard_sym(d: &sharc_ksyn::desc::Desc) -> String {
    d.stmts
        .iter()
        .find_map(|s| match s {
            sharc_ksyn::desc::Stmt::Guard { sym, .. } => Some(sym.clone()),
            _ => None,
        })
        .unwrap_or_default()
}

// TRLC-LINKS: REQ-TC-783
/// The linked words of function `func` of kernel `k` in `exe`, decoded.
fn linked_code(
    exe: &sharc_obj::Object,
    k: &Kernel,
    (func, cpu): (&str, Cpu),
) -> Result<timing::Code, String> {
    let base = sym(exe, func);
    let n = timing::code(&k.asm, func, timing::At { cpu, base })?
        .insns
        .len();
    let text = exe
        .sections
        .iter()
        .find(|s| {
            s.width == sharc_obj::Width::W48
                && (s.addr..s.addr + s.data.len() as u32).contains(&base)
        })
        .ok_or("no code")?;
    let at = (base - text.addr) as usize;
    timing::decode(&text.data[at..at + n], timing::At { cpu, base })
}

// TRLC-LINKS: REQ-TC-783
/// Emits `text` for `cpu`, runs it on the simulator and the evaluator; `Err` names the first
/// instruction whose cycles differ.
fn differential(text: &str, cpu: Cpu) -> Result<(), String> {
    differential_with(text, (cpu, budget()), None)
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// As [`differential`] with search budget `b` and the first stream's words `input`; an exit
/// kernel's evaluator path is the symbolic run's with the guard firing where the simulator's
/// fired.
fn differential_with(
    text: &str,
    (cpu, b): (Cpu, search::Budget),
    input: Option<&[f32]>,
) -> Result<(), String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let f = search::search(&cx, b).ok_or(format!("{}: no schedule\n{text}", d.name))?;
    let k = emit(&cx, &f.sched)?;
    let func = format!("_{}", d.name);
    let exe = link(&k, (&func, &guard_sym(&d)), cpu);
    let code = linked_code(&exe, &k, (&func, cpu))?;
    let (base, hi) = (code.base, code.base + code.insns.len() as u32);
    let guards: Vec<u32> = guard_lines(&k, &func).iter().map(|n| base + n).collect();
    let r = simulate((&exe, &k), ((base, hi), &guards), input);
    let model = if k.exit {
        let steps = validate::path(&cx, (&f.sched, &k), (COUNT, &r.taken))?;
        timing::run_steps(&code, &steps, r.ret)
    } else {
        let course = timing::Course {
            loops: k.loops(COUNT),
            taken: &r.taken,
            ret: r.ret,
        };
        timing::run(&code, course)?
    };
    compare(&r.trace, &model.trace, (&k, &func, base))
        .map_err(|e| format!("{} {cpu:?} fired {:?}: {e}", d.name, fired(&r.taken)))
}

// TRLC-LINKS: REQ-TC-783
/// The iterations in which the guard fired.
fn fired(taken: &[bool]) -> Vec<usize> {
    (0..taken.len()).filter(|&n| taken[n]).collect()
}

// TRLC-LINKS: REQ-TC-783
/// The first step whose cycles differ between the simulator's trace `sim` and the
/// evaluator's `model`, with the instructions before it (from the text of kernel `k`).
fn compare(
    sim: &[(u32, u32)],
    model: &[(u32, u32)],
    (k, func, base): (&Kernel, &str, u32),
) -> Result<(), String> {
    let body = insn_lines(k, func);
    let line = |a: u32| body.get((a - base) as usize).map_or("?", |l| l.trim());
    if std::env::var_os("KSYN_DIFF_TRACE").is_some() {
        for (n, (s, m)) in sim.iter().zip(model).enumerate().take(60) {
            eprintln!("{n:3} {:#x} sim {} model {} {}", s.0, s.1, m.1, line(s.0));
        }
    }
    if let Some(n) = sim.iter().zip(model).position(|(s, m)| s != m) {
        let (s, m) = (sim[n], model[n]);
        let prev: Vec<&str> = sim[n.saturating_sub(3)..=n]
            .iter()
            .map(|x| line(x.0))
            .collect();
        return Err(format!(
            "step {n} at {:#x}: simulator {} cycles, evaluator {} ({:+}); {}",
            s.0,
            s.1,
            m.1,
            i64::from(m.1) - i64::from(s.1),
            prev.join(" | ")
        ));
    }
    if sim.len() != model.len() || sim.len() < COUNT as usize {
        return Err(format!("{} vs {} steps", sim.len(), model.len()));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-783
#[test]
fn evaluator_matches_simulator() {
    let mut texts = descriptions();
    if let Ok(list) = std::env::var("KSYN_DIFF_KSD") {
        texts.extend(
            list.split(',')
                .map(|p| std::fs::read_to_string(p).expect("reads")),
        );
    }
    let bad = failures(&texts, differential);
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-841
/// Kernels whose iterations span up to four stages (rotation point at time 1): the
/// evaluator gives the simulator's cycles through the prologue and epilogue passes, and
/// for the exit kernels with the guard never, always and sometimes firing.
#[test]
fn multi_stage_matches_simulator() {
    let b = search::Budget {
        stages: 4,
        fix: search::parse_fix("rotation=1"),
        ..budget()
    };
    let bad = failures(&descriptions(), |text, cpu| {
        differential_with(text, (cpu, b.clone()), None)
    });
    let some = [0, 1, 5, 6, 7, 11, 22, 23];
    let mut bad: Vec<String> = bad;
    for ((text, step), cpu) in [(EXIT, 2), (EXIT1, 1)]
        .into_iter()
        .flat_map(|c| [Cpu::Adsp2146x, Cpu::Adsp2156x].map(move |cpu| (c, cpu)))
    {
        let inputs = [Some(pattern(step, &[])), None, Some(pattern(step, &some))];
        bad.extend(
            inputs.iter().filter_map(|input| {
                differential_with(text, (cpu, b.clone()), input.as_deref()).err()
            }),
        );
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// The first stream's words of `step` words per iteration: 1.0 (the exit guard fires) in
/// the iterations of `fire`, 2.0 elsewhere.
fn pattern(step: usize, fire: &[u32]) -> Vec<f32> {
    let mut w = vec![2.0f32; sim::BUF as usize];
    for &n in fire {
        w[n as usize * step] = 1.0;
    }
    w
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820
/// Exit guards on both CPUs, at every rotation kind (the guard in the prologue or the
/// epilogue, its branch in the loop of the body's own or next iteration): the evaluator
/// gives the simulator's cycles when the guard never fires, always fires (every word 1.0),
/// and fires at the first, consecutive, middle, next-to-last and last iterations.
#[test]
fn exit_paths_match_simulator() {
    let some = [0, 1, 5, 6, 7, 11, 22, 23];
    let cpus = [Cpu::Adsp2146x, Cpu::Adsp2156x];
    let rots = ["rotation=0", "rotation=3", "rotation=99"];
    let cases = [(EXIT, 2), (EXIT1, 1)]
        .into_iter()
        .flat_map(|c| rots.map(move |r| (c, r)))
        .flat_map(|c| cpus.map(move |cpu| (c, cpu)));
    let mut bad = Vec::new();
    for (((text, step), rot), cpu) in cases {
        let b = search::Budget {
            fix: search::parse_fix(rot),
            ..budget()
        };
        let inputs = [Some(pattern(step, &[])), None, Some(pattern(step, &some))];
        bad.extend(inputs.iter().filter_map(|input| {
            let r = differential_with(text, (cpu, b.clone()), input.as_deref());
            r.err().map(|e| format!("{rot}: {e}"))
        }));
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-859, REQ-TC-871
/// Residual guard calls after the stores (docs/design/ksyn.md 3.7) on both CPUs, one stage
/// and up to three: the evaluator gives the simulator's cycles when the call never fires,
/// always fires, and fires at the first, consecutive, middle, next-to-last and last
/// iterations.
#[test]
fn residual_paths_match_simulator() {
    let some = [0, 1, 5, 6, 7, 11, 22, 23];
    let cpus = [Cpu::Adsp2146x, Cpu::Adsp2156x];
    let deep = search::Budget {
        stages: 3,
        fix: search::parse_fix("rotation=1"),
        ..budget()
    };
    let mut bad = Vec::new();
    for ((text, step), cpu) in [(RESID, 2), (RESID1, 1)]
        .into_iter()
        .flat_map(|c| cpus.map(move |cpu| (c, cpu)))
    {
        let inputs = [Some(pattern(step, &[])), None, Some(pattern(step, &some))];
        for b in [budget(), deep.clone()] {
            bad.extend(inputs.iter().filter_map(|input| {
                let r = differential_with(text, (cpu, b.clone()), input.as_deref());
                r.err().map(|e| format!("stages {}: {e}", b.stages))
            }));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// Data registers the C ABI has a callee keep (docs/abi.md).
const ABI_KEPT: [u8; 10] = [3, 5, 6, 7, 9, 10, 11, 13, 14, 15];

// TRLC-LINKS: REQ-TC-859, REQ-TC-871
/// A residual call's routine that inverts every data register outside `Kernel::live`, the
/// pins and the ABI's kept ones leaves the kernel's results as the empty routine does, on
/// both CPUs, one stage and three, the call always or sometimes firing: the live set is
/// all the kernel holds across the call.
#[test]
fn residual_fire_keeps_live_registers() {
    let some = [0, 1, 5, 6, 7, 11, 22, 23];
    let deep = search::Budget {
        stages: 3,
        fix: search::parse_fix("rotation=1"),
        ..budget()
    };
    let cases = [(RESID, 2), (RESID1, 1)]
        .into_iter()
        .flat_map(|c| [Cpu::Adsp2146x, Cpu::Adsp2156x].map(move |cpu| (c, cpu)))
        .flat_map(|c| [budget(), deep.clone()].map(move |b| (c, b)));
    let bad: Vec<String> = cases
        .filter_map(|(((text, step), cpu), b)| {
            let input = pattern(step, &some);
            clobber_differs(text, (cpu, b), &input)
        })
        .collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-859, REQ-TC-871
/// Kernel `text` on `cpu` with budget `b`: the results with the clobbering routine differ
/// from the empty routine's, the input all 1.0 (every call fires) or `some`.
fn clobber_differs(text: &str, (cpu, b): (Cpu, search::Budget), some: &[f32]) -> Option<String> {
    let d = ksd::parse(text).expect("parses");
    let cx = Ctx::new(&d, Model::new(cpu));
    let f = search::search(&cx, b).expect("schedules");
    let k = emit(&cx, &f.sched).expect("emits");
    let keeps = ABI_KEPT.iter().fold(k.live | cx.pinned, |m, r| m | 1 << r);
    let body: String = (0..16)
        .filter(|r| keeps >> r & 1 == 0)
        .map(|r| format!("    R{r} = NOT R{r};\n"))
        .chain(["    RTS;".to_string()])
        .collect();
    assert!(body.contains("NOT"), "nothing to clobber");
    let func = format!("_{}", d.name);
    let run = |body: &str, input: Option<&[f32]>| {
        let exe = link_routine(&k, (&func, &guard_sym(&d), body), cpu);
        memory(&exe, &k, input)
    };
    [None, Some(some)]
        .into_iter()
        .any(|input| run("    RTS;", input) != run(&body, input))
        .then(|| format!("{} {cpu:?} stages {}: results differ", d.name, k.spread + 1))
}

// TRLC-LINKS: REQ-TC-871
/// The words of every stream buffer and layout block after a call of `COUNT` iterations
/// of kernel `k` in program `exe` (first buffer `input`, else 1.0).
fn memory(exe: &sharc_obj::Object, k: &Kernel, input: Option<&[f32]>) -> Vec<u32> {
    let mut s = loaded(exe, k, COUNT);
    if let Some(words) = input {
        let bits: Vec<u32> = words.iter().map(|x| x.to_bits()).collect();
        s.write_dm32(sym(exe, "_buf0"), &bits).expect("input");
    }
    while !s.core.idle {
        s.step(&mut NullBus).expect("runs");
    }
    let bufs = sim::buffers(k);
    let inst = (sym(exe, "_inst"), sym(exe, "_inst_pm"));
    let places = (0..k.layout.blocks.len())
        .filter_map(|j| Some((sim::block_addr(k, j, inst)?, k.layout.blocks[j].words)));
    places
        .chain(bufs.iter().map(|b| (sym(exe, b), sim::BUF)))
        .flat_map(|(at, n)| {
            (0..n)
                .map(|a| s.read_dm32(at + a).expect("word"))
                .collect::<Vec<_>>()
        })
        .collect()
}
