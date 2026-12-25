// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Random-program differential tests: generated IR runs in the `sir` interpreter and as
//! compiled code in mirsim; results and memory must agree bit for bit.
//!
//! `SHARC_CC_SEEDS=n` runs more programs (default 300).

mod common;
mod rgen;
mod simrun;
use rgen::*;
use sir::interp::Val;
use sir::*;

/// The IR optimiser as the driver runs it: `sir::opt::optimize`, then the IR passes the
/// environment enables (`SHARC_CC_EGRAPH=1`: the e-graph optimiser; without this the random
/// tests never ran it, which is why a soak "with -fegraph" missed an application's chorus bug).
fn optimize(m: &mut Module) {
    let o = sharc_cc::driver::Opts::default();
    sharc_cc::optimize_with(m, &o, &sharc_cc::hooks::Active::for_opts(&o))
        .unwrap_or_else(|e| panic!("{}", e));
}

/// `red` of a fast-math build against the interpreter's (which adds in program order): each
/// sum within 2 gamma(k - 1) times its magnitude sum plus the flush-to-zero term, k the
/// largest number of terms (docs and bound: tests/fast_math.rs). Sums whose magnitude sum
/// is not finite are not compared (an infinite or NaN term makes the order visible).
fn red_agree(want: &[u32], got: &[u32]) -> Result<(), String> {
    let u = (2.0f64).powi(-24);
    let k = (RED_TERMS - 1) as f64;
    let gamma = k * u / (1.0 - k * u);
    for j in 0..RED_LOOPS as usize {
        let (s, ab) = (
            f32::from_bits(want[2 * j]) as f64,
            f32::from_bits(want[2 * j + 1]) as f64,
        );
        let g = f32::from_bits(got[2 * j]) as f64;
        if !ab.is_finite() || ab > 1e37 {
            continue;
        }
        let bd = (2.0 * gamma * ab + 2.0 * k * (2.0f64).powi(-126)) * 1.01;
        if (s - g).abs() > bd {
            return Err(format!(
                "reduction {}: {:e} vs {:e} (diff {:e} > bound {:e})",
                j,
                s,
                g,
                (s - g).abs(),
                bd
            ));
        }
        let gab = f32::from_bits(got[2 * j + 1]) as f64;
        if (ab - gab).abs() > bd {
            return Err(format!("magnitude sum {}: {:e} vs {:e}", j, ab, gab));
        }
    }
    Ok(())
}

/// `red` after `entry(args)` in mirsim, for the compiled (optimised) module.
fn mirsim_red(mo: &Module, args: &[Val]) -> Vec<u32> {
    let (lm, funcs) = sharc_cc::compile_mir(mo).unwrap();
    let mut sim = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    sim.call("entry", args, &[Type::I32, Type::F32]).unwrap();
    sim.read_global("red", RED_WORDS).unwrap()
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn random_programs_agree() {
    let n: u64 = std::env::var("SHARC_CC_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(300);
    let first: u64 = std::env::var("SHARC_CC_SEED0")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1);
    for seed in first..first + n {
        check_ir_seed(seed, mode());
    }
}

/// One random IR program: the interpreter, mirsim, the optimised IR; it must assemble.
fn check_ir_seed(seed: u64, md: Mode) {
    let m = gen_module_mode(seed, md);
    if let Err(e) = verify_module(&m) {
        panic!("seed {}: generator produced invalid IR: {}\n{}", seed, e, m);
    }
    assert_assembles(&m, seed);
    let mut r = Rng(seed + 77);
    for _ in 0..3 {
        let args = [Val::W(r.word()), Val::W(r.word())];
        let res = std::panic::catch_unwind(|| check_ir_args(&m, &args));
        assert!(
            res.is_ok(),
            "seed {} failed (rerun with SHARC_CC_SEED0={} SHARC_CC_SEEDS=1)",
            seed,
            seed
        )
    }
}

/// Everything emitted for the optimised `m` must also assemble (mirsim accepts forms
/// sharc-as rejects).
fn assert_assembles(m: &Module, seed: u64) {
    let mut mo = m.clone();
    optimize(&mut mo);
    let asm = sharc_cc::compile(&mo).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
    let o = sharc_cc::driver::Opts::default();
    if let Err(e) = sharc_cc::driver::assemble(&asm, "r.s", &o) {
        panic!("seed {}: does not assemble: {}\n{}", seed, e, asm);
    }
}

/// `m` with `args`: mirsim of the IR, of the optimised IR and with -fipa-ra agree with the
/// interpreter, and so do the fast-math reductions.
fn check_ir_args(m: &Module, args: &[Val]) {
    let globals = [("mem", MEM_WORDS), ("pmem", MEM_WORDS)];
    let a = common::Diff(m).check("entry", args, &globals);
    // The IR optimiser (which also exposes hardware-loop shapes) must not change the result
    // either.
    let mut mo = m.clone();
    optimize(&mut mo);
    verify_module(&mo).unwrap_or_else(|e| panic!("after opt: {}\n{}", e, mo));
    let b = common::Diff(&mo).check("entry", args, &globals);
    assert_eq!(a, b, "optimised IR differs");
    // Per-callee clobber sets (-fipa-ra): the caller of `leaf` may keep values in the
    // caller-saved registers `leaf` does not write; mirsim checks each call against the set.
    let c = common::with_ipra(|| common::Diff(&mo).check("entry", args, &globals));
    assert_eq!(a, c, "-fipa-ra differs");
    let mut it = Interp::new(m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.call("entry", args).unwrap();
    let want = it.read_global("red", RED_WORDS).unwrap();
    if let Err(e) = red_agree(&want, &mirsim_red(&mo, args)) {
        panic!("fast-math reductions: {}\n{}", e, mo);
    }
}

/// The assembly of sources of the run-time library as the driver builds them (-Os, hot helpers
/// at -O2).
fn rt_asm(sources: &[&str]) -> String {
    let o = sharc_cc::driver::runtime_opts();
    let asm = |src: &&str| sharc_cc::driver::to_asm(src, "rt.c", &o).unwrap();
    sources.iter().map(asm).collect()
}

/// The same random programs, compiled, linked with the C run-time helpers and run in the
/// `sharc` simulator; result and memory must equal the interpreter's.
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn random_programs_agree_in_simulator() {
    let n: u64 = std::env::var("SHARC_CC_SIM_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    let rt = rt_asm(&[libsharc_rt::RT_C]);
    let first: u64 = std::env::var("SHARC_CC_SIM_SEED0")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(5000);
    for seed in first..first + n {
        check_sim_seed(seed, mode(), &rt);
    }
}

/// One random program in the `sharc` simulator against the interpreter.
fn check_sim_seed(seed: u64, md: Mode, rt: &str) {
    {
        let m = gen_module_mode(seed, md);
        let mut mo = m.clone();
        optimize(&mut mo);
        let asm = sharc_cc::compile(&mo).unwrap();
        if let Ok(dir) = std::env::var("SHARC_CC_ASM_DIR") {
            let _ = std::fs::write(format!("{}/sim_{}.s", dir, seed), &asm);
            let _ = std::fs::write(format!("{}/sim_{}.sir", dir, seed), mo.to_string());
        }
        // Helpers the program calls come from rt.c; drop its duplicate .extern lines.
        let text = format!("{}\n{}", asm, rt);
        let l = simrun::build(&text, "entry").unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
        let mut r = Rng(seed + 77);
        for _ in 0..2 {
            let args = [Val::W(r.word()), Val::W(r.word())];
            let mut it = Interp::new(&m);
            let want = it.call("entry", &args).unwrap();
            let want_mem = it.read_global("mem", MEM_WORDS).unwrap();
            let tys = [Type::I32, Type::F32];
            let (w, ns) = simrun::layout(&args, &tys, 2);
            let (r0, _, _, s) =
                simrun::run(&l, &w, ns).unwrap_or_else(|e| panic!("seed {}: {}", seed, e));
            assert_eq!(Some(Val::W(r0)), want, "seed {} result", seed);
            let a = l.sym("mem");
            let got: Vec<u32> = (0..MEM_WORDS)
                .map(|k| s.read_dm32(a + k).unwrap())
                .collect();
            assert_eq!(got, want_mem, "seed {} memory", seed);
            // Fast-math reductions: the simulator runs the same code as mirsim (bit for
            // bit) and lies within the reassociation bound of the interpreter.
            let a = l.sym("red");
            let got: Vec<u32> = (0..RED_WORDS)
                .map(|k| s.read_dm32(a + k).unwrap())
                .collect();
            assert_eq!(got, mirsim_red(&mo, &args), "seed {} red: mirsim", seed);
            let want_red = it.read_global("red", RED_WORDS).unwrap();
            if let Err(e) = red_agree(&want_red, &got) {
                panic!("seed {}: {}", seed, e);
            }
        }
    }
}

/// Random programs of `f32` and `f40` values over loops, branches, returns and calls
/// (`rgen::f40`) on both CPUs: mirsim, with and without the IR optimiser, and for one program in
/// eight the simulator agree with the interpreter bit for bit. `SHARC_CC_F40_SEEDS=n` runs more.
// TRLC-LINKS: REQ-TC-1541
#[test]
fn random_f40_programs_agree() {
    let get = |name: &str, or: u64| std::env::var(name).map_or(or, |s| s.parse().unwrap());
    let first = get("SHARC_CC_F40_SEED0", 1);
    let rt = rt_asm(&[libsharc_rt::RT_C, libsharc_rt::RT40_C]);
    for seed in first..first + get("SHARC_CC_F40_SEEDS", 120) {
        let m = f40::gen_module(seed);
        verify_module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{m}"));
        let cpu = match seed % 2 {
            0 => sharc_isa::target::Cpu::Adsp2146x,
            _ => sharc_isa::target::Cpu::Adsp2156x,
        };
        let run = || check_f40_seed(&m, seed, seed.is_multiple_of(8).then_some(&rt));
        let res = std::panic::catch_unwind(|| sharc_cc::target::with(cpu, run));
        assert!(res.is_ok(), "f40 seed {seed} on {cpu:?} failed");
    }
}

/// One program of [`random_f40_programs_agree`]; in the simulator too with the run-time
/// library `rt`.
fn check_f40_seed(m: &Module, seed: u64, rt: Option<&String>) {
    let mut mo = m.clone();
    optimize(&mut mo);
    let mut r = Rng(seed + 77);
    for _ in 0..3 {
        let args = [Val::W(r.word()), Val::W(f40::moderate(&mut r))];
        let globals = [("mem", MEM_WORDS)];
        let a = common::Diff(m).check("entry", &args, &globals);
        let b = common::Diff(&mo).check("entry", &args, &globals);
        assert_eq!(a, b, "optimised IR differs");
        let Some(rt) = rt else { continue };
        let text = format!("{}\n{rt}", sharc_cc::compile(&mo).unwrap());
        let l = simrun::build_for(&text, "entry", sharc_cc::target::cpu()).unwrap();
        let (w, ns) = simrun::layout(&args, &[Type::I32, Type::F32], 2);
        let got = simrun::run(&l, &w, ns).unwrap().0;
        assert_eq!(got, a.0, "seed {seed}: simulator");
    }
}

/// Seeds the soak (scripts/soak.sh) found, each in the modes it failed in: IR 59410 and 74031
/// (-O2 and fast-math: a software-pipelined SIMD loop got a spill slot inside its SIMD
/// region, which moves two words), simulator 9312 (all modes: the instruction after `BIT CLR
/// MODE1 ALUSAT` still saturated, PGR effect latency).
// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn soak_regressions() {
    for (seed, md) in [
        (59410, Mode::O2),
        (59410, Mode::Fast),
        (74031, Mode::O2),
        (74031, Mode::Fast),
    ] {
        check_ir_seed(seed, md);
    }
    let rt = rt_asm(&[libsharc_rt::RT_C]);
    for md in [Mode::O2, Mode::Os, Mode::Fast] {
        check_sim_seed(9312, md, &rt);
    }
}
