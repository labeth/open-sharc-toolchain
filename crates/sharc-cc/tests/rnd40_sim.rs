// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Placement of the MODE1 RND32 switches of 40-bit float code (`sharc_cc::rndmode`): loops
//! and branches of `__f40` and `float` operations give, on the `sharc` simulator of both
//! CPUs, the bits of the interpreter (`sir::arith`'s 40-bit model); a loop whose float
//! operations are all 40-bit has no MODE1 write; cycle budgets of a dot product and a biquad.

mod rnd40_programs;

use rnd40_programs::{sources, HEAD, PROGRAMS};
use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;

const CPUS: [Cpu; 2] = [Cpu::Adsp2146x, Cpu::Adsp2156x];

fn opts(cpu: Cpu, opt_size: bool) -> Opts {
    Opts {
        cpu,
        opt_size,
        ..Default::default()
    }
}

/// The lines of the loops of `asm`: from each label to the last jump back to it, and from each
/// `DO` to its end label.
fn loops(asm: &str) -> Vec<Vec<&str>> {
    let lines: Vec<&str> = asm.lines().map(str::trim).collect();
    let body = |(k, l): (usize, &&str)| {
        if let Some((_, to)) = l.split_once(", DO ") {
            let end = format!("{}:", to.split(' ').next()?);
            let e = lines.iter().position(|x| *x == end)?;
            // The last instruction stands behind the end label.
            return Some(lines[k + 1..=e + 1].to_vec());
        }
        let label = l.strip_suffix(':')?;
        let back =
            |x: &&str| x.contains("JUMP") && x.trim_end_matches(';').split(' ').any(|w| w == label);
        let e = lines.iter().rposition(back).filter(|e| *e > k)?;
        Some(lines[k + 1..=e].to_vec())
    };
    lines.iter().enumerate().filter_map(body).collect()
}

/// Words of results of one program.
const WORDS: usize = 96;

/// The sources by reference, as sharc-bench takes them.
fn refs(all: &[(String, String)]) -> Vec<(&str, &str)> {
    all.iter().map(|s| (s.0.as_str(), s.1.as_str())).collect()
}

// TRLC-LINKS: REQ-TC-1540, REQ-TC-1541, REQ-TC-1542
/// All programs in one, against the interpreter, on both CPUs with -O2 and -Os.
#[test]
fn loops_of_both_types_round_as_the_model() {
    let all = sources(PROGRAMS);
    let words = (WORDS * PROGRAMS.len()) as u32;
    let want = sharc_bench::interp_checked(&refs(&all), words, false).unwrap();
    for (cpu, size) in CPUS.into_iter().flat_map(|c| [(c, false), (c, true)]) {
        let o = opts(cpu, size);
        let got = sharc_bench::sim::run_sources(&refs(&all), (words, 0), (&o, &|_, a| a)).unwrap();
        for (k, (name, ..)) in PROGRAMS.iter().enumerate() {
            let at = k * WORDS..(k + 1) * WORDS;
            assert!(want[at.clone()].iter().any(|w| *w != 0), "{name}");
            let diff = sharc_bench::first_diff(&want[at.clone()], &got.out[at]);
            assert_eq!(diff, None, "{name} on {cpu:?}, -Os {size}");
        }
    }
}

// TRLC-LINKS: REQ-TC-1541
/// These programs show a wrong mode: without the switches to 40 bits their results differ.
#[test]
fn a_missing_switch_shows() {
    let all = sources(&PROGRAMS[..3]);
    let o = opts(Cpu::Adsp2146x, false);
    let drop = |name: &str, asm: String| match name {
        "p0.c" => asm.replace("BIT CLR MODE1 0x10000;", "NOP;"),
        _ => asm,
    };
    let run = |edit: sharc_bench::sim::AsmEdit| {
        sharc_bench::sim::run_sources(&refs(&all), (288, 0), (&o, edit))
            .unwrap()
            .out
    };
    let (good, bad) = (run(&|_, a| a), run(&drop));
    assert_ne!(good[..WORDS], bad[..WORDS]);
    assert_eq!(good[WORDS..], bad[WORDS..]);
}

// TRLC-LINKS: REQ-TC-1540
#[test]
fn loops_of_40_bit_operations_have_no_switch() {
    for (name, _, code) in PROGRAMS.iter().filter(|p| p.1) {
        for cpu in CPUS {
            let src = format!("{HEAD}{code}\n");
            let asm = sharc_cc::driver::to_asm(&src, "p.c", &opts(cpu, false)).unwrap();
            no_switch_in_loops(name, &asm);
        }
    }
}

// TRLC-LINKS: REQ-TC-1540, REQ-TC-1544
/// Cycles of 48 elements of a dot product of `float` arrays summed in 40 bits and of a biquad
/// with 40-bit coefficients and state, over those of an empty function in the same program.
/// The same loops in `float` take 118 and 667 (ADSP-2146x), 121 and 858 (ADSP-2156x).
#[test]
fn a_dot_product_and_a_biquad_keep_their_budgets() {
    let cycles = |program, cpu| {
        let all = sources(&[program]);
        let o = opts(cpu, false);
        let run = sharc_bench::sim::run_sources(&refs(&all), (96, 0), (&o, &|_, a| a)).unwrap();
        run.cycles
    };
    let empty = CPUS.map(|cpu| cycles(("empty", true, "void run(void) { }"), cpu));
    for (name, budgets) in [("dot", [125, 135]), ("biquad", [541, 692])] {
        let program = *PROGRAMS.iter().find(|p| p.0 == name).unwrap();
        for ((cpu, budget), empty) in CPUS.into_iter().zip(budgets).zip(empty) {
            let c = cycles(program, cpu) - empty;
            eprintln!("{name} on {cpu:?}: {c} cycles (budget {budget})");
            assert!(
                c <= budget,
                "{name} on {cpu:?}: {c} cycles, budget {budget}"
            );
        }
    }
}

/// No loop of `run` writes RND32.
fn no_switch_in_loops(name: &str, asm: &str) {
    let run = asm.split_once("\n_run:").unwrap().1;
    let all = loops(run);
    assert!(!all.is_empty(), "{name}: no loop\n{run}");
    for l in all {
        let switch = l.iter().find(|x| x.contains("MODE1 0x10000"));
        assert_eq!(switch, None, "{name}:\n{}", l.join("\n"));
    }
}
