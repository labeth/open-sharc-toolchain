// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Measured SHARC+ cycles of the benchmark kernels: every kernel at -O2, scheduled for the
//! ADSP-2146x and for SHARC+, runs on the simulator's SHARC+ core (`Sharc::set_cpu`, selected
//! by the ELF flags in `simrun::load`), assembled and linked as `-mcpu=adsp-2156x` links: the
//! ADSP-21569 memory map and the SHARC+ run-time library. Both results must equal the sir
//! interpreter bit for bit, and the SHARC+ schedule must not take more cycles in total than the
//! 2146x one.
//!
//! Print the table with `-- --ignored --nocapture`; docs/sharc-plus.md holds the accepted one.

use sharc_bench::{first_diff, interp, parallel, threads, Kernel, Set, KERNELS};
use sharc_isa::target::Cpu;

/// `bench_run()` cycles on the SHARC+ core of `k` scheduled for `cpu`.
fn cycles(k: &Kernel, cpu: Cpu, want: &[u32]) -> Result<u64, String> {
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Set::O2.opts()
    };
    let run = sharc_bench::sim::run_on_sharc_plus((k.src, k.file), k.out, &o)?;
    match first_diff(want, &run.out) {
        Some(d) => Err(format!("{} scheduled for {cpu}: {d}", k.file)),
        None => Ok(run.cycles),
    }
}

/// (2146x schedule, SHARC+ schedule) cycles of `k`.
fn both(k: &Kernel) -> Result<(u64, u64), String> {
    let want = interp((k.src, k.file), k.out, (false, false))?;
    Ok((
        cycles(k, Cpu::Adsp2146x, &want)?,
        cycles(k, Cpu::Adsp2156x, &want)?,
    ))
}

// TRLC-LINKS: REQ-TC-095
#[test]
#[ignore = "weekly: about 20 minutes on the step-tier SHARC+ core (cargo test -p sharc-bench -- --ignored)"]
fn sharc_plus_cycles() {
    let res = parallel(KERNELS, threads(), both);
    eprintln!("| kernel | 2146x schedule | SHARC+ schedule | change |\n|---|---|---|---|");
    let (mut a, mut p) = (0, 0);
    let mut fails = Vec::new();
    for (k, r) in KERNELS.iter().zip(res) {
        match r {
            Ok((x, y)) => {
                let pct = (y as f64 / x as f64 - 1.0) * 100.0;
                eprintln!("| `{}` | {x} | {y} | {pct:+.1} % |", k.file);
                (a, p) = (a + x, p + y);
            }
            Err(e) => fails.push(e),
        }
    }
    eprintln!(
        "| total | {a} | {p} | {:+.1} % |",
        (p as f64 / a as f64 - 1.0) * 100.0
    );
    assert!(fails.is_empty(), "{}", fails.join("\n"));
    assert!(p <= a, "SHARC+ schedules {p} > 2146x schedules {a} cycles");
}

/// (E2-active, F1-active) SHARC+ cycles of `k`: scheduled for SHARC+, with `-mno-f1-loops`
/// and with the assembler's F1-active loops (sharc_as::loops rule F).
fn e2_f1(k: &Kernel) -> Result<(u64, u64), String> {
    let want = interp((k.src, k.file), k.out, (false, false))?;
    let run = |no_f1_loops: bool| {
        let o = sharc_cc::driver::Opts {
            cpu: Cpu::Adsp2156x,
            no_f1_loops,
            ..Set::O2.opts()
        };
        let r = sharc_bench::sim::run_on_sharc_plus((k.src, k.file), k.out, &o)?;
        match first_diff(&want, &r.out) {
            Some(d) => Err(format!("{} (F1 loops {}): {d}", k.file, !no_f1_loops)),
            None => Ok(r.cycles),
        }
    };
    Ok((run(true)?, run(false)?))
}

// TRLC-LINKS: REQ-TC-095, REQ-TC-131
/// F1-active loops (PRM 4-31..4-37): the SHARC+ schedule with every counter loop E2-active
/// (`-mno-f1-loops`) against the assembler's F1-active marking. Both results equal the sir
/// interpreter, and F1-active loops never cost cycles. The gain is only visible on a simulator
/// that charges the eleven-cycle E2 exit flush (table 4-41) and takes the mode from bit 23.
#[test]
#[ignore = "weekly: about 20 minutes on the step-tier SHARC+ core (cargo test -p sharc-bench -- --ignored)"]
fn sharc_plus_f1_loops() {
    let res = parallel(KERNELS, threads(), e2_f1);
    eprintln!("| kernel | E2-active loops | F1-active loops | change |\n|---|---|---|---|");
    let (mut a, mut p) = (0, 0);
    let mut fails = Vec::new();
    for (k, r) in KERNELS.iter().zip(res) {
        let (x, y) = match r {
            Ok(v) => v,
            Err(e) => {
                fails.push(e);
                continue;
            }
        };
        let pct = (y as f64 / x as f64 - 1.0) * 100.0;
        eprintln!("| `{}` | {x} | {y} | {pct:+.1} % |", k.file);
        (a, p) = (a + x, p + y);
        if y > x {
            fails.push(format!("{}: F1-active loops {y} > E2 {x} cycles", k.file));
        }
    }
    eprintln!(
        "| total | {a} | {p} | {:+.1} % |",
        (p as f64 / a as f64 - 1.0) * 100.0
    );
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

// TRLC-LINKS: REQ-TC-092, REQ-TC-095
/// A SHARC+ run is laid out as `-mcpu=adsp-2156x` links (sharc-ld/mem/adsp21569.mem): with
/// either schedule all code in L1 block 0 (ISA 0x90000-0x97FFF), internal data in blocks 1-3
/// below the caches, SHARC+ ELF flags; and the kernel the 21469 layout faulted on
/// (wavenet_layers, data past 2156x block 1) runs with the interpreter's result.
#[test]
fn sharc_plus_runs_use_the_21569_map() {
    let k = sharc_bench::kernel("wavenet_layers.c").expect("kernel");
    let want = interp((k.src, k.file), k.out, (false, false)).expect("interp");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let o = sharc_cc::driver::Opts {
            cpu,
            ..Set::O2.opts()
        };
        let main = "void bench_run(void);\nint main(void) { bench_run(); return 7; }\n";
        let srcs = [(k.file, k.src), ("main.c", main)];
        let exe = sharc_bench::sim::build_for_plus_core(&srcs, &o).expect("link");
        assert_eq!(exe.flags & 0xFF, sharc_obj::EF_SHARC_PLUS);
        let placed = exe
            .sections
            .iter()
            .filter(|s| s.flags.alloc && !s.data.is_empty());
        for sec in placed {
            assert!(in_21569_l1(sec), "{cpu}: {} at {:#x}", sec.name, sec.addr);
        }
    }
    assert_eq!(cycles(k, Cpu::Adsp2156x, &want).map(|_| ()), Ok(()));
}

/// Whether `sec` lies inside the ADSP-21569 L1 blocks of sharc-ld/mem/adsp21569.mem: code in
/// block 0 (ISA 0x90000-0x97FFF), data in blocks 1-3 below the caches.
fn in_21569_l1(sec: &sharc_obj::Section) -> bool {
    let end = sec.addr + sec.data.len() as u32 - 1;
    let blocks: &[(u32, u32)] = match sec.width {
        sharc_obj::Width::W48 => &[(0x9_0000, 0x9_7FFF)],
        _ => &[
            (0xB_0000, 0xB_AFFF),
            (0xC_0000, 0xC_6FFF),
            (0xE_0000, 0xE_6FFF),
        ],
    };
    blocks.iter().any(|(a, b)| sec.addr >= *a && end <= *b)
}

// TRLC-LINKS: REQ-TC-162, REQ-TC-163
/// The kernels whose SHARC+ builds had a fix-up CALL among the last five instructions of a
/// loop (PRM 4-41) compile for SHARC+ at -O2 and assemble as compiler output
/// (`.strict_loop_tails`: such a CALL is an error there).
#[test]
fn sharc_plus_kernels_keep_calls_out_of_loop_tails() {
    let o = sharc_cc::driver::Opts {
        cpu: Cpu::Adsp2156x,
        ..Set::O2.opts()
    };
    for file in ["lstm_cell.c", "wavenet_layers.c", "piano_longit.c"] {
        let k = sharc_bench::kernel(file).expect("kernel");
        let asm = sharc_cc::driver::to_asm(k.src, k.file, &o).expect("compile");
        assert!(asm.starts_with("    .strict_loop_tails;"), "{file}");
        let ao = sharc_as::Options {
            cpu: Cpu::Adsp2156x,
            ..Default::default()
        };
        let (obj, d) = sharc_as::assemble_str(k.file, &asm, &ao);
        assert!(obj.is_some(), "{file}: {:?}", d.errors);
        let tail = |w: &&String| w.contains("last five") || w.contains("IF NOT LCE");
        assert_eq!(d.warnings.iter().find(tail), None, "{file}");
    }
}
