// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The budget file, the generated docs/perf.md table and the oracles themselves: a budget
//! lowered by hand fails, an edited table row fails, an injected miscompile is caught by the
//! x86 oracle.

use sharc_bench::budget::{self, Accepted, Budgets};
use sharc_bench::{check, first_diff, host, kernel, sim, Set, KERNELS};

const PERF_MD: &str = include_str!("../../../docs/perf.md");

fn budgets() -> Budgets {
    Budgets::parse(include_str!("../budgets.toml")).expect("budgets.toml")
}

/// Every kernel has a budget in every set, and nothing else does.
// TRLC-LINKS: REQ-TC-071
#[test]
fn budgets_cover_every_kernel() {
    let b = budgets();
    for set in Set::ALL {
        for k in KERNELS {
            assert!(
                b.get(set, k.file).is_some(),
                "no {} budget for {}",
                set.name(),
                k.file
            );
        }
    }
    for (set, f) in b.0.keys() {
        assert!(
            kernel(f).is_some(),
            "{} budget for unknown kernel {}",
            set.name(),
            f
        );
    }
    assert_eq!(b.0.len(), Set::ALL.len() * KERNELS.len());
}

/// The docs/perf.md table is the one generated from budgets.toml.
// TRLC-LINKS: REQ-TC-071
#[test]
fn perf_md_matches_budgets() {
    let want = budgets().perf_table(KERNELS);
    let got = budget::current_table(PERF_MD).expect("bench markers in docs/perf.md");
    assert!(
        got == want,
        "docs/perf.md bench table differs from budgets.toml; regenerate it with \
         `cargo run -p sharc-bench --release -- --update-budgets`\nexpected:\n{}",
        want
    );
}

/// An edited row of the generated table is detected.
// TRLC-LINKS: REQ-TC-071
#[test]
fn edited_perf_md_row_detected() {
    let b = budgets();
    let table = b.perf_table(KERNELS);
    let md = budget::splice(PERF_MD, &table).unwrap();
    assert_eq!(budget::current_table(&md), Some(table.as_str()));
    let a = b.get(Set::O2, "fir128.c").unwrap();
    let edited = md.replacen(&budget::group(a.cycles), &budget::group(a.cycles - 1), 1);
    assert_ne!(budget::current_table(&edited), Some(table.as_str()));
}

/// A budget lowered by hand below the measurement fails; the accepted value passes. Its row
/// is one measurement of the code measured now (`--update-budgets`): lowering one field of
/// it fails on that code even within the margin.
// TRLC-LINKS: REQ-TC-071
#[test]
fn lowered_budget_fails() {
    let k = kernel("chorus.c").unwrap();
    let m = check(k, Set::O2).unwrap();
    let acc = budgets().get(Set::O2, k.file).unwrap();
    assert_eq!(budget::judge(acc, m), Ok(None));
    let lowered = Accepted {
        cycles: m.cycles * 100 / 110,
        ..acc
    };
    assert!(budget::judge(lowered, m).is_err());
    let one_field = Accepted {
        stack: m.stack.saturating_sub(1),
        ..acc
    };
    if acc.code == m.code {
        assert!(budget::judge(one_field, m).is_err());
    }
}

/// A miscompile injected into the compiled code (every float addition of the chorus
/// block function turned into a subtraction, as a wrong opcode choice would) changes the simulator's
/// result, and the x86 oracle reports it.
// TRLC-LINKS: REQ-TC-071
#[test]
fn x86_oracle_catches_injected_miscompile() {
    let k = kernel("chorus.c").unwrap();
    let x86 = host::run(k.src, k.file, k.out).unwrap();
    let good = sim::run((k.src, k.file), (k.out, 0), &Set::O2.opts()).unwrap();
    assert_eq!(first_diff(&x86, &good.out), None);
    let flip = |name: &str, asm: String| {
        if name != k.file {
            return asm;
        }
        let f = asm
            .find("_md_process:")
            .expect("md_process in the assembly");
        let e = f + asm[f..]
            .find("_bench_init:")
            .expect("bench_init after md_process");
        assert!(
            asm[f..e].contains(" + F"),
            "no float addition in md_process"
        );
        format!(
            "{}{}{}",
            &asm[..f],
            asm[f..e].replace(" + F", " - F"),
            &asm[e..]
        )
    };
    let bad = sim::run_edited((k.src, k.file), (k.out, 0), (&Set::O2.opts(), &flip))
        .expect("the edited program runs");
    assert!(
        first_diff(&x86, &bad.out).is_some(),
        "the injected miscompile was not caught"
    );
}
