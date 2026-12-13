// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Every benchmark kernel against every oracle and its cycle budget (README.md).
//!
//! `o2_kernels` and `fast_guards` run per push. `fast_and_os_kernels` (`-ffast-math` and
//! `-Os`) is ignored by default and runs weekly (`cargo test -p sharc-bench -- --ignored`).
//!
//! Environment: `SHARC_BENCH_ONLY=a.c,b.c` (or the older `SHARC_CC_BENCH_ONLY`) runs only these
//! kernels; `SHARC_BENCH_THREADS` limits the worker threads. Print the table with
//! `-- --nocapture`.

use sharc_bench::budget::{self, Budgets};
use sharc_bench::{check, parallel, threads, Kernel, Measured, Set, KERNELS};

fn budgets() -> Budgets {
    Budgets::parse(include_str!("../budgets.toml")).expect("budgets.toml")
}

fn selected() -> Vec<&'static Kernel> {
    let only = std::env::var("SHARC_BENCH_ONLY")
        .or_else(|_| std::env::var("SHARC_CC_BENCH_ONLY"))
        .ok();
    KERNELS
        .iter()
        .filter(|k| {
            only.as_ref()
                .is_none_or(|o| o.split(',').any(|f| f == k.file))
        })
        .collect()
}

fn run_sets(sets: &[Set]) {
    run_jobs(
        sets.iter()
            .flat_map(|s| selected().into_iter().map(move |k| (*s, k)))
            .collect(),
    );
}

fn run_jobs(jobs: Vec<(Set, &'static Kernel)>) {
    let b = budgets();
    let res = parallel(&jobs, threads(), |(s, k)| check(k, *s));
    let mut fails = Vec::new();
    eprintln!(
        "| set | file | cycles | per inner-loop unit | stack accesses | note |\n|---|---|---|---|---|---|"
    );
    for ((set, k), r) in jobs.iter().zip(res) {
        let m = match r {
            Ok(m) => m,
            Err(e) => {
                fails.push(format!("{} {}: {}", set.name(), k.file, e));
                continue;
            }
        };
        let (note, fail) = verdict(&b, (*set, k), &m);
        fails.extend(fail);
        eprintln!(
            "| {} | `{}` | {} | {:.1} per {} | {} | {} |",
            set.name(),
            k.file,
            m.cycles,
            m.cycles as f64 / k.units as f64,
            k.unit,
            m.stack,
            note
        );
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// The budget verdict of one measurement: the note for the table, and the failure when the
/// budget is missing or exceeded.
fn verdict(b: &Budgets, (set, k): (Set, &Kernel), m: &Measured) -> (String, Option<String>) {
    let Some(a) = b.get(set, k.file) else {
        let fail = format!(
            "{} {}: no budget (cargo run -p sharc-bench --release -- --update-budgets)",
            set.name(),
            k.file
        );
        return (String::new(), Some(fail));
    };
    match budget::judge(a, m.cycles, m.stack) {
        Ok(n) => (n.unwrap_or_default(), None),
        Err(e) => {
            let fail = format!("{} {}: {}", set.name(), k.file, e);
            (e, Some(fail))
        }
    }
}

// TRLC-LINKS: REQ-TC-071, REQ-TC-070, REQ-TC-052, REQ-TC-225, REQ-TC-218, REQ-TC-220
#[test]
fn o2_kernels() {
    run_sets(&[Set::O2]);
}

// TRLC-LINKS: REQ-TC-071
#[test]
#[ignore = "weekly: -ffast-math and -Os sets (cargo test -p sharc-bench -- --ignored)"]
fn fast_and_os_kernels() {
    run_sets(&[Set::Fast, Set::Os]);
}

/// `-ffast-math` kernels that once ran slower than the default build, checked per push:
/// iteration pairing on top of jammed lane pairs (the FIRs) and on short loops whose set-up
/// cost more than it saved (`wn1x1.c`), sharc-cc simd.rs.
const FAST_GUARDS: &[&str] = &["fir_cab.c", "fir_cab_pm.c", "wn1x1.c"];

// TRLC-LINKS: REQ-TC-071
#[test]
fn fast_guards() {
    run_jobs(
        selected()
            .into_iter()
            .filter(|k| FAST_GUARDS.contains(&k.file))
            .map(|k| (Set::Fast, k))
            .collect(),
    );
}
