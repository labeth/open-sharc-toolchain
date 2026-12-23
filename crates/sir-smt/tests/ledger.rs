// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The proof ledger (`sir_smt::ledger`, docs/design/clocking.md section 3.1): a compile
//! reads recorded obligations and starts no solver; update mode proves and records; every
//! committed entry is discharged again when the solvers are installed.

use repo_policy::needs::{have, SOLVERS};
use sir_smt::ledger::{Ledger, Proofs, Verdict};
use std::path::PathBuf;

/// "x > x": never 1.
const NEVER: &str = "func @obligation(f32) -> i1 {
bb0(%0: f32):
  %1: i1 = cmp.gt %0, %0
  ret %1
}
";

/// "x >= x": 1 for every number.
const OFTEN: &str = "func @obligation(f32) -> i1 {
bb0(%0: f32):
  %1: i1 = cmp.ge %0, %0
  ret %1
}
";

fn func(text: &str) -> sir::Function {
    let m = sir::parse_module(text).unwrap();
    m.funcs.into_iter().next().unwrap()
}

/// A fresh file name under the test's temporary directory.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    // an archived test run (the CI shards) has no target directory of its own
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    let _ = std::fs::remove_file(&p);
    p
}

/// The solvers, or `None` (with a note) when they are not installed.
fn solvers() -> Option<impl FnMut(&sir::Function) -> bool> {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return None;
    }
    Some(|f: &sir::Function| sir_smt::oblige::discharged(f, 60_000))
}

// TRLC-LINKS: REQ-TC-797
/// A locked compile decides from the ledgers alone: a recorded obligation is discharged, a
/// missing one is not, and the solver is never asked.
#[test]
fn locked_compile_asks_no_solver() {
    let mut l = Ledger::default();
    l.record(&func(NEVER));
    let mut p = Proofs {
        local: l,
        ..Proofs::default()
    };
    let mut no = |_: &sir::Function| -> bool { panic!("solver asked") };
    assert_eq!(p.decide(&func(NEVER), &mut no), Verdict::Recorded);
    assert_eq!(p.decide(&func(OFTEN), &mut no), Verdict::Missing);
    assert!(Verdict::Recorded.discharged() && !Verdict::Missing.discharged());
    // The same answers from the text of the ledger, as another machine reads it.
    let mut q = Proofs {
        local: Ledger::parse(&p.local.render()),
        ..Proofs::default()
    };
    assert_eq!(q.local, p.local);
    assert_eq!(q.decide(&func(NEVER), &mut no), Verdict::Recorded);
    assert_eq!(q.decide(&func(OFTEN), &mut no), Verdict::Missing);
}

// TRLC-LINKS: REQ-TC-797
/// Update mode asks the prover once for a missing obligation, writes what it discharges
/// (a later locked compile finds it in the file) and records nothing that is refused.
#[test]
fn update_records_what_is_proved() {
    let path = scratch("ledger_update.sir");
    let mut p = Proofs {
        path: Some(path.clone()),
        update: true,
        ..Proofs::default()
    };
    let mut asked = 0;
    let mut prove = |f: &sir::Function| {
        asked += 1;
        f.to_string() == NEVER
    };
    assert_eq!(p.decide(&func(NEVER), &mut prove), Verdict::Proved);
    assert_eq!(p.decide(&func(NEVER), &mut prove), Verdict::Recorded);
    assert_eq!(p.decide(&func(OFTEN), &mut prove), Verdict::Refused);
    assert_eq!(asked, 2);
    let text = std::fs::read_to_string(&path).unwrap();
    let read = Ledger::parse(&text);
    assert_eq!(read.len(), 1);
    assert!(read.holds(&func(NEVER)) && !read.holds(&func(OFTEN)));
    assert_eq!(read.render(), text, "the file is its own rendering");
}

// TRLC-LINKS: REQ-TC-797
/// An entry is its exact text under its hashed name: an edited body, an entry of another
/// encoding and a renamed entry are not entries.
#[test]
fn edited_entries_are_ignored() {
    let mut l = Ledger::default();
    l.record(&func(NEVER));
    let text = l.render();
    assert!(text.contains("cmp.gt") && text.contains("@ob_"));
    let edited = text.replace("cmp.gt", "cmp.ge");
    assert!(Ledger::parse(&edited).is_empty());
    assert!(!Ledger::parse(&edited).holds(&func(OFTEN)));
    let renamed = text.replace("@ob_", "@ob_0");
    assert!(Ledger::parse(&renamed).is_empty());
    assert_eq!(Ledger::parse(&text).len(), 1);
    assert!(Ledger::parse("").is_empty());
}

// TRLC-LINKS: REQ-TC-797
/// The committed ledger has entries, is its own rendering (name order, nothing stale), and
/// the solvers discharge every entry again; they refuse an obligation that can return 1.
#[test]
fn ledger_entries_are_proved() {
    let committed = include_str!("../proofs/obligations.sir");
    let l = Ledger::builtin();
    assert!(!l.is_empty());
    assert_eq!(l.render(), committed, "stale or hand-edited entries");
    let Some(mut prove) = solvers() else { return };
    for f in l.functions() {
        assert!(l.holds(&f), "{}", f.name);
        assert!(prove(&f), "{} is not discharged", f.name);
    }
    assert!(prove(&func(NEVER)));
    assert!(!prove(&func(OFTEN)));
}

// TRLC-LINKS: REQ-TC-796, REQ-TC-797
/// The join of 2 to 32 difference tests by their minimum is in the build's ledgers: a guard
/// of any usual size needs entries for its rows only. (In update mode this test proves and
/// records the joins.)
#[test]
fn joins_are_recorded() {
    for n in 2..=32 {
        let f = sir::clock::join_obligation(n);
        let v = sir_smt::ledger::decide(&f, 120_000);
        assert!(v.discharged(), "join of {n}: {v:?}");
    }
}

// TRLC-LINKS: REQ-TC-830, REQ-TC-797
/// The folds of one to four lane pairs with up to two single tests are in the build's
/// ledgers (lane x folds the even tests, lane y the odd ones, both the single ones). (In
/// update mode this test proves and records them.)
#[test]
fn folds_are_recorded() {
    for pairs in 1..=4usize {
        for single in 0..=2usize {
            let ones = (2 * pairs..2 * pairs + single).collect::<Vec<_>>();
            let lane = |k: usize| (0..pairs).map(|p| 2 * p + k).chain(ones.clone()).collect();
            let fold = sir::clock::Fold {
                x: lane(0),
                y: lane(1),
            };
            let f = sir::clock::fold_obligation(&fold, 2 * pairs + single).expect("a fold");
            let v = sir_smt::ledger::decide(&f, 120_000);
            assert!(
                v.discharged(),
                "fold of {pairs} pairs, {single} single: {v:?}"
            );
        }
    }
}

// TRLC-LINKS: REQ-TC-868
/// A question is answered yes or no: update mode records a no as well (an entry named
/// `@no_..`, no discharged obligation), a later compile answers it without the solver, and
/// a no never counts as discharged, also not for [`Proofs::decide`].
#[test]
fn a_no_is_recorded_and_not_asked_again() {
    let path = scratch("ledger_questions.sir");
    let mut p = Proofs {
        path: Some(path.clone()),
        update: true,
        ..Proofs::default()
    };
    let mut asked = 0;
    let mut prove = |f: &sir::Function| {
        asked += 1;
        f.to_string() == NEVER
    };
    assert_eq!(p.ask(&func(OFTEN), &mut prove), Verdict::Refused);
    assert_eq!(p.ask(&func(OFTEN), &mut prove), Verdict::Refused);
    assert_eq!(p.ask(&func(NEVER), &mut prove), Verdict::Proved);
    assert_eq!(asked, 2, "the no is not asked again");
    let text = std::fs::read_to_string(&path).unwrap();
    assert!(text.contains("@no_") && text.contains("@ob_"), "{text}");
    let read = Ledger::parse(&text);
    assert_eq!(read.len(), 1, "a no is no discharged obligation");
    assert!(read.refuses(&func(OFTEN)) && !read.holds(&func(OFTEN)));
    assert_eq!(read.render(), text, "the file is its own rendering");
    let mut locked = Proofs {
        local: read,
        ..Proofs::default()
    };
    let mut no = |_: &sir::Function| -> bool { panic!("solver asked") };
    assert_eq!(locked.ask(&func(OFTEN), &mut no), Verdict::Refused);
    assert_eq!(locked.ask(&func(NEVER), &mut no), Verdict::Recorded);
    assert_eq!(locked.decide(&func(OFTEN), &mut no), Verdict::Missing);
    assert!(!Verdict::Refused.discharged());
}

// TRLC-LINKS: REQ-TC-935, REQ-TC-797
/// The eight counter-deadline obligations and the integer deadline fold obligations are in
/// the build's ledgers. (In update mode this test proves and records them.)
#[test]
fn deadlines_are_recorded() {
    for f in [
        sir::clock::fold_deadline_obligation(),
        sir::clock::fold_deadline_only_obligation(),
    ] {
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "fold deadline: {v:?}");
    }
    for kind in sir::clock::DEADLINE_KINDS {
        let f = sir::clock::deadline_obligation(kind);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "deadline {kind:?}: {v:?}");
    }
}

// TRLC-LINKS: REQ-TC-938, REQ-TC-797
/// The lazy-counter stepping, segment-budget min/sub, and lazy-latch idempotence/commit
/// obligations are in the build's ledgers. (In update mode this test proves and records
/// them.)
#[test]
fn lazy_obligations_are_recorded() {
    for (name, f) in [
        ("counter_step", sir::clock::counter_step_obligation()),
        ("budget_min", sir::clock::budget_min_obligation()),
        ("budget_sub", sir::clock::budget_sub_obligation()),
    ] {
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "lazy {name}: {v:?}");
    }
    for (ty, true_arm_other) in sir::clock::LATCH_KINDS {
        let f = sir::clock::latch_obligation(ty, true_arm_other);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(
            v.discharged(),
            "lazy latch ({ty:?}, {true_arm_other}): {v:?}"
        );
    }
}

// TRLC-LINKS: REQ-TC-958, REQ-TC-959, REQ-TC-981, REQ-TC-797
/// The sliced-fire algebraic simplification/canonicalization obligations and incremental
/// epoch/horizon segment-budget obligations are in the build's ledgers. (In update mode
/// this test proves and records them.)
#[test]
fn slice_and_horizon_obligations_are_recorded() {
    for (name, f) in [
        ("epoch_sub", sir::clock::epoch_sub_obligation()),
        ("horizon_step", sir::clock::horizon_step_obligation()),
        ("one_mul", sir::clock::one_mul_obligation()),
        ("assoc_or", sir::clock::assoc_or_obligation()),
    ] {
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "slice/horizon {name}: {v:?}");
    }
    for op in sir::clock::ZERO_ID_OPS {
        let f = sir::clock::zero_id_obligation(op);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "zero_id {op:?}: {v:?}");
    }
    for op in sir::clock::ZERO_ABSORB_OPS {
        let f = sir::clock::zero_absorb_obligation(op);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "zero_absorb {op:?}: {v:?}");
    }
    for op in sir::clock::COMM_OPS {
        let f = sir::clock::comm_obligation(op);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "comm {op:?}: {v:?}");
    }
    for ty in sir::clock::SELECT_COMM_TYS {
        let f = sir::clock::select_nest_comm_obligation(ty);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "select_nest_comm {ty:?}: {v:?}");
    }
}

// TRLC-LINKS: REQ-TC-1052, REQ-TC-797
/// The obligation of dropping a level test from a loop's quiet plan (one kernel per mode,
/// docs/design/clocking.md 4.33), for loops of 1 to 8 modes, is in the build's ledgers.
/// (In update mode this test proves and records them.)
#[test]
fn mode_drop_obligations_are_recorded() {
    for n in 1..=8 {
        let f = sir::clock::mode_drop_obligation(n);
        let v = sir_smt::ledger::decide(&f, 60_000);
        assert!(v.discharged(), "mode drop ({n} modes): {v:?}");
    }
}

// TRLC-LINKS: REQ-TC-1008, REQ-TC-797
/// The test of watched table words (dirty word, snapshot compares) is in the build's
/// ledgers. (In update mode this test proves and records it.)
#[test]
fn watch_obligation_is_recorded() {
    let f = sir::clock::watch_test_obligation();
    let v = sir_smt::ledger::decide(&f, 60_000);
    assert!(v.discharged(), "watch test: {v:?}");
}
