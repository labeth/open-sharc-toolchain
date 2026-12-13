//! Every instance of every proven peephole rule (`sharc_cc::peep_proven::RULES`) is proven
//! by two independent solvers (`sir_smt::solver`: its own bit-blaster with z3 as a SAT
//! solver, and cvc5): the rewrite equals the window on every register and flag that may be
//! live afterwards. Wrong rewrites of the same shapes are refuted (the proofs are not
//! vacuous). `SHARC_SUPEROPT_THREADS` sets the parallelism (default 4).

use sharc_cc::mir::{Comp, Imm, Op1, Reg, MI};
use sharc_cc::peep_proven::{ALU, AZ};
use sharc_superopt::rules::{obligations, Obligation};
use sharc_superopt::smt::Mode;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn solvers() -> bool {
    if sir_smt::solver::available() {
        return true;
    }
    assert!(
        !sir_egraph::smt::require_z3(),
        "FV_REQUIRE_Z3 is set but z3 or cvc5 is missing"
    );
    eprintln!("skipped: z3 and cvc5 needed");
    false
}

/// Proves the obligations from `next` on, collecting the failures in `bad`.
fn prove_from(obs: &[Obligation], next: &AtomicUsize, bad: &Mutex<Vec<String>>) {
    while let Some(o) = obs.get(next.fetch_add(1, Ordering::Relaxed)) {
        if let Err(e) = o.prove(120_000) {
            bad.lock()
                .unwrap()
                .push(format!("{}: {}: {:?} -> {:?}", o.rule, e, o.from, o.to));
        }
    }
}

fn prove_all(obs: &[Obligation]) -> Vec<String> {
    let threads: usize = std::env::var("SHARC_SUPEROPT_THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(4);
    let next = AtomicUsize::new(0);
    let bad = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| prove_from(obs, &next, &bad));
        }
    });
    let mut b = bad.into_inner().unwrap();
    b.sort();
    b
}

// TRLC-LINKS: REQ-TC-104, REQ-TC-102
#[test]
fn every_peephole_rule_instance_is_proven() {
    if !solvers() {
        return;
    }
    let obs = obligations().unwrap();
    let mut per_rule: BTreeMap<&str, usize> = BTreeMap::new();
    for o in &obs {
        *per_rule.entry(o.rule).or_default() += 1;
    }
    for r in sharc_cc::peep_proven::RULES {
        assert!(
            per_rule.get(r.name).copied().unwrap_or(0) > 0,
            "rule {} has no instance",
            r.name
        );
    }
    let bad = prove_all(&obs);
    eprintln!("{:?} instances per rule, {} in all", per_rule, obs.len());
    assert!(
        bad.is_empty(),
        "{} unproven:\n{}",
        bad.len(),
        bad[..bad.len().min(20)].join("\n")
    );
}

fn r(n: u8) -> Reg {
    Reg::R(n)
}

fn li(n: u32) -> MI {
    MI::Li(r(0), Imm::Num(n))
}

fn exact(rule: &'static str, ft: (Vec<MI>, Vec<MI>), dead: u32) -> Obligation {
    Obligation {
        rule,
        from: ft.0,
        to: ft.1,
        dead,
        mode: Mode::Exact,
    }
}

/// Wrong rewrites of compares against loaded constants.
fn wrong_compares() -> Vec<Obligation> {
    let pass = MI::Comp(None, Comp::Op1(Op1::Pass, r(0), r(1)));
    vec![
        // x - 1 for COMP(x, 1) with AN live: wrong at x = INT_MIN.
        exact(
            "neg-li1-an",
            (
                vec![li(1), MI::Comp(None, Comp::Comp(r(1), r(0)))],
                vec![MI::Comp(None, Comp::Op1(Op1::Dec, r(0), r(1)))],
            ),
            1 | (ALU & !(AZ | (1 << 17))),
        ),
        // PASS for COMPU(x, 0) with AN live.
        exact(
            "neg-li0-compu-an",
            (
                vec![li(0), MI::Comp(None, Comp::CompU(r(1), r(0)))],
                vec![pass.clone()],
            ),
            1,
        ),
        // The temporary live.
        exact(
            "neg-li0-temp-live",
            (
                vec![li(0), MI::Comp(None, Comp::Comp(r(1), r(0)))],
                vec![pass],
            ),
            0,
        ),
    ]
}

/// Wrong rewrites of a mask and of copy folding.
fn wrong_folds() -> Vec<Obligation> {
    use sharc_cc::mir::Op2;
    vec![
        // A mask one bit too wide.
        exact(
            "neg-fext-width",
            (
                vec![
                    li(0xFF),
                    MI::Comp(None, Comp::Op2(Op2::And, r(2), r(1), r(0))),
                ],
                vec![MI::Comp(
                    None,
                    Comp::Op1(Op1::Fext(0, 9, false), r(2), r(1)),
                )],
            ),
            1 | sharc_cc::peep_proven::FLAGS,
        ),
        // Copy folding with the wrong operand in generic mode.
        Obligation {
            rule: "neg-mov-op",
            from: vec![
                MI::Mov(None, r(0), r(1)),
                MI::Comp(None, Comp::Op2(Op2::Add, r(0), r(0), r(2))),
            ],
            to: vec![MI::Comp(None, Comp::Op2(Op2::Add, r(0), r(2), r(1)))],
            dead: 0,
            mode: Mode::Generic,
        },
    ]
}

// TRLC-LINKS: REQ-TC-104
/// Rewrites that are wrong in one detail are refuted.
#[test]
fn wrong_rewrites_are_refuted() {
    if !solvers() {
        return;
    }
    let mut wrong = wrong_compares();
    wrong.extend(wrong_folds());
    for o in &wrong {
        let res = o.prove(60_000);
        assert!(
            matches!(&res, Err(e) if e.starts_with("refuted")),
            "{}: {:?}",
            o.rule,
            res
        );
    }
}

// TRLC-LINKS: REQ-TC-104
/// The partition enumeration is complete: Bell numbers.
#[test]
fn partitions_are_bell_numbers() {
    let bell = [1, 1, 2, 5, 15, 52];
    for (n, b) in bell.iter().enumerate().skip(1) {
        assert_eq!(sharc_superopt::rules::partitions(n).len(), *b, "n = {}", n);
    }
}
