//! Every rewrite rule is proven sound by z3 (`guard -> lhs = rhs` for all operands, over
//! the encoding checked by the `semantics` test), and its guard is satisfiable.

mod common;
use common::{eval_terms, solver_or_skip, Rng};
use sir_egraph::proof::{obligation, prove_all, Verdict};
use sir_egraph::rules::{all, CExpr};
use sir_egraph::smt::{sanity, Solver};

// TRLC-LINKS: REQ-TC-104
#[test]
fn rules_are_well_formed() {
    let rules = all();
    let mut names = std::collections::BTreeSet::new();
    let mut bad = Vec::new();
    for r in &rules {
        assert!(
            names.insert(r.name.clone()),
            "duplicate rule name {}",
            r.name
        );
        if let Err(e) = obligation(r) {
            bad.push(format!("{}: {}", r.name, e));
        }
        if let Err(e) = sir_egraph::rewrite(r) {
            bad.push(format!("{}: {}", r.name, e));
        }
    }
    assert!(bad.is_empty(), "malformed rules:\n{}", bad.join("\n"));
    eprintln!("{} rule instances", rules.len());
}

// TRLC-LINKS: REQ-TC-104
#[test]
fn every_rule_is_proven() {
    if !solver_or_skip("every_rule_is_proven") {
        return;
    }
    let rules = all();
    let v = prove_all(&rules, Solver::Cvc5).expect("solver run");
    let bad: Vec<String> = rules
        .iter()
        .zip(&v)
        .filter(|(_, v)| **v != Verdict::Proven)
        .map(|(r, v)| format!("{}: {:?}\n  {} => {}", r.name, v, r.lhs, r.rhs))
        .collect();
    eprintln!(
        "{} of {} rules proven",
        rules.len() - bad.len(),
        rules.len()
    );
    assert!(bad.is_empty(), "unproven rules:\n{}", bad.join("\n"));
}

// TRLC-LINKS: REQ-TC-104
/// The guard and constant language's Rust evaluator agrees with its SMT encoding.
#[test]
fn guard_language_matches_smt() {
    if !solver_or_skip("guard_language_matches_smt") {
        return;
    }
    let ops = [
        "add", "sub", "shl", "lshr", "and", "or", "eq", "ne", "ult", "ule", "slt", "sle", "land",
        "lor",
    ];
    let un = ["neg", "not", "clz"];
    let mut rng = Rng(77);
    let mut terms = Vec::new();
    let mut want = Vec::new();
    for k in 0..2000 {
        let pick = |r: &mut Rng| -> u32 {
            match r.next_u64() % 4 {
                0 => r.word(),
                1 => r.word() % 40,
                2 => common::EDGES[(r.next_u64() % 20) as usize],
                _ => 1u32 << (r.next_u64() % 32),
            }
        };
        let (a, b) = (pick(&mut rng), pick(&mut rng));
        let src = if k % 4 == 0 {
            format!("({} {})", un[k / 4 % un.len()], a as i32)
        } else {
            format!("({} {} {})", ops[k % ops.len()], a as i32, b as i32)
        };
        let e = CExpr::parse(&src).unwrap();
        want.push((src, e.eval(&|_| None).unwrap()));
        terms.push(e.smt());
    }
    let out = eval_terms(&terms);
    for (o, (src, w)) in out.iter().zip(&want) {
        assert_eq!(o, w, "{}", src);
    }
}

// TRLC-LINKS: REQ-TC-102
/// The solver answers fv-tv's known-bad queries correctly (z3 4.15.8 does not).
#[test]
fn solver_sanity() {
    if !solver_or_skip("solver_sanity") {
        return;
    }
    sanity(Solver::Cvc5).unwrap();
}
