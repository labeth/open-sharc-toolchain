// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The in-process SAT solver (`sat`, CaDiCaL): its models satisfy the clauses, it agrees
//! with the z3 SAT leg on small formulas, and it is incremental (clauses added between
//! solves, assumptions).

use sir_smt::sat::{Sat, Solver};
use sir_smt::solver;

/// A deterministic random 3-CNF over `n` variables with `m` clauses.
fn random_cnf(seed: u64, n: i32, m: usize) -> Vec<Vec<i32>> {
    let mut x = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    let mut next = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let lit = |r: u64| {
        let v = (r % n as u64) as i32 + 1;
        if r >> 32 & 1 == 0 {
            v
        } else {
            -v
        }
    };
    (0..m)
        .map(|_| (0..3).map(|_| lit(next())).collect())
        .collect()
}

/// The pigeonhole formula: `n + 1` pigeons in `n` holes (unsatisfiable).
fn pigeons(n: i32) -> Vec<Vec<i32>> {
    let var = |p: i32, h: i32| p * n + h + 1;
    let mut cnf: Vec<Vec<i32>> = (0..=n)
        .map(|p| (0..n).map(|h| var(p, h)).collect())
        .collect();
    for h in 0..n {
        for a in 0..=n {
            cnf.extend((a + 1..=n).map(|b| vec![-var(a, h), -var(b, h)]));
        }
    }
    cnf
}

fn satisfies(cnf: &[Vec<i32>], model: &[bool]) -> bool {
    let holds = |l: &i32| {
        model
            .get(l.unsigned_abs() as usize)
            .copied()
            .unwrap_or(false)
            == (*l > 0)
    };
    cnf.iter().all(|c| c.iter().any(holds))
}

fn solve(cnf: &[Vec<i32>]) -> Sat {
    let mut s = Solver::new();
    cnf.iter().for_each(|c| s.add_clause(c));
    s.solve(&[], 10_000)
}

fn dimacs(cnf: &[Vec<i32>], n: i32) -> String {
    let mut out = format!("p cnf {n} {}\n", cnf.len());
    for c in cnf {
        let lits: Vec<String> = c.iter().map(i32::to_string).collect();
        out.push_str(&format!("{} 0\n", lits.join(" ")));
    }
    out
}

// TRLC-LINKS: REQ-TC-895
/// Satisfiable and unsatisfiable formulas: the models satisfy every clause, and the z3 SAT
/// leg gives the same answers (when it can be started).
#[test]
fn agrees_with_the_z3_leg() {
    let mut cases: Vec<(Vec<Vec<i32>>, i32)> = (1..=12)
        .map(|s| (random_cnf(s, 40, 160 + 4 * s as usize), 40))
        .collect();
    cases.push((pigeons(6), 42));
    let z3 = solver::available();
    for (cnf, n) in &cases {
        let ours = solve(cnf);
        if let Sat::Model(m) = &ours {
            assert!(satisfies(cnf, m), "model does not satisfy the clauses");
        }
        assert_ne!(ours, Sat::Unknown);
        if z3 {
            let theirs =
                solver::solve_dimacs(&dimacs(cnf, *n), 10_000, *n as usize).expect("z3 answers");
            assert_eq!(
                matches!(ours, Sat::Model(_)),
                theirs.is_some(),
                "the solvers disagree"
            );
        }
    }
    assert_eq!(solve(&pigeons(6)), Sat::Unsat);
}

// TRLC-LINKS: REQ-TC-895
/// Clauses added after a solve and assumptions take effect; an assumption does not stay.
#[test]
fn incremental() {
    let mut s = Solver::new();
    s.add_clause(&[1, 2]);
    assert!(matches!(s.solve(&[], 1000), Sat::Model(_)));
    assert_eq!(s.solve(&[-1, -2], 1000), Sat::Unsat);
    s.add_clause(&[-1]);
    match s.solve(&[], 1000) {
        Sat::Model(m) => assert!(!m[1] && m[2]),
        other => panic!("{other:?}"),
    }
    s.add_clause(&[-2]);
    assert_eq!(s.solve(&[], 1000), Sat::Unsat);
}
