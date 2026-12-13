//! Every rewrite rule proven with the shared sir semantics of `sir-smt` (the encoding the
//! translation validator uses) and two independent solvers: sir-smt's own bit-blaster with
//! z3 as a pure SAT solver, and cvc5. A rule counts as proven only when both legs answer
//! `unsat` (`sir_smt::solver::check`); it must also have a satisfiable guard.
//!
//! The rule's sides are built with `sir_smt::sem::pure` from the same symbols the e-graph
//! uses, so this checks the rules against fv-tv's semantics, not this crate's own encoding.
//! `SIR_EGRAPH_PROOF_THREADS` sets the parallelism (default 4).

use sir::Type;
use sir_egraph::lang::{imm_of_word, inst_of, parse_sym, Sym};
use sir_egraph::proof::{arg_tys, parse_tree, type_of, Tree};
use sir_egraph::rules::{all, CExpr, Rule};
use sir_smt::sem;
use sir_smt::solver::{self, Answer};
use sir_smt::term::{Ctx, Sort, T};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

fn term(c: &mut Ctx, t: &Tree, env: &BTreeMap<String, T>) -> T {
    match t {
        Tree::Var(v) => env[v],
        Tree::Node(s, kids) => match parse_sym(s).expect("symbol") {
            Sym::Const(w, ty) => sem::konst(c, imm_of_word(w, ty), ty),
            Sym::Op(o) => {
                let a: Vec<T> = kids.iter().map(|k| term(c, k, env)).collect();
                let (i, tys) = (inst_of(&o), arg_tys(&o));
                let p = sem::PureApp {
                    inst: &i,
                    args: &a,
                    tys: &tys,
                    rt: o.ty,
                };
                sem::pure(c, p)
            }
            other => panic!("{:?} in a rule", other),
        },
    }
}

/// A 32-bit word view of a variable term (i1 zero-extended).
fn word(c: &mut Ctx, t: T) -> T {
    let w = c.width(t);
    if w < 32 {
        c.zext(t, 32 - w)
    } else {
        t
    }
}

fn cexpr(c: &mut Ctx, e: &CExpr, env: &BTreeMap<String, T>) -> T {
    match e {
        CExpr::Var(v) => {
            let t = env[v];
            word(c, t)
        }
        CExpr::Lit(n) => c.bv(*n as u128, 32),
        CExpr::App(op, a) => {
            let x = cexpr(c, &a[0], env);
            let y = a.get(1).map(|e| cexpr(c, e, env));
            app(c, op, (x, y))
        }
    }
}

type Bin = fn(&mut Ctx, T, T) -> T;

/// Guard operations on two words that give a word.
const ARITH: [(&str, Bin); 6] = [
    ("add", Ctx::add),
    ("sub", Ctx::sub),
    ("shl", Ctx::shl),
    ("lshr", Ctx::lshr),
    ("and", Ctx::band),
    ("or", Ctx::bor),
];

/// Guard comparisons (a word 0 or 1).
const CMP: [(&str, Bin); 6] = [
    ("eq", Ctx::eq),
    ("ne", Ctx::ne),
    ("ult", Ctx::ult),
    ("ule", Ctx::ule),
    ("slt", Ctx::slt),
    ("sle", Ctx::sle),
];

fn app(c: &mut Ctx, op: &str, (x, y): (T, Option<T>)) -> T {
    let zero = c.bv(0, 32);
    match op {
        "neg" => c.neg(x),
        "not" => c.bnot(x),
        "clz" => clz(c, x),
        "land" | "lor" => logic(c, op, (x, y.unwrap(), zero)),
        _ => binary(c, op, (x, y.unwrap())),
    }
}

fn clz(c: &mut Ctx, x: T) -> T {
    let mut r = c.bv(32, 32);
    for k in 0..32u32 {
        let bit = c.bit(x, k);
        let n = c.bv((31 - k) as u128, 32);
        r = c.ite(bit, n, r);
    }
    r
}

fn logic(c: &mut Ctx, op: &str, (x, y, zero): (T, T, T)) -> T {
    let px = c.ne(x, zero);
    let py = c.ne(y, zero);
    let p = if op == "land" {
        c.and2(px, py)
    } else {
        c.or2(px, py)
    };
    c.b2bv(p, 32)
}

fn binary(c: &mut Ctx, op: &str, (x, y): (T, T)) -> T {
    if let Some((_, f)) = ARITH.iter().find(|(n, _)| *n == op) {
        return f(c, x, y);
    }
    let Some((_, f)) = CMP.iter().find(|(n, _)| *n == op) else {
        unreachable!()
    };
    let p = f(c, x, y);
    c.b2bv(p, 32)
}

/// The variables of the rule's left side and its computed constants.
fn rule_env(c: &mut Ctx, r: &Rule, lhs: &Tree) -> Result<BTreeMap<String, T>, String> {
    let mut tys: BTreeMap<String, Type> = BTreeMap::new();
    type_of(lhs, None, &mut tys)?;
    let mut env: BTreeMap<String, T> = BTreeMap::new();
    for (v, t) in &tys {
        let x = c.var(&format!("v_{}", v), Sort::Bv(sem::width(*t)));
        env.insert(v.clone(), x);
    }
    for (v, t, e) in &r.computed {
        let w = cexpr(c, e, &env);
        let tw = sem::width(*t);
        let x = if tw < 32 { c.extract(tw - 1, 0, w) } else { w };
        env.insert(v.clone(), x);
    }
    Ok(env)
}

fn guard_term(c: &mut Ctx, r: &Rule, env: &BTreeMap<String, T>) -> T {
    match &r.guard {
        Some(g) => {
            let g = cexpr(c, g, env);
            let one = c.bv(1, 32);
            c.eq(g, one)
        }
        None => c.tt(),
    }
}

fn verdict(a: Answer) -> Result<(), String> {
    match a {
        Answer::Unsat => Ok(()),
        Answer::Sat(m) => Err(format!("refuted: {:?}", m.values)),
        Answer::Unknown(why) => Err(format!("unknown: {}", why)),
    }
}

fn guard_satisfiable(c: &Ctx, guard: T, ms: u64) -> Result<(), String> {
    match solver::check(c, solver::Query::new(&[guard], &[], ms)) {
        Answer::Sat(_) => Ok(()),
        other => Err(format!("guard never holds: {:?}", other)),
    }
}

/// The verdict on one rule: `Ok(())` if both legs prove it and its guard is satisfiable.
fn prove(r: &Rule, ms: u64) -> Result<(), String> {
    let lhs = parse_tree(&r.lhs)?;
    let rhs = parse_tree(&r.rhs)?;
    let mut c = Ctx::new();
    let env = rule_env(&mut c, r, &lhs)?;
    let guard = guard_term(&mut c, r, &env);
    let l = term(&mut c, &lhs, &env);
    let rt = term(&mut c, &rhs, &env);
    let eq = c.eq(l, rt);
    let claim = c.implies(guard, eq);
    verdict(solver::prove(&mut c, claim, ms))?;
    if r.guard.is_some() {
        guard_satisfiable(&c, guard, ms)?;
    }
    Ok(())
}

fn proof_threads() -> usize {
    std::env::var("SIR_EGRAPH_PROOF_THREADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(4)
}

/// Proves rules taken from `next` until none is left, recording the failures in `bad`.
fn worker(rules: &[Rule], next: &AtomicUsize, bad: &Mutex<Vec<String>>) {
    loop {
        let k = next.fetch_add(1, Ordering::Relaxed);
        let Some(r) = rules.get(k) else {
            break;
        };
        if let Err(e) = prove(r, 120_000) {
            bad.lock()
                .unwrap()
                .push(format!("{}: {}\n  {} => {}", r.name, e, r.lhs, r.rhs));
        }
    }
}

/// The sorted failures of proving every rule on `proof_threads()` threads.
fn prove_all(rules: &[Rule]) -> Vec<String> {
    let threads = proof_threads();
    let next = AtomicUsize::new(0);
    let bad = Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..threads {
            s.spawn(|| worker(rules, &next, &bad));
        }
    });
    let mut bad = bad.into_inner().unwrap();
    bad.sort();
    bad
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn every_rule_is_proven_by_two_solvers() {
    if !solver::available() {
        assert!(
            !sir_egraph::smt::require_z3(),
            "FV_REQUIRE_Z3 is set but z3 or cvc5 is missing"
        );
        eprintln!("skipped: z3 and cvc5 needed");
        return;
    }
    let rules = all();
    let bad = prove_all(&rules);
    eprintln!(
        "{} of {} rules proven by both solvers",
        rules.len() - bad.len(),
        rules.len()
    );
    assert!(
        bad.is_empty(),
        "{} rules not proven:\n{}",
        bad.len(),
        bad.join("\n")
    );
}
