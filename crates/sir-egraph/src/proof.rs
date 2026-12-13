// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! Proof obligations for the rules: typing of both sides, and an SMT-LIB2 query whose
//! `unsat` proves `guard -> lhs = rhs` over the encoding of [`crate::smt`].

use crate::lang::{parse_sym, OpInfo, Sym};
use crate::rules::Rule;
use crate::smt::{bv, op_term};
use sir::{Opcode, Type};
use std::collections::BTreeMap;

/// A pattern as a tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Var(String),
    Node(String, Vec<Tree>),
}

// TRLC-LINKS: REQ-TC-104
pub fn parse_tree(s: &str) -> Result<Tree, String> {
    let toks: Vec<String> = s
        .replace('(', " ( ")
        .replace(')', " ) ")
        .split_whitespace()
        .map(String::from)
        .collect();
    let mut pos = 0;
    let t = tree_at(&toks, &mut pos)?;
    if pos != toks.len() {
        return Err(format!("trailing tokens in {}", s));
    }
    Ok(t)
}

// TRLC-LINKS: REQ-TC-104
fn tree_at(t: &[String], pos: &mut usize) -> Result<Tree, String> {
    let tok = t.get(*pos).ok_or("unexpected end")?.clone();
    *pos += 1;
    if tok == "(" {
        let head = t.get(*pos).ok_or("unexpected end")?.clone();
        *pos += 1;
        let mut kids = Vec::new();
        while t.get(*pos).map(String::as_str) != Some(")") {
            kids.push(tree_at(t, pos)?);
        }
        *pos += 1;
        Ok(Tree::Node(head, kids))
    } else if let Some(v) = tok.strip_prefix('?') {
        Ok(Tree::Var(v.to_string()))
    } else {
        Ok(Tree::Node(tok, vec![]))
    }
}

// TRLC-LINKS: REQ-TC-104
/// Operand types of a modelled operation.
pub fn arg_tys(o: &OpInfo) -> Vec<Type> {
    use Opcode::*;
    let t = o.ty;
    match o.op {
        Neg | Abs | Not | Clz => vec![t],
        Shl | Shr | Rotl | PtrAdd => vec![t, Type::I32],
        Cmp | PtrDiff => vec![o.from.unwrap(); 2],
        Select => vec![Type::I1, t, t],
        Conv | Bitcast => vec![o.from.unwrap()],
        _ => vec![t, t],
    }
}

// TRLC-LINKS: REQ-TC-104
/// Infers the type of `t`, recording variable types in `env` (`want`: the type the context
/// expects, if known).
pub fn type_of(
    t: &Tree,
    want: Option<Type>,
    env: &mut BTreeMap<String, Type>,
) -> Result<Type, String> {
    match t {
        Tree::Var(v) => var_type(v, want, env),
        Tree::Node(s, kids) => {
            let ty = node_type(s, kids, env)?;
            match want {
                Some(w) if w != ty => Err(format!("{} is {}, wanted {}", s, ty, w)),
                _ => Ok(ty),
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-104
fn var_type(v: &str, want: Option<Type>, env: &mut BTreeMap<String, Type>) -> Result<Type, String> {
    match (env.get(v), want) {
        (Some(&have), Some(w)) if have != w => Err(format!("?{} used as {} and {}", v, have, w)),
        (Some(&have), _) => Ok(have),
        (None, Some(w)) => {
            env.insert(v.to_string(), w);
            Ok(w)
        }
        (None, None) => Err(format!("cannot type ?{}", v)),
    }
}

// TRLC-LINKS: REQ-TC-104
/// Checks that operand `k` of node `s` has type `at`.
fn operand_type(s: &str, k: (&Tree, Type), env: &mut BTreeMap<String, Type>) -> Result<(), String> {
    let (k, at) = k;
    let got = type_of(k, Some(at), env)?;
    if got != at {
        return Err(format!("operand of {} is {}, wants {}", s, got, at));
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-104
/// The type of node `s` with operands `kids`.
fn node_type(s: &str, kids: &[Tree], env: &mut BTreeMap<String, Type>) -> Result<Type, String> {
    let sym = parse_sym(s).ok_or(format!("bad symbol {}", s))?;
    match &sym {
        Sym::Const(..) if !kids.is_empty() => Err(format!("constant {} with operands", s)),
        Sym::Const(..) => Ok(sym.ty()),
        Sym::Op(o) => {
            let ats = arg_tys(o);
            if ats.len() != kids.len() {
                return Err(format!("{} takes {} operands", s, ats.len()));
            }
            for (k, at) in kids.iter().zip(ats) {
                operand_type(s, (k, at), env)?;
            }
            Ok(o.ty)
        }
        _ => Err(format!(
            "{}: rules may only use modelled ops and constants",
            s
        )),
    }
}

// TRLC-LINKS: REQ-TC-104
/// Whether sir's verifier accepts the modelled operation on these operand types (each rule
/// node is checked, so a rule can never create an instruction the IR does not allow).
pub fn node_ok(o: &OpInfo) -> Result<(), String> {
    let ats = arg_tys(o);
    let sig = sir::Sig {
        params: ats.clone(),
        ret: None,
        variadic: false,
    };
    let mut f = sir::Function::new("rule_node", sig);
    let r = f.new_value(o.ty);
    let mut i = crate::lang::inst_of(o);
    i.result = Some(r);
    i.args = f.params().to_vec();
    f.blocks[0].insts.push(i);
    f.blocks[0].term = sir::Term::Ret(None);
    let mut m = sir::Module::default();
    m.funcs.push(f);
    sir::verify_module(&m).map_err(|e| format!("{}: {}", crate::lang::op_sym(o), e))
}

// TRLC-LINKS: REQ-TC-104
fn nodes_ok(t: &Tree) -> Result<(), String> {
    if let Tree::Node(s, kids) = t {
        if let Some(Sym::Op(o)) = parse_sym(s) {
            node_ok(&o)?;
        }
        for k in kids {
            nodes_ok(k)?;
        }
    }
    Ok(())
}

// TRLC-LINKS: REQ-TC-104
fn smt_of(t: &Tree) -> Result<String, String> {
    match t {
        Tree::Var(v) => Ok(format!("v_{}", v)),
        Tree::Node(s, kids) => match parse_sym(s).ok_or("bad symbol")? {
            Sym::Const(w, _) => Ok(bv(w)),
            Sym::Op(o) => {
                let a: Vec<String> = kids.iter().map(smt_of).collect::<Result<_, _>>()?;
                op_term(&o, &a, &arg_tys(&o)).ok_or(format!("no encoding for {}", s))
            }
            _ => Err(format!("{} in a rule", s)),
        },
    }
}

// TRLC-LINKS: REQ-TC-104
/// The type-checked proof query of a rule: `(push) ... (check-sat) (check-sat) (pop)`.
/// The first check-sat is the vacuity check (the guard is satisfiable: `sat` expected),
/// the second the proof (`unsat` expected).
pub fn obligation(r: &Rule) -> Result<String, String> {
    let lhs = parse_tree(&r.lhs)?;
    let rhs = parse_tree(&r.rhs)?;
    nodes_ok(&lhs)?;
    nodes_ok(&rhs)?;
    let mut env: BTreeMap<String, Type> = BTreeMap::new();
    let lt = type_of(&lhs, None, &mut env)?;
    for (v, t, _) in &r.computed {
        if env.insert(v.clone(), *t).is_some() {
            return Err(format!("computed ?{} also on the left", v));
        }
    }
    let rt = type_of(&rhs, Some(lt), &mut env)?;
    if lt != rt {
        return Err(format!("sides have types {} and {}", lt, rt));
    }
    let lhs_vars = {
        let mut e2 = BTreeMap::new();
        type_of(&lhs, None, &mut e2)?;
        e2
    };
    vars_bound(r, &env, &lhs_vars)?;
    let mut s = declarations(r, &lhs_vars);
    s += "(check-sat)\n";
    s += &format!(
        "(assert (not (= {} {})))\n(check-sat)\n(pop)\n",
        smt_of(&lhs)?,
        smt_of(&rhs)?
    );
    Ok(s)
}

// TRLC-LINKS: REQ-TC-104
/// Every variable of the right side is on the left or computed, every constant variable
/// on the left.
fn vars_bound(
    r: &Rule,
    env: &BTreeMap<String, Type>,
    lhs_vars: &BTreeMap<String, Type>,
) -> Result<(), String> {
    let computed = |v: &String| r.computed.iter().any(|c| &c.0 == v);
    if let Some(v) = env
        .keys()
        .find(|v| !lhs_vars.contains_key(*v) && !computed(v))
    {
        return Err(format!("?{} appears only on the right", v));
    }
    match r.consts.iter().find(|c| !lhs_vars.contains_key(*c)) {
        Some(c) => Err(format!("constant ?{} not on the left", c)),
        None => Ok(()),
    }
}

// TRLC-LINKS: REQ-TC-104
/// `(push)`, the variables of the left side, the computed variables and the guard.
fn declarations(r: &Rule, lhs_vars: &BTreeMap<String, Type>) -> String {
    let mut s = String::from("(push)\n");
    for (v, t) in lhs_vars {
        s += &format!("(declare-const v_{} (_ BitVec 32))\n", v);
        if *t == Type::I1 {
            s += &format!("(assert (bvule v_{} #x00000001))\n", v);
        }
    }
    s += &computed_defs(r);
    if let Some(g) = &r.guard {
        s += &format!("(assert (= {} #x00000001))\n", g.smt());
    }
    s
}

// TRLC-LINKS: REQ-TC-104
/// The definitions of the computed variables (`i1` ones masked to one bit).
fn computed_defs(r: &Rule) -> String {
    let mut s = String::new();
    for (v, t, e) in &r.computed {
        let term = e.smt();
        let term = if *t == Type::I1 {
            format!("(bvand {} #x00000001)", term)
        } else {
            term
        };
        s += &format!("(define-fun v_{} () (_ BitVec 32) {})\n", v, term);
    }
    s
}

/// Outcome of proving a rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Proven,
    /// The guard can never hold.
    Vacuous,
    Refuted,
    Unknown(String),
    Malformed(String),
}

// TRLC-LINKS: REQ-TC-104
/// Proves every rule with one run of `solver` (after its sanity check); one verdict per
/// rule.
pub fn prove_all(rules: &[Rule], solver: crate::smt::Solver) -> Result<Vec<Verdict>, String> {
    crate::smt::sanity(solver)?;
    let mut script = String::new();
    let mut idx = Vec::new();
    for r in rules {
        match obligation(r) {
            Ok(o) => {
                idx.push(None);
                script += &o;
            }
            Err(e) => idx.push(Some(Verdict::Malformed(e))),
        }
    }
    let out = crate::smt::run_solver(solver, &script, 60_000)?;
    let mut it = out.iter();
    let v = idx
        .into_iter()
        .map(|m| m.map_or_else(|| answer(&mut it), Ok))
        .collect::<Result<Vec<Verdict>, String>>()?;
    if let Some(extra) = it.next() {
        return Err(format!("unexpected solver output {}", extra));
    }
    Ok(v)
}

// TRLC-LINKS: REQ-TC-104
/// The verdict of the next two answers (vacuity check, proof).
fn answer(it: &mut std::slice::Iter<String>) -> Result<Verdict, String> {
    let a = it.next().ok_or("solver output ended early")?;
    let b = it.next().ok_or("solver output ended early")?;
    Ok(match (a.as_str(), b.as_str()) {
        ("sat", "unsat") => Verdict::Proven,
        ("unsat", _) => Verdict::Vacuous,
        (_, "sat") => Verdict::Refuted,
        (x, y) => Verdict::Unknown(format!("{} / {}", x, y)),
    })
}
