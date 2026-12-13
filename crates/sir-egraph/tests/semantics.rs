//! The SMT encoding of every modelled operation agrees with the interpreter
//! (`sir::interp::eval_pure`, via `lang::eval_op`) on boundary and random operands.

mod common;
use common::{eval_terms, solver_or_skip, Rng, EDGES};
use sir::{Cond, Flags, Imm, Inst, Space, Type};
use sir_egraph::lang::{eval_op, in_domain, model_inst, OpInfo, MODELLED};
use sir_egraph::proof::arg_tys;
use sir_egraph::smt::{bv, op_term};

const TYS: [Type; 7] = [
    Type::I1,
    Type::I32,
    Type::U32,
    Type::Q31,
    Type::UQ32,
    Type::Ptr(Space::Dm),
    Type::Ptr(Space::Pm),
];

fn conds(op: sir::Opcode) -> Vec<Option<Cond>> {
    if op == sir::Opcode::Cmp {
        Cond::ALL.iter().map(|c| Some(*c)).collect()
    } else {
        vec![None]
    }
}

/// The probes of `op` with result type `ty` and operand type `from` (compares: `i1` only).
fn flag_probes(op: sir::Opcode, types: (Type, Type)) -> Vec<OpInfo> {
    let (ty, from) = types;
    let cmp = op == sir::Opcode::Cmp;
    if cmp && ty != Type::I1 {
        return vec![];
    }
    let mut v = Vec::new();
    for (sat, rnd) in [(false, false), (true, false), (false, true), (true, true)] {
        v.extend(conds(op).into_iter().map(|cond| OpInfo {
            op,
            sat,
            rnd,
            cond,
            ty,
            from: Some(from),
        }));
    }
    v
}

fn probes_of(op: sir::Opcode) -> Vec<OpInfo> {
    let mut v = Vec::new();
    for &ty in &TYS {
        for &from in &TYS {
            v.extend(flag_probes(op, (ty, from)));
        }
    }
    v
}

/// The modelled form of a probe and its operand types, if it is modelled.
fn model_probe(probe: &OpInfo) -> Option<(OpInfo, Vec<Type>)> {
    let ats = arg_tys(probe);
    let i = Inst {
        result: Some(sir::Value(0)),
        ty: Some(probe.ty),
        op: probe.op,
        flags: Flags {
            sat: probe.sat,
            rnd: probe.rnd,
            ..Flags::default()
        },
        imm: match probe.cond {
            Some(c) => Imm::Cond(c),
            None => Imm::None,
        },
        args: vec![],
    };
    model_inst(&i, &ats).map(|o| (o, ats))
}

/// Every modelled operation the pass can create, with its operand types.
pub fn all_ops() -> Vec<(OpInfo, Vec<Type>)> {
    let mut out: Vec<(OpInfo, Vec<Type>)> = Vec::new();
    let modelled = MODELLED.iter().flat_map(|op| probes_of(*op));
    for (o, ats) in modelled.filter_map(|p| model_probe(&p)) {
        if !out.iter().any(|(x, _)| *x == o) {
            out.push((o, ats));
        }
    }
    out
}

/// All pairs of boundary words for binary operations, all of them for unary ones.
fn edge_cases(rng: &mut Rng, n: usize) -> Vec<Vec<u32>> {
    if n == 1 {
        return EDGES.iter().map(|w| vec![*w]).collect();
    }
    let mut cases = Vec::new();
    let step = if n == 3 { 5 } else { 1 };
    for a in EDGES {
        for b in EDGES.iter().step_by(step) {
            cases.push(edge_case(rng, (a, *b), n));
        }
    }
    cases
}

/// The operands `ab`, after a random condition bit for a select.
fn edge_case(rng: &mut Rng, ab: (u32, u32), n: usize) -> Vec<u32> {
    let mut c = vec![ab.0, ab.1];
    if n == 3 {
        c.insert(0, rng.word() & 1);
    }
    c
}

/// Boundary and random operand words for an operation of `n` operands.
fn cases(rng: &mut Rng, n: usize) -> Vec<Vec<u32>> {
    let mut cases = edge_cases(rng, n);
    for _ in 0..60 {
        cases.push((0..n).map(|_| rng.word()).collect());
        // small shift amounts in both directions
        let mut c: Vec<u32> = (0..n).map(|_| rng.word()).collect();
        if n == 2 {
            c[1] = (rng.word() % 80).wrapping_sub(40);
        }
        cases.push(c);
    }
    cases
}

/// The terms and interpreter results to compare.
#[derive(Default)]
struct Checks {
    terms: Vec<String>,
    expect: Vec<(String, u32)>,
}

impl Checks {
    fn add(&mut self, op: (&OpInfo, &[Type]), mut c: Vec<u32>) {
        let (o, ats) = op;
        for (w, t) in c.iter_mut().zip(ats) {
            if !in_domain(*w, *t) {
                *w &= 1;
            }
        }
        let args: Vec<String> = c.iter().map(|w| bv(*w)).collect();
        let term = op_term(o, &args, ats).expect("encoding");
        let want = eval_op(o, &c, ats);
        self.terms.push(term);
        self.expect
            .push((format!("{:?} {:?} {:x?}", o.op, o, c), want));
    }

    /// The mismatches between the solver's values and the interpreter's.
    fn mismatches(&self) -> Vec<String> {
        let out = eval_terms(&self.terms);
        out.iter()
            .zip(&self.expect)
            .filter(|(got, (_, want))| *got != want)
            .map(|(got, (what, want))| format!("{}: smt {:#x}, interp {:#x}", what, got, want))
            .collect()
    }
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn encoding_matches_interpreter() {
    if !solver_or_skip("encoding_matches_interpreter") {
        return;
    }
    let ops = all_ops();
    assert!(ops.len() > 100, "only {} modelled operations", ops.len());
    let mut rng = Rng(0x5eed_1234_abcd_0001);
    let mut checks = Checks::default();
    for (o, ats) in &ops {
        for c in cases(&mut rng, ats.len()) {
            checks.add((o, ats), c);
        }
    }
    let bad = checks.mismatches();
    eprintln!("{} operations, {} cases", ops.len(), checks.expect.len());
    assert!(
        bad.is_empty(),
        "{} mismatches:\n{}",
        bad.len(),
        bad[..bad.len().min(20)].join("\n")
    );
}
