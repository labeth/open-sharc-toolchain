// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! The rewrite rules. Each [`Rule`] is a typed template instance: a left and a right
//! pattern over the symbols of [`crate::lang`], optionally with constant variables (which
//! must match constant e-classes), a guard over them and computed constants for the right
//! side. Guards and computed constants are [`CExpr`] terms, which have both a Rust
//! evaluator and an SMT encoding.
//!
//! Soundness: the `proofs` test proves, for every rule, with z3 over the encoding of
//! [`crate::smt`], that `guard -> lhs = rhs` for all values of the variables (i1 variables
//! range over 0 and 1). It also type-checks both sides. A rule that is not proven fails the
//! test; there is no list of exceptions.
//!
//! Families:
//! * `int`: two's complement identities of add/sub/neg/mul/and/or/xor/not (wrapping).
//! * `shift`: constant shift combining, multiply by a power of two.
//! * `sel`: compare and select simplification, select to min/max/abs/clip.
//! * `frac`: saturating and fractional (1.31) identities.
//! * `addr`: pointer arithmetic.
//! * `conv`: round trips through conversions and bit casts.
//!
//! No float rules: SHARC float operations flush denormals and turn every NaN into all ones
//! (`sir::arith`), so even `-(-x) = x` is false for f32; the identities that do hold are
//! not worth an encoding of the float unit. `-ffast-math` licenses only the division
//! sequence and reassociation of marked additions (handled elsewhere), not unproven rules.

use crate::lang::{const_sym, ty_code};
use sir::{Cond, Space, Type};

/// A guard / constant expression over 32-bit words (booleans are 0 and 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CExpr {
    Var(String),
    Lit(u32),
    App(String, Vec<CExpr>),
}

/// One operation of [`CExpr`]: its name, arity, evaluator and SMT encoding (unary
/// operations get `0` and an empty string as their second operand).
struct OpDef {
    name: &'static str,
    arity: usize,
    eval: fn(u32, u32) -> u32,
    smt: fn(&str, &str) -> String,
}

// TRLC-LINKS: REQ-TC-104
fn b(p: bool) -> u32 {
    p as u32
}

// TRLC-LINKS: REQ-TC-104
fn bit(p: String) -> String {
    format!("(ite {} #x00000001 #x00000000)", p)
}

const CEXPR_OPS: [OpDef; 17] = [
    OpDef {
        name: "add",
        arity: 2,
        eval: |x, y| x.wrapping_add(y),
        smt: |x, y| format!("(bvadd {} {})", x, y),
    },
    OpDef {
        name: "sub",
        arity: 2,
        eval: |x, y| x.wrapping_sub(y),
        smt: |x, y| format!("(bvsub {} {})", x, y),
    },
    OpDef {
        name: "neg",
        arity: 1,
        eval: |x, _| x.wrapping_neg(),
        smt: |x, _| format!("(bvneg {})", x),
    },
    OpDef {
        name: "shl",
        arity: 2,
        eval: |x, y| x.checked_shl(y).unwrap_or(0),
        smt: |x, y| format!("(bvshl {} {})", x, y),
    },
    OpDef {
        name: "lshr",
        arity: 2,
        eval: |x, y| x.checked_shr(y).unwrap_or(0),
        smt: |x, y| format!("(bvlshr {} {})", x, y),
    },
    OpDef {
        name: "and",
        arity: 2,
        eval: |x, y| x & y,
        smt: |x, y| format!("(bvand {} {})", x, y),
    },
    OpDef {
        name: "or",
        arity: 2,
        eval: |x, y| x | y,
        smt: |x, y| format!("(bvor {} {})", x, y),
    },
    OpDef {
        name: "not",
        arity: 1,
        eval: |x, _| !x,
        smt: |x, _| format!("(bvnot {})", x),
    },
    OpDef {
        name: "clz",
        arity: 1,
        eval: |x, _| x.leading_zeros(),
        smt: |x, _| crate::smt::clz(x),
    },
    OpDef {
        name: "eq",
        arity: 2,
        eval: |x, y| b(x == y),
        smt: |x, y| bit(format!("(= {} {})", x, y)),
    },
    OpDef {
        name: "ne",
        arity: 2,
        eval: |x, y| b(x != y),
        smt: |x, y| bit(format!("(not (= {} {}))", x, y)),
    },
    OpDef {
        name: "ult",
        arity: 2,
        eval: |x, y| b(x < y),
        smt: |x, y| bit(format!("(bvult {} {})", x, y)),
    },
    OpDef {
        name: "ule",
        arity: 2,
        eval: |x, y| b(x <= y),
        smt: |x, y| bit(format!("(bvule {} {})", x, y)),
    },
    OpDef {
        name: "slt",
        arity: 2,
        eval: |x, y| b((x as i32) < (y as i32)),
        smt: |x, y| bit(format!("(bvslt {} {})", x, y)),
    },
    OpDef {
        name: "sle",
        arity: 2,
        eval: |x, y| b((x as i32) <= (y as i32)),
        smt: |x, y| bit(format!("(bvsle {} {})", x, y)),
    },
    OpDef {
        name: "land",
        arity: 2,
        eval: |x, y| b(x != 0 && y != 0),
        smt: |x, y| {
            bit(format!(
                "(and (not (= {} #x00000000)) (not (= {} #x00000000)))",
                x, y
            ))
        },
    },
    OpDef {
        name: "lor",
        arity: 2,
        eval: |x, y| b(x != 0 || y != 0),
        smt: |x, y| {
            bit(format!(
                "(or (not (= {} #x00000000)) (not (= {} #x00000000)))",
                x, y
            ))
        },
    },
];

// TRLC-LINKS: REQ-TC-104
/// The definition of a parsed operation (parsing admits only the names of the table).
fn op_def(op: &str) -> &'static OpDef {
    CEXPR_OPS
        .iter()
        .find(|d| d.name == op)
        .unwrap_or_else(|| unreachable!())
}

impl CExpr {
    // TRLC-LINKS: REQ-TC-104
    /// Parses `(op a b)`, `?var`, decimal or negative literals.
    pub fn parse(s: &str) -> Result<CExpr, String> {
        let toks: Vec<String> = s
            .replace('(', " ( ")
            .replace(')', " ) ")
            .split_whitespace()
            .map(String::from)
            .collect();
        let mut pos = 0;
        let e = Self::parse_at(&toks, &mut pos)?;
        if pos != toks.len() {
            return Err(format!("trailing tokens in {}", s));
        }
        Ok(e)
    }

    // TRLC-LINKS: REQ-TC-104
    fn parse_at(t: &[String], pos: &mut usize) -> Result<CExpr, String> {
        let tok = t.get(*pos).ok_or("unexpected end")?.clone();
        *pos += 1;
        if tok == "(" {
            let op = t.get(*pos).ok_or("unexpected end")?.clone();
            *pos += 1;
            let arity = CEXPR_OPS
                .iter()
                .find(|d| d.name == op)
                .ok_or(format!("unknown guard op {}", op))?
                .arity;
            let mut args = Vec::new();
            while t.get(*pos).map(String::as_str) != Some(")") {
                args.push(Self::parse_at(t, pos)?);
            }
            *pos += 1;
            if args.len() != arity {
                return Err(format!("{} takes {} operands", op, arity));
            }
            Ok(CExpr::App(op, args))
        } else if let Some(v) = tok.strip_prefix('?') {
            Ok(CExpr::Var(v.to_string()))
        } else if let Ok(n) = tok.parse::<i64>() {
            Ok(CExpr::Lit(n as u32))
        } else {
            Err(format!("bad guard token {}", tok))
        }
    }

    // TRLC-LINKS: REQ-TC-104
    pub fn eval(&self, env: &dyn Fn(&str) -> Option<u32>) -> Option<u32> {
        match self {
            CExpr::Var(v) => env(v),
            CExpr::Lit(n) => Some(*n),
            CExpr::App(op, a) => {
                let x = a[0].eval(env)?;
                let y = match a.get(1) {
                    Some(e) => e.eval(env)?,
                    None => 0,
                };
                Some((op_def(op).eval)(x, y))
            }
        }
    }

    // TRLC-LINKS: REQ-TC-104
    /// The SMT term (a `(_ BitVec 32)`); variables are named `v_<name>`.
    pub fn smt(&self) -> String {
        match self {
            CExpr::Var(v) => format!("v_{}", v),
            CExpr::Lit(n) => crate::smt::bv(*n),
            CExpr::App(op, a) => {
                let x = a[0].smt();
                let y = a.get(1).map(|e| e.smt()).unwrap_or_default();
                (op_def(op).smt)(&x, &y)
            }
        }
    }
}

/// One rule instance (a template at one type).
#[derive(Clone, Debug)]
pub struct Rule {
    pub name: String,
    pub lhs: String,
    pub rhs: String,
    /// Variables of `lhs` that must match constant e-classes (available to guard and
    /// computed constants).
    pub consts: Vec<String>,
    pub guard: Option<CExpr>,
    /// Constants created for the right side: variable, type, value.
    pub computed: Vec<(String, Type, CExpr)>,
}

// TRLC-LINKS: REQ-TC-104
/// Expands `{T}` to the type code and `#N:ty` / `#N` (type `{T}`) to constant symbols.
fn expand(s: &str, t: Type) -> String {
    let s = s.replace("{T}", &ty_code(t));
    let mut out = String::new();
    for tok in s.replace('(', " ( ").replace(')', " ) ").split_whitespace() {
        let piece = expand_token(tok, t);
        if !out.is_empty() && piece != ")" && !out.ends_with('(') {
            out.push(' ');
        }
        out.push_str(&piece);
    }
    out
}

// TRLC-LINKS: REQ-TC-104
/// One token of [`expand`]: a `#N:ty` / `#N` constant becomes its symbol.
fn expand_token(tok: &str, t: Type) -> String {
    let Some(c) = tok.strip_prefix('#') else {
        return tok.to_string();
    };
    let (n, ty) = match c.split_once(':') {
        Some((n, ty)) => (n, crate::lang::parse_ty(ty).expect("type in constant")),
        None => (c, t),
    };
    let w = n.parse::<i64>().expect("constant") as u32;
    const_sym(w, ty)
}

/// The left and the right side of a rule template.
type Sides<'a> = (&'a str, &'a str);

/// An unguarded template: name, types, left and right side.
type Simple = (&'static str, &'static [Type], &'static str, &'static str);

/// A template with constant variables, a guard and computed constants.
struct Spec<'a> {
    name: &'a str,
    tys: &'a [Type],
    lhs: &'a str,
    rhs: &'a str,
    consts: &'a [&'a str],
    guard: Option<&'a str>,
    /// Variable, type (`None`: the rule's type) and value.
    computed: &'a [(&'a str, Option<Type>, &'a str)],
}

impl Spec<'_> {
    // TRLC-LINKS: REQ-TC-104
    /// The instance at type `t`.
    fn instance(&self, t: Type) -> Rule {
        Rule {
            name: format!("{}/{}", self.name, ty_code(t)),
            lhs: expand(self.lhs, t),
            rhs: expand(self.rhs, t),
            consts: self.consts.iter().map(|c| c.to_string()).collect(),
            guard: self.guard.map(|g| CExpr::parse(g).expect("guard")),
            computed: self.computed_at(t),
        }
    }

    // TRLC-LINKS: REQ-TC-104
    fn computed_at(&self, t: Type) -> Vec<(String, Type, CExpr)> {
        self.computed
            .iter()
            .map(|(v, ty, e)| {
                (
                    v.to_string(),
                    ty.unwrap_or(t),
                    CExpr::parse(e).expect("computed"),
                )
            })
            .collect()
    }
}

struct Cat(Vec<Rule>);

impl Cat {
    // TRLC-LINKS: REQ-TC-104
    fn add(&mut self, name: &str, tys: &[Type], sides: Sides<'_>) {
        self.full(&Spec {
            name,
            tys,
            lhs: sides.0,
            rhs: sides.1,
            consts: &[],
            guard: None,
            computed: &[],
        });
    }

    // TRLC-LINKS: REQ-TC-104
    fn simple(&mut self, table: &[Simple]) {
        for &(name, tys, lhs, rhs) in table {
            self.add(name, tys, (lhs, rhs));
        }
    }

    // TRLC-LINKS: REQ-TC-104
    fn guarded(&mut self, table: &[Spec<'_>]) {
        for s in table {
            self.full(s);
        }
    }

    // TRLC-LINKS: REQ-TC-104
    fn full(&mut self, s: &Spec<'_>) {
        for &t in s.tys {
            self.0.push(s.instance(t));
        }
    }
}

use Type::*;

/// Integer word types with wrapping add/sub/neg and bitwise operations.
const WRAP: [Type; 4] = [I32, U32, Q31, UQ32];
const INT: [Type; 2] = [I32, U32];
/// Types with `neg` and `abs` (not unsigned, sir verifier).
const NEGT: [Type; 2] = [I32, Q31];
const BITS: [Type; 5] = [I1, I32, U32, Q31, UQ32];
const SIGNED: [Type; 2] = [I32, Q31];
const CMP_TYS: [Type; 7] = [I1, I32, U32, Q31, UQ32, Ptr(Space::Dm), Ptr(Space::Pm)];
const SEL_TYS: [Type; 7] = [I1, I32, U32, Q31, UQ32, Ptr(Space::Dm), Ptr(Space::Pm)];
const SAT_TYS: [Type; 4] = [I32, Q31, U32, UQ32];

// TRLC-LINKS: REQ-TC-104
/// The rule catalogue (every instance).
pub fn all() -> Vec<Rule> {
    let mut c = Cat(Vec::new());
    int_rules(&mut c);
    shift_rules(&mut c);
    sel_rules(&mut c);
    frac_rules(&mut c);
    addr_rules(&mut c);
    conv_rules(&mut c);
    c.0
}

// --- int: wrapping two's complement -------------------------------------------------------

const INT_HEAD: [Simple; 6] = [
    ("add-comm", &WRAP, "(add:{T} ?a ?b)", "(add:{T} ?b ?a)"),
    (
        "add-assoc",
        &WRAP,
        "(add:{T} (add:{T} ?a ?b) ?c)",
        "(add:{T} ?a (add:{T} ?b ?c))",
    ),
    ("add-zero", &WRAP, "(add:{T} ?a #0)", "?a"),
    ("sub-zero", &WRAP, "(sub:{T} ?a #0)", "?a"),
    ("sub-self", &WRAP, "(sub:{T} ?a ?a)", "#0"),
    ("zero-sub", &NEGT, "(sub:{T} #0 ?a)", "(neg:{T} ?a)"),
];

const SUB_CONST: [Spec<'static>; 1] = [Spec {
    name: "sub-const",
    tys: &WRAP,
    lhs: "(sub:{T} ?a ?k)",
    rhs: "(add:{T} ?a ?n)",
    consts: &["k"],
    guard: None,
    computed: &[("n", None, "(neg ?k)")],
}];

const INT_TAIL: [Simple; 9] = [
    (
        "add-neg",
        &NEGT,
        "(add:{T} ?a (neg:{T} ?b))",
        "(sub:{T} ?a ?b)",
    ),
    (
        "sub-neg",
        &NEGT,
        "(sub:{T} ?a (neg:{T} ?b))",
        "(add:{T} ?a ?b)",
    ),
    ("neg-neg", &NEGT, "(neg:{T} (neg:{T} ?a))", "?a"),
    (
        "neg-sub",
        &NEGT,
        "(neg:{T} (sub:{T} ?a ?b))",
        "(sub:{T} ?b ?a)",
    ),
    (
        "add-sub-cancel",
        &WRAP,
        "(add:{T} (sub:{T} ?a ?b) ?b)",
        "?a",
    ),
    (
        "sub-add-cancel",
        &WRAP,
        "(sub:{T} (add:{T} ?a ?b) ?b)",
        "?a",
    ),
    (
        "sub-sub",
        &WRAP,
        "(sub:{T} (sub:{T} ?a ?b) ?c)",
        "(sub:{T} ?a (add:{T} ?b ?c))",
    ),
    ("not-not", &BITS, "(not:{T} (not:{T} ?a))", "?a"),
    ("not-neg", &WRAP, "(not:{T} ?a)", "(sub:{T} #-1 ?a)"),
];

const BIT_RULES: [Simple; 17] = [
    ("and-one-i1", &[I1], "(and:{T} ?a #1)", "?a"),
    ("or-one-i1", &[I1], "(or:{T} ?a #1)", "#1"),
    ("xor-one-i1", &[I1], "(xor:{T} ?a #1)", "(not:{T} ?a)"),
    ("and-self", &BITS, "(and:{T} ?a ?a)", "?a"),
    ("or-self", &BITS, "(or:{T} ?a ?a)", "?a"),
    ("xor-self", &BITS, "(xor:{T} ?a ?a)", "#0"),
    (
        "xor-ones",
        &[I32, U32, Q31, UQ32],
        "(xor:{T} ?a #-1)",
        "(not:{T} ?a)",
    ),
    ("and-absorb", &BITS, "(and:{T} ?a (or:{T} ?a ?b))", "?a"),
    ("or-absorb", &BITS, "(or:{T} ?a (and:{T} ?a ?b))", "?a"),
    (
        "demorgan-and",
        &BITS,
        "(and:{T} (not:{T} ?a) (not:{T} ?b))",
        "(not:{T} (or:{T} ?a ?b))",
    ),
    (
        "demorgan-or",
        &BITS,
        "(or:{T} (not:{T} ?a) (not:{T} ?b))",
        "(not:{T} (and:{T} ?a ?b))",
    ),
    (
        "and-or-dist",
        &BITS,
        "(or:{T} (and:{T} ?a ?b) (and:{T} ?a ?c))",
        "(and:{T} ?a (or:{T} ?b ?c))",
    ),
    (
        "xor-and-dist",
        &BITS,
        "(xor:{T} (and:{T} ?a ?b) (and:{T} ?a ?c))",
        "(and:{T} ?a (xor:{T} ?b ?c))",
    ),
    ("mul-comm", &INT, "(mul:{T} ?a ?b)", "(mul:{T} ?b ?a)"),
    ("mul-one", &INT, "(mul:{T} ?a #1)", "?a"),
    ("mul-zero", &INT, "(mul:{T} ?a #0)", "#0"),
    ("add-self", &INT, "(add:{T} ?a ?a)", "(shl:{T} ?a #1:i32)"),
];

// TRLC-LINKS: REQ-TC-104
fn int_rules(c: &mut Cat) {
    c.simple(&INT_HEAD);
    c.guarded(&SUB_CONST);
    c.simple(&INT_TAIL);
    for (op, unit, zero) in [
        ("and", Some("-1"), Some("0")),
        ("or", Some("0"), Some("-1")),
        ("xor", Some("0"), None),
    ] {
        c.add(
            &format!("{}-comm", op),
            &BITS,
            (
                &format!("({op}:{{T}} ?a ?b)", op = op),
                &format!("({op}:{{T}} ?b ?a)", op = op),
            ),
        );
        c.add(
            &format!("{}-assoc", op),
            &BITS,
            (
                &format!("({op}:{{T}} ({op}:{{T}} ?a ?b) ?c)", op = op),
                &format!("({op}:{{T}} ?a ({op}:{{T}} ?b ?c))", op = op),
            ),
        );
        unit_rule(c, op, unit);
        zero_rule(c, op, zero);
    }
    c.simple(&BIT_RULES);
}

// TRLC-LINKS: REQ-TC-104
/// The bitwise types for a unit or zero constant `k`: i1 constants are 0 and 1, so only
/// a constant 0 also holds at i1.
fn bits_for(k: &str) -> Vec<Type> {
    BITS.iter()
        .copied()
        .filter(|t| *t != I1 || k == "0")
        .collect()
}

// TRLC-LINKS: REQ-TC-104
fn unit_rule(c: &mut Cat, op: &str, unit: Option<&str>) {
    let Some(u) = unit else {
        return;
    };
    // i1 constants are 0 and 1: the all-ones unit of AND is 1 there.
    c.add(
        &format!("{}-unit", op),
        &bits_for(u),
        (&format!("({}:{{T}} ?a #{})", op, u), "?a"),
    );
}

// TRLC-LINKS: REQ-TC-104
fn zero_rule(c: &mut Cat, op: &str, zero: Option<&str>) {
    let Some(z) = zero else {
        return;
    };
    c.add(
        &format!("{}-zero", op),
        &bits_for(z),
        (&format!("({}:{{T}} ?a #{})", op, z), &format!("#{}", z)),
    );
}

// --- shift: constant amounts -------------------------------------------------------------

const SHIFT_RULES: [Spec<'static>; 7] = [
    Spec {
        name: "mul-pow2",
        tys: &INT,
        lhs: "(mul:{T} ?a ?c)",
        rhs: "(shl:{T} ?a ?k)",
        consts: &["c"],
        guard: Some("(land (ne ?c 0) (eq (and ?c (sub ?c 1)) 0))"),
        computed: &[("k", Some(I32), "(sub 31 (clz ?c))")],
    },
    Spec {
        name: "shl-shl",
        tys: &INT,
        lhs: "(shl:{T} (shl:{T} ?a ?p) ?q)",
        rhs: "(shl:{T} ?a ?s)",
        consts: &["p", "q"],
        guard: Some("(land (land (ule ?p 31) (ule ?q 31)) (ule (add ?p ?q) 31))"),
        computed: &[("s", Some(I32), "(add ?p ?q)")],
    },
    Spec {
        name: "shl-shl-out",
        tys: &INT,
        lhs: "(shl:{T} (shl:{T} ?a ?p) ?q)",
        rhs: "#0",
        consts: &["p", "q"],
        guard: Some("(land (land (ule ?p 31) (ule ?q 31)) (ult 31 (add ?p ?q)))"),
        computed: &[],
    },
    Spec {
        name: "shr-shr",
        tys: &[U32, I32, Q31, UQ32],
        lhs: "(shr:{T} (shr:{T} ?a ?p) ?q)",
        rhs: "(shr:{T} ?a ?s)",
        consts: &["p", "q"],
        guard: Some("(land (land (ule ?p 31) (ule ?q 31)) (ule (add ?p ?q) 31))"),
        computed: &[("s", Some(I32), "(add ?p ?q)")],
    },
    Spec {
        name: "shr-shr-out",
        tys: &[U32, UQ32],
        lhs: "(shr:{T} (shr:{T} ?a ?p) ?q)",
        rhs: "#0",
        consts: &["p", "q"],
        guard: Some("(land (land (ule ?p 31) (ule ?q 31)) (ult 31 (add ?p ?q)))"),
        computed: &[],
    },
    Spec {
        name: "shr-shr-sign",
        tys: &[I32, Q31],
        lhs: "(shr:{T} (shr:{T} ?a ?p) ?q)",
        rhs: "(shr:{T} ?a #31:i32)",
        consts: &["p", "q"],
        guard: Some("(land (land (ule ?p 31) (ule ?q 31)) (ult 31 (add ?p ?q)))"),
        computed: &[],
    },
    Spec {
        name: "shl-and-pow2",
        tys: &INT,
        lhs: "(and:{T} (shl:{T} ?a ?p) ?m)",
        rhs: "#0",
        consts: &["p", "m"],
        guard: Some("(land (ule ?p 31) (eq (and ?m (not (shl -1 ?p))) ?m))"),
        computed: &[],
    },
];

// TRLC-LINKS: REQ-TC-104
fn shift_rules(c: &mut Cat) {
    c.guarded(&SHIFT_RULES);
}

// --- sel: compares and selects -----------------------------------------------------------

const SELECT_HEAD: [Simple; 2] = [
    ("select-same", &SEL_TYS, "(select:{T} ?c ?a ?a)", "?a"),
    (
        "select-not",
        &SEL_TYS,
        "(select:{T} (not:i1 ?c) ?a ?b)",
        "(select:{T} ?c ?b ?a)",
    ),
];

const SELECT_CONST: [Spec<'static>; 2] = [
    Spec {
        name: "select-const",
        tys: &SEL_TYS,
        lhs: "(select:{T} ?c ?a ?b)",
        rhs: "?a",
        consts: &["c"],
        guard: Some("(eq (and ?c 1) 1)"),
        computed: &[],
    },
    Spec {
        name: "select-const-f",
        tys: &SEL_TYS,
        lhs: "(select:{T} ?c ?a ?b)",
        rhs: "?b",
        consts: &["c"],
        guard: Some("(eq (and ?c 1) 0)"),
        computed: &[],
    },
];

const SELECT_BOOL: [Simple; 4] = [
    ("select-bool", &[I1], "(select:i1 ?c #1 #0)", "?c"),
    (
        "select-bool-not",
        &[I1],
        "(select:i1 ?c #0 #1)",
        "(not:i1 ?c)",
    ),
    (
        "select-and",
        &[I1],
        "(select:i1 ?c ?a #0)",
        "(and:i1 ?c ?a)",
    ),
    ("select-or", &[I1], "(select:i1 ?c #1 ?b)", "(or:i1 ?c ?b)"),
];

const MINMAX: [Simple; 4] = [
    ("min-comm", &SIGNED, "(min:{T} ?a ?b)", "(min:{T} ?b ?a)"),
    ("max-comm", &SIGNED, "(max:{T} ?a ?b)", "(max:{T} ?b ?a)"),
    ("min-self", &SIGNED, "(min:{T} ?a ?a)", "?a"),
    ("max-self", &SIGNED, "(max:{T} ?a ?a)", "?a"),
];

const CLIP: [Spec<'static>; 2] = [
    Spec {
        name: "clip-minmax",
        tys: &SIGNED,
        lhs: "(min:{T} (max:{T} ?a ?d) ?c)",
        rhs: "(clip:{T} ?a ?c)",
        consts: &["c", "d"],
        guard: Some("(land (sle 0 ?c) (eq ?d (neg ?c)))"),
        computed: &[],
    },
    Spec {
        name: "clip-maxmin",
        tys: &SIGNED,
        lhs: "(max:{T} (min:{T} ?a ?c) ?d)",
        rhs: "(clip:{T} ?a ?c)",
        consts: &["c", "d"],
        guard: Some("(land (sle 0 ?c) (eq ?d (neg ?c)))"),
        computed: &[],
    },
];

// TRLC-LINKS: REQ-TC-104
fn sel_rules(c: &mut Cat) {
    for &t in &CMP_TYS {
        for cnd in Cond::ALL {
            cmp_rules(c, t, cnd);
        }
    }
    c.simple(&SELECT_HEAD);
    c.guarded(&SELECT_CONST);
    c.simple(&SELECT_BOOL);
    // Select of a compare of its own operands: min and max (signed types: MIN/MAX are
    // signed on the ALU, PGR 11-22), abs and clip.
    for m in [
        ("lt", true, "min"),
        ("le", true, "min"),
        ("gt", true, "max"),
        ("ge", true, "max"),
        ("lt", false, "max"),
        ("le", false, "max"),
        ("gt", false, "min"),
        ("ge", false, "min"),
    ] {
        select_minmax(c, m);
    }
    c.simple(&MINMAX);
    for (cn, neg_first) in [("lt", true), ("le", true), ("gt", false), ("ge", false)] {
        select_abs(c, cn, neg_first);
    }
    c.guarded(&CLIP);
}

// TRLC-LINKS: REQ-TC-104
fn cmp_rules(c: &mut Cat, t: Type, cnd: Cond) {
    let cn = cnd.name();
    let inv = cnd.invert().name();
    let sw = cnd.swap().name();
    c.add(
        &format!("not-cmp-{}", cn),
        &[t],
        (
            &format!("(not:i1 (cmp.{}:{{T}} ?a ?b))", cn),
            &format!("(cmp.{}:{{T}} ?a ?b)", inv),
        ),
    );
    c.add(
        &format!("cmp-swap-{}", cn),
        &[t],
        (
            &format!("(cmp.{}:{{T}} ?a ?b)", cn),
            &format!("(cmp.{}:{{T}} ?b ?a)", sw),
        ),
    );
    let refl = matches!(cnd, Cond::Eq | Cond::Le | Cond::Ge);
    c.add(
        &format!("cmp-self-{}", cn),
        &[t],
        (
            &format!("(cmp.{}:{{T}} ?a ?a)", cn),
            if refl { "#1:i1" } else { "#0:i1" },
        ),
    );
}

// TRLC-LINKS: REQ-TC-104
/// `select (cmp.<cn> a b) x y` to `<op> a b`; `a_first`: `x` is `a`.
fn select_minmax(c: &mut Cat, (cn, a_first, op): (&str, bool, &str)) {
    let (x, y, suffix) = if a_first {
        ("?a", "?b", "")
    } else {
        ("?b", "?a", "-r")
    };
    c.add(
        &format!("select-{}-{}{}", op, cn, suffix),
        &SIGNED,
        (
            &format!("(select:{{T}} (cmp.{}:{{T}} ?a ?b) {} {})", cn, x, y),
            &format!("({}:{{T}} ?a ?b)", op),
        ),
    );
}

// TRLC-LINKS: REQ-TC-104
fn select_abs(c: &mut Cat, cn: &str, neg_first: bool) {
    let (x, y) = if neg_first {
        ("(neg:{T} ?a)", "?a")
    } else {
        ("?a", "(neg:{T} ?a)")
    };
    c.add(
        &format!("select-abs-{}", cn),
        &SIGNED,
        (
            &format!("(select:{{T}} (cmp.{}:{{T}} ?a #0) {} {})", cn, x, y),
            "(abs:{T} ?a)",
        ),
    );
}

// --- frac: saturating and 1.31 fractional ------------------------------------------------

const SAT_RULES: [Simple; 3] = [
    (
        "addsat-comm",
        &SAT_TYS,
        "(add.sat:{T} ?a ?b)",
        "(add.sat:{T} ?b ?a)",
    ),
    ("addsat-zero", &SAT_TYS, "(add.sat:{T} ?a #0)", "?a"),
    ("subsat-zero", &SAT_TYS, "(sub.sat:{T} ?a #0)", "?a"),
];

// TRLC-LINKS: REQ-TC-104
fn frac_rules(c: &mut Cat) {
    c.simple(&SAT_RULES);
    for f in ["", ".rnd", ".sat", ".sat.rnd"] {
        c.add(
            &format!("fmul{}-comm", f),
            &[Q31, UQ32],
            (
                &format!("(mul{}:{{T}} ?a ?b)", f),
                &format!("(mul{}:{{T}} ?b ?a)", f),
            ),
        );
        c.add(
            &format!("fmul{}-zero", f),
            &[Q31, UQ32],
            (&format!("(mul{}:{{T}} ?a #0)", f), "#0"),
        );
    }
    // Not included: rules whose proof needs multiplier algebra (associativity and
    // distributivity of mul, x * -1 = -x, the q31 x * -1.0 = -x family). cvc5 proves them,
    // but the bit-blasted SAT leg times out on 32- and 80-bit multipliers, and a rule
    // needs both solvers.

    // x * 2^-k (k >= 1) is an arithmetic right shift by k when not rounding.
    for f in ["", ".sat"] {
        c.full(&Spec {
            name: &format!("fmul{}-pow2", f),
            tys: &[Q31],
            lhs: &format!("(mul{}:{{T}} ?a ?c)", f),
            rhs: "(shr:{T} ?a ?k)",
            consts: &["c"],
            guard: Some("(land (land (ne ?c 0) (eq (and ?c (sub ?c 1)) 0)) (ult ?c 1073741825))"),
            computed: &[("k", Some(I32), "(clz ?c)")],
        });
    }
}

// --- addr: pointer arithmetic ------------------------------------------------------------

/// Pointer rules: name, left and right side (at each pointer type).
const PTR_RULES: [(&str, &str, &str); 6] = [
    (
        "ptradd-assoc",
        "(ptradd:{T} (ptradd:{T} ?p ?a) ?b)",
        "(ptradd:{T} ?p (add:i32 ?a ?b))",
    ),
    ("ptradd-zero", "(ptradd:{T} ?p #0:i32)", "?p"),
    ("ptrdiff-self", "(ptrdiff:{T} ?p ?p)", "#0:i32"),
    ("ptrdiff-add", "(ptrdiff:{T} (ptradd:{T} ?p ?a) ?p)", "?a"),
    (
        "ptrdiff-add2",
        "(ptrdiff:{T} (ptradd:{T} ?p ?a) (ptradd:{T} ?p ?b))",
        "(sub:i32 ?a ?b)",
    ),
    ("ptradd-diff", "(ptradd:{T} ?p (ptrdiff:{T} ?q ?p))", "?q"),
];

// TRLC-LINKS: REQ-TC-104
fn addr_rules(c: &mut Cat) {
    for tys in [[Ptr(Space::Dm)], [Ptr(Space::Pm)]] {
        for (name, lhs, rhs) in PTR_RULES {
            c.add(name, &tys, (lhs, rhs));
        }
    }
}

// --- conv: conversions and bit casts -----------------------------------------------------

const CONV_RULES: [Simple; 10] = [
    (
        "conv-i32-u32-i32",
        &[I32],
        "(conv:u32>i32 (conv:i32>u32 ?a))",
        "?a",
    ),
    (
        "conv-u32-i32-u32",
        &[U32],
        "(conv:i32>u32 (conv:u32>i32 ?a))",
        "?a",
    ),
    (
        "conv-i1-i32-i1",
        &[I1],
        "(conv:i32>i1 (conv:i1>i32 ?a))",
        "?a",
    ),
    (
        "conv-i1-u32-i1",
        &[I1],
        "(conv:u32>i1 (conv:i1>u32 ?a))",
        "?a",
    ),
    (
        "cmp-ne-bool",
        &[I32],
        "(cmp.ne:i32 (conv:i1>i32 ?c) #0)",
        "?c",
    ),
    (
        "cmp-eq-bool",
        &[I32],
        "(cmp.eq:i32 (conv:i1>i32 ?c) #0)",
        "(not:i1 ?c)",
    ),
    (
        "cmp-ne-bool-u",
        &[U32],
        "(cmp.ne:u32 (conv:i1>u32 ?c) #0)",
        "?c",
    ),
    (
        "cmp-eq-bool-u",
        &[U32],
        "(cmp.eq:u32 (conv:i1>u32 ?c) #0)",
        "(not:i1 ?c)",
    ),
    (
        "conv-cmp-ne",
        &[I32],
        "(conv:i32>i1 ?a)",
        "(cmp.ne:i32 ?a #0)",
    ),
    (
        "conv-cmp-ne-u",
        &[U32],
        "(conv:u32>i1 ?a)",
        "(cmp.ne:u32 ?a #0)",
    ),
];

// TRLC-LINKS: REQ-TC-104
fn conv_rules(c: &mut Cat) {
    c.simple(&CONV_RULES);
    for (a, b) in [
        (I32, U32),
        (I32, Q31),
        (I32, UQ32),
        (U32, Q31),
        (U32, UQ32),
        (Q31, UQ32),
    ] {
        for (x, y) in [(a, b), (b, a)] {
            c.add(
                &format!("bitcast-rt-{}", ty_code(y)),
                &[x],
                (
                    &format!("(bitcast:{y}>{{T}} (bitcast:{{T}}>{y} ?a))", y = ty_code(y)),
                    "?a",
                ),
            );
        }
    }
}
