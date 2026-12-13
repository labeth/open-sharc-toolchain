// ENGMODEL-OWNER-UNIT: FU-TC-SIR-EGRAPH
//! SMT-LIB2 encoding of the modelled operations (bit-vectors, exact SHARC semantics from
//! `sir::arith` as the interpreter applies them) and a driver for the `z3` binary.
//!
//! Every value of a modelled type is a `(_ BitVec 32)`; i1 values are the words 0 and 1
//! (the proofs assume this for i1 variables, and every i1 result is masked to bit 0 as in
//! `sir::interp::scalar_op`). The multiplier works on the 80-bit accumulator exactly as
//! `sir::arith::mac`, `acc_rnd`, `acc_sat` and `acc_extract` do.
//!
//! The encoding is checked against [`crate::lang::eval_op`] (the interpreter) on random and
//! boundary operands by the `semantics` test, so a rule proven here holds for the IR.

use crate::lang::OpInfo;
use sir::{Cond, Opcode, Type};
use std::io::Write;
use std::process::{Command, Stdio};

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
pub fn bv(w: u32) -> String {
    format!("#x{:08x}", w)
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn bvn(v: u128, bits: u32) -> String {
    format!("(_ bv{} {})", v, bits)
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn signed_ty(t: Type) -> bool {
    matches!(t, Type::I32 | Type::Q31)
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
/// `sat32(x op y)` on sign-extended operands (MODE1 ALUSAT, PGR 3-37).
fn ssat(op: &str, a: &str, b: &str) -> String {
    let s = format!(
        "({} ((_ sign_extend 1) {}) ((_ sign_extend 1) {}))",
        op, a, b
    );
    format!(
        "(let ((s {s})) (ite (bvsgt s {hi}) #x7fffffff (ite (bvslt s {lo}) #x80000000 ((_ extract 31 0) s))))",
        s = s,
        hi = bvn(0x7FFF_FFFF, 33),
        lo = "(bvneg (_ bv2147483648 33))"
    )
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn neg(x: &str, sat: bool) -> String {
    if sat {
        ssat("bvsub", "#x00000000", x)
    } else {
        format!("(bvneg {})", x)
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
/// `arith::lshift(x, by)`.
fn lshift(x: &str, by: &str) -> String {
    format!(
        "(let ((y {by})) (ite (bvule y #x0000001f) (bvshl {x} y) \
         (ite (and (bvslt y #x00000000) (bvsge y #xffffffe1)) (bvlshr {x} (bvneg y)) #x00000000)))",
        x = x,
        by = by
    )
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
/// `arith::ashift(x, by)`.
fn ashift(x: &str, by: &str) -> String {
    format!(
        "(let ((y {by})) (ite (bvule y #x0000001f) (bvshl {x} y) \
         (ite (and (bvslt y #x00000000) (bvsge y #xffffffe1)) (bvashr {x} (bvneg y)) \
         (ite (bvslt y #x00000000) (bvashr {x} #x0000001f) #x00000000))))",
        x = x,
        by = by
    )
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
/// Leading zeros of a 32-bit word (32 for zero).
pub fn clz(x: &str) -> String {
    let mut s = "#x00000020".to_string();
    for k in 0..32u32 {
        // bit k set and every bit above clear: 31 - k leading zeros. Built from bit 0 up so
        // the outermost test is the highest bit.
        s = format!(
            "(ite (= ((_ extract {k} {k}) {x}) #b1) {n} {s})",
            k = k,
            x = x,
            n = bv(31 - k),
            s = s
        );
    }
    s
}

/// The fractional product in MR (PGR 3-14) with optional rounding and saturation, as
/// `arith::mul32` / `mul32_sat`, then the 32-bit field bits 63..32.
/// The format of a fractional multiply: signed, rounding, saturating.
#[derive(Clone, Copy)]
struct FMul {
    signed: bool,
    rnd: bool,
    sat: bool,
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn fmul(ab: (&str, &str), m: FMul) -> String {
    let ((a, b), FMul { signed, rnd, sat }) = (ab, m);
    let p = if signed {
        format!(
            "(bvshl (bvmul ((_ sign_extend 48) {a}) ((_ sign_extend 48) {b})) {one})",
            a = a,
            b = b,
            one = bvn(1, 80)
        )
    } else {
        format!(
            "(bvmul ((_ zero_extend 48) {}) ((_ zero_extend 48) {}))",
            a, b
        )
    };
    let r = if rnd {
        format!(
            "(let ((p {p})) (let ((low (bvand p {m}))) (bvadd (bvsub p low) \
             (ite (or (bvugt low {h}) (and (= low {h}) (= ((_ extract 32 32) p) #b1))) {t} {z}))))",
            p = p,
            m = bvn(0xFFFF_FFFF, 80),
            h = bvn(1 << 31, 80),
            t = bvn(1 << 32, 80),
            z = bvn(0, 80)
        )
    } else {
        p
    };
    let s = if sat {
        if signed {
            format!(
                "(let ((r {r})) (ite (bvsgt r {hi}) {hi} (ite (bvslt r {lo}) {lo} r)))",
                r = r,
                hi = bvn((1u128 << 63) - 1, 80),
                lo = format!("(bvneg {})", bvn(1u128 << 63, 80))
            )
        } else {
            format!(
                "(let ((r {r})) (ite (bvugt r {hi}) {hi} r))",
                r = r,
                hi = bvn((1u128 << 64) - 1, 80)
            )
        }
    } else {
        r
    };
    format!("((_ extract 63 32) {})", s)
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn cmp(c: Cond, ab: (&str, &str), signed: bool) -> String {
    let (a, b) = ab;
    let (lt, le, gt, ge) = if signed {
        ("bvslt", "bvsle", "bvsgt", "bvsge")
    } else {
        ("bvult", "bvule", "bvugt", "bvuge")
    };
    let p = match c {
        Cond::Eq => format!("(= {} {})", a, b),
        Cond::Ne => format!("(not (= {} {}))", a, b),
        Cond::Lt => format!("({} {} {})", lt, a, b),
        Cond::Le => format!("({} {} {})", le, a, b),
        Cond::Gt => format!("({} {} {})", gt, a, b),
        Cond::Ge => format!("({} {} {})", ge, a, b),
    };
    format!("(ite {} #x00000001 #x00000000)", p)
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
/// The SMT term of a modelled operation applied to argument terms; `arg_tys` are the
/// operand types. Returns `None` for a combination without an encoding.
pub fn op_term(o: &OpInfo, a: &[String], arg_tys: &[Type]) -> Option<String> {
    use Opcode::*;
    let x = a.first().map(String::as_str).unwrap_or("");
    let y = a.get(1).map(String::as_str).unwrap_or("");
    let r = match o.op {
        Add | Sub => addsub_term(o, (x, y)),
        Mul | Neg | Abs | Min | Max | Clip => arith_term(o, (x, y)),
        And | Or | Xor | Not => logic_term(o, (x, y)),
        Shl | Shr | Rotl | Clz => shift_term(o, (x, y)),
        _ => other_term(o, a, arg_tys)?,
    };
    Some(
        if o.ty == Type::I1 && !matches!(o.op, Cmp | Select | Conv) {
            format!("(bvand {} #x00000001)", r)
        } else {
            r
        },
    )
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn addsub_term(o: &OpInfo, xy: (&str, &str)) -> String {
    let (x, y) = xy;
    let unsigned_sat = matches!(o.ty, Type::U32 | Type::UQ32);
    match (o.op, o.sat, unsigned_sat) {
        (Opcode::Add, true, true) => format!(
            "(let ((s (bvadd {x} {y}))) (ite (bvult s {x}) #xffffffff s))",
            x = x,
            y = y
        ),
        (Opcode::Sub, true, true) => {
            format!(
                "(ite (bvult {x} {y}) #x00000000 (bvsub {x} {y}))",
                x = x,
                y = y
            )
        }
        (Opcode::Add, true, false) => ssat("bvadd", x, y),
        (Opcode::Sub, true, false) => ssat("bvsub", x, y),
        (Opcode::Add, false, _) => format!("(bvadd {} {})", x, y),
        _ => format!("(bvsub {} {})", x, y),
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn arith_term(o: &OpInfo, xy: (&str, &str)) -> String {
    let ((x, y), t) = (xy, o.ty);
    match o.op {
        Opcode::Mul if t.is_fract() => {
            let m = FMul {
                signed: t == Type::Q31,
                rnd: o.rnd,
                sat: o.sat,
            };
            fmul((x, y), m)
        }
        Opcode::Mul => format!("(bvmul {} {})", x, y),
        Opcode::Neg => neg(x, o.sat),
        Opcode::Abs => format!(
            "(ite (bvslt {x} #x00000000) {n} {x})",
            x = x,
            n = neg(x, o.sat)
        ),
        Opcode::Min | Opcode::Max => minmax_term(o, xy),
        _ => format!(
            "(let ((xs ((_ sign_extend 32) {x})) (ys0 ((_ sign_extend 32) {y}))) \
             (let ((ys (ite (bvslt ys0 {z}) (bvneg ys0) ys0)) (ax (ite (bvslt xs {z}) (bvneg xs) xs))) \
             ((_ extract 31 0) (ite (bvslt ax ys) xs (ite (bvsge xs {z}) ys (bvneg ys))))))",
            x = x,
            y = y,
            z = bvn(0, 64)
        ),
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn minmax_term(o: &OpInfo, xy: (&str, &str)) -> String {
    let (x, y) = xy;
    let lt = if signed_ty(o.ty) { "bvslt" } else { "bvult" };
    if o.op == Opcode::Min {
        format!("(ite ({lt} {y} {x}) {y} {x})", lt = lt, x = x, y = y)
    } else {
        format!("(ite ({lt} {x} {y}) {y} {x})", lt = lt, x = x, y = y)
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn logic_term(o: &OpInfo, xy: (&str, &str)) -> String {
    let (x, y) = xy;
    match o.op {
        Opcode::And => format!("(bvand {} {})", x, y),
        Opcode::Or => format!("(bvor {} {})", x, y),
        Opcode::Xor => format!("(bvxor {} {})", x, y),
        _ if o.ty == Type::I1 => format!("(bvxor {} #x00000001)", x),
        _ => format!("(bvnot {})", x),
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn shift_term(o: &OpInfo, xy: (&str, &str)) -> String {
    let (x, y) = xy;
    match o.op {
        Opcode::Shl => lshift(x, y),
        Opcode::Shr if signed_ty(o.ty) => ashift(x, &format!("(bvneg {})", y)),
        Opcode::Shr => lshift(x, &format!("(bvneg {})", y)),
        Opcode::Rotl => format!(
            "(let ((k (bvand {y} #x0000001f))) (bvor (bvshl {x} k) (bvlshr {x} (bvsub #x00000020 k))))",
            x = x,
            y = y
        ),
        _ => clz(x),
    }
}

// TRLC-LINKS: REQ-TC-103, REQ-TC-104
fn other_term(o: &OpInfo, a: &[String], arg_tys: &[Type]) -> Option<String> {
    let x = a.first().map(String::as_str).unwrap_or("");
    let y = a.get(1).map(String::as_str).unwrap_or("");
    Some(match o.op {
        Opcode::Cmp => {
            let ft = *arg_tys.first()?;
            cmp(o.cond?, (x, y), signed_ty(ft))
        }
        Opcode::Select => format!("(ite (= ((_ extract 0 0) {}) #b1) {} {})", x, y, a.get(2)?),
        Opcode::Conv if o.ty == Type::I1 => {
            format!("(ite (= {} #x00000000) #x00000000 #x00000001)", x)
        }
        Opcode::Conv | Opcode::Bitcast => x.to_string(),
        Opcode::PtrAdd => format!("(bvadd {} {})", x, y),
        Opcode::PtrDiff => format!("(bvsub {} {})", x, y),
        _ => return None,
    })
}

/// An SMT solver leg. z3's own bit-vector rewriter is unsound in the installed 4.15.8 (it
/// mis-folds `bvneg` of constants with the top bit set, also inside `bit-blast`), so z3 is
/// only used as a SAT solver on CNF bit-blasted outside it (`sir-smt`); cvc5 reads the
/// SMT-LIB2 text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Solver {
    Cvc5,
}

impl Solver {
    // TRLC-LINKS: REQ-TC-104
    pub fn binary(self) -> &'static str {
        match self {
            Solver::Cvc5 => "cvc5",
        }
    }
}

// TRLC-LINKS: REQ-TC-104
/// Whether a solver binary can be run.
pub fn available(s: Solver) -> bool {
    Command::new(s.binary())
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|st| st.success())
}

// TRLC-LINKS: REQ-TC-104
/// Runs an SMT-LIB2 script (QF_BV, incremental) and returns its non-empty output lines.
/// `per_query_ms` bounds each check.
pub fn run_solver(s: Solver, script: &str, per_query_ms: u32) -> Result<Vec<String>, String> {
    let sc = Script {
        logic: "QF_BV",
        text: script,
    };
    run_solver_logic(s, sc, per_query_ms)
}

/// An SMT-LIB2 script and its logic.
#[derive(Clone, Copy, Debug)]
pub struct Script<'a> {
    pub logic: &'a str,
    pub text: &'a str,
}

// TRLC-LINKS: REQ-TC-104
/// [`run_solver`] with another SMT-LIB2 logic (e.g. `QF_UFBV`).
pub fn run_solver_logic(s: Solver, sc: Script, per_query_ms: u32) -> Result<Vec<String>, String> {
    let (logic, script) = (sc.logic, sc.text);
    let args: Vec<String> = match s {
        Solver::Cvc5 => vec![
            "--lang=smt2".into(),
            "--incremental".into(),
            "--produce-models".into(),
            format!("--tlimit-per={}", per_query_ms),
        ],
    };
    let mut child = Command::new(s.binary())
        .args(&args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {}: {}", s.binary(), e))?;
    let full = format!("(set-logic {})\n{}", logic, script);
    let mut stdin = child.stdin.take().ok_or("no stdin")?;
    let writer = std::thread::spawn(move || stdin.write_all(full.as_bytes()));
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    writer
        .join()
        .map_err(|_| "writer panicked".to_string())?
        .map_err(|e| e.to_string())?;
    let text = String::from_utf8_lossy(&out.stdout);
    if let Some(e) = text.lines().find(|l| l.trim_start().starts_with("(error")) {
        return Err(format!("{}: {}", s.binary(), e.trim()));
    }
    Ok(text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(String::from)
        .collect())
}

/// A query a correct solver answers `sat` (x = 0x40 and x - 0x20 = 0x20) and z3 4.15.8's
/// rewriter answers `unsat`. Every proof run first checks that its solver gets it right.
pub const SANITY: &str = "(push)(declare-const a (_ BitVec 32))(assert (= a #x00000040))\
(assert (= (bvadd a #xffffffe0) #x00000020))(check-sat)(pop)\
(push)(assert (not (= (bvneg #xffffffc0) #x00000040)))(check-sat)(pop)\n";

// TRLC-LINKS: REQ-TC-102, REQ-TC-104
/// Runs [`SANITY`]: `Ok` if the solver answers `sat` then `unsat`.
pub fn sanity(s: Solver) -> Result<(), String> {
    let out = run_solver(s, SANITY, 10_000)?;
    if out == ["sat", "unsat"] {
        Ok(())
    } else {
        Err(format!(
            "{} fails the sanity queries: {:?}",
            s.binary(),
            out
        ))
    }
}

// TRLC-LINKS: REQ-TC-103
/// Parses a z3 bit-vector literal (`#x0000002a`, `#b...`).
pub fn parse_bv(s: &str) -> Option<u32> {
    if let Some(h) = s.strip_prefix("#x") {
        u32::from_str_radix(h, 16).ok()
    } else if let Some(b) = s.strip_prefix("#b") {
        u32::from_str_radix(b, 2).ok()
    } else {
        None
    }
}

// TRLC-LINKS: REQ-TC-104
/// For tests: whether the solvers are required (`FV_REQUIRE_Z3=1`, set in CI) or the proof
/// tests may be skipped.
pub fn require_z3() -> bool {
    std::env::var_os("FV_REQUIRE_Z3").is_some_and(|v| v != "0")
}
