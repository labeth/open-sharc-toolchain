// SPDX-License-Identifier: GPL-3.0-or-later
//! The unbounded proof with header correspondence and relation candidates (homes, facts):
//! scalar promotion, `mem2reg` and if-conversion of loops reach PROVEN, and the same
//! passes with an injected miscompile (or a false witness) never do.

use sir::witness::{HomeHint, Witness};
use sir::{Function, Module, Opcode, Value};
use sir_tv::{validate_with, Config, Pair, Side, Verdict};

fn solvers() -> bool {
    let ok = sir_smt::solver::available();
    if !ok {
        eprintln!("solvers not found; skipped");
    }
    ok
}

fn module(src: &str) -> Module {
    let m = sir::parse_module(src).unwrap();
    sir::verify_module(&m).unwrap();
    m
}

/// Validates `after` against function `name` of `m`.
fn check(m: &Module, after: &Function, w: Option<&Witness>) -> Verdict {
    let mut ma = m.clone();
    *ma.funcs.iter_mut().find(|f| f.name == after.name).unwrap() = after.clone();
    sir::verify_module(&ma).unwrap();
    let p = Pair {
        before: Side {
            m,
            f: m.func(&after.name).unwrap(),
        },
        after: Side { m: &ma, f: after },
    };
    let v = validate_with(p, Config::default(), w);
    eprintln!("{}: {}", after.name, v);
    v
}

/// A loop updating two words of a structure (`s[1] += i`, `s[2] = s[1] * 2`) and reading
/// an array through a second pointer (which may alias the words: no promotion of it).
const PROMOTE: &str = r#"
func @f(ptr.dm, i32) -> i32 {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 2
  %5: ptr.dm = ptradd %0, %3
  %6: ptr.dm = ptradd %0, %4
  br bb1(%2)
bb1(%7: i32):
  %8: i1 = cmp.lt %7, %1
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = load %5
  %10: i32 = add %9, %7
  store %5, %10
  %11: i32 = mul %10, %4
  store %6, %11
  %12: i32 = add %7, %3
  br bb1(%12)
bb3():
  %13: i32 = load %6
  ret %13
}
"#;

/// The promoted function and the pass's witness.
fn promoted() -> (Module, Function, Witness) {
    let m = module(PROMOTE);
    let mut f = m.func("f").unwrap().clone();
    let w = sir::opt::promote_loop_memory_witnessed(&mut f);
    assert_eq!(w.homes.len(), 2, "{}", f);
    (m, f, w)
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
#[test]
fn promotion_is_proven_with_and_without_witness() {
    if !solvers() {
        return;
    }
    let (m, f, w) = promoted();
    assert!(matches!(check(&m, &f, Some(&w)), Verdict::Proven));
    assert!(matches!(check(&m, &f, None), Verdict::Proven));
}

/// The value stored back at a loop exit: the first store of the exit block.
fn exit_store(f: &mut Function) -> &mut sir::Inst {
    let b = f
        .blocks
        .iter()
        .position(|b| matches!(b.term, sir::Term::Ret(_)))
        .unwrap();
    f.blocks[b]
        .insts
        .iter_mut()
        .find(|i| i.op == Opcode::Store)
        .unwrap()
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// Promotion writing back the wrong register (the loop counter) is a counterexample with
/// the witness and without it.
#[test]
fn wrong_write_back_is_a_counterexample() {
    if !solvers() {
        return;
    }
    let (m, mut f, w) = promoted();
    let counter = f.blocks[1].params[0];
    exit_store(&mut f).args[1] = counter;
    assert!(check(&m, &f, Some(&w)).is_cex());
    assert!(check(&m, &f, None).is_cex());
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// A false witness (a home at a word the loop does not keep in a register, or of another
/// header) never makes a wrong function PROVEN, and a correct one stays correct.
#[test]
fn false_witness_is_not_trusted() {
    if !solvers() {
        return;
    }
    let (m, mut f, _) = promoted();
    let lie = Witness {
        homes: vec![
            HomeHint {
                header: 1,
                addr: Value(0),
                ty: sir::Type::I32,
            },
            HomeHint {
                header: 3,
                addr: Value(5),
                ty: sir::Type::I32,
            },
        ],
    };
    assert!(!check(&m, &f, Some(&lie)).is_cex());
    let counter = f.blocks[1].params[0];
    exit_store(&mut f).args[1] = counter;
    let v = check(&m, &f, Some(&lie));
    assert!(
        !matches!(v, Verdict::Proven | Verdict::ProvenUpTo(_)),
        "{}",
        v
    );
}

/// A loop summing `|a[i]|` with a branch in its body (a triangle for if-conversion).
const IFCONV: &str = r#"
func @g(ptr.dm, i32) -> i32 {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  br bb1(%2, %2)
bb1(%4: i32, %5: i32):
  %6: i1 = cmp.lt %4, %1
  cbr %6, bb2(), bb5()
bb2():
  %7: ptr.dm = ptradd %0, %4
  %8: i32 = load %7
  %9: i1 = cmp.lt %8, %2
  cbr %9, bb3(), bb4(%8)
bb3():
  %10: i32 = sub %2, %8
  br bb4(%10)
bb4(%11: i32):
  %12: i32 = add %5, %11
  %13: i32 = add %4, %3
  br bb1(%13, %12)
bb5():
  ret %5
}
"#;

// TRLC-LINKS: REQ-TC-100
/// If-conversion changes the loop body's blocks: the headers still correspond. Swapping
/// the select's arms is a counterexample.
#[test]
fn if_conversion_in_a_loop() {
    if !solvers() {
        return;
    }
    let m = module(IFCONV);
    let mut f = m.func("g").unwrap().clone();
    assert!(sir::ifconv::if_convert(&mut f));
    assert!(matches!(check(&m, &f, None), Verdict::Proven));
    let sel = f
        .blocks
        .iter_mut()
        .flat_map(|b| b.insts.iter_mut())
        .find(|i| i.op == Opcode::Select)
        .unwrap();
    sel.args.swap(1, 2);
    assert!(check(&m, &f, None).is_cex());
}

/// A loop accumulating in a stack slot, and reading the bound from another slot that is
/// only written before the loop.
const MEM2REG: &str = r#"
func @h(i32) -> i32 {
bb0(%0: i32):
  %1: ptr.dm = stack 1
  %11: ptr.dm = stack 1
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 5
  store %1, %4
  store %11, %0
  br bb1(%2)
bb1(%5: i32):
  %12: i32 = load %11
  %6: i1 = cmp.lt %5, %12
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = load %1
  %8: i32 = add %7, %5
  store %1, %8
  %9: i32 = add %5, %3
  br bb1(%9)
bb3():
  %10: i32 = load %1
  ret %10
}
"#;

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// `mem2reg` of a slot carried around a loop (a home in the local memory); a wrong initial
/// value is a counterexample.
#[test]
fn mem2reg_in_a_loop() {
    if !solvers() {
        return;
    }
    let m = module(MEM2REG);
    let mut f = m.func("h").unwrap().clone();
    sir::opt::mem2reg(&mut f);
    assert!(
        !f.blocks[0].insts.iter().any(|i| i.op == Opcode::Stack),
        "{}",
        f
    );
    assert!(matches!(check(&m, &f, None), Verdict::Proven));
    let five = f.blocks[0]
        .insts
        .iter_mut()
        .find(|i| i.op == Opcode::Const && i.imm == sir::Imm::Int(5))
        .unwrap();
    five.imm = sir::Imm::Int(6);
    assert!(check(&m, &f, None).is_cex());
}

/// The Faust delay-line reproducer after `promote_loop_memory` (versioned loop: the output
/// and input pointers miss the promoted fields only by the entry test).
fn faust_ring() -> (Module, Function) {
    let mb = module(include_str!("data/faust_ring_promote.sir"));
    let ma = module(include_str!("data/faust_ring_promote.after.sir"));
    (mb, ma.func("_compute").unwrap().clone())
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-107
/// Promotion in the versioned copy of a Faust loop is PROVEN (entry guard, pointer
/// facts, homes); writing back one field's register into another is a counterexample.
#[test]
fn faust_ring_promotion() {
    if !solvers() {
        return;
    }
    let (m, mut f) = faust_ring();
    assert!(matches!(check(&m, &f, None), Verdict::Proven));
    let st = f
        .blocks
        .iter_mut()
        .flat_map(|b| b.insts.iter_mut())
        .find(|i| i.op == Opcode::Store && i.args == [Value(67), Value(224)])
        .unwrap();
    st.args[1] = Value(222);
    let v = check(&m, &f, None);
    assert!(
        !matches!(v, Verdict::Proven | Verdict::ProvenUpTo(_)),
        "{}",
        v
    );
}
