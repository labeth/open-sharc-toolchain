use repo_policy::needs::{have, SOLVERS};
use sir_tv::{validate, Config, Side, Verdict};

fn check(src_before: &str, src_after: &str, name: &str) -> Verdict {
    let mb = sir::parse_module(src_before).unwrap();
    sir::verify_module(&mb).unwrap();
    let ma = sir::parse_module(src_after).unwrap();
    sir::verify_module(&ma).unwrap();
    let before = Side {
        m: &mb,
        f: mb.func(name).unwrap(),
    };
    let after = Side {
        m: &ma,
        f: ma.func(name).unwrap(),
    };
    let v = validate(before, after, Config::default());
    eprintln!("{}: {}", name, v);
    v
}

fn solvers() -> bool {
    have(sir_smt::solver::available(), SOLVERS)
}

const ADD0: &str = "func @f(i32) -> i32 {\nbb0(%0: i32):\n  %1: i32 = const 0\n  %2: i32 = add %0, %1\n  ret %2\n}\n";
const ID: &str = "func @f(i32) -> i32 {\nbb0(%0: i32):\n  ret %0\n}\n";
const ADD1: &str = "func @f(i32) -> i32 {\nbb0(%0: i32):\n  %1: i32 = const 1\n  %2: i32 = add %0, %1\n  ret %2\n}\n";

// TRLC-LINKS: REQ-TC-100
#[test]
fn straight_line() {
    if !solvers() {
        return;
    }
    assert!(matches!(check(ADD0, ID, "f"), Verdict::Proven));
    let v = check(ADD0, ADD1, "f");
    assert!(v.is_cex(), "{}", v);
}

pub const FACT: &str = r#"
global @tab: dm 4 = [1, 2, 3, 0x4]
func @fact(i32) -> i32 export {
bb0(%0: i32):
  %1: i32 = const 1
  br bb1(%0, %1)
bb1(%2: i32, %3: i32):
  %4: i32 = const 0
  %5: i1 = cmp.gt %2, %4
  cbr %5, bb2(), bb3()
bb2():
  %6: i32 = mul %3, %2
  %7: i32 = sub %2, %1
  br bb1(%7, %6)
bb3():
  ret %3
}
func @sumtab() -> i32 {
bb0():
  %0: ptr.dm = addr @tab
  %1: i32 = const 0
  %2: i32 = const 4
  br bb1(%0, %1, %1)
bb1(%3: ptr.dm, %4: i32, %5: i32):
  %6: i1 = cmp.lt %5, %2
  cbr %6, bb2(), bb3()
bb2():
  %7: i32 = load %3
  %8: i32 = add %4, %7
  %9: i32 = const 1
  %10: ptr.dm = ptradd %3, %9
  %11: i32 = add %5, %9
  br bb1(%10, %8, %11)
bb3():
  %12: i32 = call @fact(%4)
  ret %12
}
"#;

// TRLC-LINKS: REQ-TC-100
#[test]
fn loops_bounded() {
    if !solvers() {
        return;
    }
    let m = sir::parse_module(FACT).unwrap();
    let f = m.func("fact").unwrap().clone();
    let mut g = f.clone();
    sir::opt::hoist_loop_constants(&mut g);
    sir::opt::licm(&mut g);
    sir::opt::strength_reduce(&mut g);
    let v = validate(
        Side { m: &m, f: &f },
        Side { m: &m, f: &g },
        Config::default(),
    );
    eprintln!("fact: {}", v);
    assert!(
        matches!(v, Verdict::ProvenUpTo(_) | Verdict::Proven),
        "{}",
        v
    );
    // Off by one in the loop: compare with ge instead of gt.
    let bad = FACT.replace("%5: i1 = cmp.gt %2, %4", "%5: i1 = cmp.ge %2, %4");
    let v = check(FACT, &bad, "fact");
    assert!(v.is_cex(), "{}", v);
}

const CALL: &str = r#"
global @g: dm 2
extern func @h(i32) -> i32
func @f(i32) -> i32 {
bb0(%0: i32):
  %1: i32 = call @h(%0)
  %2: ptr.dm = addr @g
  %3: i32 = load %2
  %4: i32 = const 0
  %5: i32 = add %3, %4
  %6: i32 = add %5, %1
  ret %6
}
"#;

// TRLC-LINKS: REQ-TC-100
#[test]
fn reads_after_calls() {
    if !solvers() {
        return;
    }
    // Memory after an uninterpreted call is read: the call's arguments take part in
    // congruence. Removing `add 0` is proven; swapping the load before the call is not.
    let simpler = CALL.replace(
        "  %4: i32 = const 0\n  %5: i32 = add %3, %4\n",
        "  %5: i32 = bitcast %3\n",
    );
    let v = check(CALL, &simpler, "f");
    assert!(matches!(v, Verdict::Proven), "{}", v);
    let moved = CALL.replace(
        "  %1: i32 = call @h(%0)\n  %2: ptr.dm = addr @g\n  %3: i32 = load %2\n",
        "  %2: ptr.dm = addr @g\n  %3: i32 = load %2\n  %1: i32 = call @h(%0)\n",
    );
    // The interpreter shows it with a callee that writes the word.
    let v = check(CALL, &moved, "f");
    assert!(
        matches!(&v, Verdict::Counterexample(c) if c.what.contains("callees that change memory")),
        "{v}"
    );
    // A callee that never touches memory (`call.nomem`) may be passed.
    let [before, after] = [CALL, moved.as_str()].map(|t| t.replace("call @h", "call.nomem @h"));
    let v = check(&before, &after, "f");
    assert!(matches!(v, Verdict::Proven), "{v}");
}

// TRLC-LINKS: REQ-TC-100
/// A difference only after many trips: the bounded check cannot see it, and the inductive
/// proof must not claim it (sir-tv `induct`).
#[test]
fn late_difference_is_not_proven() {
    if !solvers() {
        return;
    }
    let late = FACT.replace(
        "  %6: i32 = mul %3, %2\n",
        "  %60: i32 = mul %3, %2\n  %61: i32 = const 100\n  %62: i1 = cmp.eq %2, %61\n  %6: i32 = select %62, %3, %60\n",
    );
    let v = check(FACT, &late, "fact");
    assert!(
        matches!(
            v,
            Verdict::ProvenUpTo(_) | Verdict::Counterexample(_) | Verdict::Unknown(_)
        ),
        "{}",
        v
    );
    assert!(!matches!(v, Verdict::Proven), "{}", v);
}

// TRLC-LINKS: REQ-TC-150
#[test]
fn a_pass_may_drop_facts_but_not_add_them() {
    let with = "func @f(ptr.dm noalias 4) -> i32 ronly %0 0 4 {\nbb0(%0: ptr.dm):\n  %1: i32 = load %0\n  ret %1\n}\n";
    let without = "func @f(ptr.dm) -> i32 {\nbb0(%0: ptr.dm):\n  %1: i32 = load %0\n  ret %1\n}\n";
    match check(without, with, "f") {
        Verdict::Unknown(w) => assert!(w.contains("added promises"), "{}", w),
        v => panic!("{}", v),
    }
    if solvers() {
        assert!(matches!(check(with, without, "f"), Verdict::Proven));
    }
}

// TRLC-LINKS: REQ-TC-154
#[test]
fn a_model_breaking_a_promise_is_no_counterexample() {
    // The second load reuses the first across a store through %1: right only when %1 cannot
    // point into %0's word, which `noalias 1` promises.
    let body =
        "bb0(%0: ptr.dm, %1: ptr.dm):\n  %2: i32 = load %0\n  %3: i32 = const 5\n  store %1, %3\n";
    let before = |na: &str| {
        format!("func @f(ptr.dm{na}, ptr.dm) -> i32 {{\n{body}  %4: i32 = load %0\n  ret %4\n}}\n")
    };
    let after = |na: &str| format!("func @f(ptr.dm{na}, ptr.dm) -> i32 {{\n{body}  ret %2\n}}\n");
    if !solvers() {
        return;
    }
    assert!(check(&before(""), &after(""), "f").is_cex());
    match check(&before(" noalias 1"), &after(" noalias 1"), "f") {
        Verdict::Unconfirmed(w, _) => assert!(w.contains("producer promise"), "{}", w),
        v => panic!("{}", v),
    }
}

/// Two paths, the second one after a loop.
const TWO_PATHS: &str = "func @f(i32) -> i32 {
bb0(%0: i32):
  %1: i32 = const 0
  %2: i1 = cmp.gt %0, %1
  cbr %2, bb1(), bb2(%0)
bb1():
  ret %0
bb2(%3: i32):
  %4: i32 = const 1
  %5: i32 = add %3, %4
  %6: i1 = cmp.lt %5, %1
  cbr %6, bb2(%5), bb3()
bb3():
  ret %5
}
";

// TRLC-LINKS: REQ-TC-100, REQ-TC-1612
/// A path that ends in a block without a terminator is no return and no undefined behaviour:
/// the pair is refused, whichever side has it. The compiler's verifier refuses such a module
/// too, but only after the last pass, and the passes are validated one by one before that.
#[test]
fn a_reachable_open_block_is_refused() {
    let whole = sir::parse_module(TWO_PATHS).unwrap();
    for block in [1, 3] {
        let mut open = whole.clone();
        open.funcs[0].blocks[block].term = sir::Term::Open;
        for (before, after) in [(&whole, &open), (&open, &whole)] {
            let [before, after] = [before, after].map(|m| Side { m, f: &m.funcs[0] });
            let v = validate(before, after, Config::default());
            let refused = "UNKNOWN (reachable block without a terminator)";
            assert_eq!(v.to_string(), refused, "bb{block}");
        }
    }
}
