// SPDX-License-Identifier: GPL-3.0-or-later
//! Facts in sir (crate::facts): text round trip, verifier rules, interpreter checks.

use sir::interp::Trap;
use sir::{parse_module, verify_module, Interp, Val};

fn module(src: &str) -> sir::Module {
    let m = parse_module(src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    verify_module(&m).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    m
}

fn rejected(src: &str) -> String {
    let m = parse_module(src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    match verify_module(&m) {
        Ok(()) => panic!("accepted:\n{}", src),
        Err(e) => e.to_string(),
    }
}

const STATE: &str = "\
global @tab: dm 8 private init_const
global @dly: dm 19 private ring 16 3
func @step(ptr.dm noalias 6, ptr.dm, i32) init ring %0 0 4 0 ronly %0 4 1 lanes %0 1 [5 5] {
bb0(%0: ptr.dm, %1: ptr.dm, %2: i32):
  %3: i32 = const 0
  %4: i1 = cmp.lt %2, %3
  cbr.p25 %4, bb1(), bb2()
bb1():
  ret
bb2():
  ret
}
";

// TRLC-LINKS: REQ-TC-150
#[test]
fn facts_survive_a_text_round_trip() {
    // lanes [5 5] overlap: build a valid variant for the round trip
    let src = STATE
        .replace("lanes %0 1 [5 5]", "lanes %0 1 [4 5]")
        .replace("ronly %0 4 1 ", "");
    let m = module(&src);
    let text = m.to_string();
    for w in [
        "noalias 6",
        "private init_const",
        "private ring 16 3",
        "init ring %0 0 4 0 lanes %0 1 [4 5]",
        "cbr.p25 %4",
    ] {
        assert!(text.contains(w), "{} missing in\n{}", w, text);
    }
    assert_eq!(parse_module(&text).unwrap(), m);
    let f = m.func("step").unwrap();
    assert_eq!(f.attrs.noalias_of(0), Some(6));
    assert_eq!(f.blocks[0].prob, Some(25));
}

// TRLC-LINKS: REQ-TC-434
#[test]
fn verifier_rejects_ill_formed_facts() {
    let ok = STATE
        .replace("lanes %0 1 [5 5]", "lanes %0 1 [5 4]")
        .replace("ronly %0 4 1 ", "");
    module(&ok);
    let cases = [
        (ok.replace("[5 4]", "[5 5]"), "overlaps"),
        (ok.replace("ring %0 0 4 0", "ring %0 0 3 0"), "ring"),
        (ok.replace("ring %0 0 4 0", "ring %0 4 4 0"), "outside"),
        (ok.replace("ring %0 0 4 0", "ring %1 0 4 0"), "no noalias"),
        (
            ok.replace(
                "(ptr.dm noalias 6, ptr.dm, i32)",
                "(ptr.dm noalias 6, ptr.dm, i32 noalias 2)",
            ),
            "not a pointer",
        ),
        (ok.replace("ring 16 3", "ring 16 4"), "ring 16 4"),
        (ok.replace("init ring", "prec f32 init ring"), "prec"),
    ];
    for (src, want) in cases {
        let parsed = parse_module(&src);
        let e = match parsed {
            Err(e) => e.to_string(),
            Ok(_) => rejected(&src),
        };
        assert!(e.contains(want), "{:?} not in {:?}", want, e);
    }
    // `cbr.pN` above 1000 does not parse; a probability needs a `cbr`
    assert!(parse_module(&ok.replace("cbr.p25", "cbr.p1001")).is_err());
    let mut m = parse_module(&ok).unwrap();
    m.funcs[0].blocks[1].prob = Some(3);
    assert!(verify_module(&m).unwrap_err().to_string().contains("prob"));
}

// TRLC-LINKS: REQ-TC-434
#[test]
fn private_globals_do_not_escape() {
    let base = "\
global @g: dm 4 private
extern func @use(ptr.dm)
func @f(ptr.dm) {
bb0(%0: ptr.dm):
  %1: ptr.dm = addr @g
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  BODY
  ret
}
";
    module(&base.replace("BODY", "store %3, %2"));
    let e = rejected(&base.replace("BODY", "store %0, %3"));
    assert!(e.contains("escapes"), "{}", e);
    let e = rejected(&base.replace("BODY", "call @use(%3)"));
    assert!(e.contains("escapes"), "{}", e);
    let e = rejected(
        &base
            .replace("BODY", "store %3, %2")
            .replace("global @g: dm 4 private", "global @g: dm 4 private export"),
    );
    assert!(e.contains("exported"), "{}", e);
}

const ALIAS: &str = "\
func @k(ptr.dm noalias 2, ptr.dm, i32) ronly %0 1 1 {
bb0(%0: ptr.dm, %1: ptr.dm, %2: i32):
  %3: f32 = load %0
  %4: i32 = const 1
  %5: ptr.dm = ptradd %0, %4
  store BASE, %3
  ret
}
func @main(i32) -> i32 export {
bb0(%0: i32):
  %1: ptr.dm = addr @buf
  %2: i32 = const 4
  %3: ptr.dm = ptradd %1, %2
  OUT
  call @k(%1, %5, %0)
  %6: i32 = const 0
  ret %6
}
global @buf: dm 16
";

fn run_checked(src: &str) -> Result<Option<Val>, Trap> {
    let m = module(src);
    let mut it = Interp::new(&m);
    it.enable_fact_checks();
    it.call("main", &[Val::i32(0)])
}

// TRLC-LINKS: REQ-TC-435
#[test]
fn interpreter_checks_noalias_and_ronly() {
    // an output pointer outside the object: fine
    let ok = ALIAS
        .replace("BASE", "%1")
        .replace("OUT", "%5: ptr.dm = ptradd %3, %2");
    assert!(run_checked(&ok).is_ok());
    // the "other" pointer points into the noalias object and is used: broken
    let bad = ALIAS
        .replace("BASE", "%1")
        .replace("OUT", "%7: i32 = const 0\n  %5: ptr.dm = ptradd %1, %7");
    match run_checked(&bad) {
        Err(Trap::Fact(e)) => assert!(e.contains("noalias"), "{}", e),
        r => panic!("{:?}", r),
    }
    // a store into the read-only word through the object's own pointer: broken
    let ro = ALIAS
        .replace("BASE", "%5")
        .replace("OUT", "%5: ptr.dm = ptradd %3, %2");
    match run_checked(&ro) {
        Err(Trap::Fact(e)) => assert!(e.contains("ronly"), "{}", e),
        r => panic!("{:?}", r),
    }
    // without the checks, the same program runs
    let m = module(&bad);
    assert!(Interp::new(&m).call("main", &[Val::i32(0)]).is_ok());
}

// TRLC-LINKS: REQ-TC-435
#[test]
fn interpreter_checks_ring_guards_and_init_const() {
    let src = "\
global @r: dm 6 private ring 4 2
global @c: dm 1 private init_const
func @fill() init {
bb0():
  %0: ptr.dm = addr @c
  %1: i32 = const 7
  store %0, %1
  ret
}
func @main(i32) -> i32 export {
bb0(%0: i32):
  call @fill()
  %1: ptr.dm = addr @r
  %2: i32 = const 5
  %3: ptr.dm = ptradd %1, %2
  %4: i32 = const 1
  %5: ptr.dm = ptradd %1, %4
  %6: i32 = const 9
  store %5, %6
  MIRROR
  %7: i32 = load %3
  LATE
  ret %7
}
";
    let ok = src.replace("MIRROR", "store %3, %6").replace("LATE", "");
    assert_eq!(run_checked(&ok), Ok(Some(Val::i32(9))));
    match run_checked(&src.replace("MIRROR", "").replace("LATE", "")) {
        Err(Trap::Fact(e)) => assert!(e.contains("guard"), "{}", e),
        r => panic!("{:?}", r),
    }
    let late = src
        .replace("MIRROR", "store %3, %6")
        .replace("LATE", "%8: ptr.dm = addr @c\n  store %8, %6");
    match run_checked(&late) {
        Err(Trap::Fact(e)) => assert!(e.contains("init_const"), "{}", e),
        r => panic!("{:?}", r),
    }
}

// TRLC-LINKS: REQ-TC-150
#[test]
fn passes_may_drop_facts_but_not_add_them() {
    let m = module(
        &STATE
            .replace("lanes %0 1 [5 5]", "lanes %0 1 [5 4]")
            .replace("ronly %0 4 1 ", ""),
    );
    let mut t = m.clone();
    let f = m.func("step").unwrap();
    assert!(sir::facts::subset(f, f).is_empty());
    t.funcs[0].attrs.regions.clear();
    t.funcs[0].attrs.lanes.clear();
    t.funcs[0].blocks[0].prob = None;
    assert!(sir::facts::subset(f, &t.funcs[0]).is_empty());
    assert!(!sir::facts::subset(&t.funcs[0], f).is_empty());
    t.globals[1].facts.private = false;
    assert!(sir::facts::global_subset(&m, &t).is_empty());
    assert_eq!(sir::facts::global_subset(&t, &m), vec!["@dly".to_string()]);
}

const FLAG: &str = "\
func @tick(ptr.dm noalias 4, i32) range %0 1 2 0 1 ronly %0 2 1 {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 1
  %3: ptr.dm = ptradd %0, %2
  %4: i32 = load %3
  %5: i32 = add %4, %1
  store %3, STORED
  ret
}
func @main(i32) -> i32 export {
bb0(%0: i32):
  %1: ptr.dm = addr @st
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  store %3, INIT
  call @tick(%1, %0)
  %4: i32 = load %3
  ret %4
}
global @st: dm 4
";

// TRLC-LINKS: REQ-TC-410
#[test]
fn range_facts_round_trip_and_follow_their_rules() {
    let ok = FLAG.replace("STORED", "%5").replace("INIT", "%0");
    let m = module(&ok);
    let text = m.to_string();
    assert!(text.contains("range %0 1 2 0 1 ronly %0 2 1"), "{}", text);
    assert_eq!(parse_module(&text).unwrap(), m);
    // a range may overlap ronly words, not another range; bounds in order, inside the object
    let two = ok.replace("ronly %0 2 1", "range %0 2 1 -3 -1");
    assert!(rejected(&two).contains("overlaps"));
    assert!(rejected(&ok.replace("range %0 1 2 0 1", "range %0 1 2 1 0")).contains("empty"));
    assert!(rejected(&ok.replace("range %0 1 2 0 1", "range %0 3 2 0 1")).contains("outside"));
    module(&ok.replace("2 0 1 ronly", "2 -2147483648 2147483647 ronly"));
    assert!(parse_module(&ok.replace("2 0 1 ronly", "2 0 2147483648 ronly")).is_err());
}

// TRLC-LINKS: REQ-TC-410
#[test]
fn interpreter_checks_range_loads_and_stores() {
    // the word holds 0 before and after
    let ok = FLAG.replace("INIT", "%0").replace("STORED", "%5");
    assert_eq!(run_checked(&ok), Ok(Some(Val::i32(0))));
    // the caller leaves 2 in the word: the callee's load breaks the fact
    let load = FLAG
        .replace("store %3, INIT", "%9: i32 = const 2\n  store %3, %9")
        .replace("STORED", "%4");
    match run_checked(&load) {
        Err(Trap::Fact(e)) => assert!(e.contains("range: load of 2"), "{}", e),
        r => panic!("{:?}", r),
    }
    // the callee stores 1 + 1
    let store = FLAG
        .replace("INIT", "%2")
        .replace("STORED", "%5")
        .replace("@tick(%1, %0)", "@tick(%1, %2)");
    match run_checked(&store) {
        Err(Trap::Fact(e)) => assert!(e.contains("range: store of 2"), "{}", e),
        r => panic!("{:?}", r),
    }
    // without the checks, the same program runs
    let m = module(&store);
    assert_eq!(
        Interp::new(&m).call("main", &[Val::i32(0)]),
        Ok(Some(Val::i32(2)))
    );
}
