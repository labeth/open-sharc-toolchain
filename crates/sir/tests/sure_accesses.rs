// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Promotion touches only words that the program touches: an interrupt handler or the DMA may
//! change a word that a loop leaves alone, and a pointer that is not followed may be to a
//! register. Each loop runs before and after the pass, and the words that its loads and stores
//! reach are compared.

use sir::interp::Touched;
use sir::{Module, Opcode, Space, Val};

/// `for (i = 0; i < n; i++) <round>`, where bb2 begins the round, NEXT ends it and OUT is after
/// the loop and uses the last `i`. `p` points to `@s`, `on` is an argument, and `%20` is an array
/// of the function.
fn source(round: &str) -> String {
    let next = 2 + round.matches("():").count();
    let text = format!(
        "global @s: dm 8
func @f(ptr.dm, i32, i32) -> i32 export {{
bb0(%0: ptr.dm, %1: i32, %2: i32):
  %20: ptr.dm = stack 4
  %3: i32 = const 0
  %4: i32 = const 1
  %5: i32 = const 2
  store %20, %3
  %6: ptr.dm = ptradd %0, %4
  %7: ptr.dm = ptradd %0, %5
  %8: i1 = cmp.ne %2, %3
  br bb1(%3, %3)
bb1(%9: i32, %10: i32):
  %11: i1 = cmp.lt %9, %1
  cbr %11, bb2(), OUT(%10)
{round}
NEXT(%12: i32):
  %13: i32 = add %9, %4
  br bb1(%13, %12)
OUT(%14: i32):
  %15: i32 = load %20
  %16: i32 = add %14, %15
  %17: i32 = add %16, %9
  ret %17
}}
"
    );
    text.replace("NEXT", &format!("bb{next}"))
        .replace("OUT", &format!("bb{}", next + 1))
}

/// The result, the words of `@s` and what the run touched there, for `f(s, n, on)`.
fn run(m: &Module, n: u32, on: u32) -> (Option<Val>, Vec<Option<u32>>, Touched) {
    let mut it = sir::Interp::new(m);
    let s = it.addr_of("s").unwrap();
    for k in 0..8 {
        it.mem(Space::Dm).write(s + k, 10 + k);
    }
    it.touched = Some(Touched::default());
    let r = it.call("f", &[Val::W(s), Val::W(n), Val::W(on)]).unwrap();
    let mut t = it.touched.take().unwrap();
    for set in [&mut t.loaded, &mut t.stored] {
        set.retain(|(_, at)| (s..s + 8).contains(at));
    }
    (
        r,
        (0..8)
            .map(|k| it.mem(Space::Dm).read(s + k))
            .map(Some)
            .collect(),
        t,
    )
}

/// Promotes the words of the loop with `round`, compares every way through it, and returns how
/// many accesses are left between the loop's header and its exits.
fn left_in_loop(round: &str) -> usize {
    let before = sir::parse_module(&source(round)).unwrap();
    let mut after = before.clone();
    sir::opt::promote_loop_memory(&mut after.funcs[0]);
    sir::verify_module(&after).unwrap();
    for (n, on) in [
        (0, 0),
        (0, 1),
        (1, 0),
        (1, 1),
        (5, 0),
        (5, 1),
        (u32::MAX, 1),
    ] {
        let (r0, w0, t0) = run(&before, n, on);
        let (r1, w1, t1) = run(&after, n, on);
        assert_eq!((r0, w0), (r1, w1), "n {n} on {on}\n{after}");
        assert_eq!(t0.stored, t1.stored, "stores, n {n} on {on}\n{after}");
        let hull = |t: &Touched| {
            let all = || t.loaded.union(&t.stored);
            (all().min().copied(), all().max().copied())
        };
        assert_eq!(hull(&t0), hull(&t1), "loads, n {n} on {on}\n{after}");
    }
    let accesses = |i: &&sir::Inst| matches!(i.op, Opcode::Load | Opcode::Store);
    let rounds = &after.funcs[0].blocks[1..=2 + round.matches("():").count()];
    rounds
        .iter()
        .flat_map(|b| &b.insts)
        .filter(accesses)
        .count()
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn a_word_stored_in_every_round_is_promoted() {
    let round = "bb2():
  %30: i32 = load %0
  %31: i32 = add %30, %9
  cbr %8, bb3(), bb4()
bb3():
  store %0, %31
  br NEXT(%31)
bb4():
  store %0, %9
  br NEXT(%9)";
    assert_eq!(left_in_loop(round), 0);
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn one_test_leads_around_the_loop_and_its_accesses() {
    let round = "bb2():
  %30: i32 = load %0
  %31: i32 = add %30, %9
  store %0, %31
  br NEXT(%31)";
    assert_eq!(left_in_loop(round), 0);
    let mut m = sir::parse_module(&source(round)).unwrap();
    sir::opt::promote_loop_memory(&mut m.funcs[0]);
    let tests = m.to_string().matches("cbr ").count();
    assert_eq!(tests, 2, "the header's and the one before the loop\n{m}");
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn a_word_stored_on_one_way_stays_in_memory() {
    let round = "bb2():
  %30: i32 = load %0
  %31: i32 = add %30, %9
  cbr %8, bb3(), NEXT(%31)
bb3():
  store %0, %31
  br NEXT(%31)";
    assert_eq!(left_in_loop(round), 2);
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn a_word_stored_after_a_way_out_stays_in_memory() {
    let round = "bb2():
  %30: i32 = load %0
  %31: i32 = add %30, %9
  cbr %8, OUT(%31), bb3()
bb3():
  store %0, %31
  br NEXT(%31)";
    assert_eq!(left_in_loop(round), 2);
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn a_word_loaded_on_one_way_is_loaded_ahead_only_inside_the_object() {
    let round = |bound: &str| {
        format!(
            "bb2():
  {bound}
  cbr %8, bb3(), NEXT(%9)
bb3():
  %31: i32 = load %6
  br NEXT(%31)"
        )
    };
    assert_eq!(left_in_loop(&round("%30: i32 = load %0")), 1);
    assert_eq!(
        left_in_loop(&round("%30: i32 = load %0\n  %32: i32 = load %7")),
        0
    );
}

// TRLC-LINKS: REQ-TC-1621
#[test]
fn a_word_of_an_own_array_is_promoted_on_any_way() {
    let round = "bb2():
  cbr %8, bb3(), NEXT(%9)
bb3():
  %30: i32 = load %20
  %31: i32 = add %30, %9
  store %20, %31
  br NEXT(%31)";
    assert_eq!(left_in_loop(round), 0);
}
