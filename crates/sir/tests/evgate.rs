// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Held-zero gates for event guards (`sir::evgate`): the merged event test of a loop body
//! first tests the held factors of its flags, and the flags' work moves behind that test;
//! each case against the original through the interpreter.

use sir::{Opcode, Space, Term, Val};

/// Runs `f` of `m` with `@a` holding `mem` and trip count `n`; returns the result and `@a`.
fn run(m: &sir::Module, (n, mem): (i32, &[u32])) -> (Option<Val>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("a").unwrap();
    for (k, w) in mem.iter().enumerate() {
        it.mem(Space::Dm).write(base + k as u32, *w);
    }
    let r = it.call("f", &[Val::W(base), Val::i32(n)]).unwrap();
    (r, it.read_global("a", mem.len() as u32).unwrap())
}

/// A loop whose event test ORs a crossing-like flag `x > 9` with a selection flag
/// `select (x - 3)^2 < t, (mul g, h), 0`, where `h` is a word the event path toggles; the
/// common path passes `H_NEXT` back as `h`.
const LOOP: &str = "global @a: dm 24
func @f(ptr.dm noalias 24, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = load %0
  br bb1(%2, %3, %2)
bb1(%4: i32, %5: i32, %6: i32):
  %7: i1 = cmp.lt %4, %1
  cbr %7, bb2(), bb5()
bb2():
  %8: i32 = const 2
  %9: i32 = add %4, %8
  %10: ptr.dm = ptradd %0, %9
  %11: i32 = load %10
  %12: i32 = const 9
  %13: i1 = cmp.gt %11, %12
  %14: i32 = const 1
  %15: i32 = const 0
  %16: i32 = select %13, %14, %15
  %17: i32 = const 3
  %18: i32 = sub %11, %17
  %19: i32 = mul %18, %18
  %20: i32 = const 40
  %21: ptr.dm = ptradd %0, %14
  %22: i32 = load %21
  %23: i32 = add %22, %20
  %24: i1 = cmp.lt %19, %23
  %25: i1 = cmp.gt %11, %15
  %26: i32 = conv %25
  %27: i32 = mul %26, %5
  %28: i1 = cmp.ne %19, %12
  %29: i32 = select %28, %27, %15
  %30: i32 = select %24, %29, %15
  %31: i32 = or %16, %30
  %32: i1 = cmp.ne %31, %15
  cbr.p50 %32, bb3(), bb4(H_NEXT)
bb3():
  %33: i32 = const 1
  %34: i32 = xor %5, %33
  %35: i32 = add %6, %30
  store %21, %35
  br bb4(%34)
bb4(%36: i32):
  %37: i32 = const 1
  %38: i32 = add %4, %37
  %39: i32 = add %6, %36
  br bb1(%38, %36, %39)
bb5():
  ret %6
}
";

/// [`LOOP`] with `h` held (passed back unchanged) or replaced by the sample each iteration.
fn src(held: bool) -> String {
    LOOP.replace("H_NEXT", if held { "%5" } else { "%11" })
}

/// [`LOOP`] with `g` computed by each arm of a diamond on `x > 9` and joined as a parameter
/// of the guard block `bb5` (as unswitched copies of one test leave it).
const DIAMOND: &str = "global @a: dm 24
func @f(ptr.dm noalias 24, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = load %0
  br bb1(%2, %3, %2)
bb1(%4: i32, %5: i32, %6: i32):
  %7: i1 = cmp.lt %4, %1
  cbr %7, bb2(), bb8()
bb2():
  %8: i32 = const 2
  %9: i32 = add %4, %8
  %10: ptr.dm = ptradd %0, %9
  %11: i32 = load %10
  %12: i32 = const 9
  %13: i1 = cmp.gt %11, %12
  %14: i32 = const 1
  %15: i32 = const 0
  %16: i32 = select %13, %14, %15
  %17: i32 = const 3
  %18: i32 = sub %11, %17
  %19: i32 = mul %18, %18
  %20: i32 = const 40
  %21: ptr.dm = ptradd %0, %14
  %22: i32 = load %21
  %23: i32 = add %22, %20
  %24: i1 = cmp.lt %19, %23
  cbr %13, bb3(), bb4()
bb3():
  %25: i1 = cmp.gt %11, %15
  %40: i32 = conv %25
  br bb5(%40)
bb4():
  %41: i1 = cmp.gt %11, %15
  %42: i32 = conv %41
  br bb5(%42)
bb5(%26: i32):
  %27: i32 = mul %26, %5
  %28: i1 = cmp.ne %19, %12
  %29: i32 = select %28, %27, %15
  %30: i32 = select %24, %29, %15
  %31: i32 = or %16, %30
  %32: i1 = cmp.ne %31, %15
  cbr.p50 %32, bb6(), bb7(%5)
bb6():
  %33: i32 = const 1
  %34: i32 = xor %5, %33
  %35: i32 = add %6, %30
  store %21, %35
  br bb7(%34)
bb7(%36: i32):
  %37: i32 = const 1
  %38: i32 = add %4, %37
  %39: i32 = add %6, %36
  br bb1(%38, %36, %39)
bb8():
  ret %6
}
";

/// [`LOOP`] with a second held word `h2` (header parameter `%51`, toggled with `h` by the
/// event path) gating a second selection flag.
const TWO: &str = "global @a: dm 24
func @f(ptr.dm noalias 24, i32) -> i32 export {
bb0(%0: ptr.dm, %1: i32):
  %2: i32 = const 0
  %3: i32 = load %0
  %50: i32 = const 1
  %59: i32 = xor %3, %50
  br bb1(%2, %3, %2, %59)
bb1(%4: i32, %5: i32, %6: i32, %51: i32):
  %7: i1 = cmp.lt %4, %1
  cbr %7, bb2(), bb5()
bb2():
  %8: i32 = const 2
  %9: i32 = add %4, %8
  %10: ptr.dm = ptradd %0, %9
  %11: i32 = load %10
  %12: i32 = const 9
  %13: i1 = cmp.gt %11, %12
  %14: i32 = const 1
  %15: i32 = const 0
  %16: i32 = select %13, %14, %15
  %17: i32 = const 3
  %18: i32 = sub %11, %17
  %19: i32 = mul %18, %18
  %20: i32 = const 40
  %21: ptr.dm = ptradd %0, %14
  %22: i32 = load %21
  %23: i32 = add %22, %20
  %24: i1 = cmp.lt %19, %23
  %25: i1 = cmp.gt %11, %15
  %26: i32 = conv %25
  %27: i32 = mul %26, %5
  %28: i1 = cmp.ne %19, %12
  %29: i32 = select %28, %27, %15
  %30: i32 = select %24, %29, %15
  %52: i32 = mul %26, %51
  %53: i32 = select %28, %52, %15
  %54: i1 = cmp.gt %19, %23
  %55: i32 = select %54, %53, %15
  %31: i32 = or %16, %30
  %56: i32 = or %31, %55
  %32: i1 = cmp.ne %56, %15
  cbr.p50 %32, bb3(), bb4(%5, %51)
bb3():
  %33: i32 = const 1
  %34: i32 = xor %5, %33
  %57: i32 = xor %51, %34
  %35: i32 = add %6, %30
  %58: i32 = add %35, %55
  store %21, %58
  br bb4(%34, %57)
bb4(%36: i32, %60: i32):
  %37: i32 = const 1
  %38: i32 = add %4, %37
  %39: i32 = add %6, %36
  %61: i32 = add %39, %60
  br bb1(%38, %36, %61, %60)
bb5():
  ret %6
}
";

/// Memory images (held word, bound, samples) and trip counts.
fn cases() -> Vec<(i32, Vec<u32>)> {
    let words = [0u32, 1, 6]
        .into_iter()
        .flat_map(|h0| [0u32, 30, 200].map(|t| (h0, t)));
    let runs = [(1u32, 12), (7, 20), (13, 0)];
    words
        .flat_map(|(h0, t)| runs.map(|(seed, n)| (n, image((h0, t), seed))))
        .collect()
}

/// `@a`: the held word, the bound, and 22 samples `(k * seed + 5) % 14`.
fn image((h0, t): (u32, u32), seed: u32) -> Vec<u32> {
    let samples = (0..22u32).map(|k| (k * seed + 5) % 14);
    [h0, t].into_iter().chain(samples).collect()
}

/// The instructions with opcode `op` in block `b` of `@f`.
fn count_in(m: &sir::Module, b: usize, op: Opcode) -> usize {
    let insts = &m.funcs[0].blocks[b].insts;
    insts.iter().filter(|i| i.op == op).count()
}

/// The selection flag's work leaves the loop body's common block; outputs stay equal.
// TRLC-LINKS: REQ-TC-730
#[test]
fn held_factor_gates_the_event_test() {
    let m0 = sir::parse_module(&src(true)).unwrap();
    let mut m1 = m0.clone();
    assert!(
        sir::evgate::gate_event_guards(&mut m1.funcs[0]),
        "no change\n{}",
        m1
    );
    sir::opt::dce(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for (n, mem) in cases() {
        assert_eq!(
            run(&m0, (n, &mem)),
            run(&m1, (n, &mem)),
            "{n} {mem:?}\n{m1}"
        );
    }
    assert_eq!(count_in(&m1, 2, Opcode::Mul), 0, "{}", m1);
    assert_eq!(count_in(&m1, 2, Opcode::Load), 1, "{}", m1);
    let Term::CondBr(_, t, _) = &m1.funcs[0].blocks[2].term else {
        panic!("{}", m1)
    };
    assert_eq!(count_in(&m1, t.block.0 as usize, Opcode::Mul), 2, "{}", m1);
}

/// A factor that changes every iteration is no gate: nothing changes.
// TRLC-LINKS: REQ-TC-730
#[test]
fn per_sample_factor_is_no_gate() {
    let mut m = sir::parse_module(&src(false)).unwrap();
    assert!(!sir::evgate::gate_event_guards(&mut m.funcs[0]), "{}", m);
}

/// A gate operand that each arm of a diamond computes alike is recomputed in the guard block
/// and moves behind the gate with the flag; the arms' copies die.
// TRLC-LINKS: REQ-TC-730
#[test]
fn congruent_parameter_moves_behind_the_gate() {
    let m0 = sir::parse_module(DIAMOND).unwrap();
    let mut m1 = m0.clone();
    assert!(
        sir::evgate::gate_event_guards(&mut m1.funcs[0]),
        "no change\n{}",
        m1
    );
    sir::opt::remove_dead_params(&mut m1.funcs[0]);
    sir::opt::dce(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for (n, mem) in cases() {
        assert_eq!(
            run(&m0, (n, &mem)),
            run(&m1, (n, &mem)),
            "{n} {mem:?}\n{m1}"
        );
    }
    for arm in [3, 4] {
        assert_eq!(count_in(&m1, arm, Opcode::Conv), 0, "{}", m1);
    }
    assert_eq!(count_in(&m1, 5, Opcode::Conv), 0, "{}", m1);
}

/// Two held words gating two flags reach the test as one loop-carried `or`: the latch's
/// join gets a parameter for it, which the common path passes through and the event path
/// computes.
// TRLC-LINKS: REQ-TC-730
#[test]
fn held_gates_are_carried_as_one_word() {
    let m0 = sir::parse_module(TWO).unwrap();
    let mut m1 = m0.clone();
    assert!(
        sir::evgate::gate_event_guards(&mut m1.funcs[0]),
        "no change\n{}",
        m1
    );
    sir::opt::dce(&mut m1.funcs[0]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for (n, mem) in cases() {
        assert_eq!(
            run(&m0, (n, &mem)),
            run(&m1, (n, &mem)),
            "{n} {mem:?}\n{m1}"
        );
    }
    let blocks = &m1.funcs[0].blocks;
    assert_eq!(blocks[1].params.len(), 5, "{}", m1);
    assert_eq!(blocks[4].params.len(), 3, "{}", m1);
    assert_eq!(count_in(&m1, 2, Opcode::Or), 1, "{}", m1);
    assert_eq!(count_in(&m1, 3, Opcode::Or), 1, "{}", m1);
}

/// A function that raises the bound `@a[1]`.
const MOVE_BOUND: &str = "func @g() {
bb0():
  %0: ptr.dm = addr @a+1
  %1: i32 = load %0
  %2: i32 = const 10
  %3: i32 = add %1, %2
  store %0, %3
  ret
}
";

/// The bound stays read before a call that raises it, and before a volatile access: only the
/// arithmetic of the selection flag moves behind the gate.
// TRLC-LINKS: REQ-TC-730
#[test]
fn a_load_stays_before_a_call() {
    let read = "%22: i32 = load %21\n";
    for (later, loads) in [("call @g()", 2), ("%62: i32 = load.vol %21", 3)] {
        let text = src(true)
            .replace(" noalias 24", "")
            .replace(read, &format!("{read}  {later}\n"));
        let m0 = sir::parse_module(&(text + MOVE_BOUND)).unwrap();
        let mut m1 = m0.clone();
        let gated = sir::evgate::gate_event_guards(&mut m1.funcs[0]);
        assert!(gated, "{later}: no change\n{m1}");
        sir::opt::dce(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{e}\n{m1}"));
        assert_eq!(count_in(&m1, 2, Opcode::Load), loads, "{later}\n{m1}");
        assert_eq!(count_in(&m1, 2, Opcode::Mul), 0, "{later}\n{m1}");
        for (n, mem) in cases() {
            let runs = [&m0, &m1].map(|m| run(m, (n, &mem)));
            assert_eq!(runs[0], runs[1], "{later}: {n} {mem:?}\n{m1}");
        }
    }
}
