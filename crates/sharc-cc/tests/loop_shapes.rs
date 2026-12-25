// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-ISEL
//! Loops of the shapes that decide whether and how one becomes a hardware loop, given as SIR so
//! that no pass changes the shape: nests, values at the exit, several first values, blocks that
//! run rarely, volatile accesses and rings. Each runs in the simulator, gives what the
//! interpreter gives, keeps to the depth of the loop stack that docs/abi.md grants a function,
//! and leaves every length register 0.

mod simrun;

use sharc_cc::driver::Opts;
use sharc_isa::target::Cpu;
use sir::interp::Val;

/// Most entries of the loop stack that a function may use (docs/abi.md).
const DEPTH: usize = 3;
/// Instructions that no call here comes near.
const STEPS: u32 = 100_000;

/// What a call did in the simulator.
#[derive(Debug, PartialEq)]
struct Seen {
    result: u32,
    /// The values that the two words of `seen` took one after the other.
    words: Vec<[u32; 2]>,
}

/// Calls `f(args)` of `text` in the simulator of `cpu`.
fn watch(text: &str, args: &[u32], cpu: Cpu) -> Seen {
    let m = sir::parse_module(text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    sir::verify_module(&m).unwrap();
    let o = Opts {
        cpu,
        circbuf: true,
        ..Opts::default()
    };
    let asm = sharc_cc::compile_opts(&m, &o).unwrap();
    let linked = simrun::build_for(&asm, "f", cpu).unwrap();
    let mut sim = simrun::load(&linked.exe).unwrap();
    let values: Vec<Val> = args.iter().map(|a| Val::W(*a)).collect();
    let (words, stack) = simrun::layout(&values, &vec![sir::Type::I32; args.len()], args.len());
    let at = |name: &str| linked.sym(name);
    sim.write_dm32(at("__t_args"), &words).unwrap();
    sim.write_dm32(at("__t_nstack"), &[stack as u32]).unwrap();
    sim.core.pc = at("_start");
    let place = m.global("seen").map(|_| at("seen"));
    let (mut seen, mut depth) = (Vec::new(), 0);
    for _ in 0..STEPS {
        if sim.core.idle {
            break;
        }
        sim.step(&mut sharc::NullBus).unwrap();
        depth = depth.max(sim.core.lsp);
        let now = place.map(|p| [0, 1].map(|k| sim.read_dm32(p + k).unwrap()));
        seen.extend(now.filter(|n| seen.last() != Some(n)));
    }
    assert!(sim.core.idle, "{args:?} runs on:\n{asm}");
    assert!(depth <= DEPTH, "{depth} loops deep:\n{asm}");
    assert_eq!(sim.core.dag.l, [0; 16], "{args:?}, lengths:\n{asm}");
    Seen {
        result: sim.read_dm32(at("__t_ret")).unwrap(),
        words: seen,
    }
}

/// `f(args)` of `text` returns in the simulators what it does in the interpreter.
fn check(text: &str, calls: &[&[u32]]) {
    let m = sir::parse_module(text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    for args in calls {
        let values: Vec<Val> = args.iter().map(|a| Val::W(*a)).collect();
        let want = sir::Interp::new(&m).call("f", &values).unwrap();
        for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
            let got = watch(text, args, cpu).result;
            assert_eq!(Some(Val::W(got)), want, "{cpu:?} {args:?}\n{text}");
        }
    }
}

/// `depth` loops, one in the other, of `%0` rounds each: they count their innermost rounds. A
/// round of an outer loop ends in the block that the inner loop's exit leads to.
fn nest(depth: usize) -> String {
    let mut text = String::from(
        "func @f(i32) -> i32 export {\nbb0(%0: i32):\n  %1: i32 = const 0\n  %2: i32 = const 1\n  \
         br bb1(%1, %1)\n",
    );
    for d in 0..depth {
        // Header, body, closing block and exit of loop d; its counter and sum are %v and %s.
        let [head, body, close, exit] = [1, 2, 3, 4].map(|k| 4 * d + k);
        let [v, s, c, t, next, sum] = [0, 1, 2, 3, 4, 5].map(|k| 10 * (d + 1) + k);
        let inner = match d + 1 == depth {
            true => format!("br bb{close}(%{s})"),
            false => format!("br bb{}(%1, %{s})", head + 4),
        };
        // An outer round adds nothing of its own, the innermost one adds 1.
        let one = if d + 1 == depth { 2 } else { 1 };
        let leave = match d {
            0 => format!("ret %{s}"),
            _ => format!("br bb{}(%{s})", close - 4),
        };
        text += &format!(
            "bb{head}(%{v}: i32, %{s}: i32):\n  %{c}: i1 = cmp.lt %{v}, %0\n  \
             cbr %{c}, bb{body}(), bb{exit}()\nbb{body}():\n  {inner}\n\
             bb{close}(%{t}: i32):\n  %{next}: i32 = add %{v}, %2\n  \
             %{sum}: i32 = add %{t}, %{one}\n  br bb{head}(%{next}, %{sum})\n\
             bb{exit}():\n  {leave}\n"
        );
    }
    text + "}\n"
}

// TRLC-LINKS: REQ-TC-053, REQ-TC-425
#[test]
fn nests_of_one_to_five_loops() {
    for depth in 1..=5 {
        check(&nest(depth), &[&[0], &[1], &[2], &[3]]);
    }
}

/// A counted loop around one that no counter ends, whose exit is the block that ends a round of
/// the outer loop.
const SEARCH_IN_EVERY_ROUND: &str = "func @f(i32) -> i32 export {
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 1
  %3: i32 = const 5
  br bb1(%1, %3)
bb1(%4: i32, %5: i32):
  %6: i1 = cmp.lt %4, %0
  cbr %6, bb2(), bb6()
bb2():
  br bb3(%5, %1)
bb3(%7: i32, %8: i32):
  %9: i1 = cmp.ne %7, %1
  cbr %9, bb5(), bb4()
bb4():
  %10: i32 = mul %8, %3
  %11: i32 = add %4, %2
  br bb1(%11, %10)
bb5():
  %12: i32 = shr %7, %2
  %13: i32 = add %8, %7
  br bb3(%12, %13)
bb6():
  ret %5
}
";

// TRLC-LINKS: REQ-TC-425
#[test]
fn a_loop_without_a_counter_inside() {
    check(SEARCH_IN_EVERY_ROUND, &[&[0], &[1], &[4]]);
}

/// The exit takes the sum of the loop, or another value on the way round it.
const VALUE_AT_THE_EXIT: &str = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i1 = cmp.eq %1, %2
  cbr %4, bb1(%2, %3), bb3(%1)
bb1(%5: i32, %6: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3(%6)
bb2():
  %8: i32 = add %6, %6
  %9: i32 = add %5, %3
  br bb1(%9, %8)
bb3(%10: i32):
  ret %10
}
";

// TRLC-LINKS: REQ-TC-053
#[test]
fn a_value_that_the_exit_takes() {
    check(VALUE_AT_THE_EXIT, &[&[0, 0], &[4, 0], &[4, 9]]);
}

/// The counter starts at 0 on one way into the loop and at 2 on the other.
const TWO_FIRST_VALUES: &str = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 2
  %5: i1 = cmp.eq %1, %2
  cbr %5, bb1(%2, %2), bb1(%4, %2)
bb1(%6: i32, %7: i32):
  %8: i1 = cmp.lt %6, %0
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = add %7, %4
  %10: i32 = add %6, %3
  br bb1(%10, %9)
bb3():
  ret %7
}
";

// TRLC-LINKS: REQ-TC-621
#[test]
fn a_first_value_of_zero_on_one_way() {
    check(TWO_FIRST_VALUES, &[&[5, 0], &[5, 1], &[1, 1], &[0, 1]]);
}

/// Two blocks that run rarely lie between the ones that always run.
const RARE_BLOCKS: &str = "func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 31
  br bb1(%2, %3)
bb1(%5: i32, %6: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb8()
bb2():
  %8: i32 = mul %6, %4
  %9: i1 = cmp.eq %5, %1
  cbr.p50 %9, bb3(), bb4(%8)
bb3():
  %10: i32 = xor %8, %4
  br bb4(%10)
bb4(%11: i32):
  %12: i32 = add %11, %5
  %13: i1 = cmp.gt %5, %1
  cbr.p50 %13, bb5(), bb6(%12)
bb5():
  %14: i32 = sub %12, %4
  br bb6(%14)
bb6(%15: i32):
  %16: i32 = mul %15, %4
  br bb7()
bb7():
  %17: i32 = add %5, %3
  br bb1(%17, %16)
bb8():
  ret %6
}
";

// TRLC-LINKS: REQ-TC-301
#[test]
fn blocks_that_run_rarely() {
    check(RARE_BLOCKS, &[&[0, 0], &[1, 0], &[6, 2], &[6, 9]]);
}

/// Every round writes its number to the first word of `seen` and then, after some work, to the
/// second one.
const VOLATILE_PAIR: &str = "global @seen: dm 2
func @f(i32, i32) -> i32 export {
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: ptr.dm = addr @seen
  %5: ptr.dm = ptradd %4, %1
  %6: ptr.dm = ptradd %5, %3
  %16: f32 = const 0x40000000
  %17: f32 = const 0x3f000000
  br bb1(%2)
bb1(%7: i32):
  %8: i1 = cmp.lt %7, %0
  cbr %8, bb2(), bb3()
bb2():
  %9: i32 = add %7, %3
  store.vol %5, %9
  %10: f32 = conv %9
  %11: f32 = mul %10, %16
  %12: f32 = mul %11, %17
  %13: f32 = mul %12, %16
  %14: f32 = mul %13, %17
  %15: i32 = conv %14
  store.vol %6, %15
  br bb1(%9)
bb3():
  ret %0
}
";

// TRLC-LINKS: REQ-TC-053
#[test]
fn volatile_accesses_stay_in_order() {
    let rounds = (1..=9).flat_map(|k| [[k, k - 1], [k, k]]);
    let want: Vec<[u32; 2]> = std::iter::once([0, 0]).chain(rounds).collect();
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        assert_eq!(watch(VOLATILE_PAIR, &[9, 0], cpu).words, want, "{cpu:?}");
    }
}

/// A ring of 16 words, stepped by `%0`, in rounds `%2` to `%1`.
const RING: &str = "global @buf: dm 16
func @f(i32, i32, i32) -> i32 export circbuf {
bb0(%0: i32, %1: i32, %2: i32):
  %16: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 16
  %5: ptr.dm = addr @buf
  %6: circ.dm = circ.new %5, %4, %5
  br bb1(%2, %6, %16)
bb1(%7: i32, %8: circ.dm, %9: i32):
  %10: i1 = cmp.lt %7, %1
  cbr %10, bb2(), bb3()
bb2():
  %11: ptr.dm = circ.ptr %8
  %12: i32 = load %11
  %13: i32 = add %9, %12
  store %11, %7
  %14: circ.dm = circ.add %8, %0
  %15: i32 = add %7, %3
  br bb1(%15, %14, %13)
bb3():
  ret %9
}
";

// TRLC-LINKS: REQ-TC-053
#[test]
fn rings_end_with_their_loop() {
    check(RING, &[&[1, 0, 0], &[1, 40, 0], &[3, 7, 5], &[3, 5, 7]]);
}
