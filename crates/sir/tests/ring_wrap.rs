// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Wrapped positions to `circ` values (`sir::ring::wrapped_rings`): compare-and-select
//! wraps up and down, masked steps with constant and run-time masks, `i32` and `u32`
//! positions; the loop is versioned on the position's start and the result agrees with the
//! original through the interpreter at starts and lengths inside and outside the ring.

use sir::interp::Val;
use sir::Opcode;

/// A loop of `%1` trips over `buf[p]` (read into a hash, then written with the trip number)
/// with position `p` entering as `%0`; `%2` is the length (or mask); `step` computes `%40`,
/// the next position, from `%11` (`t` the position type). Returns the hash; the final
/// position is stored to `@pos`.
fn src(t: &str, step: &str, pre: &str) -> String {
    // `@next` before the step: the accesses at the next position (`pos = wrap(pos); buf[pos]`).
    let (step, at) = match step.strip_prefix("@next") {
        Some(s) => (s, "%40"),
        None => (step, "%11"),
    };
    let idx = if t == "i32" {
        format!("  %16: ptr.dm = ptradd %3, {at}\n")
    } else {
        format!("  %15: i32 = conv {at}\n  %16: ptr.dm = ptradd %3, %15\n")
    };
    let (early, late) = if at == "%40" { (step, "") } else { ("", step) };
    format!(
        "global @buf: dm 256
global @pos: dm 1
func @f({t}, i32, {t}) -> i32 export circbuf {{
bb0(%0: {t}, %1: i32, %2: {t}):
  %4: i32 = const 0
  %3: ptr.dm = addr @buf
  %5: {t} = const 0
  %6: {t} = const 1
  %9: i32 = const 31
  %8: i32 = const 1
{pre}  br bb1(%4, %0, %4)
bb1(%10: i32, %11: {t}, %12: i32):
  %13: i1 = cmp.lt %10, %1
  cbr %13, bb2(), bb3()
bb2():
{early}{idx}  %17: i32 = load %16
  %22: i32 = mul %12, %9
  %25: i32 = add %22, %17
  store %16, %10
{late}  %29: i32 = add %10, %8
  br bb1(%29, %40, %25)
bb3():
  %50: ptr.dm = addr @pos
  store %50, %11
  ret %12
}}
"
    )
}

/// The step forms: (name, position type, step, preheader). `@next`: accesses at the next
/// position.
const FORMS: [(&str, &str, &str, &str); 14] = [
    ("up_eq", "i32", "  %30: i32 = add %11, %6\n  %31: i1 = cmp.eq %30, %2\n  %40: i32 = select %31, %5, %30\n", ""),
    ("up_ge", "i32", "  %30: i32 = add %11, %6\n  %31: i1 = cmp.ge %30, %2\n  %40: i32 = select %31, %5, %30\n", ""),
    ("up_lt", "i32", "  %30: i32 = add %11, %6\n  %31: i1 = cmp.lt %30, %2\n  %40: i32 = select %31, %30, %5\n", ""),
    ("up_le_swapped", "i32", "  %30: i32 = add %11, %6\n  %31: i1 = cmp.le %2, %30\n  %40: i32 = select %31, %5, %30\n", ""),
    ("up_sub3", "i32", "  %32: i32 = const 3\n  %30: i32 = add %11, %32\n  %31: i1 = cmp.ge %30, %2\n  %33: i32 = sub %30, %2\n  %40: i32 = select %31, %33, %30\n", ""),
    ("down", "i32", "  %31: i1 = cmp.eq %11, %5\n  %30: i32 = sub %11, %6\n  %40: i32 = select %31, %7, %30\n", "  %7: i32 = sub %2, %6\n"),
    ("down_at_next", "i32", "@next  %31: i1 = cmp.eq %11, %5\n  %30: i32 = sub %11, %6\n  %40: i32 = select %31, %7, %30\n", "  %7: i32 = sub %2, %6\n"),
    ("u32_mask_at_next", "u32", "@next  %30: u32 = add %11, %6\n  %40: u32 = and %30, %2\n", ""),
    ("mask_var", "i32", "  %30: i32 = add %11, %6\n  %40: i32 = and %30, %2\n", ""),
    ("mask_const_down", "i32", "  %30: i32 = sub %11, %6\n  %32: i32 = const 15\n  %40: i32 = and %30, %32\n", ""),
    ("u32_mask_var", "u32", "  %30: u32 = add %11, %6\n  %40: u32 = and %30, %2\n", ""),
    ("u32_up_eq", "u32", "  %30: u32 = add %11, %6\n  %31: i1 = cmp.eq %30, %2\n  %40: u32 = select %31, %5, %30\n", ""),
    ("u32_up_lt_two_adds", "u32", "  %30: u32 = add %11, %6\n  %31: i1 = cmp.lt %30, %2\n  %34: u32 = add %11, %6\n  %40: u32 = select %31, %34, %5\n", ""),
    ("up_sub2_two_adds", "i32", "  %32: i32 = const 2\n  %30: i32 = add %11, %32\n  %31: i1 = cmp.ge %30, %2\n  %34: i32 = add %11, %32\n  %33: i32 = sub %34, %2\n  %40: i32 = select %31, %33, %30\n", ""),
];

/// The result, final position and buffer of `f(p0, trips, len)`, or the error.
fn run(m: &sir::Module, args: [u32; 3]) -> String {
    let mut it = sir::Interp::new(m);
    let r = it.call("f", &args.map(Val::W));
    let mem = r.as_ref().ok().map(|_| {
        let b = it.read_global("buf", 256).unwrap();
        (b, it.read_global("pos", 1).unwrap())
    });
    format!("{:?} {:?}", r, mem)
}

/// (entry position, trips, length) around the ring's ends and the int limits; a mask is a
/// length minus one.
fn cases(mask: bool) -> Vec<[u32; 3]> {
    let starts = [
        0i64,
        1,
        3,
        15,
        16,
        17,
        63,
        64,
        100,
        -1,
        -64,
        i32::MIN as i64,
    ];
    let lens = [
        1i64,
        2,
        3,
        5,
        15,
        16,
        63,
        64,
        0,
        -1,
        -16,
        1 << 30,
        i32::MAX as i64,
    ];
    let lens = lens.map(|n| if mask { n - 1 } else { n });
    let pairs = starts
        .iter()
        .flat_map(|p| lens.iter().map(move |n| (*p, *n)));
    let all = pairs.flat_map(|(p, n)| [0u32, 1, 7, 40].map(|t| [p as u32, t, n as u32]));
    all.collect()
}

/// Form `name` with a ring after the pass, verified, equal to the original on every case.
fn check(name: &str, t: &str, (step, pre): (&str, &str)) {
    let m0 = sir::parse_module(&src(t, step, pre)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut m1 = m0.clone();
    assert!(
        sir::ring::wrapped_rings(&mut m1.funcs[0]),
        "{name}: no ring\n{m1}"
    );
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{name}: {e}\n{m1}"));
    let insts = m1.funcs[0].blocks.iter().flat_map(|b| b.insts.iter());
    let circs = insts.filter(|i| i.op == Opcode::CircPtr).count();
    assert_eq!(circs, 1, "{name}\n{m1}");
    for args in cases(name.contains("mask")) {
        assert_eq!(run(&m0, args), run(&m1, args), "{name} {args:?}\n{m1}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-215
#[test]
fn wrapped_positions_agree() {
    for (name, t, step, pre) in FORMS {
        check(name, t, (step, pre));
    }
}

/// Steps that are no ring: a select to a constant other than 0, a step of 2 wrapped to 0,
/// a compare against a value the loop changes.
// TRLC-LINKS: REQ-TC-052, REQ-TC-215
#[test]
fn not_wrapped_left_alone() {
    let cases = [
        "  %30: i32 = add %11, %6\n  %31: i1 = cmp.ge %30, %2\n  %40: i32 = select %31, %6, %30\n",
        "  %32: i32 = const 2\n  %30: i32 = add %11, %32\n  %31: i1 = cmp.ge %30, %2\n  \
         %40: i32 = select %31, %5, %30\n",
        "  %30: i32 = add %11, %6\n  %31: i1 = cmp.ge %30, %10\n  %40: i32 = select %31, %5, %30\n",
        "  %30: i32 = add %11, %6\n  %40: i32 = and %30, %10\n",
    ];
    for step in cases {
        let mut m = sir::parse_module(&src("i32", step, "")).unwrap();
        assert!(!sir::ring::wrapped_rings(&mut m.funcs[0]), "{m}");
    }
}

// TRLC-LINKS: REQ-TC-233
/// Without `-fcircbuf` (the default, ADR-TC-RING-DEFAULT): compare-and-select wraps and
/// constant masks become rings, a run-time mask does not.
#[test]
fn default_subset() {
    for (name, t, step, pre) in FORMS {
        let text = src(t, step, pre).replace(" export circbuf ", " export ");
        let m0 = sir::parse_module(&text).unwrap();
        let mut m1 = m0.clone();
        let ringed = sir::ring::wrapped_rings(&mut m1.funcs[0]);
        let run_time_mask = name.contains("mask") && !name.contains("const");
        assert_eq!(ringed, !run_time_mask, "{name}\n{m1}");
        for args in cases(name.contains("mask")).into_iter().step_by(7) {
            assert_eq!(run(&m0, args), run(&m1, args), "{name} {args:?}\n{m1}");
        }
    }
}

// TRLC-LINKS: REQ-TC-590
/// Run-time ring length and position checks use two test blocks (one range test, one unsigned
/// position compare) for both `i32` and `u32`, with the fallback block on each taken edge.
#[test]
fn compact_entry_tests_fall_through_to_ring() {
    use sir::guard::GuardRole;
    for (name, t, step, pre) in [FORMS[1], FORMS[11]] {
        let mut m = sir::parse_module(&src(t, step, pre)).unwrap();
        let f = &mut m.funcs[0];
        assert!(sir::ring::wrapped_rings(f), "{name}");
        let tests: Vec<usize> = (0..f.blocks.len())
            .filter(|b| {
                f.blocks[*b]
                    .wcet_guard
                    .is_some_and(|g| g.role == GuardRole::Test)
            })
            .collect();
        assert_eq!(tests.len(), 2, "{name}\n{f}");
        for b in tests {
            let sir::Term::CondBr(_, taken, fall) = &f.blocks[b].term else {
                panic!("{name}: test block bb{b} not cbr");
            };
            assert_eq!(
                f.blocks[taken.block.0 as usize].wcet_guard.map(|g| g.role),
                Some(GuardRole::Fallback),
                "{name}: fallback must be on taken edge\n{f}"
            );
            assert_ne!(
                f.blocks[fall.block.0 as usize].wcet_guard.map(|g| g.role),
                Some(GuardRole::Fallback),
                "{name}: fast path must fall through\n{f}"
            );
        }
    }
}
