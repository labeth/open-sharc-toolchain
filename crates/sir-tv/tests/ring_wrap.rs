// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Translation validation of `sir::ring::wrapped_rings` (ADR-TC-CIRCBUF): every wrapped
//! position form the pass turns into a versioned ring (the same shapes as sir's
//! tests/ring_wrap.rs) is validated before against after; none may give a counterexample,
//! and none may stay UNKNOWN. Four representative forms by default (about 30 s each in a
//! release build); `SIR_TV_ALL_FORMS=1` checks all of them.

use sir_tv::{validate, Config, Side, Verdict};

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

// TRLC-LINKS: REQ-TC-052, REQ-TC-100, REQ-TC-215
#[test]
fn wrapped_rings_validate() {
    if !sir_smt::solver::available() {
        eprintln!("solvers not found; skipped");
        return;
    }
    let all = std::env::var_os("SIR_TV_ALL_FORMS").is_some();
    let some = [
        "up_eq",
        "down_at_next",
        "mask_var",
        "u32_up_eq",
        "u32_up_lt_two_adds",
    ];
    for (name, t, step, pre) in FORMS {
        if !all && !some.contains(&name) {
            continue;
        }
        let m = sir::parse_module(&src(t, step, pre)).unwrap();
        let mut after = m.funcs[0].clone();
        assert!(sir::ring::wrapped_rings(&mut after), "{name}");
        let (b, a) = (
            Side {
                m: &m,
                f: &m.funcs[0],
            },
            Side { m: &m, f: &after },
        );
        let v = validate(b, a, Config::default());
        eprintln!("{name}: {v}");
        assert!(
            matches!(v, Verdict::Proven | Verdict::ProvenUpTo(_)),
            "{name}: {v}"
        );
    }
}

/// A ring beside its position in one object (`s->pos`, `s->buf[(pos + 1) & 63]`, the Faust
/// shape; sir's tests/ring.rs): with `-fcircbuf` promotion keeps the position in a register
/// (the masked stores miss it) and ring_idioms turns the accesses into a ring.
const BESIDE: &str = "global @s: dm 65
func @f(i32, i32) -> i32 export circbuf {
bb0(%0: i32, %20: i32):
  %1: ptr.dm = addr @s
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 63
  store %1, %20
  br bb1(%2, %2)
bb1(%5: i32, %6: i32):
  %7: i1 = cmp.lt %5, %0
  cbr %7, bb2(), bb3()
bb2():
  %8: i32 = load %1
  %9: ptr.dm = ptradd %1, %3
  %10: i32 = add %8, %3
  %11: i32 = and %10, %4
  %12: ptr.dm = ptradd %9, %11
  %13: i32 = load %12
  %14: i32 = add %6, %13
  store %12, %5
  store %1, %10
  %15: i32 = add %5, %3
  br bb1(%15, %14)
bb3():
  ret %6
}
";

// TRLC-LINKS: REQ-TC-052, REQ-TC-100
#[test]
fn struct_position_passes_validate() {
    use sir::opt::{optimize_observed, OptEvent};
    if !sir_smt::solver::available() {
        eprintln!("solvers not found; skipped");
        return;
    }
    let mut m = sir::parse_module(BESIDE).unwrap();
    let mut seen = Vec::new();
    let mut obs = |e: &OptEvent| {
        let OptEvent::Function {
            pass,
            before,
            after,
            module,
            ..
        } = e
        else {
            return;
        };
        if before == after {
            return;
        }
        let (b, a) = (
            Side {
                m: module,
                f: before,
            },
            Side {
                m: module,
                f: after,
            },
        );
        let v = validate(b, a, Config::default());
        eprintln!("{pass}: {v}");
        assert!(!v.is_cex(), "{pass}: {v}");
        seen.push((pass.to_string(), v));
    };
    optimize_observed(&mut m, Some(&mut obs));
    let proven = |p: &str| {
        seen.iter()
            .any(|(n, v)| n == p && matches!(v, Verdict::Proven | Verdict::ProvenUpTo(_)))
    };
    assert!(proven("ring_idioms"), "{seen:?}");
    assert!(proven("promote_loop_memory"), "{seen:?}");
}
