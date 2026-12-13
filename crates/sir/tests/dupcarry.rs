// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Duplicate carried parameters (`sir::dupcarry`): a promoted two-slot recursion whose
//! `x[0]` parameter is only written back after the loop, against the original through the
//! interpreter (return value and every word of the global), with trip counts 0, 1, 2 and 5
//! and `x[0] != x[1]` on entry, so a wrong write-back on the zero-trip path shows.

use sir::{Space, Val};

/// Initial words of `@a`: x[0] = 3.0, x[1] = 0.5, in = 1.0, a fourth word 2.0.
const MEM: [u32; 4] = [0x4040_0000, 0x3F00_0000, 0x3F80_0000, 0x4000_0000];

/// Runs `merge_dup_carried` on `@f` of `src`, verifies the result and compares both with the
/// interpreter; returns the module after the pass and whether the pass changed anything.
// TRLC-LINKS: REQ-TC-512
fn check(src: &str) -> (sir::Module, bool) {
    let m0 = sir::parse_module(src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    sir::verify_module(&m0).unwrap();
    let mut m1 = m0.clone();
    let i = m1.funcs.iter().position(|f| f.name == "f").unwrap();
    let changed = sir::dupcarry::merge_dup_carried(&mut m1.funcs[i]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for n in [0, 1, 2, 5] {
        assert_eq!(run(&m0, n), run(&m1, n), "n = {}\n{}", n, m1);
    }
    (m1, changed)
}

/// The return value of `@f(n)` and the words of `@a` after it.
// TRLC-LINKS: REQ-TC-512
fn run(m: &sir::Module, n: i32) -> (Option<Val>, Option<Vec<u32>>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("a").unwrap();
    for (k, w) in MEM.iter().enumerate() {
        it.mem(Space::Dm).write(base + k as u32, *w);
    }
    let r = it.call("f", &[Val::i32(n)]).unwrap();
    (r, it.read_global("a", MEM.len() as u32))
}

/// Header parameters of the loop of `@f` (block 1).
// TRLC-LINKS: REQ-TC-512
fn header_params(m: &sir::Module) -> usize {
    m.func("f").unwrap().blocks[1].params.len()
}

/// A promoted one-pole filter over `n` samples: `%1` is `&a[0]` (x[0]), `%4` `&a[1]`
/// (x[1]), `%6` `&a[2]` (the input), `%8` `&a[3]`. The header `bb1` carries the counter,
/// the sum, x[0] (`%12`) and x[1] (`%13`); `body` is the loop body from `bb3`, `exit` the
/// exit block `bb2` before `ret %11`.
// TRLC-LINKS: REQ-TC-512
fn looped(body: &str, exit: &str) -> String {
    format!(
        "global @a: dm 4
func @f(i32) -> f32 export {{
bb0(%0: i32):
  %1: ptr.dm = addr @a
  %2: i32 = const 0
  %3: i32 = const 1
  %4: ptr.dm = ptradd %1, %3
  %5: i32 = const 2
  %6: ptr.dm = ptradd %1, %5
  %7: f32 = const 0
  %9: i32 = const 3
  %8: ptr.dm = ptradd %1, %9
  %40: f32 = load %1
  %41: f32 = load %4
  br bb1(%2, %7, %40, %41)
bb1(%10: i32, %11: f32, %12: f32, %13: f32):
  %14: i1 = cmp.lt %10, %0
  cbr %14, bb3(), bb2()
bb2():
{exit}  ret %11
{body}}}
"
    )
}

/// The body: x[0] = in + 0.5 * x[1]; the sum adds x[0]; both parameters get x[0].
const BODY: &str = "bb3():
  %20: f32 = load %6
  %21: f32 = const 1056964608
  %22: f32 = mul %21, %13
  %23: f32 = add %20, %22
  %24: f32 = add %11, %23
  %25: i32 = add %10, %3
  br bb1(%25, %24, %23, %23)
";

/// Write-backs of both words.
const EXIT: &str = "  store %1, %12\n  store %4, %13\n";

// TRLC-LINKS: REQ-TC-512
#[test]
fn removes_the_written_back_parameter() {
    let (m, changed) = check(&looped(BODY, EXIT));
    assert!(changed);
    assert_eq!(header_params(&m), 3, "{}", m);
}

// TRLC-LINKS: REQ-TC-512
#[test]
fn keeps_a_parameter_the_loop_reads() {
    let body = BODY.replace("%22: f32 = mul %21, %13", "%22: f32 = mul %21, %12");
    let (m, changed) = check(&looped(&body, EXIT));
    // x[1] (%13) is now the one only written back: it goes, x[0] stays.
    assert!(changed);
    assert_eq!(header_params(&m), 3, "{}", m);
    let both = body.replace(
        "%24: f32 = add %11, %23",
        "%26: f32 = add %11, %13\n  %24: f32 = add %26, %23",
    );
    let (m, changed) = check(&looped(&both, EXIT));
    assert!(!changed);
    assert_eq!(header_params(&m), 4);
}

// TRLC-LINKS: REQ-TC-512
#[test]
fn keeps_a_write_back_to_another_word() {
    // x[0] is stored to a[3], not to the word it was loaded from.
    let exit = "  store %8, %12\n  store %4, %13\n";
    let (m, changed) = check(&looped(BODY, exit));
    assert!(!changed);
    assert_eq!(header_params(&m), 4);
}

// TRLC-LINKS: REQ-TC-512
#[test]
fn keeps_a_write_back_after_an_access_of_its_word() {
    // A load of x[0]'s word before its write-back: the store may not move before it.
    let exit = "  %30: f32 = load %1\n  store %6, %30\n  store %1, %12\n  store %4, %13\n";
    let (_, changed) = check(&looped(BODY, exit));
    assert!(!changed);
    // A store to another word before it does not matter.
    let exit = "  store %8, %13\n  store %1, %12\n  store %4, %13\n";
    let (m, changed) = check(&looped(BODY, exit));
    assert!(changed);
    assert_eq!(header_params(&m), 3);
}

// TRLC-LINKS: REQ-TC-512
#[test]
fn keeps_a_parameter_read_elsewhere_after_the_loop() {
    let exit = "  store %1, %12\n  store %4, %13\n  %31: f32 = add %11, %12\n  store %8, %31\n";
    let (_, changed) = check(&looped(BODY, exit));
    assert!(!changed);
}

// TRLC-LINKS: REQ-TC-512
#[test]
fn keeps_the_partner_of_a_removed_parameter() {
    // Three parameters with the same latch value: x[1] is read in the loop, x[0] and a[3]
    // are only written back to their own words. Both go, with x[1] as their partner.
    let src = looped(BODY, EXIT)
        .replace(
            "%40: f32 = load %1\n",
            "%40: f32 = load %1\n  %42: f32 = load %8\n",
        )
        .replace("br bb1(%2, %7, %40, %41)", "br bb1(%2, %7, %40, %41, %42)")
        .replace("%13: f32):", "%13: f32, %16: f32):")
        .replace(
            "br bb1(%25, %24, %23, %23)",
            "br bb1(%25, %24, %23, %23, %23)",
        );
    let exit = "  store %1, %12\n  store %4, %13\n  store %8, %16\n";
    let src = src.replace(EXIT, exit);
    let (m, changed) = check(&src);
    assert!(changed);
    assert_eq!(header_params(&m), 3, "{}", m);
    // Now the loop reads a[3]'s parameter: x[0] goes with x[1] as its partner, and x[1],
    // the partner, keeps its parameter and its own write-back.
    let src2 = src.replace("%22: f32 = mul %21, %13", "%22: f32 = mul %21, %16");
    let (m, changed) = check(&src2);
    assert!(changed);
    assert_eq!(header_params(&m), 4, "{}", m);
}
