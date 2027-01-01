// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-OPT
//! Inlining (`sir::opt::inline_calls`): helpers nested in inlined callees (the bit casts of
//! `<math.h>`'s inline `fmaxf`) are inlined at every site, and call-sized callees cost no
//! budget, also in callers compiled for size; results equal the original's.

use sir::interp::{Interp, Val};
use sir::opt::{inline_calls, INLINE_MAX};
use sir::{Imm, Module, Opcode};

/// `asu`/`asf` (bit casts), `fmx` (larger than a call: the header's `fmaxf` shape), `wrap`
/// (a call-sized wrapper of `fmx`, as sharc-cc's `.sir` C library wrappers).
const HELPERS: &str = r#"
func @asu(f32) -> u32 {
bb0(%0: f32):
  %1: u32 = bitcast %0
  ret %1
}
func @asf(u32) -> f32 {
bb0(%0: u32):
  %1: f32 = bitcast %0
  ret %1
}
func @fmx(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: u32 = call @asu(%0)
  %3: u32 = call @asu(%1)
  %4: u32 = and %2, %3
  %5: f32 = call @asf(%4)
  %6: i1 = cmp.gt %0, %1
  %7: f32 = select %6, %0, %1
  %8: i1 = cmp.eq %0, %1
  %9: f32 = select %8, %5, %7
  ret %9
}
func @wrap(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: f32 = call @wrap2(%0, %1)
  ret %2
}
func @wrap2(f32, f32) -> f32 {
bb0(%0: f32, %1: f32):
  %2: f32 = call @fmx(%0, %1)
  ret %2
}
"#;

// TRLC-LINKS: REQ-TC-520
/// A caller of `wrap` at `sites` (at least one) sites in a chain (`x = wrap(x, y)`), with
/// attributes `attrs`.
fn module(sites: usize, attrs: &str) -> Module {
    let mut s = format!(
        "{}func @run(f32, f32) -> f32 export{} {{\nbb0(%0: f32, %1: f32):\n",
        HELPERS, attrs
    );
    for k in 0..sites {
        let x = if k == 0 { 0 } else { k + 1 };
        s += &format!("  %{}: f32 = call @wrap(%{}, %1)\n", k + 2, x);
    }
    s += &format!("  ret %{}\n}}\n", sites + 1);
    sir::parse_module(&s).unwrap()
}

// TRLC-LINKS: REQ-TC-520
/// Calls in `run`, by callee.
fn calls(m: &Module, callee: &str) -> usize {
    let f = m.func("run").unwrap();
    f.blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| i.op == Opcode::Call && matches!(&i.imm, Imm::Sym(s, _) if s == callee))
        .count()
}

// TRLC-LINKS: REQ-TC-520
/// `run` on a few argument pairs (zeros of both signs, equal and NaN arguments).
fn results(m: &Module) -> Vec<Option<Val>> {
    let args = [(1.5f32, -2.0f32), (-0.0, 0.0), (3.0, 3.0), (f32::NAN, 1.0)];
    args.iter()
        .map(|(a, b)| {
            let mut it = Interp::new(m);
            it.call("run", &[Val::f32(*a), Val::f32(*b)]).unwrap()
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-520
/// Every nested bit cast and wrapper is inlined; only `fmx` copies count against the budget.
#[test]
fn nested_helpers_inline_at_every_site() {
    let m0 = module(80, "");
    let mut m = m0.clone();
    inline_calls(&mut m, INLINE_MAX);
    sir::verify_module(&m).unwrap();
    for helper in ["asu", "asf", "wrap", "wrap2"] {
        assert_eq!(calls(&m, helper), 0, "calls of {}", helper);
    }
    // 64 copies of fmx grow the code (the budget); the other 16 sites stay calls.
    assert_eq!(calls(&m, "fmx"), 16);
    assert_eq!(results(&m), results(&m0));
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-520
/// In a caller compiled for size only call-sized callees are inlined, at every site.
#[test]
fn size_callers_inline_call_sized_only() {
    let m0 = module(80, " opt_size");
    let mut m = m0.clone();
    inline_calls(&mut m, INLINE_MAX);
    sir::verify_module(&m).unwrap();
    assert_eq!(calls(&m, "wrap") + calls(&m, "wrap2"), 0);
    assert_eq!(calls(&m, "fmx"), 80);
    // fmx itself has its bit casts inlined.
    let fmx = m.func("fmx").unwrap();
    let left = fmx.blocks.iter().flat_map(|b| &b.insts);
    assert!(left.clone().all(|i| i.op != Opcode::Call));
    assert_eq!(results(&m), results(&m0));
}

// TRLC-LINKS: REQ-TC-205
/// An interrupt handler cannot call, so it takes every function it reaches, whatever the
/// callee's size, its `no_simd` (the handler is scalar then) or the number of calls.
#[test]
fn a_handler_takes_every_callee() {
    for (attrs, sites) in [(" interrupt", 80), (" opt_size interrupt_fast", 3)] {
        let src = module(sites, attrs).to_string().replace(
            "func @fmx(f32, f32) -> f32 {",
            "func @fmx(f32, f32) -> f32 no_simd {",
        );
        let m0 = sir::parse_module(&src).unwrap();
        assert!(m0.func("fmx").unwrap().attrs.no_simd, "{src}");
        let mut m = m0.clone();
        inline_calls(&mut m, INLINE_MAX);
        sir::verify_module(&m).unwrap();
        let run = m.func("run").unwrap();
        let left = run.blocks.iter().flat_map(|b| &b.insts);
        assert!(left.clone().all(|i| i.op != Opcode::Call), "{attrs}");
        assert!(run.attrs.no_simd && !run.attrs.simd(), "{attrs}");
        assert_eq!(results(&m), results(&m0));
    }
}

/// `h1` is called, `h2` is not (it alone calls `h3`), `h4`'s address is a global's initial
/// word, `h5` is named in the module's `asm`, `h6` is an interrupt handler, `h7` calls itself.
const UNUSED: &str = r#"
asm "    CALL _h5_alias; /* h5 */"
global @vec: dm 1 = [@h4]
func @run() -> i32 export {
bb0():
  %0: i32 = call @h1()
  ret %0
}
func @h1() -> i32 {
bb0():
  %0: i32 = const 1
  ret %0
}
func @h2() -> i32 {
bb0():
  %0: i32 = call @h3()
  ret %0
}
func @h3() -> i32 {
bb0():
  %0: i32 = const 3
  ret %0
}
func @h4() -> i32 {
bb0():
  %0: i32 = const 4
  ret %0
}
func @h5() -> i32 {
bb0():
  %0: i32 = const 5
  ret %0
}
func @h6() interrupt {
bb0():
  ret
}
func @h7() -> i32 {
bb0():
  %0: i32 = call @h7()
  ret %0
}
"#;

// TRLC-LINKS: REQ-TC-521
/// Unreferenced functions go, also those only a removed function called; functions callable
/// from outside the module's code stay.
#[test]
fn unused_functions_are_removed() {
    let mut m = sir::parse_module(UNUSED).unwrap();
    sir::verify_module(&m).unwrap();
    assert_eq!(sir::opt::remove_unused_functions(&mut m), 3);
    sir::verify_module(&m).unwrap();
    let left: Vec<&str> = m.funcs.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(left, ["run", "h1", "h4", "h5", "h6"]);
}
