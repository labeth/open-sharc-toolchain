// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! The address `x + (j + i) * 2` of a 40-bit element, `j` fixed in the loop over `i` (a FIR
//! over `double` under `-fdouble=40`: `x[j + i]`), becomes a pointer the back edge steps by 2
//! (`sir::opt::strength_reduce`); the interpreter gives the same memory before and after.
//! The same index of a one-word load stays as it is.

/// `f(j, n)`: the sum of the `ty` elements `x[j + i]`, `i` below `n`, each read through the
/// product and through the shift, converted to an integer in `y[0]`.
fn src(ty: &str) -> String {
    let x: Vec<String> = (0..16)
        .map(|k| format!("{}", 0x3F80_0000u32 + (k << 20)))
        .collect();
    format!(
        r#"
global @x: dm 16 = [{}] export
global @y: dm 4 = [0, 0, 0, 0] export
func @f(i32, i32) export {{
bb0(%0: i32, %1: i32):
  %2: i32 = const 0
  %3: i32 = const 1
  %4: i32 = const 2
  %5: ptr.dm = addr @x
  %6: ptr.dm = addr @y
  br bb1(%2, %2)
bb1(%7: i32, %8: i32):
  %9: i1 = cmp.lt %7, %1
  cbr %9, bb2(), bb3()
bb2():
  %10: i32 = add %0, %7
  %11: i32 = mul %10, %4
  %12: ptr.dm = ptradd %5, %11
  %13: {ty} = load %12
  %20: i32 = conv %13
  %14: i32 = add %8, %20
  %15: i32 = shl %10, %3
  %16: ptr.dm = ptradd %5, %15
  %17: {ty} = load %16
  %21: i32 = conv %17
  %18: i32 = add %14, %21
  %19: i32 = add %7, %3
  br bb1(%19, %18)
bb3():
  store %6, %8
  ret
}}
"#,
        x.join(", ")
    )
}

fn run(m: &sir::Module, j: i32, n: i32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let w = |v: i32| sir::Val::W(v as u32);
    it.call("f", &[w(j), w(n)]).unwrap();
    it.read_global("y", 4).unwrap()
}

/// `src(ty)` before and after strength reduction, checked to compute the same.
fn reduced(ty: &str) -> sir::Module {
    let m = sir::parse_module(&src(ty)).unwrap();
    sir::verify_module(&m).unwrap();
    let mut o = m.clone();
    sir::opt::strength_reduce(&mut o.funcs[0]);
    sir::verify_module(&o).unwrap();
    for (j, n) in [(0, 0), (0, 3), (1, 4), (3, 5)] {
        assert_eq!(run(&o, j, n), run(&m, j, n), "{ty}: j = {j}, n = {n}");
    }
    o
}

// TRLC-LINKS: REQ-TC-1560
#[test]
fn scaled_sum_of_counter_and_invariant_becomes_a_pointer() {
    // Both addresses (the product and the shift) are header parameters now.
    let o = reduced("f40");
    assert_eq!(o.funcs[0].blocks[1].params.len(), 4, "{}", o);
    // One-word elements keep their index.
    let o = reduced("i32");
    assert_eq!(o.funcs[0].blocks[1].params.len(), 2, "{}", o);
}
