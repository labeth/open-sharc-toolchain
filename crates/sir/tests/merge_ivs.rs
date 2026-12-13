// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Pointer streams of one global started by two separate `addr` instructions
//! (`busp[i][0]`, `busp[i][1]` read and written through four pointers) merge into one
//! pointer at constant offsets (`sir::opt::merge_pointer_ivs`), so the backend sees lane 1
//! at lane 0's word + 1; the interpreter gives the same memory before and after.

const SRC: &str = r#"
global @bus: dm 8 = [0x3f800000, 0x40000000, 0x40400000, 0x40800000, 0x40a00000, 0x40c00000, 0x40e00000, 0x41000000] export
func @f(i32) export {
bb0(%0: i32):
  %1: i32 = const 0
  %2: i32 = const 2
  %3: i32 = const 1
  %4: ptr.dm = addr @bus
  %5: ptr.dm = addr @bus+1
  %6: ptr.dm = addr @bus
  br bb1(%1, %4, %5, %6)
bb1(%7: i32, %8: ptr.dm, %9: ptr.dm, %10: ptr.dm):
  %11: i1 = cmp.lt %7, %0
  cbr %11, bb2(), bb3()
bb2():
  %12: f32 = load %8
  %13: f32 = load %9
  %14: f32 = add %12, %13
  store %10, %14
  %15: i32 = add %7, %3
  %16: ptr.dm = ptradd %8, %2
  %17: ptr.dm = ptradd %9, %2
  %18: ptr.dm = ptradd %10, %2
  br bb1(%15, %16, %17, %18)
bb3():
  ret
}
"#;

fn run(m: &sir::Module, n: i32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    it.call("f", &[sir::Val::W(n as u32)]).unwrap();
    it.read_global("bus", 8).unwrap()
}

// TRLC-LINKS: REQ-TC-243
#[test]
fn streams_of_one_global_share_a_pointer() {
    let m = sir::parse_module(SRC).unwrap();
    sir::verify_module(&m).unwrap();
    let mut o = m.clone();
    let f = &mut o.funcs[0];
    sir::opt::merge_pointer_ivs(f);
    sir::opt::remove_dead_params(f);
    sir::verify_module(&o).unwrap();
    assert_eq!(o.funcs[0].blocks[1].params.len(), 2, "{}", o);
    for n in 0..=4 {
        assert_eq!(run(&o, n), run(&m, n), "n = {}", n);
    }
}
