// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Regression for random simulator seed 5075 (docs/open-questions.md, compiler section 22):
//! an `f40` word promoted out of a loop that never stores it must not be written back, because
//! an `f40` load does not read 24 bits of one of its memory words (sir layout,
//! `arith::f40_words`: bits 23-0 of word 0; at the time of the failure bits 31-8 of word 1),
//! so storing the loaded value back changes memory (here 0xb89d4952 -> 0x52000000). The unoptimised IR, the optimised IR and the compiled code in mirsim
//! and in the `sharc` simulator must agree. A loop that does store the word, and a loop that
//! only reads it (promoted: a load before the loop, nothing written back), are checked too.

mod simrun;

use sir::interp::Val;
use sir::Type;

const SRC: &str = r#"
global @mem: dm 16 = [0x3b, 0x1, 0x501502f9, 0x80000000, 0x0, 0x1, 0x13f05f, 0xbd9510e1, 0x3f000000, 0x4b2c50, 0xb89d4952, 0x7fffffff, 0x135b91b5, 0xd3f, 0x37e05, 0x35db] export
func @entry(i32, f32) -> u32 export {
bb0(%0: i32, %1: f32):
  %2: ptr.dm = addr @mem+10
  %3: i32 = const 0
  %4: i32 = const 7
  %5: i32 = and %0, %4
  %6: f40 = conv %1
  br bb1(%3)
bb1(%7: i32):
  %8: i1 = cmp.lt %7, %5
  cbr %8, bb2(), bb3()
bb2():
  %9: f40 = load %2
  %10: f40 = add %9, %6
  store %2, %10
  %11: i32 = const 1
  %12: i32 = add %7, %11
  br bb1(%12)
bb3():
  %13: ptr.dm = addr @mem+3
  %14: i32 = const 0
  br bb4(%14, %14)
bb4(%15: i32, %16: i32):
  %17: i1 = cmp.lt %15, %5
  cbr %17, bb5(), bb6()
bb5():
  %18: ptr.dm = addr @mem+10
  %19: f40 = load %18
  %20: i32 = conv %19
  %21: i32 = add %16, %20
  %22: i32 = const 1
  %23: i32 = add %15, %22
  br bb4(%23, %21)
bb6():
  %24: u32 = bitcast %16
  ret %24
}
"#;

// TRLC-LINKS: REQ-TC-052, REQ-TC-070
#[test]
fn seed_5075_f40_store_back() {
    let m = sir::parse_module(SRC).unwrap();
    let mut mo = m.clone();
    sir::opt::optimize(&mut mo);
    sir::verify_module(&mo).unwrap();
    let asm = sharc_cc::compile(&mo).unwrap();
    let l = simrun::build(&asm, "entry").unwrap();
    // Trip counts 0 (the original failure: nothing stored) and 3; float 0, 0.5, -1.25.
    for (n, x) in [(0u32, 0.0f32), (0, 0.5), (3, 0.5), (8, -1.25), (5, 0.0)] {
        let args = [Val::W(n), Val::W(x.to_bits())];
        let run = |m: &sir::Module| {
            let mut it = sir::Interp::new(m);
            sharc_cc::legalize::host_helpers(&mut it);
            let r = it.call("entry", &args).unwrap();
            (r, it.read_global("mem", 16).unwrap())
        };
        let want = run(&m);
        assert_eq!(run(&mo), want, "optimised IR, args {:x?}", args);
        let (lm, funcs) = sharc_cc::compile_mir(&mo).unwrap();
        let mut ms = sharc_cc::mirsim::Sim::new(&lm, &funcs);
        let mr = ms.call("entry", &args, &[Type::I32, Type::F32]).unwrap();
        assert_eq!(
            (Some(Val::W(mr.0)), ms.read_global("mem", 16).unwrap()),
            want,
            "mirsim, args {:x?}",
            args
        );
        let (w, ns) = simrun::layout(&args, &[Type::I32, Type::F32], 2);
        let (r0, _, _, s) = simrun::run(&l, &w, ns).unwrap();
        let a = l.sym("mem");
        let got: Vec<u32> = (0..16).map(|k| s.read_dm32(a + k).unwrap()).collect();
        assert_eq!((Some(Val::W(r0)), got), want, "simulator, args {:x?}", args);
    }
}
