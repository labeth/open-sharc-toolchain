// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-LOOPOPT
//! `sir::reassoc::combine_offsets`: two constants around one value become one `add`, the
//! result equal to the original through the interpreter at the limits of both integer
//! types, and a chain that cancels forwards its value.

use sir::interp::Val;
use sir::Opcode;

/// `f(x)` of type `t` returning the chain `body` ends in `%9`.
fn src(t: &str, body: &str) -> String {
    format!(
        "func @f({t}) -> {t} export {{
bb0(%0: {t}):
  %1: {t} = const 8
  %2: {t} = const 4
  %3: {t} = const -3
{body}  ret %9
}}
"
    )
}

/// (name, type, chain): `(x + 8) - 4`, `(8 + x) + 4`, `(x - 4) - (-3)`, `(x - 8) + 8`.
const CHAINS: [(&str, &str, &str); 5] = [
    (
        "add_sub",
        "u32",
        "  %5: u32 = add %0, %1\n  %9: u32 = sub %5, %2\n",
    ),
    (
        "const_first",
        "i32",
        "  %5: i32 = add %1, %0\n  %9: i32 = add %5, %2\n",
    ),
    (
        "sub_sub",
        "i32",
        "  %5: i32 = sub %0, %2\n  %9: i32 = sub %5, %3\n",
    ),
    (
        "cancel",
        "u32",
        "  %5: u32 = sub %0, %1\n  %9: u32 = add %5, %1\n",
    ),
    (
        "cancel_i32",
        "i32",
        "  %5: i32 = add %0, %2\n  %9: i32 = sub %5, %2\n",
    ),
];

fn run(m: &sir::Module, x: u32) -> String {
    format!("{:?}", sir::Interp::new(m).call("f", &[Val::W(x)]))
}

// TRLC-LINKS: REQ-TC-235
#[test]
fn chains_combine_and_agree() {
    let xs = [
        0u32,
        1,
        3,
        4,
        7,
        8,
        0x7FFF_FFFC,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FFF8,
        u32::MAX,
    ];
    for (name, t, body) in CHAINS {
        let m0 = sir::parse_module(&src(t, body)).unwrap();
        let mut m1 = m0.clone();
        assert!(sir::reassoc::combine_offsets(&mut m1.funcs[0]), "{name}");
        sir::opt::dce(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{name}: {e}\n{m1}"));
        let insts = m1.funcs[0].blocks[0].insts.iter();
        let ops = insts
            .filter(|i| matches!(i.op, Opcode::Add | Opcode::Sub))
            .count();
        let want = if name.starts_with("cancel") { 0 } else { 1 };
        assert_eq!(ops, want, "{name}\n{m1}");
        for x in xs {
            assert_eq!(run(&m0, x), run(&m1, x), "{name} {x:#x}\n{m1}");
        }
    }
}

// TRLC-LINKS: REQ-TC-235
#[test]
fn saturating_shared_and_single_steps_left_alone() {
    let cases = [
        "  %5: i32 = add.sat %0, %1\n  %9: i32 = sub %5, %2\n",
        "  %9: i32 = add %0, %1\n",
        "  %5: i32 = sub %1, %0\n  %9: i32 = add %5, %2\n",
        "  %5: i32 = sub %0, %1\n  %6: i32 = add %5, %2\n  %9: i32 = mul %5, %6\n",
    ];
    for body in cases {
        let mut m = sir::parse_module(&src("i32", body)).unwrap();
        assert!(!sir::reassoc::combine_offsets(&mut m.funcs[0]), "{body}");
    }
}

/// `f(x, y, z) = a * b + a` for `a = (x - y) + c`, `b = (x - z) + c`, with `c = 3` (`add`) or
/// `-5` (`sub 5`); not symmetric in the sign of `a` and `b`.
fn shared_src(step: &str) -> String {
    format!(
        "func @f(i32, i32, i32) -> i32 export {{
bb0(%0: i32, %1: i32, %2: i32):
  %3: i32 = const 3
  %4: i32 = const 5
  %5: i32 = sub %0, %1
  %6: i32 = {step}
  %7: i32 = sub %0, %2
  %8: i32 = {}
  %9: i32 = mul %6, %8
  %10: i32 = add %9, %6
  ret %10
}}
",
        step.replace("%5", "%7")
    )
}

// TRLC-LINKS: REQ-TC-1282
#[test]
fn shared_offsets_agree_and_save_a_step() {
    let vals = [
        0u32,
        1,
        3,
        5,
        0x7FFF_FFFD,
        0x8000_0002,
        0xFFFF_FFFB,
        u32::MAX,
    ];
    for step in ["add %5, %3", "sub %5, %4", "add %3, %5"] {
        let m0 = sir::parse_module(&shared_src(step)).unwrap();
        let mut m1 = m0.clone();
        assert!(sir::reassoc::share_offsets(&mut m1.funcs[0]), "{step}");
        sir::opt::dce(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap_or_else(|e| panic!("{step}: {e}\n{m1}"));
        let steps = |m: &sir::Module| {
            m.funcs[0].blocks[0]
                .insts
                .iter()
                .filter(|i| matches!(i.op, Opcode::Add | Opcode::Sub))
                .count()
        };
        assert_eq!(steps(&m1) + 1, steps(&m0), "{step}\n{m1}");
        let run = |m: &sir::Module, a: [u32; 3]| {
            format!("{:?}", sir::Interp::new(m).call("f", &a.map(Val::W)))
        };
        let pairs = vals.iter().flat_map(|x| vals.iter().map(move |y| (*x, *y)));
        for (x, y) in pairs {
            let a = [x, y, y.wrapping_mul(7) ^ x];
            assert_eq!(run(&m0, a), run(&m1, a), "{step} {a:?}\n{m1}");
        }
    }
}

// TRLC-LINKS: REQ-TC-1282
#[test]
fn a_single_chain_or_other_offsets_are_not_shared() {
    let single =
        shared_src("add %5, %3").replace("  %9: i32 = mul %6, %8", "  %9: i32 = mul %6, %7");
    let apart = shared_src("add %5, %3").replace("%8: i32 = add %7, %3", "%8: i32 = add %7, %4");
    for src in [single, apart] {
        let mut m = sir::parse_module(&src).unwrap();
        assert!(!sir::reassoc::share_offsets(&mut m.funcs[0]), "{src}");
    }
}
