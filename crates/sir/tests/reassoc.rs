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
