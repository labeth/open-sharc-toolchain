// ENGMODEL-OWNER-UNIT: FU-TC-CC
// SPDX-License-Identifier: GPL-3.0-or-later
//! The MIR form of the SHARC+ 64-bit operations: operand layout, encoding, semantics and
//! the pair fall-back.
use super::*;
use crate::mir::Class;

// TRLC-LINKS: REQ-TC-170
fn v(n: u32) -> Reg {
    Reg::V(n)
}

// TRLC-LINKS: REQ-TC-170
/// Results first, then operands; a multiply also writes MRF and MRB (PRM 3-25).
#[test]
fn operand_layout() {
    let (mut d, mut u) = (Regs::default(), Regs::default());
    let regs = [v(0), v(1), v(2), v(3), v(4), v(5)];
    defs_uses(DpKind::Mul, &regs, (&mut d, &mut u));
    assert_eq!(d, [v(0), v(1), Reg::Mr(false), Reg::Mr(true)]);
    assert_eq!(u, [v(2), v(3), v(4), v(5)]);
    let (mut d, mut u) = (Regs::default(), Regs::default());
    defs_uses(DpKind::Comp, &regs[..4], (&mut d, &mut u));
    assert!(d.is_empty());
    assert_eq!(u.len(), 4);
    assert_eq!(
        pairs(DpKind::TruncI32, &[v(9), v(2), v(3)]),
        [(v(2), v(3), false)]
    );
    assert_eq!(
        pairs(DpKind::FromF32, &[v(2), v(3), v(9)]),
        [(v(2), v(3), true)]
    );
}

// TRLC-LINKS: REQ-TC-170
/// The allocated text is the assembler's syntax; before allocation the operands are named.
#[test]
fn text_of_operations() {
    let r = Reg::R;
    let cases: [(DpKind, Vec<Reg>, &str); 5] = [
        (
            DpKind::Add,
            vec![r(0), r(1), r(4), r(5), r(8), r(9)],
            "F1:0 = F5:4 + F9:8",
        ),
        (
            DpKind::Comp,
            vec![r(4), r(5), r(8), r(9)],
            "COMP(F5:4, F9:8)",
        ),
        (DpKind::ToF32, vec![r(2), r(4), r(5)], "F2 = CVT F5:4"),
        (DpKind::FromI32, vec![r(2), r(3), r(7)], "F3:2 = FLOAT R7"),
        (DpKind::TruncI32, vec![r(7), r(2), r(3)], "R7 = TRUNC F3:2"),
    ];
    for (k, regs, want) in cases {
        assert_eq!(text(k, &regs), want);
    }
    assert!(text(DpKind::Add, &[v(1), v(2), v(3), v(4), v(5), v(6)]).contains("%v1:%v2"));
}

// TRLC-LINKS: REQ-TC-170
/// The encoding is sharc_isa::dp's; an odd or split pair has none.
#[test]
fn encoding() {
    let r = Reg::R;
    let regs = [r(0), r(1), r(4), r(5), r(8), r(9)];
    for k in [DpKind::Add, DpKind::Sub, DpKind::Mul] {
        let op = encode(k, &regs).unwrap();
        assert_eq!(DpOp::decode(op.encode()), Some(op));
        assert_eq!(op.template(), k.template());
    }
    let odd = [r(1), r(2), r(4), r(5), r(8), r(9)];
    assert_eq!(encode(DpKind::Add, &odd), None);
}

// TRLC-LINKS: REQ-TC-170
fn words(x: f64) -> Vec<u32> {
    vec![x.to_bits() as u32, (x.to_bits() >> 32) as u32]
}

// TRLC-LINKS: REQ-TC-170, REQ-TC-094
/// The semantics are sir::dpplus's, word for word.
#[test]
fn eval_matches_the_model() {
    let ab = [words(1.5), words(-0.25)].concat();
    let cases: [(DpKind, Vec<u32>, Vec<u32>); 6] = [
        (DpKind::Mul, ab.clone(), words(-0.375)),
        (DpKind::Sub, ab.clone(), words(1.75)),
        (DpKind::FromI32, vec![-3i32 as u32], words(-3.0)),
        (DpKind::TruncI32, words(1.5), vec![1]),
        (DpKind::ToF32, words(1.5), vec![1.5f32.to_bits()]),
        (DpKind::FromF32, vec![2.5f32.to_bits()], words(2.5)),
    ];
    for (k, ins, want) in cases {
        assert_eq!(eval(k, &ins).words, want, "{k:?}");
    }
}

// TRLC-LINKS: REQ-TC-170
/// COMP sets AZ for equal, AN for less, neither when unordered.
#[test]
fn eval_compare_flags() {
    let lt = [words(-0.25), words(1.5)].concat();
    assert_eq!(eval(DpKind::Comp, &lt).flags, Some((false, true)));
    let nan = [vec![u32::MAX, u32::MAX], words(1.5)].concat();
    assert_eq!(eval(DpKind::Comp, &nan).flags, Some((false, false)));
}

// TRLC-LINKS: REQ-TC-170
fn func(insts: Vec<MI>, nv: u32) -> MFunc {
    let mut mf = MFunc {
        name: "t".into(),
        insts,
        ..MFunc::default()
    };
    mf.vclass = vec![Class::R; nv as usize];
    mf
}

// TRLC-LINKS: REQ-TC-170
/// A register named in two different pairs has no constraint; [`pairs_ok`] checks the
/// assignment.
#[test]
fn pair_constraints() {
    let add = |d: u32, x: u32, y: u32| {
        MI::Comp(
            None,
            Comp::Dp(
                DpKind::Add,
                vec![v(d), v(d + 1), v(x), v(x + 1), v(y), v(y + 1)],
            ),
        )
    };
    let odd = vec![v(6), v(7), v(1), v(8), v(4), v(5)];
    let mf = func(
        vec![add(4, 0, 2), MI::Comp(None, Comp::Dp(DpKind::Add, odd))],
        9,
    );
    let p = Pairs::of(&mf);
    assert!(p.has(4) && p.has(2) && p.has(0) && p.has(8));
    assert!(
        !p.has(1),
        "1 is the high half of 0:1 and the low half of 1:8"
    );
    let free = |_: u32, _: Reg| true;
    let c = [Reg::R(3), Reg::R(5), Reg::R(4)];
    assert_eq!(p.pick(4, &c, &free), Some((Reg::R(4), 5, Reg::R(5))));
    assert_eq!(p.pick(5, &c, &free), Some((Reg::R(3), 4, Reg::R(2))));
    let not_r5 = |_: u32, r: Reg| r != Reg::R(5);
    assert_eq!(
        p.pick(4, &c, &not_r5),
        None,
        "the partner's half must be free too"
    );
    let one = func(vec![add(4, 0, 2)], 6);
    let mut a: BTreeMap<u32, Reg> = (0..6).map(|n| (n, Reg::R(n as u8))).collect();
    assert!(pairs_ok(&one, &a));
    a.insert(5, Reg::R(7));
    assert!(!pairs_ok(&one, &a));
}

// TRLC-LINKS: REQ-TC-170
/// The fall-back moves the operands through physical pairs that hold nothing else there,
/// the result through the first operand's pair.
#[test]
fn precolor_uses_free_pairs() {
    let mut mf = func(
        vec![
            MI::Li(Reg::R(0), crate::mir::Imm::Num(1)),
            MI::Comp(
                None,
                Comp::Dp(DpKind::Add, vec![v(4), v(5), v(0), v(1), v(0), v(1)]),
            ),
            MI::Mov(None, Reg::R(4), Reg::R(0)),
        ],
        6,
    );
    precolor(&mut mf);
    let want = [
        MI::Li(Reg::R(0), crate::mir::Imm::Num(1)),
        MI::Mov(None, Reg::R(2), v(0)),
        MI::Mov(None, Reg::R(3), v(1)),
        MI::Comp(
            None,
            Comp::Dp(
                DpKind::Add,
                vec![
                    Reg::R(2),
                    Reg::R(3),
                    Reg::R(2),
                    Reg::R(3),
                    Reg::R(2),
                    Reg::R(3),
                ],
            ),
        ),
        MI::Mov(None, v(4), Reg::R(2)),
        MI::Mov(None, v(5), Reg::R(3)),
        MI::Mov(None, Reg::R(4), Reg::R(0)),
    ];
    assert_eq!(mf.insts, want);
    assert!(pairs_ok(&mf, &BTreeMap::new()));
}
