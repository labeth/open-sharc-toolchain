// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The machine-IR check follows passes that change the branch structure (sharc-cc
//! `branch`): an inverted `IF cc JUMP L1; JUMP L2` chain tests a status value one step
//! earlier than the original, so a decision must carry over to the next step; and it still
//! rejects an inversion that keeps the wrong sense.

use sharc_cc::mir::{Cc, Comp, MFunc, Op1, Reg, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

fn f(insts: Vec<MI>) -> MFunc {
    MFunc {
        name: "t".into(),
        insts,
        next_label: 100,
        ..Default::default()
    }
}

fn pass(r: u8) -> MI {
    MI::Comp(None, Comp::Op1(Op1::Pass, Reg::R(r), Reg::R(r)))
}

fn inc(r: u8) -> MI {
    MI::Comp(None, Comp::Op1(Op1::Inc, Reg::R(r), Reg::R(r)))
}

/// `if (r1 < 0 && r2 != 0) r0++` as `IF cc JUMP next; JUMP out` pairs, and `invert`'s form.
fn chain(first: Cc, second: Cc) -> (MFunc, MFunc) {
    let before = f(vec![
        pass(1),
        MI::Jump(Some(Cc::Lt), 1, false),
        MI::Jump(None, 9, false),
        MI::Label(1),
        pass(2),
        MI::Jump(Some(Cc::Ne), 2, false),
        MI::Jump(None, 9, false),
        MI::Label(2),
        inc(0),
        MI::Label(9),
        MI::Ret,
    ]);
    let after = f(vec![
        pass(1),
        MI::Jump(Some(first), 9, false),
        pass(2),
        MI::Jump(Some(second), 9, false),
        inc(0),
        MI::Label(9),
        MI::Ret,
    ]);
    (before, after)
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn inverted_chain_is_proven() {
    let (b, a) = chain(Cc::Ge, Cc::Eq);
    let v = check(&b, &a, 2);
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn wrong_sense_is_a_counterexample() {
    let (b, a) = chain(Cc::Ge, Cc::Ne);
    let v = check(&b, &a, 2);
    assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
}
