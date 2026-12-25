// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The memory accesses of a multifunction instruction: the one over DM is complete before the
//! one over PM (PGR 7-20), whichever was first in the program. `DM(I4, M6) = R8,
//! R12 = PM(I9, M14)` with I4 = I9 loads R8. The machine-IR check must reject a pairing that
//! turns the two around, and accept one that does not.

use sharc_cc::mir::{Addr, MFunc, Reg, MI};
use sharc_cc_tv::mir::{check, MirVerdict};

fn func(mut insts: Vec<MI>) -> MFunc {
    insts.push(MI::Ret);
    MFunc {
        name: "t".into(),
        insts,
        ..Default::default()
    }
}

/// A store through index register `i`, whose number says over which bus.
fn st(i: u8) -> MI {
    MI::St(Reg::R(2), i > 7, Addr::PostImm(Reg::I(i), 2))
}

/// A load through index register `i`.
fn ld(i: u8) -> MI {
    MI::Ld(Reg::R(3), i > 7, Addr::PostImm(Reg::I(i), 2))
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-100
/// Two accesses on one bus (before crate::bundle splits them) happen in the listed order.
#[test]
fn dm_is_complete_before_pm() {
    let same = |parts: &[MI; 2], turned: bool| {
        let mut apart = parts.to_vec();
        if turned {
            apart.reverse();
        }
        let together = func(vec![MI::Multi(parts.to_vec())]);
        matches!(check(&func(apart), &together, 4), MirVerdict::Proven)
    };
    for (parts, listed) in [
        ([st(4), ld(12)], true),
        ([ld(12), st(4)], false),
        ([ld(4), st(12)], true),
        ([st(12), ld(4)], false),
        ([st(12), ld(13)], true),
        ([ld(13), st(12)], true),
    ] {
        assert_eq!(same(&parts, false), listed, "{parts:?}");
        assert_eq!(same(&parts, true), !listed, "{parts:?}, turned");
    }
}

// TRLC-LINKS: REQ-TC-052
/// Different words may pack in either order.
#[test]
fn different_words_pack() {
    let at = |o| Addr::Off(Reg::I(4), o);
    let pair = vec![
        MI::St(Reg::R(8), false, at(0)),
        MI::Ld(Reg::R(12), false, at(5)),
    ];
    let together = func(vec![MI::Multi(pair.clone())]);
    assert!(matches!(
        check(&func(pair), &together, 4),
        MirVerdict::Proven
    ));
}

// TRLC-LINKS: REQ-TC-100, REQ-TC-221
/// The real pass keeps the meaning of such pairs.
#[test]
fn real_pack_is_validated() {
    for pair in [
        [st(4), ld(12)],
        [ld(12), st(4)],
        [ld(4), st(12)],
        [st(12), ld(4)],
    ] {
        let before = func(pair.to_vec());
        let mut after = before.clone();
        sharc_cc::peep::pack(&mut after);
        let v = check(&before, &after, 4);
        assert!(matches!(v, MirVerdict::Proven), "{pair:?}: {v:?}");
    }
}
