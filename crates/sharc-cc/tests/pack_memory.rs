// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `peep::pack` puts two accesses of memory, one of them a store, into one multifunction
//! instruction only if they cannot meet: the instruction completes its DM access before its PM
//! access (PGR 7-20), whichever was first in the program (docs/known-problems.md, 23).

use sharc_cc::mir::{Addr, Imm, MFunc, Reg, MI};

fn packed(insts: Vec<MI>) -> Vec<MI> {
    let mut mf = MFunc {
        name: "t".into(),
        insts,
        ..Default::default()
    };
    sharc_cc::peep::pack(&mut mf);
    mf.insts
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-221
/// Whichever comes first and over which bus; two loads always share an instruction.
#[test]
fn accesses_that_may_meet_stay_apart() {
    let (a, b) = (Reg::I(4), Reg::I(12));
    let to = |pm: bool| Addr::PostImm(if pm { b } else { a }, 1);
    let ld = |r, pm| MI::Ld(Reg::R(r), pm, to(pm));
    let st = |r, pm| MI::St(Reg::R(r), pm, to(pm));
    let at = |r, s: &str| MI::Li(r, Imm::Sym(s.into(), 0));
    let share = |known: &[MI], pair: &[MI; 2]| {
        let insts = packed([known, pair].concat());
        insts.len() == known.len() + 1
    };
    for pm in [false, true] {
        for pair in [
            [ld(0, pm), st(8, !pm)],
            [st(8, pm), ld(0, !pm)],
            [st(8, pm), st(2, !pm)],
        ] {
            assert!(!share(&[], &pair), "{pair:?}");
            assert!(!share(&[at(a, "x"), at(b, "x")], &pair), "{pair:?}");
            assert!(share(&[at(a, "x"), at(b, "y")], &pair), "{pair:?}");
        }
        assert!(share(&[], &[ld(0, pm), ld(1, !pm)]));
    }
}

/// Pointers into two different globals (set from their addresses, stepped by MODIFY) never
/// meet: the store and the load pack again (firmware delay.c `dly_w[i] = ...; ... dly_a[i]`).
/// Two pointers into one global do not.
#[test]
fn provenance_from_global_addresses() {
    let li = |r, s: &str| MI::Li(Reg::I(r), Imm::Sym(s.into(), 0));
    let st = MI::St(Reg::R(8), false, Addr::Post(Reg::I(4), Reg::M(6)));
    let ld = MI::Ld(Reg::R(12), true, Addr::Post(Reg::I(9), Reg::M(14)));
    let step = MI::Modify(Reg::I(9), Reg::I(9), 3);
    let distinct = packed(vec![
        li(4, "_dly_w"),
        li(9, "_dly_a"),
        step.clone(),
        st.clone(),
        ld.clone(),
    ]);
    assert!(
        distinct
            .iter()
            .any(|m| matches!(m, MI::Multi(v) if v.contains(&st) && v.contains(&ld))),
        "{:?}",
        distinct
    );
    let same = packed(vec![
        li(4, "_dly_w"),
        li(9, "_dly_w"),
        step,
        st.clone(),
        ld.clone(),
    ]);
    assert!(
        !same
            .iter()
            .any(|m| matches!(m, MI::Multi(v) if v.contains(&st) && v.contains(&ld))),
        "{:?}",
        same
    );
}
