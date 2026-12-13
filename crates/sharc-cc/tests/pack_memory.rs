// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `peep::pack` never puts a store and a later access to a possibly equal word into one
//! multifunction instruction: its parts read before they write, so the load would see the
//! old value. an application's -fegraph chorus miscompile (`_chorus_proc`, toolchain
//! 7e1ad29): `l[i] = dry * x[i]; r[i] = l[i];` with the two `l` pointers in I4 (DM bus) and
//! I9 (PM bus) became `DM(I4, M6) = R8, R12 = PM(I9, M14)`.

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
#[test]
fn store_then_load_through_other_registers_stays_apart() {
    let st = MI::St(Reg::R(8), false, Addr::Post(Reg::I(4), Reg::M(6)));
    let ld = MI::Ld(Reg::R(12), true, Addr::Post(Reg::I(9), Reg::M(14)));
    let out = packed(vec![st.clone(), ld.clone()]);
    assert_eq!(
        out,
        vec![st, ld],
        "a store and a load that may meet were packed"
    );
}

#[test]
fn load_then_store_and_distinct_words_still_pack() {
    // Reads come first in a multifunction instruction: load then store keeps its meaning.
    let ld = MI::Ld(Reg::R(12), true, Addr::Post(Reg::I(9), Reg::M(14)));
    let st = MI::St(Reg::R(8), false, Addr::Post(Reg::I(4), Reg::M(6)));
    let out = packed(vec![ld, st]);
    assert_eq!(out.len(), 1, "{:?}", out);
    assert!(matches!(out[0], MI::Multi(_)));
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
