// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC-REGALLOC
//! Spill to home (`sharc_cc::spillhome`): spill slots moved onto the struct word a carried
//! value lives in. A hand-written allocation is rewritten and accepted by the allocation
//! checker (`racheck`), which refuses it with a home spill store left out; a word another
//! pointer may store to keeps its slot. A Faust-like C loop with more carried state than
//! registers (versioned on its streams, so its homes come from the loop's `private` words)
//! gives the interpreter's results in the simulator with and without the pass, faster with
//! it, with the checker on.

mod simrun;

use sharc_cc::mir::{Addr, Cc, Class, Comp, MFunc, Op2, Reg, MI};
use sharc_cc::spillhome::{apply, Final};
use std::collections::{BTreeMap, BTreeSet};

/// `x = s->w[3]; loop { x = x + x; [*q = x] }; s->w[3] = x`, allocated with `x` spilled to
/// slot 0 (`%v2..%v5` its pieces); with `escape`, the loop also stores through `q` (%v7)
/// and `s` is no `noalias` parameter.
// TRLC-LINKS: REQ-TC-514
fn spilled(escape: bool) -> (MFunc, MFunc, Vec<Option<usize>>) {
    let (orig, fin) = codes(escape);
    let mut mf = MFunc {
        name: "_f".into(),
        insts: orig,
        slots: vec![1],
        vclass: vec![
            Class::I1,
            Class::R,
            Class::R,
            Class::R,
            Class::R,
            Class::R,
            Class::R,
            Class::I1,
        ],
        ..Default::default()
    };
    if !escape {
        mf.noalias.insert(Reg::V(0), 8);
    }
    let original = mf.clone();
    let origin = fin.iter().map(|x| x.1).collect();
    mf.insts = fin.into_iter().map(|x| x.0).collect();
    (original, mf, origin)
}

/// The original code of [`spilled`] and the final code with its alignment.
// TRLC-LINKS: REQ-TC-514
fn codes(escape: bool) -> (Vec<MI>, Vec<(MI, Option<usize>)>) {
    use Reg::V;
    let add = |d, a| MI::Comp(None, Comp::Op2(Op2::Add, V(d), V(a), V(a)));
    let (w, slot) = (|| Addr::Off(V(0), 3), || Addr::Slot(0, 0));
    let mut orig = vec![
        MI::Mov(None, V(0), Reg::R(4)),
        MI::Mov(None, V(7), Reg::R(8)),
        MI::Ld(V(1), false, w()),
        MI::Label(1),
        add(1, 1),
        MI::Jump(Some(Cc::Lt), 1, false),
        MI::St(V(1), false, w()),
        MI::Ret,
    ];
    let ins = |m: MI| (m, None);
    let mut fin: Vec<(MI, Option<usize>)> = orig
        .iter()
        .cloned()
        .enumerate()
        .map(|(k, m)| (m, Some(k)))
        .collect();
    fin[2].0 = MI::Ld(V(2), false, w());
    fin[4].0 = add(4, 3);
    fin[6].0 = MI::St(V(5), false, w());
    fin.insert(6, ins(MI::Ld(V(5), false, slot())));
    fin.insert(5, ins(MI::St(V(4), false, slot())));
    fin.insert(4, ins(MI::Ld(V(3), false, slot())));
    fin.insert(3, ins(MI::St(V(2), false, slot())));
    if escape {
        let store_q = MI::St(V(7), false, Addr::Off(V(7), 0));
        orig.insert(5, store_q.clone());
        fin.insert(8, (store_q, Some(5)));
        for (_, o) in fin.iter_mut().skip(9) {
            *o = o.map(|k| k + 1);
        }
    }
    (orig, fin)
}

// TRLC-LINKS: REQ-TC-514
fn assignment() -> BTreeMap<u32, Reg> {
    let mut a: BTreeMap<u32, Reg> = (1..7).map(|v| (v, Reg::R(v as u8))).collect();
    a.insert(0, Reg::I(4));
    a.insert(7, Reg::I(5));
    a
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-516
fn check(orig: &MFunc, mf: &MFunc, origin: &[Option<usize>]) -> Result<(), String> {
    sharc_cc::regalloc::check_assignment(&sharc_cc::racheck::Allocation {
        orig: &orig.insts,
        orig_wide: &BTreeSet::new(),
        mf,
        origin,
        assign: &assignment(),
    })
}

// TRLC-LINKS: REQ-TC-514
fn rewrite(escape: bool) -> (MFunc, MFunc, Vec<Option<usize>>) {
    let (orig, mut mf, mut origin) = spilled(escape);
    check(&orig, &mf, &origin).expect("the slot allocation is valid");
    let assign = assignment();
    apply(Final {
        mf: &mut mf,
        origin: &mut origin,
        orig: &orig.insts,
        assign: &assign,
    });
    (orig, mf, origin)
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-516
#[test]
fn slot_moves_onto_its_home_and_the_checker_accepts_it() {
    let (orig, mf, origin) = rewrite(false);
    let slots = mf
        .insts
        .iter()
        .filter(|m| format!("{:?}", m).contains("Slot"))
        .count();
    assert_eq!(slots, 0, "{:#?}", mf.insts);
    // Left: the load before the loop, the loop's reload and spill store, the return.
    let w = Addr::Off(Reg::V(0), 3);
    let at_home = |m: &MI| matches!(m, MI::Ld(_, _, a) | MI::St(_, _, a) if *a == w);
    assert_eq!(
        mf.insts.iter().filter(|m| at_home(m)).count(),
        3,
        "{:#?}",
        mf.insts
    );
    assert_eq!(mf.spill_homes.len(), 1);
    assert_eq!(mf.exclusive.len(), 1);
    check(&orig, &mf, &origin).expect("checker accepts the home");
}

// TRLC-LINKS: REQ-TC-516
#[test]
fn checker_refuses_a_lost_home_store() {
    let (orig, mut mf, mut origin) = rewrite(false);
    let k = mf
        .insts
        .iter()
        .zip(&origin)
        .position(|(m, o)| o.is_none() && matches!(m, MI::St(..)))
        .expect("the loop's spill store");
    mf.insts.remove(k);
    origin.remove(k);
    assert!(check(&orig, &mf, &origin).is_err());
}

// TRLC-LINKS: REQ-TC-514
#[test]
fn a_word_another_pointer_may_store_keeps_its_slot() {
    let (orig, mf, origin) = rewrite(true);
    assert!(mf.spill_homes.is_empty());
    let slots = mf
        .insts
        .iter()
        .filter(|m| format!("{:?}", m).contains("Slot"))
        .count();
    assert_eq!(slots, 4);
    check(&orig, &mf, &origin).unwrap();
}

/// A Faust-like loop: 40 carried state words (more than the registers), read from `in`,
/// written to `out`.
// TRLC-LINKS: REQ-TC-514, REQ-TC-515
fn carried_src() -> String {
    let mut body = String::new();
    for k in 0..40 {
        body += &format!("        t = s->x[{k}] * 0.5f + y; s->x[{k}] = t; y = y + t * 0.25f;\n");
    }
    format!(
        r#"
typedef struct {{ float x[40]; }} st_t;
st_t st;
float in[32], out[32];
void compute(st_t *s, int n, float *i0, float *o0) {{
    for (int i = 0; i < n; i++) {{
        float y = i0[i], t;
{body}        o0[i] = y;
    }}
}}
int main(void) {{
    for (int k = 0; k < 40; k++) st.x[k] = (float)k * 0.01f;
    for (int i = 0; i < 32; i++) in[i] = (float)(i % 7) * 0.125f;
    compute(&st, 32, in, out);
    compute(&st, 32, in, out);
    return 9;
}}
"#
    )
}

/// The output and state words in the simulator, and the cycles.
// TRLC-LINKS: REQ-TC-514
fn run_carried(home: bool) -> (Vec<u32>, u64) {
    sharc_cc::hooks::inject::set("no_spill_home", !home);
    sharc_cc::hooks::inject::set("check_ra", true);
    let src = carried_src();
    let (code, cycles, mut s, exe) = simrun::run_c_program(&[("sh.c", &src)]).unwrap();
    sharc_cc::hooks::inject::set("no_spill_home", false);
    sharc_cc::hooks::inject::set("check_ra", false);
    assert_eq!(code, 9);
    let sym = |n: &str| exe.symbols.iter().find(|x| x.name == n).unwrap().value;
    let mut words = Vec::new();
    for (n, len) in [("_out", 32), ("_st", 40)] {
        for k in 0..len {
            words.push(simrun::read_dm32(&mut s, sym(n) + k).unwrap());
        }
    }
    (words, cycles)
}

// TRLC-LINKS: REQ-TC-514, REQ-TC-515
#[test]
fn carried_state_spills_to_its_home_with_the_same_results() {
    let src = carried_src();
    let tu = cfront::parse(&src, "sh.c", &cfront::Options::default()).unwrap();
    let m = cfront::lower::lower_opts(&tu, false, false).unwrap();
    let mut it = sir::Interp::new(&m);
    sharc_cc::legalize::host_helpers(&mut it);
    it.fuel = 10_000_000;
    it.call("_main", &[]).unwrap();
    let mut want = it.read_global("_out", 32).unwrap();
    want.extend(it.read_global("_st", 40).unwrap());
    let (with, fast) = run_carried(true);
    let (without, slow) = run_carried(false);
    assert_eq!(with, want, "with spill to home");
    assert_eq!(without, want, "without");
    assert!(
        fast < slow,
        "spill to home: {} cycles, without: {}",
        fast,
        slow
    );
    // The copy of the loop keeps the state words to itself.
    let o = sharc_cc::driver::Opts::default();
    let m = sharc_cc::c_to_sir(&src, "sh.c", &o).unwrap();
    let f = m.func("_compute").unwrap();
    assert!(f.blocks.iter().any(|b| !b.private.is_empty()), "{}", f);
}

// TRLC-LINKS: REQ-TC-653
fn push_versioned_loop(out: &mut Vec<MI>, (lbl, v): (u32, u32)) {
    use Reg::V;
    let w = Addr::Off(V(0), 3);
    out.extend([
        MI::Ld(V(v), false, w.clone()),
        MI::Label(lbl),
        MI::Comp(None, Comp::Op2(Op2::Add, V(v), V(v), V(v))),
        MI::St(V(7), false, Addr::Off(V(7), 0)),
        MI::Jump(Some(Cc::Lt), lbl, false),
        MI::St(V(v), false, w),
        MI::Ret,
    ]);
}

// TRLC-LINKS: REQ-TC-653
fn push_spilled_loop(
    out: &mut Vec<(MI, Option<usize>)>,
    orig: &[MI],
    (base, slot, v): (usize, u32, u32),
) {
    use Reg::V;
    let w = || Addr::Off(V(0), 3);
    let s = || Addr::Slot(slot, 0);
    out.extend([
        (MI::Ld(V(v), false, w()), Some(base)),
        (MI::St(V(v), false, s()), None),
        (orig[base + 1].clone(), Some(base + 1)),
        (MI::Ld(V(v + 1), false, s()), None),
        (
            MI::Comp(None, Comp::Op2(Op2::Add, V(v + 2), V(v + 1), V(v + 1))),
            Some(base + 2),
        ),
        (MI::St(V(v + 2), false, s()), None),
        (orig[base + 3].clone(), Some(base + 3)),
        (orig[base + 4].clone(), Some(base + 4)),
        (MI::Ld(V(v + 3), false, s()), None),
        (MI::St(V(v + 3), false, w()), Some(base + 5)),
        (orig[base + 6].clone(), Some(base + 6)),
    ]);
}

/// Builds a versioned-loop function with a fast `private` loop (using slot 0) and a slow
/// aliased fallback loop (using slot 1) that both spill `s->w[3]`.
// TRLC-LINKS: REQ-TC-653
fn versioned_spilled() -> (MFunc, MFunc, Vec<Option<usize>>, BTreeMap<u32, Reg>) {
    use sharc_cc::mir::PrivateWord;
    use Reg::V;
    let mut orig = vec![
        MI::Mov(None, V(0), Reg::R(4)),
        MI::Mov(None, V(7), Reg::R(8)),
        MI::Jump(Some(Cc::Eq), 2, false),
    ];
    push_versioned_loop(&mut orig, (1, 1));
    orig.push(MI::Label(2));
    push_versioned_loop(&mut orig, (3, 8));
    let mut fin = vec![
        (orig[0].clone(), Some(0)),
        (orig[1].clone(), Some(1)),
        (orig[2].clone(), Some(2)),
    ];
    push_spilled_loop(&mut fin, &orig, (3, 0, 2));
    fin.push((orig[10].clone(), Some(10)));
    push_spilled_loop(&mut fin, &orig, (11, 1, 9));
    let mut vclass = vec![Class::R; 13];
    vclass[0] = Class::I1;
    vclass[7] = Class::I1;
    let mut mf = MFunc {
        name: "_ver".into(),
        insts: orig,
        slots: vec![1, 1],
        vclass,
        private: vec![PrivateWord {
            label: 1,
            root: V(0),
            off: 3,
            loads: true,
        }],
        ..Default::default()
    };
    let original = mf.clone();
    let origin = fin.iter().map(|x| x.1).collect();
    mf.insts = fin.into_iter().map(|x| x.0).collect();
    let mut assign = assignment();
    for v in 8..13u32 {
        assign.insert(v, Reg::R((v - 7) as u8));
    }
    (original, mf, origin, assign)
}

// TRLC-LINKS: REQ-TC-653
#[test]
fn component_fallback_homes_fast_loop_slot_when_fallback_loop_aliases() {
    let (orig, mut mf, mut origin, assign) = versioned_spilled();
    apply(Final {
        mf: &mut mf,
        origin: &mut origin,
        orig: &orig.insts,
        assign: &assign,
    });
    let has_slot = |s: u32| {
        mf.insts
            .iter()
            .any(|m| matches!(m, MI::Ld(_, _, Addr::Slot(x, 0)) | MI::St(_, _, Addr::Slot(x, 0)) if *x == s))
    };
    assert!(!has_slot(0), "fast-loop slot 0 must move onto its home");
    assert!(has_slot(1), "aliased fallback slot 1 must stay on stack");
    sharc_cc::regalloc::check_assignment(&sharc_cc::racheck::Allocation {
        orig: &orig.insts,
        orig_wide: &BTreeSet::new(),
        mf: &mf,
        origin: &origin,
        assign: &assign,
    })
    .expect("racheck accepts per-component spill home");
}
