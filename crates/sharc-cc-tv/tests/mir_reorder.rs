// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! The machine-IR check lets independent instructions trade places and rejects swaps of
//! dependent ones: the `fill_delay_slots` output of a real function, modified by hand.

use sharc_cc::hooks::{self, Event, PassObserver};
use sharc_cc::mir::{MFunc, MI};
use sharc_cc_tv::mir::{check, MirVerdict};
use std::sync::{Arc, Mutex};

const SRC: &str = r#"
int tab[8];
int f(int *p, int n)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        s += p[k] * 3;
        tab[k & 7] = s;
    }
    return s;
}
"#;

struct Grab(Mutex<Option<MFunc>>);
impl PassObserver for Grab {
    fn observe(&self, e: &Event) -> Result<(), String> {
        if let Event::Mir {
            stage: "fill_delay_slots",
            after,
            ..
        } = e
        {
            if after.name == "_f" {
                *self.0.lock().unwrap() = Some((*after).clone());
            }
        }
        Ok(())
    }
}

fn data(m: &MI) -> bool {
    match m {
        MI::Comp(None, _) | MI::Mov(None, ..) | MI::Li(..) | MI::Ld(..) | MI::St(..) => true,
        MI::Multi(v) => v.iter().all(data),
        _ => false,
    }
}

fn touches(m: &MI, f: &dyn Fn(&MI) -> bool) -> bool {
    match m {
        MI::Multi(v) => v.iter().any(f),
        m => f(m),
    }
}

/// The `fill_delay_slots` output of `_f`.
fn grabbed() -> MFunc {
    let g = Arc::new(Grab(Mutex::new(None)));
    hooks::register_observer("grab-mir", g.clone());
    let args: Vec<String> = ["-fgrab-mir", "-O2", "-S", "t.c"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let o = sharc_cc::driver::parse_args(&args).unwrap();
    sharc_cc::driver::to_asm(SRC, "t.c", &o).unwrap();
    let f = g.0.lock().unwrap().clone();
    f.expect("fill_delay_slots event for _f")
}

/// Whether two adjacent data instructions depend on each other (registers, or both write
/// the status flags); `None` when the swap is not asserted: not both data, or two memory
/// accesses (dependent or not by address).
fn dependence(a: &MI, b: &MI) -> Option<bool> {
    if !data(a) || !data(b) {
        return None;
    }
    let comp = |m: &MI| matches!(m, MI::Comp(..));
    let mem = |m: &MI| matches!(m, MI::Ld(..) | MI::St(..));
    let dep = clash(a, b) || both((a, b), &comp);
    (dep || !both((a, b), &mem)).then_some(dep)
}

/// Whether two instructions share a register one of them writes.
fn clash(a: &MI, b: &MI) -> bool {
    let (da, ua) = a.defs_uses();
    let (db, ub) = b.defs_uses();
    da.iter().any(|r| ub.contains(r) || db.contains(r)) || db.iter().any(|r| ua.contains(r))
}

/// Whether both instructions (or a part of each) satisfy `f`.
fn both((a, b): (&MI, &MI), f: &dyn Fn(&MI) -> bool) -> bool {
    touches(a, f) && touches(b, f)
}

/// A swap of dependent instructions is a counterexample, one of independent ones proven.
fn assert_swap(v: &MirVerdict, dependent: bool, (a, b): (&MI, &MI)) {
    if dependent {
        assert!(
            matches!(v, MirVerdict::Counterexample(_)),
            "swap of dependent `{}` / `{}` accepted",
            a.asm("_f"),
            b.asm("_f")
        );
    } else {
        assert!(
            matches!(v, MirVerdict::Proven),
            "swap of independent `{}` / `{}`: {:?}",
            a.asm("_f"),
            b.asm("_f"),
            v
        );
    }
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn independent_swaps_pass_dependent_swaps_fail() {
    let f = grabbed();
    assert!(matches!(check(&f, &f, 4), MirVerdict::Proven));
    let (mut indep, mut dep) = (0, 0);
    for i in 0..f.insts.len() - 1 {
        let (a, b) = (&f.insts[i], &f.insts[i + 1]);
        let Some(d) = dependence(a, b) else { continue };
        let mut g = f.clone();
        g.insts.swap(i, i + 1);
        assert_swap(&check(&f, &g, 4), d, (a, b));
        if d {
            dep += 1;
        } else {
            indep += 1;
        }
    }
    assert!(
        dep > 0 && indep > 0,
        "dependent {}, independent {}",
        dep,
        indep
    );
}

// TRLC-LINKS: REQ-TC-100
/// A register swap `Rx <-> Sy` (PGR 9-22) is an ordinary data instruction for the check: it
/// may trade places with an independent computation, not with one that reads its registers.
#[test]
fn register_swap_is_ordered_by_its_registers() {
    use sharc_cc::mir::{Addr, Comp, Op2, Reg};
    let add =
        |d: u8, a: u8, b: u8| MI::Comp(None, Comp::Op2(Op2::Add, Reg::R(d), Reg::R(a), Reg::R(b)));
    let func = |body: Vec<MI>| {
        let mut f = MFunc {
            name: "_s".into(),
            ..Default::default()
        };
        f.insts = body;
        f.insts.extend([
            MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            MI::Nop,
            MI::Rframe,
        ]);
        f
    };
    let swap = MI::Swap(Reg::R(3), Reg::R(4));
    let base = func(vec![add(0, 1, 2), swap.clone(), add(5, 3, 0)]);
    let indep = func(vec![swap.clone(), add(0, 1, 2), add(5, 3, 0)]);
    let dep = func(vec![add(0, 1, 2), add(5, 3, 0), swap]);
    assert!(matches!(check(&base, &indep, 4), MirVerdict::Proven));
    assert!(matches!(
        check(&base, &dep, 4),
        MirVerdict::Counterexample(_)
    ));
}

/// Circular buffers (ADR-TC-CIRCBUF): a post-modify through I1 and an enhanced
/// `I2 = MODIFY(I1, k)` wrap on B1 and L1 (PGR 6-22, 6-12), so neither may move across the
/// write that clears L1; an access through an unrelated I3 may. A B write loads its I
/// register too (PGR 6-23).
// TRLC-LINKS: REQ-TC-052
#[test]
fn circular_accesses_stay_inside_their_buffer() {
    use sharc_cc::mir::{Addr, Imm, Reg, Sys};
    let func = |body: Vec<MI>| {
        // An interrupt handler: its L registers may be non-zero at entry (a function has
        // them 0 by docs/abi.md, so there the MODIFY of I1 is linear and may move).
        let mut f = MFunc {
            name: "_c".into(),
            interrupt: true,
            ..Default::default()
        };
        f.insts = body;
        f.insts.extend([
            MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
            MI::JumpInd(Reg::M(14), Reg::I(12), true),
            MI::Nop,
            MI::Rframe,
        ]);
        f
    };
    let clr = MI::Li(Reg::Sys(Sys::L(1)), Imm::Num(0));
    let post = MI::Ld(Reg::R(0), false, Addr::PostImm(Reg::I(1), 1));
    let tap = MI::Modify(Reg::I(2), Reg::I(1), -3);
    let other = MI::Ld(Reg::R(4), false, Addr::PostImm(Reg::I(3), 1));
    let set_b = MI::Mov(None, Reg::Sys(Sys::B(1)), Reg::R(5));
    let read_i = MI::Mov(None, Reg::R(6), Reg::I(1));
    let swapped = |a: &MI, b: &MI| {
        let before = func(vec![a.clone(), b.clone()]);
        let after = func(vec![b.clone(), a.clone()]);
        check(&before, &after, 4)
    };
    for (a, b) in [(&post, &clr), (&tap, &clr), (&set_b, &read_i)] {
        assert_swap(&swapped(a, b), true, (a, b));
    }
    assert_swap(&swapped(&other, &clr), false, (&other, &clr));
}
