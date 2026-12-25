// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! Branch layout moves a loop's exit out of line, so one side reaches the end of a hardware
//! loop's round a control step later than the other. The check follows it (`Trips`): the
//! compiler's layout is PROVEN for every trip count, and seeded faults (another exit, a
//! swapped condition, a lost instruction) are refuted. The machine-IR simulator decides which
//! changes are faults.

use sharc_cc::driver::{parse_args, to_asm, to_sir, Opts};
use sharc_cc::hooks::{self, Event, PassObserver};
use sharc_cc::mir::{MFunc, MI};
use sharc_cc::mirsim::Sim;
use sharc_cc_tv::mir::{check, MirVerdict};
use sir::{interp::Val, Type};
use std::sync::{Arc, Mutex};

/// A loop that is left at its head, with hardware loops in it and one after it: the code after
/// it stands behind the test and is moved to the end.
const SRC: &str = "
int a[8], b[8];
int f(int n, int lim)
{
    int s = 0;
    while (s <= lim) {
        for (int k = 0; k < n; k++)
            s += a[k];
        for (int k = 0; k < n; k++)
            a[k] = a[k] + b[k] + 1;
    }
    for (int k = 0; k < n; k++)
        b[k] = a[k] ^ s;
    return s;
}
";

/// The layout step of the last compilation: the function before and after it.
#[derive(Default)]
struct Layout(Mutex<Option<(MFunc, MFunc)>>);

impl PassObserver for Layout {
    fn observe(&self, e: &Event) -> Result<(), String> {
        if let Event::Mir {
            stage: "branch_layout",
            before: Some(b),
            after,
        } = e
        {
            *self.0.lock().unwrap() = Some(((*b).clone(), (*after).clone()));
        }
        Ok(())
    }
}

/// Built for size, with the observer [`Layout`].
fn options() -> Opts {
    parse_args(&["-flayout", "-Os", "-S", "t.c"].map(String::from)).unwrap()
}

/// [`SRC`]'s function and what the compiler's layout pass makes of it.
fn laid_out() -> (MFunc, MFunc) {
    let seen = Arc::new(Layout::default());
    hooks::register_observer("layout", seen.clone());
    to_asm(SRC, "t.c", &options()).unwrap();
    let pair = seen.0.lock().unwrap().take();
    pair.expect("the layout stage ran")
}

/// `f` as the simulator takes it: each hardware loop ends with the instruction that its label
/// stands before, here a NOP.
fn runnable(f: &MFunc) -> MFunc {
    let mut g = f.clone();
    let end = |i: MI| match i {
        MI::LoopEnd(l) => vec![MI::Label(l), MI::Nop],
        i => vec![i],
    };
    g.insts = g.insts.into_iter().flat_map(end).collect();
    g
}

/// The result and both arrays for some trip counts and limits; none where `f` does not return.
fn results(f: &MFunc) -> Vec<Option<(u32, Vec<u32>)>> {
    let module = to_sir(SRC, "t.c", &options()).unwrap();
    let f = runnable(f);
    let one = |n: i32, lim: i32| {
        let mut s = Sim::new(&module, std::slice::from_ref(&f));
        s.fuel = 20_000;
        for (name, scale) in [("_a", 3), ("_b", 1)] {
            let at = s.addr_of(name).unwrap();
            (0..8).for_each(|k| s.dm.write(at + k, k * scale + 1));
        }
        let args = [Val::i32(n), Val::i32(lim)];
        let (r0, _) = s.call("_f", &args, &[Type::I32, Type::I32]).ok()?;
        let both = ["_a", "_b"].map(|g| s.read_global(g, 8).unwrap());
        Some((r0, both.concat()))
    };
    let limits = [-1, 5, 400];
    (1..=8)
        .flat_map(|n| limits.map(|lim| one(n, lim)))
        .collect()
}

/// `f` with the instruction at `at` replaced.
fn with(f: &MFunc, at: usize, new: Option<MI>) -> MFunc {
    let mut g = f.clone();
    g.insts.splice(at..=at, new);
    g
}

/// The faults seeded in `f`, one at a time: each jump to every other label and with its
/// condition swapped, and each instruction but labels and loop ends lost.
fn seeded(f: &MFunc) -> Vec<(String, MFunc)> {
    let labels = f.insts.iter().filter_map(|i| match i {
        MI::Label(l) => Some(*l),
        _ => None,
    });
    let labels: Vec<u32> = labels.collect();
    let all = f.insts.iter().enumerate().flat_map(|(k, i)| {
        let faults = faults_of(i, &labels).into_iter();
        faults.map(move |(what, new)| (format!("{k}: {i:?} {what}"), with(f, k, new)))
    });
    all.collect()
}

/// The faults of instruction `i`: what happened to it, and what stands in its place.
fn faults_of(i: &MI, labels: &[u32]) -> Vec<(String, Option<MI>)> {
    let mut all = Vec::new();
    if let MI::Jump(cc, to, db) = i {
        let others = labels.iter().filter(|l| *l != to);
        all.extend(others.map(|l| (format!("to {l}"), Some(MI::Jump(*cc, *l, *db)))));
        let swapped = cc.map(|c| MI::Jump(Some(c.invert()), *to, *db));
        all.extend(swapped.map(|jump| ("swapped".into(), Some(jump))));
    }
    if !matches!(i, MI::Label(_) | MI::LoopEnd(_) | MI::Do(..) | MI::Loc(..)) {
        all.push(("lost".into(), None));
    }
    all
}

// TRLC-LINKS: REQ-TC-100
/// The layout is proven, and no seeded fault is. One that gives a wrong result is refuted; one
/// that keeps the function from returning may reach the check's limit instead.
#[test]
fn moved_loop_exits_are_followed_and_faults_refuted() {
    let (before, after) = laid_out();
    assert_ne!(before.insts, after.insts, "{}", before.listing());
    let want = results(&before);
    assert!(want.iter().all(Option::is_some), "{}", before.listing());
    assert_eq!(want, results(&after), "{}", after.listing());
    let v = check(&before, &after, 4);
    assert!(
        matches!(v, MirVerdict::Proven),
        "{v:?}\n{}\n----\n{}",
        before.listing(),
        after.listing()
    );
    let (mut refuted, mut open) = (0, Vec::new());
    for (what, bad) in seeded(&after) {
        let got = results(&bad);
        if got == want {
            continue;
        }
        let v = check(&before, &bad, 4);
        if matches!(v, MirVerdict::Counterexample(_)) {
            refuted += 1;
            continue;
        }
        assert!(got.contains(&None), "{what}: {v:?}");
        assert!(matches!(v, MirVerdict::Unknown(_)), "{what}: {v:?}");
        open.push(what);
    }
    assert!(
        refuted > 25 && open.len() <= 3,
        "{refuted} refuted, open: {open:#?}"
    );
}
