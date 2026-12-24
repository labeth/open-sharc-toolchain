// ENGMODEL-OWNER-UNIT: FU-TC-SIR-TV
//! A comparison of the same two values has one answer on a path, also when one of them is a
//! constant that the program loads again for each question. The branches are those of the
//! runtime's `__sharc_fdiv_special`, which asks several times whether a biased exponent is
//! 255: the check once refuted their correct layout on a path where the exponent was both
//! 255 and not 255. Seeded faults in the same layout stay refuted; the machine-IR simulator
//! decides which changes are faults.

use sharc_cc::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use sharc_cc::mirsim::Sim;
use sharc_cc_tv::mir::{check, MirVerdict};
use sir::{interp::Val, Type};

const NAN: u32 = 0xFFFF_FFFF;
const INFINITY: u32 = 0x7F80_0000;

fn li(r: u8, value: u32) -> MI {
    MI::Li(Reg::R(r), Imm::Num(value))
}

fn compare(a: u8, b: u8) -> MI {
    MI::Comp(None, Comp::Comp(Reg::R(a), Reg::R(b)))
}

fn pass(d: u8, s: u8) -> MI {
    MI::Comp(None, Comp::Op1(Op1::Pass, Reg::R(d), Reg::R(s)))
}

fn op(o: Op2, d: u8, s: u8) -> MI {
    MI::Comp(None, Comp::Op2(o, Reg::R(d), Reg::R(d), Reg::R(s)))
}

fn field(d: u8, s: u8, position: i8) -> MI {
    MI::Comp(
        None,
        Comp::Op1(Op1::LshiftI(position), Reg::R(d), Reg::R(s)),
    )
}

fn jump(cc: Cc, label: u32) -> MI {
    MI::Jump(Some(cc), label, false)
}

fn go(label: u32) -> MI {
    MI::Jump(None, label, false)
}

/// Sign in R0, exponents in R1 and R2, fractions in R4 and R8, of the operands R4 and R8.
fn unpack() -> Vec<MI> {
    vec![
        MI::Mov(None, Reg::R(0), Reg::R(4)),
        op(Op2::Xor, 0, 8),
        li(1, 0x8000_0000),
        op(Op2::And, 0, 1),
        li(12, 0xFF),
        field(1, 4, -23),
        op(Op2::And, 1, 12),
        field(2, 8, -23),
        op(Op2::And, 2, 12),
        li(12, 0x7F_FFFF),
        op(Op2::And, 4, 12),
        op(Op2::And, 8, 12),
    ]
}

/// The function as instruction selection leaves it: `IF cc JUMP next; JUMP other` pairs.
fn special() -> MFunc {
    let mut insts = unpack();
    // a is a NaN
    insts.extend([li(12, 0xFF), compare(1, 12), jump(Cc::Eq, 9), go(8)]);
    insts.extend([MI::Label(9), li(12, 0), compare(4, 12), jump(Cc::Ne, 3)]);
    // b is a NaN
    insts.extend([MI::Label(8), li(4, 0xFF), compare(2, 4)]);
    insts.extend([jump(Cc::Eq, 10), go(7)]);
    insts.extend([MI::Label(10), li(4, 0), compare(8, 4), jump(Cc::Ne, 3)]);
    // both infinite
    insts.extend([MI::Label(7), li(4, 0xFF), compare(1, 4)]);
    insts.extend([jump(Cc::Eq, 11), go(6)]);
    insts.extend([MI::Label(11), compare(2, 4), jump(Cc::Eq, 3)]);
    // both zero
    insts.extend([MI::Label(6), pass(4, 1), jump(Cc::Eq, 12), go(4)]);
    insts.extend([MI::Label(12), pass(4, 2), jump(Cc::Eq, 3)]);
    // a infinite or b zero, else a zero or b infinite
    insts.extend([MI::Label(4), li(4, 0xFF), compare(1, 4), jump(Cc::Eq, 13)]);
    insts.extend([pass(1, 2), jump(Cc::Eq, 13), go(15)]);
    insts.extend([MI::Label(13), li(1, INFINITY), op(Op2::Or, 0, 1)]);
    insts.extend([MI::Label(15), go(5)]);
    insts.extend([MI::Label(3), li(0, NAN), MI::Label(5), MI::Ret]);
    MFunc {
        name: "_special".into(),
        insts,
        next_label: 100,
        ..Default::default()
    }
}

/// `f` with the calling convention's return sequence (docs/abi.md) for the simulator.
fn runnable(f: &MFunc) -> MFunc {
    let mut g = f.clone();
    assert_eq!(g.insts.pop(), Some(MI::Ret));
    g.insts.extend([
        MI::Ld(Reg::I(12), false, Addr::Off(Reg::I(6), -1)),
        MI::JumpInd(Reg::M(14), Reg::I(12), true),
        MI::Nop,
        MI::Nop,
    ]);
    g
}

/// The results for every pair of operand classes: both signs, a biased exponent of 0, 255 or
/// between, a fraction of zero or not; none where the function does not return.
fn results(f: &MFunc) -> Vec<Option<u32>> {
    let exponents = [0u32, 127, 255];
    let magnitudes = exponents.iter().flat_map(|e| [e << 23, (e << 23) | 1]);
    let xs: Vec<u32> = magnitudes.flat_map(|x| [x, x | (1 << 31)]).collect();
    let module = sir::Module::default();
    let f = runnable(f);
    let one = |a: u32, b: u32| {
        let mut s = Sim::new(&module, std::slice::from_ref(&f));
        s.fuel = 1000;
        let got = s.call("_special", &[Val::W(a), Val::W(b)], &[Type::I32, Type::I32]);
        got.ok().map(|(r0, _)| r0)
    };
    xs.iter()
        .flat_map(|a| xs.iter().map(move |b| (*a, *b)))
        .map(|(a, b)| one(a, b))
        .collect()
}

/// The function and what the compiler's own layout pass makes of it.
fn laid_out() -> (MFunc, MFunc) {
    let before = special();
    let mut after = before.clone();
    sharc_cc::branch::layout(&mut after);
    assert!(after.insts.len() < before.insts.len());
    (before, after)
}

/// `f` with the instruction at `at` replaced.
fn with(f: &MFunc, at: usize, new: Vec<MI>) -> MFunc {
    let mut g = f.clone();
    g.insts.splice(at..=at, new);
    g
}

/// Jump `i` to every other label, swapped, and after a comparison that overwrites its flags.
fn jump_faults(i: &MI, labels: &[u32]) -> Vec<(String, Vec<MI>)> {
    let MI::Jump(cc, to, db) = i else {
        return Vec::new();
    };
    let elsewhere = labels.iter().filter(|l| *l != to);
    let mut all: Vec<_> = elsewhere
        .map(|l| (format!("to {l}"), vec![MI::Jump(*cc, *l, *db)]))
        .collect();
    if let Some(c) = cc {
        let swapped = MI::Jump(Some(c.invert()), *to, *db);
        all.push(("swapped".into(), vec![swapped]));
        all.push(("flags lost".into(), vec![compare(0, 0), i.clone()]));
    }
    all
}

/// The faults seeded in `f`, one at a time: those of each jump, and each constant changed.
fn seeded(f: &MFunc) -> Vec<(String, MFunc)> {
    let label = |i: &MI| match i {
        MI::Label(l) => Some(*l),
        _ => None,
    };
    let labels: Vec<u32> = f.insts.iter().filter_map(label).collect();
    let faults = |i: &MI| match i {
        MI::Li(Reg::R(r), Imm::Num(v)) => vec![("changed".into(), vec![li(*r, v ^ 1)])],
        _ => jump_faults(i, &labels),
    };
    let numbered = f.insts.iter().enumerate();
    numbered
        .flat_map(|(k, i)| faults(i).into_iter().map(move |x| (k, i, x)))
        .map(|(k, i, (what, new))| (format!("{k}: {i:?} {what}"), with(f, k, new)))
        .collect()
}

// TRLC-LINKS: REQ-TC-100
#[test]
fn a_question_asked_again_has_the_same_answer() {
    let (before, after) = laid_out();
    let want = results(&before);
    assert!(want.iter().all(Option::is_some));
    assert_eq!(want, results(&after));
    let v = check(&before, &after, 4);
    assert!(matches!(v, MirVerdict::Proven), "{:?}", v);
}

/// Changes after which the function never returns for some operands and gives the right
/// result for all others: no state at a return shows them.
const ENDLESS: [&str; 3] = [
    "24: Jump(Some(Ne), 3, false) to 8",
    "30: Jump(Some(Eq), 3, false) to 7",
    "35: Jump(Some(Eq), 3, false) to 6",
];

/// The one fault the check leaves open: its endless loop makes a new value in every round
/// (`R0 = R0 OR R1`), so no state comes back.
const OPEN: &str = "45: Jump(None, 5, false) to 13";

// TRLC-LINKS: REQ-TC-100
/// Every seeded change that gives another result, or none, for some operands is refuted,
/// except [`OPEN`], which is not proven either.
#[test]
fn seeded_faults_in_the_same_branches_are_refuted() {
    let (before, after) = laid_out();
    let want = results(&before);
    let mut refuted = Vec::new();
    for (what, bad) in seeded(&after) {
        if results(&bad) == want {
            continue;
        }
        match check(&before, &bad, 4) {
            MirVerdict::Counterexample(_) => refuted.push(what),
            MirVerdict::Unknown(_) if what == OPEN => {}
            v => panic!("{what}: {v:?}"),
        }
    }
    assert_eq!(refuted.len(), 95, "{refuted:#?}");
    for name in ENDLESS {
        assert!(refuted.iter().any(|r| r == name), "{name} was not seeded");
    }
}

// TRLC-LINKS: REQ-TC-100
/// The circle that the check has to see by itself: no state at a return differs, because
/// the changed function never returns. The other way round it is a difference as well.
#[test]
fn a_function_that_no_longer_returns_is_refuted() {
    let returns = MFunc {
        name: "_f".into(),
        insts: vec![li(0, 1), MI::Label(1), compare(0, 0), MI::Ret],
        next_label: 100,
        ..Default::default()
    };
    let mut circles = returns.clone();
    circles.insts.insert(3, go(1));
    for (b, a) in [(&returns, &circles), (&circles, &returns)] {
        let v = check(b, a, 4);
        assert!(matches!(v, MirVerdict::Counterexample(_)), "{:?}", v);
    }
    let same = check(&circles, &circles, 4);
    assert!(matches!(same, MirVerdict::Proven), "{:?}", same);
}
