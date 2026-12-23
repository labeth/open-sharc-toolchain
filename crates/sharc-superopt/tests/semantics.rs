//! The superoptimiser's semantics agree with mirsim's: `sem::exec` against mirsim on real
//! programs (registers with all 40 bits, the observable conditions), and the exact SMT
//! encoding against `sem::exec` on random states.

use repo_policy::needs::{have, SOLVERS};
use sharc_cc::mir::{Addr, Cc, Comp, Imm, Op1, Op2, Reg, Sys, MI};
use sharc_superopt::search::Rng;
use sharc_superopt::sem::{cond, exec, State};
use sharc_superopt::smt::{Mode, St};
use sir::interp::Val;
use sir::{Module, Sig, Term, Type};
use sir_smt::term::Ctx;

/// The instructions with an exact encoding, over R0..R3.
fn exact_insts() -> Vec<MI> {
    let r = Reg::R;
    let mut v = Vec::new();
    for (d, a, b) in [(0, 1, 2), (1, 1, 1), (2, 0, 3), (3, 3, 0)] {
        let (d, a, b) = (r(d), r(a), r(b));
        v.push(MI::Li(d, Imm::Num(0)));
        v.push(MI::Li(d, Imm::Num(0x8000_00FF)));
        v.push(MI::Mov(None, d, a));
        v.push(MI::Comp(None, Comp::Comp(a, b)));
        v.push(MI::Comp(None, Comp::CompU(a, b)));
        v.push(MI::Comp(None, Comp::Op1(Op1::Pass, d, a)));
        v.push(MI::Comp(None, Comp::Op1(Op1::Dec, d, a)));
        for k in [1u8, 5, 16, 31] {
            v.push(MI::Comp(None, Comp::Op1(Op1::Fext(0, k, false), d, a)));
        }
        for k in [0u8, 7, 31] {
            v.push(MI::Comp(None, Comp::Op1(Op1::BsetI(k), d, a)));
            v.push(MI::Comp(None, Comp::Op1(Op1::BclrI(k), d, a)));
        }
        v.push(MI::Comp(None, Comp::Op2(Op2::And, d, a, b)));
        v.push(MI::Comp(None, Comp::Op2(Op2::Or, d, a, b)));
    }
    v
}

fn random_state(rng: &mut Rng, sat: bool) -> State {
    let mut s = State {
        r: [0; 16],
        az: false,
        an: false,
        ac: false,
        av: false,
        sz: false,
        alusat: sat,
    };
    for k in 0..4 {
        let w = rng.next_u64();
        s.r[k] = match w % 4 {
            0 => (w >> 8) & 0xFF_FFFF_FFFF,
            1 => 0x80_0000_0000 | (w >> 56),
            2 => 0x00_0000_0100 | (w >> 60),
            _ => 0xFF_FFFF_FF00 | (w >> 56),
        };
    }
    let f = rng.next_u64();
    (s.az, s.an, s.ac, s.av, s.sz) = (f & 1 != 0, f & 2 != 0, f & 4 != 0, f & 8 != 0, f & 16 != 0);
    s
}

/// Assertions that the symbolic state `init` is the concrete state `s0`.
fn pin(c: &mut Ctx, init: &St, s0: &State) -> Vec<sir_smt::T> {
    let mut asserts = Vec::new();
    for k in 0..16 {
        let v = c.bv(s0.r[k] as u128, 40);
        asserts.push(c.eq(init.r[k], v));
    }
    for (i, b) in [s0.az, s0.an, s0.ac, s0.av, s0.sz].iter().enumerate() {
        let v = c.bool(*b);
        asserts.push(c.eq(init.f[i], v));
    }
    let v = c.bool(s0.alusat);
    asserts.push(c.eq(init.sat, v));
    asserts
}

/// The model's R0..R3 and flags are those of `s1`.
fn assert_model(values: &[u128], s1: &State, mi: &MI) {
    for (k, v) in values[..4].iter().enumerate() {
        assert_eq!(*v as u64, s1.r[k], "{:?} r{}", mi, k);
    }
    let want = [s1.az, s1.an, s1.ac, s1.av, s1.sz];
    for (i, w) in want.iter().enumerate() {
        assert_eq!(values[4 + i] == 1, *w, "{:?} flag {}", mi, i);
    }
}

/// `mi` from `s0`, encoded and read back from the solvers' model, against `exec`.
fn check_smt_case(mi: &MI, s0: State) {
    let mut s1 = s0;
    exec(&mut s1, mi);
    let mut c = Ctx::new();
    let init = St::initial(&mut c);
    let after = Mode::Exact.step(&mut c, &init, mi).unwrap();
    let asserts = pin(&mut c, &init, &s0);
    let mut query: Vec<_> = after.r[..4].to_vec();
    query.extend(after.f.iter().copied());
    let q = sir_smt::solver::Query::new(&asserts, &query, 60_000);
    match sir_smt::solver::check(&c, q) {
        sir_smt::solver::Answer::Sat(m) => assert_model(&m.values, &s1, mi),
        other => panic!("{:?}: {:?}", mi, other),
    }
}

// TRLC-LINKS: REQ-TC-104, REQ-TC-106
/// The exact encoding against `sem::exec`: each instruction on random states, the
/// encoded result read back from the solvers' model.
#[test]
fn smt_matches_exec() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let mut rng = Rng(12345);
    let mut checked = 0;
    for mi in exact_insts() {
        for t in 0..4 {
            check_smt_case(&mi, random_state(&mut rng, t % 3 == 0));
            checked += 1;
        }
    }
    eprintln!("{} cases", checked);
}

/// The registers an instruction on R0..R3 runs on in the probe.
const REGS: [u8; 4] = [0, 4, 8, 12];
/// The conditions the probe stores.
const CONDS: [Cc; 6] = [Cc::Eq, Cc::Lt, Cc::Le, Cc::Ac, Cc::Av, Cc::Sz];

/// `mi` with R0..R3 mapped to [`REGS`].
fn map_regs(mi: &MI) -> MI {
    let mut x = mi.clone();
    x.map_regs(&mut |r, _| match r {
        Reg::R(n) if n < 4 => Reg::R(REGS[n as usize]),
        r => r,
    });
    x
}

/// Sets R0 and prepares the flags from R1/R2 (with ALUSAT set when `sat`).
fn preamble(vals: (u32, u32, u32), sat: bool) -> Vec<MI> {
    let (r0, p1, p2) = vals;
    let mut pre = vec![
        MI::Li(Reg::R(0), Imm::Num(r0)),
        MI::Li(Reg::R(1), Imm::Num(p1)),
        MI::Li(Reg::R(2), Imm::Num(p2)),
    ];
    if sat {
        pre.push(MI::Bit("SET", Sys::Mode1, 1 << 13));
        pre.push(MI::Nop);
    }
    pre.push(MI::Comp(
        None,
        Comp::Op2(Op2::Lshift, Reg::R(2), Reg::R(1), Reg::R(2)),
    ));
    pre.push(MI::Comp(
        None,
        Comp::Op2(Op2::Add, Reg::R(2), Reg::R(1), Reg::R(2)),
    ));
    pre
}

fn out(k: usize) -> Addr {
    Addr::Abs("out".into(), k as i32)
}

/// Stores every register of [`REGS`] (both halves, through PX) and the conditions.
fn postamble(sat: bool) -> Vec<MI> {
    let mut post = Vec::new();
    for (k, &rr) in REGS.iter().enumerate() {
        post.push(MI::St(Reg::R(rr), false, out(k)));
        post.push(MI::Mov(None, Reg::Sys(Sys::Px), Reg::R(rr)));
        post.push(MI::St(Reg::Sys(Sys::Px1), false, out(8 + k)));
    }
    post.push(MI::Li(Reg::R(1), Imm::Num(1)));
    for (k, c) in CONDS.iter().enumerate() {
        post.push(MI::Li(Reg::R(2), Imm::Num(0)));
        post.push(MI::Mov(Some(*c), Reg::R(2), Reg::R(1)));
        post.push(MI::St(Reg::R(2), false, out(16 + k)));
    }
    if sat {
        post.push(MI::Bit("CLR", Sys::Mode1, 1 << 13));
        post.push(MI::Nop);
    }
    post
}

/// A probe function compiled by sharc-cc, to run instruction sequences in mirsim.
struct Probe {
    sig: Sig,
    lm: Module,
    base: Vec<sharc_cc::mir::MFunc>,
}

impl Probe {
    fn new() -> Probe {
        let sig = Sig {
            params: vec![Type::F40, Type::F40, Type::F40],
            ret: None,
            variadic: false,
        };
        let mut f = sir::Function::new("probe", sig.clone());
        f.blocks[0].term = Term::Ret(None);
        let mut m = Module::default();
        m.globals.push(sir::Global {
            name: "out".into(),
            space: sir::Space::Dm,
            words: 64,
            align: 1,
            wide: false,
            init: None,
            readonly: false,
            export: true,
            section: None,
            facts: Default::default(),
        });
        m.funcs.push(f);
        let (lm, base) = sharc_cc::compile_mir(&m).unwrap();
        Probe { sig, lm, base }
    }

    /// Runs `seq` at the start of the probe with arguments `a`: the first 32 words of `out`.
    fn run(&self, seq: Vec<MI>, a: &[u64]) -> Vec<u32> {
        let mut funcs = self.base.clone();
        let at = funcs[0]
            .insts
            .iter()
            .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
            .unwrap();
        funcs[0].insts.splice(at..at, seq);
        let mut sim = sharc_cc::mirsim::Sim::new(&self.lm, &funcs);
        let args: Vec<Val> = a.iter().map(|x| Val::D(*x)).collect();
        sim.call("probe", &args, &self.sig.params).unwrap();
        sim.read_global("out", 32).unwrap()
    }
}

/// The state `sem::exec` gives for the preamble and `body` with arguments `a`.
fn expected(pre: &[MI], body: &MI, args: (&[u64], bool)) -> State {
    let (a, sat) = args;
    let mut s = State {
        r: [0; 16],
        az: false,
        an: false,
        ac: false,
        av: false,
        sz: false,
        alusat: sat,
    };
    s.r[4] = a[0];
    s.r[8] = a[1];
    s.r[12] = a[2];
    for p in pre.iter().filter(|p| !matches!(p, MI::Bit(..) | MI::Nop)) {
        exec(&mut s, p);
    }
    exec(&mut s, body);
    s
}

/// The words mirsim stored are those of `s`.
fn assert_probe(got: &[u32], s: &State, mi: &MI) {
    for (k, &rr) in REGS.iter().enumerate() {
        let v = s.r[rr as usize];
        assert_eq!(got[k], (v >> 8) as u32, "{:?}: R{} high", mi, rr);
        let low = ((v & 0xFF) << 24) as u32;
        assert_eq!(got[8 + k], low, "{:?}: R{} low", mi, rr);
    }
    for (k, c) in CONDS.iter().enumerate() {
        assert_eq!(got[16 + k] == 1, cond(s, *c), "{:?}: {:?}", mi, c);
    }
}

/// One random program around `mi`.
fn probe_case(probe: &Probe, mi: &MI, r: (&mut Rng, bool)) {
    let (rng, sat) = r;
    let a: Vec<u64> = (0..3).map(|_| rng.next_u64() & 0xFF_FFFF_FFFF).collect();
    let r0 = rng.next_u64() as u32;
    let (p1, p2) = (rng.next_u64() as u32, rng.next_u64() as u32);
    let pre = preamble((r0, p1, p2), sat);
    let body = map_regs(mi);
    let mut seq = pre.clone();
    seq.push(body.clone());
    seq.extend(postamble(sat));
    let got = probe.run(seq, &a);
    assert_probe(&got, &expected(&pre, &body, (&a, sat)), mi);
}

// TRLC-LINKS: REQ-TC-106
/// `sem::exec` against mirsim: a program sets R4, R8, R12 (40-bit arguments) and R0,
/// prepares the flags, runs one instruction on R0/R4/R8/R12, and stores every register
/// (both halves, through PX) and the observable conditions.
#[test]
fn exec_matches_mirsim() {
    let probe = Probe::new();
    let mut rng = Rng(777);
    let mut checked = 0;
    for mi in exact_insts() {
        for t in 0..6 {
            probe_case(&probe, &mi, (&mut rng, t % 3 == 0));
            checked += 1;
        }
    }
    eprintln!("{} programs", checked);
}
