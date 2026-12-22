// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! mirsim's shifter operations and compares against the `sharc` simulator's units, one
//! instruction at a time: the result and the `SZ` flag (the only shifter flag a MIR condition
//! reads) after FEXT, FDEP, BSET, BCLR, BTST, LSHIFT, ASHIFT, ROT and LEFTZ, and that COMP,
//! COMPU and FCOMP leave `SZ` alone (a compare sets ALU flags only, PGR 11-8 and 11-29;
//! the simulator's `alu::compare` and `alu::fcomp`). `SZ` is
//! seeded both ways before each instruction, so an operation that left it unchanged where the
//! simulator writes it (or the reverse) is caught.

use sharc::alu::{self, AluIn, Flags};
use sharc::regs::astat as A;
use sharc::shifter::{self, Bff, ShiftIn, Y};
use sharc_cc::mir::{Addr, Cc, Comp, Imm, MFunc, Op1, Op2, Reg, MI};
use sharc_isa::compute::{AluOp, ShiftOp};
use sir::interp::Val;
use sir::{Module, Sig, Term};

/// A function compiled by sharc-cc into which the instructions under test are spliced.
struct Probe {
    sig: Sig,
    lm: Module,
    base: Vec<MFunc>,
}

/// Operands: zero, single bits, sign boundaries, and mixed patterns.
const XS: [u32; 10] = [
    0,
    1,
    2,
    0x8000_0000,
    0x7FFF_FFFF,
    0xFFFF_FFFF,
    0x0000_FF00,
    0x1234_5678,
    0xF0F0_0F0F,
    0x0001_0000,
];

impl Probe {
    // TRLC-LINKS: REQ-TC-052
    fn new() -> Probe {
        let sig = Sig {
            params: vec![],
            ret: None,
            variadic: false,
        };
        let mut f = sir::Function::new("probe", sig.clone());
        f.blocks[0].term = Term::Ret(None);
        let mut m = Module::default();
        m.globals.push(sir::Global {
            name: "out".into(),
            space: sir::Space::Dm,
            words: 4,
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

    // TRLC-LINKS: REQ-TC-052
    /// Runs `inst` (reading R0 and R1, writing R2) with R0 = `x`, R1 = `y` and `SZ` = `sz`
    /// before it; returns R2 and `SZ` after it.
    fn run(&self, inst: Comp, (x, y): (u32, u32), sz: bool) -> (u32, bool) {
        let (r0, r1, r2, r4) = (Reg::R(0), Reg::R(1), Reg::R(2), Reg::R(4));
        let out = |k| Addr::Abs("out".into(), k);
        let seq = vec![
            MI::Li(r4, Imm::Num(u32::from(!sz))),
            MI::Comp(None, Comp::Btst(r4, 0)),
            MI::Li(r0, Imm::Num(x)),
            MI::Li(r1, Imm::Num(y)),
            MI::Li(r2, Imm::Num(0xDEAD_BEEF)),
            MI::Comp(None, inst),
            MI::St(r2, false, out(0)),
            MI::Li(r4, Imm::Num(1)),
            MI::Li(r2, Imm::Num(0)),
            MI::Mov(Some(Cc::Sz), r2, r4),
            MI::St(r2, false, out(1)),
        ];
        let mut funcs = self.base.clone();
        let at = funcs[0]
            .insts
            .iter()
            .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
            .unwrap();
        funcs[0].insts.splice(at..at, seq);
        let mut sim = sharc_cc::mirsim::Sim::new(&self.lm, &funcs);
        sim.call("probe", &[] as &[Val], &self.sig.params).unwrap();
        let o = sim.read_global("out", 2).unwrap();
        (o[0], o[1] == 1)
    }
}

/// Flags with `SZ` = `sz` (and every other ASTAT bit clear).
// TRLC-LINKS: REQ-TC-052
fn seeded(sz: bool) -> Flags {
    Flags {
        astat: if sz { A::SZ } else { 0 },
        stky: 0,
    }
}

/// The simulator's shifter: the result (R2 unchanged without one) and `SZ`.
// TRLC-LINKS: REQ-TC-052
fn sim_shift((op, y): (ShiftOp, Y), x: u32, sz: bool) -> (u32, bool) {
    let mut f = seeded(sz);
    let s = ShiftIn {
        op,
        x,
        y,
        rn: 0,
        av: false,
    };
    let r = shifter::exec(s, &mut Bff::default(), &mut f);
    (r.unwrap_or(0xDEAD_BEEF), f.astat & A::SZ != 0)
}

/// The simulator's fixed-point compare: R2 unchanged and `SZ`.
// TRLC-LINKS: REQ-TC-052
fn sim_compare(op: AluOp, (x, y): (u32, u32), sz: bool) -> (u32, bool) {
    let mut f = seeded(sz);
    let a = AluIn {
        op,
        x,
        y,
        m: alu::Mode::default(),
    };
    alu::fixed(a, &mut f);
    (0xDEAD_BEEF, f.astat & A::SZ != 0)
}

/// A shifter case: the MIR computation (R2 from R0, R1) and the simulator operation.
type Case = (Comp, ShiftOp, Y);

/// The bit fields FEXT and FDEP are tried with: inside the word, ending at bit 31, and past
/// it (`bit + len > 32`).
const FIELDS: [(u8, u8); 10] = [
    (0, 1),
    (0, 16),
    (0, 31),
    (0, 32),
    (1, 31),
    (8, 8),
    (16, 16),
    (31, 1),
    (24, 16),
    (31, 2),
];

/// FEXT (zero- and sign-extended) and FDEP of one field.
// TRLC-LINKS: REQ-TC-052
fn field_cases((p, l): (u8, u8)) -> [Case; 3] {
    let (r0, r2) = (Reg::R(0), Reg::R(2));
    let y = Y::Imm(u16::from(l) << 6 | u16::from(p));
    let fext = |se| Comp::Op1(Op1::Fext(p, l, se), r2, r0);
    [
        (fext(false), ShiftOp::Fext, y),
        (fext(true), ShiftOp::FextSe, y),
        (Comp::Op1(Op1::Fdep(p, l), r2, r0), ShiftOp::Fdep, y),
    ]
}

/// BSET, BCLR and BTST of bit `n`.
// TRLC-LINKS: REQ-TC-052
fn bit_cases(n: u8) -> [Case; 3] {
    let (r0, r2) = (Reg::R(0), Reg::R(2));
    let y = Y::Imm(u16::from(n));
    [
        (Comp::Op1(Op1::BsetI(n), r2, r0), ShiftOp::Bset, y),
        (Comp::Op1(Op1::BclrI(n), r2, r0), ShiftOp::Bclr, y),
        (Comp::Btst(r0, n), ShiftOp::Btst, y),
    ]
}

/// LSHIFT, ASHIFT and ROT by the immediate `n`.
// TRLC-LINKS: REQ-TC-052
fn shift_cases(n: i8) -> [Case; 3] {
    let (r0, r2) = (Reg::R(0), Reg::R(2));
    let y = Y::Imm(u16::from(n as u8));
    [
        (Comp::Op1(Op1::LshiftI(n), r2, r0), ShiftOp::Lshift, y),
        (Comp::Op1(Op1::AshiftI(n), r2, r0), ShiftOp::Ashift, y),
        (Comp::Op1(Op1::RotI(n), r2, r0), ShiftOp::Rot, y),
    ]
}

/// The one-operand shifter operations, with field and bit-position edge cases.
// TRLC-LINKS: REQ-TC-052
fn op1_cases() -> Vec<Case> {
    let leftz = (
        Comp::Op1(Op1::Leftz, Reg::R(2), Reg::R(0)),
        ShiftOp::Leftz,
        Y::Imm(0),
    );
    FIELDS
        .into_iter()
        .flat_map(field_cases)
        .chain([0u8, 1, 7, 31, 32, 255].into_iter().flat_map(bit_cases))
        .chain(
            [-32i8, -31, -1, 0, 1, 31, 32]
                .into_iter()
                .flat_map(shift_cases),
        )
        .chain([leftz])
        .collect()
}

/// The register-count shifts: R2 = op R0 BY R1, with R1 a count in -32..=32.
// TRLC-LINKS: REQ-TC-052
fn op2_cases() -> Vec<(Comp, ShiftOp)> {
    let (r0, r1, r2) = (Reg::R(0), Reg::R(1), Reg::R(2));
    [
        (Op2::Lshift, ShiftOp::Lshift),
        (Op2::Ashift, ShiftOp::Ashift),
        (Op2::Rot, ShiftOp::Rot),
    ]
    .into_iter()
    .map(|(o, s)| (Comp::Op2(o, r2, r0, r1), s))
    .collect()
}

/// The simulator's (R2, `SZ`) for operands `x`, `y` and the seed `SZ`.
type Want<'a> = &'a dyn Fn(u32, u32, bool) -> (u32, bool);

/// Every mismatch of mirsim against the simulator (`want`) for `inst` on `XS` x `ys` x both
/// `SZ` seeds.
// TRLC-LINKS: REQ-TC-052
fn mismatches(p: &Probe, inst: &Comp, (ys, want): (&[u32], Want)) -> Vec<String> {
    let inputs = XS
        .iter()
        .flat_map(|&x| ys.iter().map(move |&y| (x, y)))
        .flat_map(|xy| [(xy, false), (xy, true)]);
    inputs
        .filter_map(|((x, y), sz)| {
            let got = p.run(inst.clone(), (x, y), sz);
            let exp = want(x, y, sz);
            (got != exp).then(|| {
                format!(
                    "{:?} x={:#x} y={:#x} sz0={}: mirsim {:#x?} sim {:#x?}",
                    inst, x, y, sz, got, exp
                )
            })
        })
        .collect()
}

/// Fails with every mismatch listed.
// TRLC-LINKS: REQ-TC-052
fn assert_none(bad: &[String]) {
    assert!(
        bad.is_empty(),
        "{} mismatches:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

// TRLC-LINKS: REQ-TC-052
/// FEXT, FDEP, BSET, BCLR, BTST, shifts by an immediate and LEFTZ: result and `SZ` equal
/// the simulator's.
#[test]
fn op1_shifter_matches_simulator() {
    let p = Probe::new();
    let bad: Vec<String> = op1_cases()
        .into_iter()
        .flat_map(|(inst, op, y)| {
            let want = move |x, _, sz| sim_shift((op, y), x, sz);
            mismatches(&p, &inst, (&[0], &want))
        })
        .collect();
    assert_none(&bad);
}

// TRLC-LINKS: REQ-TC-052
/// LSHIFT, ASHIFT and ROT by a register: result and `SZ` equal the simulator's.
#[test]
fn op2_shifter_matches_simulator() {
    let p = Probe::new();
    let counts = [-32i32, -31, -5, -1, 0, 1, 5, 31, 32].map(|n| n as u32);
    let bad: Vec<String> = op2_cases()
        .into_iter()
        .flat_map(|(inst, op)| {
            let want = move |x, y, sz| sim_shift((op, Y::Reg(y)), x, sz);
            mismatches(&p, &inst, (&counts, &want))
        })
        .collect();
    assert_none(&bad);
}

// TRLC-LINKS: REQ-TC-052
/// COMP, COMPU and COMP(Fx, Fy) keep `SZ` (the simulator's `alu::compare` writes AZ AN and
/// clears AV AC AS AI only; `alu::fcomp` likewise), so a BTST result stays readable across a
/// compare.
#[test]
fn compare_keeps_sz() {
    let p = Probe::new();
    let (r0, r1) = (Reg::R(0), Reg::R(1));
    let ys = [0, 1, 0x8000_0000, 0x3F80_0000];
    let mut bad: Vec<String> = [
        (Comp::Comp(r0, r1), AluOp::Comp),
        (Comp::CompU(r0, r1), AluOp::CompU),
    ]
    .into_iter()
    .flat_map(|(inst, op)| {
        let want = move |x, y, sz| sim_compare(op, (x, y), sz);
        mismatches(&p, &inst, (&ys, &want))
    })
    .collect();
    let keep = |_, _, sz| (0xDEAD_BEEF, sz);
    bad.extend(mismatches(&p, &Comp::FComp(r0, r1), (&ys, &keep)));
    assert_none(&bad);
}
