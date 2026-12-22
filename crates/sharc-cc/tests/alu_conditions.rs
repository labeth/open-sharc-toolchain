// SPDX-License-Identifier: GPL-3.0-or-later
//! mirsim's ALU conditions after a fixed-point add or subtract agree with the simulator
//! (PGR Table 4-37 footnotes 1-4, p. 4-93): with ALUSAT clear an overflow (AV) inverts AN
//! for LT, LE, GE and GT; with ALUSAT set the saturated result's AN stands.

mod simrun;

use sharc_cc::mir::{Addr, Cc, Comp, Imm, MFunc, Op2, Reg, Sys, MI};
use sir::interp::Val;
use sir::{Module, Sig, Term, Type};

const CONDS: [Cc; 6] = [Cc::Eq, Cc::Ne, Cc::Lt, Cc::Ge, Cc::Le, Cc::Gt];
const ALUSAT: u32 = 1 << 13;

/// Operand pairs: no overflow, positive and negative overflow, a wrap to zero.
const PAIRS: [(u32, u32); 8] = [
    (5, 3),
    (3, 5),
    (0x7FFF_FFFF, 1),
    (0x8000_0000, 0xFFFF_FFFF),
    (0x8000_0000, 0x8000_0000),
    (0x7FFF_FFFF, 0x7FFF_FFFF),
    (0x8000_0000, 1),
    (0, 0),
];

/// The probe: `x op y`, then each condition of [`CONDS`] as 0 or 1 into `out[k]`.
fn probe(op: Op2, (x, y): (u32, u32), sat: bool) -> Vec<MI> {
    let r = Reg::R;
    let mut p = vec![MI::Li(r(1), Imm::Num(x)), MI::Li(r(2), Imm::Num(y))];
    if sat {
        p.extend([MI::Bit("SET", Sys::Mode1, ALUSAT), MI::Nop]);
    }
    p.push(MI::Comp(None, Comp::Op2(op, r(3), r(1), r(2))));
    p.push(MI::Li(r(5), Imm::Num(1)));
    for (k, c) in CONDS.iter().enumerate() {
        p.push(MI::Li(r(0), Imm::Num(0)));
        p.push(MI::Mov(Some(*c), r(0), r(5)));
        p.push(MI::St(r(0), false, Addr::Abs("out".into(), k as i32)));
    }
    if sat {
        p.extend([MI::Bit("CLR", Sys::Mode1, ALUSAT), MI::Nop]);
    }
    p
}

/// The conditions mirsim gives for `seq`.
fn mirsim(seq: Vec<MI>) -> Vec<u32> {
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
        words: 8,
        align: 1,
        wide: false,
        init: None,
        readonly: false,
        export: true,
        section: None,
        facts: Default::default(),
    });
    m.funcs.push(f);
    let (lm, mut funcs): (Module, Vec<MFunc>) = sharc_cc::compile_mir(&m).unwrap();
    let at = funcs[0]
        .insts
        .iter()
        .position(|m| !matches!(m, MI::Label(_) | MI::Loc(..)))
        .unwrap();
    funcs[0].insts.splice(at..at, seq);
    let mut sim = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    let none: [Val; 0] = [];
    sim.call("probe", &none, &[] as &[Type]).unwrap();
    sim.read_global("out", CONDS.len() as u32).unwrap()
}

/// The conditions the simulator gives for `seq` (assembled as sharc-cc prints it).
fn simulator(seq: &[MI]) -> Vec<u32> {
    let mut asm = String::from(".section .data;\n.global out;\nout: .space 8;\n");
    asm += ".section .text;\n.global _probe;\n_probe:\n";
    for mi in seq {
        asm += &format!("    {};\n", mi.asm("_probe"));
    }
    asm += "    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n";
    let l = simrun::build(&asm, "_probe").unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, s) = simrun::run(&l, &[0, 0, 0], 0).unwrap();
    let out = l.sym("out");
    (0..CONDS.len() as u32)
        .map(|k| s.read_dm32(out + k).unwrap())
        .collect()
}

// TRLC-LINKS: REQ-TC-052
#[test]
fn add_and_subtract_conditions_match_the_simulator() {
    let cases = [Op2::Add, Op2::Sub]
        .into_iter()
        .flat_map(|op| PAIRS.map(|p| (op, p)))
        .flat_map(|c| [false, true].map(|sat| (c, sat)));
    let bad: Vec<String> = cases
        .filter_map(|((op, p), sat)| {
            let seq = probe(op, p, sat);
            let (want, got) = (simulator(&seq), mirsim(seq));
            (want != got)
                .then(|| format!("{op:?} {p:x?} sat {sat}: simulator {want:?} mirsim {got:?}"))
        })
        .collect();
    assert!(bad.is_empty(), "{CONDS:?}\n{}", bad.join("\n"));
}
