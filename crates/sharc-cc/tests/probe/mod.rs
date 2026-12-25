// SPDX-License-Identifier: GPL-3.0-or-later
//! Runs a sequence of machine instructions in mirsim and in the simulator.

use crate::simrun;
use sharc_cc::mir::{MFunc, MI};
use sir::interp::Val;
use sir::{Module, Sig, Term, Type};

/// The size of the global `out`, where a sequence leaves its results.
const WORDS: u32 = 8;

/// The words that `seq` leaves in `out`, in mirsim.
pub fn mirsim(seq: &[MI]) -> Vec<u32> {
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
        words: WORDS,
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
    funcs[0].insts.splice(at..at, seq.iter().cloned());
    let mut sim = sharc_cc::mirsim::Sim::new(&lm, &funcs);
    let none: [Val; 0] = [];
    sim.call("probe", &none, &[] as &[Type]).unwrap();
    sim.read_global("out", WORDS).unwrap()
}

/// The words that `seq` leaves in `out`, in the simulator (assembled as sharc-cc prints it).
pub fn simulator(seq: &[MI]) -> Vec<u32> {
    let mut asm = String::from(".section .data;\n.global out;\nout: .space 8;\n");
    asm += ".section .text;\n.global _probe;\n_probe:\n";
    for mi in seq {
        asm += &format!("    {};\n", mi.asm("_probe"));
    }
    asm += "    I12 = DM(-1, I6);\n    JUMP (M14, I12) (DB);\n    NOP;\n    RFRAME;\n";
    let l = simrun::build(&asm, "_probe").unwrap_or_else(|e| panic!("{e}\n{asm}"));
    let (_, _, _, s) = simrun::run(&l, &[0, 0, 0], 0).unwrap();
    let out = l.sym("out");
    (0..WORDS).map(|k| s.read_dm32(out + k).unwrap()).collect()
}
