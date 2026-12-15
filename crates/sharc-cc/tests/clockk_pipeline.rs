// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The kernel hook in the pipeline (`sharc_cc::clockk`, REQ-TC-834): the optimiser binds a
//! clocked loop to its kernel (the pass and the kernel are on by default; `SIR_CLOCK=1
//! SIR_CLOCK_KERNEL=1` say so whatever the defaults are, `SIR_CLOCK_GAIN=0` takes the
//! kernel whatever today's estimate is) and optimises the exact iteration it adds, and the
//! program computes in the simulator what the original computes in the interpreter, with
//! the input block in program memory and in data memory. One test: the switches are
//! environment variables of the process.

mod clockk_bands;
mod simrun;
use clockk_bands::{got, module, want};

// TRLC-LINKS: REQ-TC-834
/// The module after the pipeline, and its assembly.
fn optimised(space: &str, cpu: sharc_isa::target::Cpu) -> (sir::Module, String) {
    let mut m = module(space);
    let o = sharc_cc::driver::Opts {
        cpu,
        ..Default::default()
    };
    sharc_cc::optimize_with(&mut m, &o, &sharc_cc::hooks::Active::for_opts(&o)).unwrap();
    sir::verify_module(&m).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    let asm = sharc_cc::compile_opts(&m, &o).unwrap_or_else(|e| panic!("{e:?}\n{m}"));
    (m, asm)
}

// TRLC-LINKS: REQ-TC-834
#[test]
fn pipeline_binds_the_loop() {
    std::env::set_var("SIR_CLOCK", "1");
    std::env::set_var("SIR_CLOCK_KERNEL", "1");
    std::env::set_var("SIR_CLOCK_GAIN", "0");
    let calls = |m: &sir::Module| {
        let f = m.func("f").unwrap();
        let insts = f.blocks.iter().flat_map(|b| &b.insts);
        insts.filter(|i| i.op == sir::Opcode::Call).count()
    };
    // Input in program memory, then in data memory: there the input stream and the
    // instance's single words are two broadcast places on one bus (REQ-TC-842).
    use sharc_isa::target::Cpu;
    let runs = [Cpu::Adsp2146x, Cpu::Adsp2156x].into_iter();
    for (cpu, space) in runs.flat_map(|c| [(c, "pm"), (c, "dm")]) {
        let (m, asm) = optimised(space, cpu);
        assert_eq!(calls(&m), 1, "{space}: the loop is bound:\n{m}");
        assert_eq!(m.funcs.len(), 2, "{space}: the exact iteration:\n{m}");
        let l = simrun::build_for(&asm, "f", cpu).unwrap_or_else(|e| panic!("{e}\n{asm}"));
        // Pattern 4: an event at sample 32.
        for n in [0, 1, 2, 33, 64] {
            assert_eq!(got(&l, n, 4), want(space, n, 4), "{cpu:?} {space}, n = {n}");
        }
    }
}
