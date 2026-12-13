// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The target processor of the code being compiled (`-mcpu=`, sharc_isa::target) and its
//! timing model (sharc_isa::machine), set by the driver for one compilation on this thread,
//! as [`crate::seed`] is: the passes read it without new parameters.

use sharc_isa::machine::Machine;
use sharc_isa::target::Cpu;
use std::cell::Cell;

thread_local! {
    static CPU: Cell<Cpu> = const { Cell::new(Cpu::Adsp2146x) };
}

// TRLC-LINKS: REQ-TC-094
/// Runs `f` with `cpu` as the target of this thread, its `double` model (sir::dpplus)
/// included, so interpretation and constant folding compute what the target computes.
pub fn with<T>(cpu: Cpu, f: impl FnOnce() -> T) -> T {
    let model = if cpu.has_dp() {
        sir::dpplus::DoubleModel::SharcPlus
    } else {
        sir::dpplus::DoubleModel::Ieee
    };
    let prev = CPU.with(|c| c.replace(cpu));
    let r = sir::dpplus::with_model(model, f);
    CPU.with(|c| c.set(prev));
    r
}

// TRLC-LINKS: REQ-TC-090
/// The target in effect (the ADSP-2146x unless [`with`] says otherwise).
pub fn cpu() -> Cpu {
    CPU.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-095
/// The timing model of the target in effect.
pub fn machine() -> &'static dyn Machine {
    cpu().machine()
}
