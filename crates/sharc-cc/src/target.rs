// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The target processor of the code being compiled (`-mcpu=`, sharc_isa::target) and its
//! timing model (sharc_isa::machine), set by the driver for one compilation on this thread,
//! as [`crate::seed`] is: the passes read it without new parameters.

use sharc_isa::machine::Machine;
use sharc_isa::target::Cpu;
use std::cell::Cell;

thread_local! {
    pub(crate) static CPU: Cell<Cpu> = const { Cell::new(Cpu::Adsp2146x) };
}

// TRLC-LINKS: REQ-TC-094, REQ-TC-1334
/// Runs `f` with `cpu` as the target of this thread, its `double` model (sir::dpplus)
/// included, so interpretation and constant folding compute what the target computes, and
/// the settings' defaults of `cpu` (sir::clock::settings::with_cpu).
pub fn with<T>(cpu: Cpu, f: impl FnOnce() -> T) -> T {
    let model = if cpu.has_dp() {
        sir::dpplus::DoubleModel::SharcPlus
    } else {
        sir::dpplus::DoubleModel::Ieee
    };
    let prev = CPU.with(|c| c.replace(cpu));
    let r = sir::clock::settings::with_cpu(cpu, || sir::dpplus::with_model(model, f));
    CPU.with(|c| c.set(prev));
    r
}

// TRLC-LINKS: REQ-TC-090
/// The target in effect (the ADSP-2146x unless [`with`] says otherwise).
pub fn cpu() -> Cpu {
    CPU.with(|c| c.get())
}

// TRLC-LINKS: REQ-TC-054, REQ-TC-090
/// The target has the five-stage pipeline and may move and compute in one instruction
/// ([`Cpu::five_stage`]): the passes that fill such instructions and shorten the code around
/// loops pay there.
pub(crate) fn five_stage() -> bool {
    cpu().five_stage()
}

// TRLC-LINKS: REQ-TC-095
/// The timing model of the target in effect.
pub fn machine() -> &'static dyn Machine {
    cpu().machine()
}
