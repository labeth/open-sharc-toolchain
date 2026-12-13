// SPDX-License-Identifier: GPL-3.0-or-later
//! The engine's model view: groups from the encoder, numbers from sharc_isa::machine.

use sharc_isa::machine::Hazard;
use sharc_isa::target::Cpu;
use sharc_ksyn::model::{Model, Role};

// TRLC-LINKS: REQ-TC-781, REQ-TC-783
#[test]
fn groups_from_the_encoder() {
    let m = Model::new(Cpu::Adsp2146x);
    assert_eq!(m.group(Role::MulX), 0x000f);
    assert_eq!(m.group(Role::AluY), 0xf000);
}

// TRLC-LINKS: REQ-TC-783
#[test]
fn latencies_from_the_machine() {
    let m = Model::new(Cpu::Adsp2146x);
    assert_eq!(m.result_lat(), 1);
    assert_eq!(Model::new(Cpu::Adsp2156x).result_lat(), 2);
    assert_eq!(m.pm().distance, 2);
}

// TRLC-LINKS: REQ-TC-783
#[test]
fn stall_distances_from_the_machine() {
    let fresh = |cpu| Model::new(cpu).clear_dist(Hazard::MulOperandsFresh);
    assert_eq!(fresh(Cpu::Adsp2146x), 2);
    assert_eq!(fresh(Cpu::Adsp2156x), 3);
}

// TRLC-LINKS: REQ-TC-781
#[test]
fn probe_encodings() {
    for l in [
        "F8 = ABS F9",
        "F12 = F1 * F5, F9 = ABS F8",
        "R0 = S11",
        "F1 = FLOAT R2 BY R12",
        "R3 = TRUNC F2",
        "F1 = F2 * F5, F9 = FLOAT R8 BY R12",
        "F0 = F2 * F4, F8 = F8 + F12, F9 = F8 - F12",
    ] {
        let i = sharc_ksyn::asm::one(l, Cpu::Adsp2146x);
        eprintln!("{l}: {i:?}");
    }
}
