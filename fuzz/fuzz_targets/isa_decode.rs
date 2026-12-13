// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! The instruction decoder on arbitrary 48-bit words, in both spaces. A decoded instruction
//! must encode without a panic, and an encoding it produces must decode to the same instruction.
#![no_main]
use libfuzzer_sys::fuzz_target;
use sharc_isa::{decode, Space};

fuzz_target!(|data: [u8; 6]| {
    let mut b = [0u8; 8];
    b[..6].copy_from_slice(&data);
    let w = u64::from_le_bytes(b);
    for space in [Space::Isa, Space::Visa] {
        if let Ok(insn) = decode(w, space) {
            if let Ok(w2) = insn.encode() {
                assert_eq!(decode(w2, space).ok(), Some(insn), "{w:012x} -> {w2:012x} in {space:?}");
            }
        }
    }
});
