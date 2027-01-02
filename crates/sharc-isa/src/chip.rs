// ENGMODEL-OWNER-UNIT: FU-TC-ISA
//! One description of each processor the toolchain builds for.
//!
//! Every hardware difference between parts is data here, with its source: the core, the memory
//! map, the macros, the boot, and the silicon anomalies code can meet. A further ADSP-213xx or
//! ADSP-214xx part is one variant of [`Cpu`], one [`Chip`] in [`CHIPS`] and its memory map
//! (crates/sharc-ld/mem). No pass names a processor: it asks a fact, or judges the code.
//!
//! Sources: SHARC Processor Programming Reference rev 2.4 (`PGR`); ADSP-214xx Hardware
//! Reference rev 1.1 and ADSP-2137x Hardware Reference rev 2.2 (`HWR`); the data sheets; the
//! silicon anomaly lists NR003347G (ADSP-21371/21375), NR003870L (ADSP-21467/21469) and
//! NR004008L (ADSP-21483/21486/21487/21488/21489).

use crate::machine::{Adsp2146x, Classic, Machine, SharcPlus};
use crate::target::{Core, Cpu};

/// The external memory the SPI boot kernel can start before the program's blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootMemory {
    /// None: the program starts its own.
    None,
    /// The DDR2 controller (214xx HWR 3-57).
    Ddr2,
    /// The SDR SDRAM controller (ADSP-2148x data sheet rev I, p. 9).
    Sdram,
}

/// The boot through the SPI slave kernel of sharc-ldr.
#[derive(Clone, Copy, Debug)]
pub struct Boot {
    /// The interrupt vector table in internal memory, an instruction address (the region IVT of
    /// the memory map).
    pub ivt: u32,
    pub memory: BootMemory,
}

/// Silicon anomalies that compiled code can meet; sharc-cc `silicon.rs` works around them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Anomalies {
    /// 09000018: no multiplier operation into MRF or MRB in one instruction with an access to
    /// external memory.
    pub mr_with_external: bool,
    /// 09000021 / 15000003: no access to a memory-mapped register directly after an external
    /// access; 09000022 / 15000004: no external access in the two instructions after a write of
    /// MODE1, MODE2, MMASK, ASTATx/y or STKYx/y.
    pub around_external: bool,
    /// 15000010: the result of MODIFY or BITREV into another index register is not ready for the
    /// next instruction.
    pub modify_result: bool,
}

/// A processor: what differs from the others.
#[derive(Debug)]
pub struct Chip {
    pub cpu: Cpu,
    /// The family's `-mcpu=` name and the part numbers it goes by.
    pub name: &'static str,
    pub parts: &'static [&'static str],
    pub core: Core,
    /// Pipeline costs.
    pub timing: &'static dyn Machine,
    /// The low byte of ELF `e_flags`.
    pub elf_family: u32,
    /// The default memory description.
    pub memory_map: &'static str,
    /// The part macros of C and of the assembler's preprocessor.
    pub c_macros: &'static [&'static str],
    pub asm_macros: &'static [&'static str],
    /// Internal blocks so small that code size comes before sharing the whole run-time library.
    pub small_program_memory: bool,
    /// A prologue may make its frame by pushing the saved registers, one instruction less. Not for
    /// the processors of sound modules: the stack check of their listings reads the size of a
    /// frame from `MODIFY(I7, -n)` (docs/abi.md).
    pub frames_by_push: bool,
    /// SIMD accesses reach external memory.
    pub external_simd: bool,
    /// None: no kernel of ours boots it.
    pub boot: Option<Boot>,
    pub anomalies: Anomalies,
}

/// NR003870L and NR004008L list the same three. Of NR003870L only search excerpts were at hand
/// (docs/abi.md).
const ANOMALIES_214XX: Anomalies = Anomalies {
    mr_with_external: false,
    around_external: true,
    modify_result: true,
};

/// In the order of [`Cpu`]'s variants.
pub static CHIPS: [Chip; Cpu::ALL.len()] = [
    Chip {
        cpu: Cpu::Adsp2146x,
        name: "adsp-2146x",
        parts: &["adsp-21467", "adsp-21469"],
        core: Core::Sharc214xx,
        timing: &Adsp2146x,
        elf_family: 1,
        memory_map: include_str!("../../sharc-ld/mem/adsp21469.mem"),
        c_macros: &["__ADSP21469__"],
        asm_macros: &["__ADSP2146X__", "__ADSP21469__"],
        small_program_memory: false,
        frames_by_push: false,
        external_simd: true,
        boot: Some(Boot {
            ivt: 0x8_C000,
            memory: BootMemory::Ddr2,
        }),
        anomalies: ANOMALIES_214XX,
    },
    Chip {
        cpu: Cpu::Adsp2156x,
        name: "adsp-2156x",
        parts: &[
            "adsp-21562",
            "adsp-21563",
            "adsp-21565",
            "adsp-21566",
            "adsp-21567",
            "adsp-21569",
        ],
        core: Core::SharcPlus,
        timing: &SharcPlus,
        elf_family: 2,
        memory_map: include_str!("../../sharc-ld/mem/adsp21569.mem"),
        // (sources written for the ADSP-21469 compile for it: its instructions are there)
        c_macros: &["__ADSP21469__", "__SHARC_PLUS__", "__ADSP2156x__"],
        asm_macros: &["__ADSP2146X__", "__ADSP21469__", "__SHARC_PLUS__"],
        small_program_memory: false,
        frames_by_push: false,
        external_simd: true,
        boot: None,
        anomalies: Anomalies {
            mr_with_external: false,
            around_external: false,
            modify_result: false,
        },
    },
    Chip {
        cpu: Cpu::Adsp2137x,
        name: "adsp-2137x",
        parts: &["adsp-21371", "adsp-21375"],
        core: Core::Sharc2137x,
        timing: &Classic(Cpu::Adsp2137x),
        elf_family: 3,
        memory_map: include_str!("../../sharc-ld/mem/adsp21371.mem"),
        c_macros: &["__ADSP2137x__"],
        asm_macros: &["__ADSP2137X__"],
        // Four blocks of 32 KiB each (ADSP-21371 data sheet, table 3): room for 5461
        // instructions in one, so the whole run-time library would take a third of it.
        small_program_memory: true,
        frames_by_push: true,
        // PGR 4-103 names the ADSP-214xx only.
        external_simd: false,
        // HWR rev 2.2, 17-27. Its SDRAM controller has other registers (HWR 3-16): the program
        // starts it.
        boot: Some(Boot {
            ivt: 0x9_0000,
            memory: BootMemory::None,
        }),
        anomalies: Anomalies {
            mr_with_external: true,
            around_external: true,
            modify_result: false,
        },
    },
    Chip {
        cpu: Cpu::Adsp21489,
        name: "adsp-21489",
        parts: &[],
        core: Core::Sharc214xx,
        timing: &Classic(Cpu::Adsp21489),
        elf_family: 4,
        memory_map: include_str!("../../sharc-ld/mem/adsp21489.mem"),
        c_macros: &["__ADSP21489__", "__ADSP2148X__"],
        asm_macros: &["__ADSP2148X__", "__ADSP21489__"],
        small_program_memory: false,
        frames_by_push: true,
        external_simd: true,
        boot: Some(Boot {
            ivt: 0x8_C000,
            memory: BootMemory::Sdram,
        }),
        anomalies: ANOMALIES_214XX,
    },
];

// TRLC-LINKS: REQ-TC-091
/// The part macros the C front end and the assembler define by themselves (the default target's).
pub fn default_macros() -> (&'static [&'static str], &'static [&'static str]) {
    let c = Cpu::default().chip();
    (c.c_macros, c.asm_macros)
}

impl Cpu {
    // TRLC-LINKS: REQ-TC-091
    /// The processor's description.
    pub fn chip(self) -> &'static Chip {
        &CHIPS[self as usize]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-091
    #[test]
    fn every_processor_has_one_description() {
        for (k, cpu) in Cpu::ALL.into_iter().enumerate() {
            let chip = cpu.chip();
            assert_eq!((chip.cpu, cpu as usize), (cpu, k));
            assert_eq!(chip.timing.cpu(), cpu);
            assert_eq!(Cpu::from_elf_flags(chip.elf_family), Some(cpu));
            for name in chip.parts.iter().chain([&chip.name]) {
                assert_eq!(Cpu::parse(name), Some(cpu), "{name}");
            }
        }
    }
}
