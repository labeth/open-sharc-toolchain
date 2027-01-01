// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! The built-in open SPI-slave boot kernel (`kernel/spi_slave.s`), assembled and linked with
//! our own assembler and linker at the vector table of the processor (`build::ivt_start`).

use crate::build::{kernel_from_exe, BuildError};
use sharc_isa::target::Cpu;
use sharc_obj::Object;

pub const SOURCE: &str = include_str!("../kernel/spi_slave.s");

// TRLC-LINKS: REQ-TC-031
/// Memory description for the kernel: block 0 and the 256 IVT instructions of the processor's
/// memory map only.
fn memory(cpu: Cpu) -> String {
    let lines = cpu.chip().memory_map.lines();
    let first = |what: &str| {
        let words = |l: &str| l.split_whitespace().take(2).collect::<Vec<_>>().join(" ");
        lines.clone().find(|l| words(l) == what).unwrap_or_default()
    };
    let (block, ivt) = (first("memory BLOCK0"), first("region IVT"));
    format!("{block}\n{ivt}\nplace .ivt IVT\n")
}

/// Instruction offset where the kernel's scratch area begins (see the source).
pub const SCRATCH_OFFSET: u32 = 0xFA;

// TRLC-LINKS: REQ-TC-031
/// Assemble and link the kernel of the ADSP-2146x; returns the linked executable.
pub fn kernel_exe() -> Result<Object, BuildError> {
    kernel_exe_with(Cpu::Adsp2146x, &[])
}

// TRLC-LINKS: REQ-TC-031
/// The kernel for `cpu` assembled with preprocessor definitions (e.g. `DDR2_WAIT_MASK`).
pub fn kernel_exe_with(cpu: Cpu, defines: &[(String, String)]) -> Result<Object, BuildError> {
    let opts = sharc_as::Options {
        cpu,
        defines: defines.to_vec(),
        ..Default::default()
    };
    let (obj, d) = sharc_as::assemble_str("spi_slave.s", SOURCE, &opts);
    let obj = obj
        .ok_or_else(|| BuildError(format!("kernel does not assemble: {}", d.errors.join("; "))))?;
    let mem =
        sharc_ld::memory::MemoryMap::parse(&memory(cpu)).map_err(|e| BuildError(e.to_string()))?;
    let out = sharc_ld::link(
        &[sharc_ld::Input {
            name: "spi_slave.o".into(),
            obj,
        }],
        &mem,
        &sharc_ld::Options {
            entry: Some("ivt".into()),
        },
    )
    .map_err(|e| BuildError(format!("kernel does not link: {e}")))?;
    let end = out
        .exe
        .symbols
        .iter()
        .find(|s| s.name == "kernel_end")
        .map(|s| s.value)
        .ok_or_else(|| BuildError("kernel_end missing".into()))?;
    if end > crate::build::ivt_start(out.exe.flags) + SCRATCH_OFFSET {
        return Err(BuildError(format!(
            "kernel code ends at {end:#x}, overlapping its scratch area"
        )));
    }
    Ok(out.exe)
}

// TRLC-LINKS: REQ-TC-031
/// The 384 packed kernel words of the ADSP-2146x.
pub fn kernel_words() -> Result<Vec<u32>, BuildError> {
    kernel_from_exe(&kernel_exe()?)
}

// TRLC-LINKS: REQ-TC-031
/// Kernel words for the processor in an executable's `e_flags` and a stream with external
/// memory init (its DDR2STAT0 check, if overridden).
pub fn kernel_words_for(
    e_flags: u32,
    ext: Option<&crate::ext::ExtInit>,
) -> Result<Vec<u32>, BuildError> {
    let cpu = match Cpu::from_elf_flags(e_flags) {
        Some(c) if c.chip().boot.is_some() => c,
        _ => {
            return Err(BuildError(format!(
                "no SPI boot kernel for processor family {} (e_flags)",
                e_flags & 0xFF
            )))
        }
    };
    let mut d = Vec::new();
    if ext.is_some_and(|x| x.sdram) {
        d.push(("SDRAM_BOOT".into(), "1".into()));
    }
    if let Some((m, v)) = ext.and_then(|x| x.wait) {
        d.push(("DDR2_WAIT_MASK".to_string(), format!("{m:#x}")));
        d.push(("DDR2_WAIT_VALUE".to_string(), format!("{v:#x}")));
    }
    kernel_from_exe(&kernel_exe_with(cpu, &d)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sharc_isa::{decode, Space};

    // TRLC-LINKS: REQ-TC-031
    #[test]
    fn kernel_builds_and_has_boot_vectors() {
        let exe = kernel_exe().unwrap();
        let ivt = &exe.sections[0];
        assert_eq!(ivt.addr, 0x8C000);
        let dis = |k: usize| decode(ivt.data[k], Space::Isa).unwrap().to_string();
        assert_eq!(dis(4), "NOP");
        assert!(dis(5).starts_with("JUMP 0x8C034"), "{}", dis(5));
        assert_eq!(dis(0x30), "RTI");
        let w = kernel_words().unwrap();
        assert_eq!(w.len(), 384);
        let end = exe
            .symbols
            .iter()
            .find(|s| s.name == "kernel_end")
            .unwrap()
            .value;
        eprintln!("kernel: {} instructions", end - 0x8C000);
    }
}
