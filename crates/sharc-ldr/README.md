# sharc-ldr

Boot-stream builder and verifier for ADSP-2146x SPI-slave boot.

    sharc-ldr build app.elf -o app.ldr [--kernel K.elf | --no-kernel] [--format bin|hex] [--min-zero-run N]
    sharc-ldr walk app.ldr [--no-kernel] [--format bin|hex]

Stream = kernel (256 instructions = 384 words, HWR 24-15) + blocks + FINAL_INIT (IVT,
384 words). Each block: tag, count, address (loader manual 5-23); tags per Table 5-12;
INIT_L48 / INIT_L16 padded to an even count with the original count in the header, packing per
Tables 5-13..5-15 (also HWR Figure 24-4). FINAL_INIT per 5-29: the instruction at the SPI vector
(IVT+0x30, P1I) is saved in the header (count = 16 LSBs << 16, address = 32 MSBs), RTI is put
there and the self-modifying patch instruction 0x39732D802000 at IVT+4. Files are
little-endian 32-bit words (the LSB-first SPI order).

Builder: sections are emitted in executable order with logical addresses and counts in the
section's own view; NOBITS and zero runs >= `--min-zero-run` (default 16) words become ZERO
blocks; INIT payloads are split at 0x7FFE words and ZERO counts at 0xFFFC (our limits).

Walker/verifier: lists every block (offset, tag, count, address, payload), checks tags,
truncation, payload lengths, trailing data after FINAL_INIT, the FINAL_INIT patches; non-zero
padding is reported as a note. Private self-check (outside this repo): the walker reproduces a
reference walk of a production stream exactly.

Boot kernel: our own, `kernel/spi_slave.s`, written in our assembler from the loader manual's
and HWR's descriptions, assembled and linked at run time by `sharc-ldr` (default; `--kernel
K.elf` takes another linked 256-instruction kernel at 0x8C000). It receives headers and
word-aligned payload by SPI DMA straight into place and the rest (IOP/external addresses, odd
short/instruction starts, padded last words) through a bounce buffer in its own IVT memory with
core stores in the block's view; FINAL_INIT follows listing 5-3 (IMDW0 set for the patch, RTI at
the P1I vector, self-modifying reset vector). The builder starts 48-bit blocks at even
instruction offsets so they take the DMA path.

End-to-end test (`tests/boot_sim.rs`): assemble -> link -> build -> SPI-slave boot in the
simulator (`sharc` core + `adsp2146x` SPI boot); every section is in memory afterwards, the
FINAL_INIT sequence restores the IVT and the application runs and produces its results.

External memory: `--ext-init FILE` (syntax in `src/ext.rs`; values from the user's DDR2 part,
fields per HWR 4-80..4-90 and A-49..A-55, RDIV from the formula on 4-82) makes the loader emit
INIT_L32 blocks to DDR2RRC, EPCTL, DDR2CTL1-5 and DDR2CTL0 (+DDR2PSS) first, then a padding
block received by DMA into internal memory that a later block overwrites (SPI slave has no flow
control while the controller powers up); the kernel then waits for DDR2STAT0 to report the
power-up and DLL calibration done (table A-24) before the next block. External data is stored
with core writes. ISA code in DDR2 (`.exttext`, bank 0 ISA addresses 0x200000-0x5FFFFF): ISA
address L is 16-bit locations 3L..3L+2 (HWR 4-44, table 4-9), so the loader writes instruction
pairs as data words at 3L/2 (the linker keeps such sections in whole pairs).

Not modelled: SPI master / PROM initial word (0xA5), multi-processor (MULTI_PROC) streams,
compression, 8/16-bit host packing (32-bit host only), external-memory tags.
