// SPDX-License-Identifier: MIT
// Start-up code of a program with native 40-bit objects (`__dm40`, `__pm40`; docs/abi.md,
// "Native 40-bit objects"). The linker adds this member to such a program only; its _start
// replaces crt0's weak one, so the reset vector and the entry come here first.
//
// SYSCTL bits 9-12 (IMDW0-3) make every data-register access to an internal memory block 40
// bits wide (PGR 7-20; on SHARC+ the same bits of CMMR_SYSCTL, PRM Table 35-1). The linker
// defines __sharc_imdw as the bits of the blocks it placed 40-bit data in. The register is
// read, changed and written: its other bits (IIVT: where the vector table is) stay. A
// write acts after the next instruction (PGR 4-109), on SHARC+ after the second.

    .section .text;
    .align 4;               // the ADSP-2156x boot ROM takes an entry divisible by 4 (HWR 40-39)
    .global __sharc_imdw_init;
    .global _start;
    .type _start, @function;
__sharc_imdw_init:
_start:
    R0 = DM(0x30024);
    R1 = __sharc_imdw;
    R0 = R0 OR R1;
    DM(0x30024) = R0;
    NOP;
    NOP;
    JUMP __sharc_start;
    .size _start, . - _start;
