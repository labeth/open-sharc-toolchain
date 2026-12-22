// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
// libsharc-rt start-up code and interrupt dispatch for SHARC+ (ADSP-2156x, -mcpu=adsp-2156x;
// docs/abi.md, docs/sharc-plus.md). SHARC+ Core Programming Reference rev 1.5 ("PRM") and
// ADSP-2156x Hardware Reference ("HWR").
//
// Interrupt vector table: 32 vectors of 4 instructions (PRM Table 4-46 pp. 4-71..4-73), in
// section .ivt (L1 block 0, 0x90000 by mem/adsp21569.mem), used once _start sets
// CMMR_SYSCTL.IIVT (until then the IVT is in the L2 boot ROM, PRM Table 4-47 p. 4-73). Every
// interrupt pushes the status stack itself and RTI pops it (PRM 4-73..4-74), so the vectors
// only jump to their entry stub, which leaves SIMD mode, pushes R0, loads the interrupt number
// and enters the common dispatcher, which calls the C handler registered with
// sharc_install_isr(). SECI (15) is dispatched further by source ID in sec.c.
//
// The boot ROM starts the application at the entry of the first boot block (HWR 40-65,
// RCU_SVECT0); sharc-ldr's ROM stream names _start there.

    .section .ivt;
    .global __sharc_ivt;
__sharc_ivt:
// 0 EMUI
    NOP;
    NOP;
    NOP;
    RTI;
// 1 RSTI
    NOP;
    JUMP _start;
    NOP;
    NOP;
// 2 reserved
    JUMP __sharc_vec_2;
    NOP;
    NOP;
    NOP;
// 3 PARI
    JUMP __sharc_vec_3;
    NOP;
    NOP;
    NOP;
// 4 ILOPI
    JUMP __sharc_vec_4;
    NOP;
    NOP;
    NOP;
// 5 CB7I
    JUMP __sharc_vec_5;
    NOP;
    NOP;
    NOP;
// 6 IICDI
    JUMP __sharc_vec_6;
    NOP;
    NOP;
    NOP;
// 7 SOVFI
    JUMP __sharc_vec_7;
    NOP;
    NOP;
    NOP;
// 8 ILADI
    JUMP __sharc_vec_8;
    NOP;
    NOP;
    NOP;
// 9 reserved
    JUMP __sharc_vec_9;
    NOP;
    NOP;
    NOP;
// 10 reserved
    JUMP __sharc_vec_10;
    NOP;
    NOP;
    NOP;
// 11 TMZHI
    JUMP __sharc_vec_11;
    NOP;
    NOP;
    NOP;
// 12 BKPI
    JUMP __sharc_vec_12;
    NOP;
    NOP;
    NOP;
// 13 FIRI
    JUMP __sharc_vec_13;
    NOP;
    NOP;
    NOP;
// 14 IIRI
    JUMP __sharc_vec_14;
    NOP;
    NOP;
    NOP;
// 15 SECI
    JUMP __sharc_vec_15;
    NOP;
    NOP;
    NOP;
// 16 reserved
    JUMP __sharc_vec_16;
    NOP;
    NOP;
    NOP;
// 17 reserved
    JUMP __sharc_vec_17;
    NOP;
    NOP;
    NOP;
// 18 reserved
    JUMP __sharc_vec_18;
    NOP;
    NOP;
    NOP;
// 19 reserved
    JUMP __sharc_vec_19;
    NOP;
    NOP;
    NOP;
// 20 RINSEQI
    JUMP __sharc_vec_20;
    NOP;
    NOP;
    NOP;
// 21 CB15I
    JUMP __sharc_vec_21;
    NOP;
    NOP;
    NOP;
// 22 TMZLI
    JUMP __sharc_vec_22;
    NOP;
    NOP;
    NOP;
// 23 FIXI
    JUMP __sharc_vec_23;
    NOP;
    NOP;
    NOP;
// 24 FLTOI
    JUMP __sharc_vec_24;
    NOP;
    NOP;
    NOP;
// 25 FLTUI
    JUMP __sharc_vec_25;
    NOP;
    NOP;
    NOP;
// 26 FLTII
    JUMP __sharc_vec_26;
    NOP;
    NOP;
    NOP;
// 27 EMULI
    JUMP __sharc_vec_27;
    NOP;
    NOP;
    NOP;
// 28 SFT0I
    JUMP __sharc_vec_28;
    NOP;
    NOP;
    NOP;
// 29 SFT1I
    JUMP __sharc_vec_29;
    NOP;
    NOP;
    NOP;
// 30 SFT2I
    JUMP __sharc_vec_30;
    NOP;
    NOP;
    NOP;
// 31 SFT3I
    JUMP __sharc_vec_31;
    NOP;
    NOP;
    NOP;

    .section .bss;
__sharc_bss_anchor:
    .space 1;

    .section .data;
    .global __sharc_exit_code;
__sharc_exit_code:
    .word 0;

    .section .text;
// Reset entry. Establishes the ABI machine state (docs/abi.md), enables the L1 caches and the
// SEC, clears .bss, calls main and stores its result in __sharc_exit_code, then idles.
// _start is weak: in a program with native 40-bit objects the linker adds imdw.s, whose
// _start makes their blocks 40 bits wide and continues at __sharc_start (docs/abi.md).
    .weak _start;
    .global __sharc_start;
    .type _start, @function;
_start:
__sharc_start:
    // MODE1 and MMASK as on the 2146x: the MODE1 bits are the same (PRM REGF_MODE1).
    MODE1 = 0x01010000;
    MMASK = 0x00E0A4FF;
    NOP;
    .abi_exempt all, "start-up: the constant M registers and zero L registers";
    M5 = 0;
    M6 = 1;
    M7 = -1;
    M13 = 0;
    M14 = 1;
    M15 = -1;
    L0 = 0;
    L1 = 0;
    L2 = 0;
    L3 = 0;
    L4 = 0;
    L5 = 0;
    L6 = 0;
    L7 = 0;
    L8 = 0;
    L9 = 0;
    L10 = 0;
    L11 = 0;
    L12 = 0;
    L13 = 0;
    L14 = 0;
    L15 = 0;
    .abi_exempt_end;
    // IVT in L1: CMMR_SYSCTL (core MMR 0x30024, PRM Table 35-1 p. 35-1) bit 2 IIVT (PRM
    // Table 30-8 p. 30-12).
    R0 = DM(0x30024);
    R0 = BSET R0 BY 2;
    DM(0x30024) = R0;
    NOP;
    // L1 caches: SHL1C_CFG (core MMR 0x3E000, PRM Table 35-5 p. 35-7) ICAEN (bit 0), DMCAEN
    // (8), PMCAEN (16), all three at 128 Kbit (size fields 0; PRM Table 33-2 pp. 33-2..33-4;
    // the D-caches only together with the I-cache). The next twelve instructions must not be
    // cache operations and must be 48-bit (PRM 8-9, "Programming Model for Changing Cache
    // Configuration"). The cache areas are left out of mem/adsp21569.mem.
    R0 = 0x00010101;
    DM(0x3E000) = R0;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    NOP;
    // Stack: I7 points at the next free word, the top of the stack region.
    .abi_exempt frame, "start-up: the initial stack";
    I7 = __stack_end;
    MODIFY(I7, -1);
    I6 = I7;
    .abi_exempt_end;
    // Clear .bss (normal words).
    I0 = __start_bss;
    R0 = __stop_bss;
    R1 = __start_bss;
    R0 = R0 - R1;
    R1 = 0;
    R0 = PASS R0;
    IF EQ JUMP .Lcrt_bss_done;
.Lcrt_bss:
    DM(I0, M6) = R1;
    R0 = R0 - 1;
    IF NE JUMP .Lcrt_bss;
.Lcrt_bss_done:
    // Alternate DAG registers of fast interrupt handlers (docs/abi.md), as on the 2146x.
    BIT SET MODE1 0x70;
    NOP;
    .abi_exempt mconst, "start-up: the alternate DAG registers get the same constants";
    M13 = 0;
    M14 = 1;
    M15 = -1;
    .abi_exempt_end;
    L0 = 0;
    L1 = 0;
    L2 = 0;
    L3 = 0;
    L8 = 0;
    L9 = 0;
    L10 = 0;
    L11 = 0;
    L12 = 0;
    L13 = 0;
    L14 = 0;
    L15 = 0;
    BIT CLR MODE1 0x70;
    NOP;
    // SEC: enabled, SECI dispatched by source ID (sec.c); SECI is core interrupt 15 (IMASK
    // bit 15, PRM Table 4-46 p. 4-72).
    CJUMP _sharc_sec_init (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    BIT SET IMASK 0x8000;
    // Enable interrupts (individual sources stay masked in IMASK and in the SEC).
    BIT SET MODE1 0x1000;
    NOP;
    CJUMP _main (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
    DM(__sharc_exit_code) = R0;
    .global __sharc_halt;
__sharc_halt:
    IDLE;
    JUMP __sharc_halt;

// Per-vector entries: the status stack is already pushed (MMASK applied); leave SIMD,
// broadcast, saturation, truncation and secondary-register modes before the first store,
// then enter the dispatcher with the interrupt number in R0 and the interrupted R0 pushed.
__sharc_vec_2:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 2;
    NOP;
__sharc_vec_3:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 3;
    NOP;
__sharc_vec_4:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 4;
    NOP;
__sharc_vec_5:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 5;
    NOP;
__sharc_vec_6:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 6;
    NOP;
__sharc_vec_7:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 7;
    NOP;
__sharc_vec_8:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 8;
    NOP;
__sharc_vec_9:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 9;
    NOP;
__sharc_vec_10:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 10;
    NOP;
__sharc_vec_11:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 11;
    NOP;
__sharc_vec_12:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 12;
    NOP;
__sharc_vec_13:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 13;
    NOP;
__sharc_vec_14:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 14;
    NOP;
__sharc_vec_15:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 15;
    NOP;
__sharc_vec_16:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 16;
    NOP;
__sharc_vec_17:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 17;
    NOP;
__sharc_vec_18:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 18;
    NOP;
__sharc_vec_19:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 19;
    NOP;
__sharc_vec_20:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 20;
    NOP;
__sharc_vec_21:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 21;
    NOP;
__sharc_vec_22:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 22;
    NOP;
__sharc_vec_23:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 23;
    NOP;
__sharc_vec_24:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 24;
    NOP;
__sharc_vec_25:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 25;
    NOP;
__sharc_vec_26:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 26;
    NOP;
__sharc_vec_27:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 27;
    NOP;
__sharc_vec_28:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 28;
    NOP;
__sharc_vec_29:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 29;
    NOP;
__sharc_vec_30:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 30;
    NOP;
__sharc_vec_31:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 31;
    NOP;

__sharc_dispatch:
    DM(I7, M7) = R1;
    DM(I7, M7) = R2;
    DM(I7, M7) = R4;
    DM(I7, M7) = R8;
    DM(I7, M7) = R12;
    R1 = I4;
    DM(I7, M7) = R1;
    DM(I7, M7) = I12;
    DM(I7, M7) = I13;
    R1 = M4;
    DM(I7, M7) = R1;
    DM(I7, M7) = M12;
    R1 = L0;
    DM(I7, M7) = R1;
    L0 = 0;
    R1 = L1;
    DM(I7, M7) = R1;
    L1 = 0;
    R1 = L2;
    DM(I7, M7) = R1;
    L2 = 0;
    R1 = L3;
    DM(I7, M7) = R1;
    L3 = 0;
    R1 = L4;
    DM(I7, M7) = R1;
    L4 = 0;
    R1 = L5;
    DM(I7, M7) = R1;
    L5 = 0;
    DM(I7, M7) = L8;
    L8 = 0;
    DM(I7, M7) = L9;
    L9 = 0;
    DM(I7, M7) = L10;
    L10 = 0;
    DM(I7, M7) = L11;
    L11 = 0;
    DM(I7, M7) = L12;
    L12 = 0;
    DM(I7, M7) = L13;
    L13 = 0;
    DM(I7, M7) = L14;
    L14 = 0;
    DM(I7, M7) = L15;
    L15 = 0;
    R1 = MR0F;
    DM(I7, M7) = R1;
    R1 = MR1F;
    DM(I7, M7) = R1;
    R1 = MR2F;
    DM(I7, M7) = R1;
    R1 = MR0B;
    DM(I7, M7) = R1;
    R1 = MR1B;
    DM(I7, M7) = R1;
    R1 = MR2B;
    DM(I7, M7) = R1;
    // handler = __sharc_isr_table[irq]
    I4 = __sharc_isr_table;
    M4 = R0;
    R1 = DM(M4, I4);
    R1 = PASS R1;
    IF EQ JUMP .Ldisp_none;
    I13 = R1;
    R4 = R0;
    R2 = I6;
    I6 = I7;
    JUMP (M13, I13) (DB);
    DM(I7, M7) = R2;
    DM(I7, M7) = PC;
.Ldisp_none:
    R1 = DM(1, I7);
    MR2B = R1;
    R1 = DM(2, I7);
    MR1B = R1;
    R1 = DM(3, I7);
    MR0B = R1;
    R1 = DM(4, I7);
    MR2F = R1;
    R1 = DM(5, I7);
    MR1F = R1;
    R1 = DM(6, I7);
    MR0F = R1;
    MODIFY(I7, 6);
    MODIFY(I7, 1);
    L15 = DM(0, I7);
    MODIFY(I7, 1);
    L14 = DM(0, I7);
    MODIFY(I7, 1);
    L13 = DM(0, I7);
    MODIFY(I7, 1);
    L12 = DM(0, I7);
    MODIFY(I7, 1);
    L11 = DM(0, I7);
    MODIFY(I7, 1);
    L10 = DM(0, I7);
    MODIFY(I7, 1);
    L9 = DM(0, I7);
    MODIFY(I7, 1);
    L8 = DM(0, I7);
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L5 = R1;
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L4 = R1;
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L3 = R1;
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L2 = R1;
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L1 = R1;
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    L0 = R1;
    MODIFY(I7, 1);
    M12 = DM(0, I7);
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    M4 = R1;
    MODIFY(I7, 1);
    I13 = DM(0, I7);
    MODIFY(I7, 1);
    I12 = DM(0, I7);
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    I4 = R1;
    MODIFY(I7, 1);
    R12 = DM(0, I7);
    MODIFY(I7, 1);
    R8 = DM(0, I7);
    MODIFY(I7, 1);
    R4 = DM(0, I7);
    MODIFY(I7, 1);
    R2 = DM(0, I7);
    MODIFY(I7, 1);
    R1 = DM(0, I7);
    MODIFY(I7, 1);
    R0 = DM(0, I7);
    // RTI pops the status stack on SHARC+ (PRM 4-74)
    RTI;
