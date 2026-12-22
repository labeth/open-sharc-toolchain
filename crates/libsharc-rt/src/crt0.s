// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
// libsharc-rt start-up code and interrupt dispatch for the ADSP-2146x (docs/abi.md).
//
// Interrupt vector table: 42 vectors of 4 instructions (PGR Table B-2, B-2..B-4), placed in
// section .ivt (0x8C000 by the default memory map). The boot stream's final-init block
// rewrites instruction 4 (the reset vector), so it is a NOP and instruction 5 jumps to
// _start (loader manual, final init).
//
// Every vector except EMUI (0) and RSTI (1) pushes the status stack and jumps to its entry
// stub, which leaves SIMD mode, pushes R0, loads the interrupt number and enters the common
// dispatcher, which calls the C handler registered with sharc_install_isr().

    .section .ivt;
    .global __sharc_ivt;
__sharc_ivt:
// 0 EMUI: emulator, not used.
    NOP;
    NOP;
    NOP;
    RTI;
// 1 RSTI
    NOP;
    JUMP _start;
    NOP;
    NOP;
// 2 IICDI
    PUSH STS;
    JUMP __sharc_vec_2;
    NOP;
    NOP;
// 3 SOVFI
    PUSH STS;
    JUMP __sharc_vec_3;
    NOP;
    NOP;
// 4 TMZHI
    PUSH STS;
    JUMP __sharc_vec_4;
    NOP;
    NOP;
// 5 SPERRI
    PUSH STS;
    JUMP __sharc_vec_5;
    NOP;
    NOP;
// 6 BKPI
    PUSH STS;
    JUMP __sharc_vec_6;
    NOP;
    NOP;
// 7 reserved
    PUSH STS;
    JUMP __sharc_vec_7;
    NOP;
    NOP;
// 8 IRQ2I
    PUSH STS;
    JUMP __sharc_vec_8;
    NOP;
    NOP;
// 9 IRQ1I
    PUSH STS;
    JUMP __sharc_vec_9;
    NOP;
    NOP;
// 10 IRQ0I
    PUSH STS;
    JUMP __sharc_vec_10;
    NOP;
    NOP;
// 11 P0I
    PUSH STS;
    JUMP __sharc_vec_11;
    NOP;
    NOP;
// 12 P1I
    PUSH STS;
    JUMP __sharc_vec_12;
    NOP;
    NOP;
// 13 P2I
    PUSH STS;
    JUMP __sharc_vec_13;
    NOP;
    NOP;
// 14 P3I
    PUSH STS;
    JUMP __sharc_vec_14;
    NOP;
    NOP;
// 15 P4I
    PUSH STS;
    JUMP __sharc_vec_15;
    NOP;
    NOP;
// 16 P5I
    PUSH STS;
    JUMP __sharc_vec_16;
    NOP;
    NOP;
// 17 P6I
    PUSH STS;
    JUMP __sharc_vec_17;
    NOP;
    NOP;
// 18 P7I
    PUSH STS;
    JUMP __sharc_vec_18;
    NOP;
    NOP;
// 19 P8I
    PUSH STS;
    JUMP __sharc_vec_19;
    NOP;
    NOP;
// 20 P9I
    PUSH STS;
    JUMP __sharc_vec_20;
    NOP;
    NOP;
// 21 P10I
    PUSH STS;
    JUMP __sharc_vec_21;
    NOP;
    NOP;
// 22 P11I
    PUSH STS;
    JUMP __sharc_vec_22;
    NOP;
    NOP;
// 23 P12I
    PUSH STS;
    JUMP __sharc_vec_23;
    NOP;
    NOP;
// 24 P13I
    PUSH STS;
    JUMP __sharc_vec_24;
    NOP;
    NOP;
// 25 P14I
    PUSH STS;
    JUMP __sharc_vec_25;
    NOP;
    NOP;
// 26 P15I
    PUSH STS;
    JUMP __sharc_vec_26;
    NOP;
    NOP;
// 27 P16I
    PUSH STS;
    JUMP __sharc_vec_27;
    NOP;
    NOP;
// 28 P17I
    PUSH STS;
    JUMP __sharc_vec_28;
    NOP;
    NOP;
// 29 P18I
    PUSH STS;
    JUMP __sharc_vec_29;
    NOP;
    NOP;
// 30 CB7I
    PUSH STS;
    JUMP __sharc_vec_30;
    NOP;
    NOP;
// 31 CB15I
    PUSH STS;
    JUMP __sharc_vec_31;
    NOP;
    NOP;
// 32 TMZLI
    PUSH STS;
    JUMP __sharc_vec_32;
    NOP;
    NOP;
// 33 FIXI
    PUSH STS;
    JUMP __sharc_vec_33;
    NOP;
    NOP;
// 34 FLTOI
    PUSH STS;
    JUMP __sharc_vec_34;
    NOP;
    NOP;
// 35 FLTUI
    PUSH STS;
    JUMP __sharc_vec_35;
    NOP;
    NOP;
// 36 FLTII
    PUSH STS;
    JUMP __sharc_vec_36;
    NOP;
    NOP;
// 37 EMULI
    PUSH STS;
    JUMP __sharc_vec_37;
    NOP;
    NOP;
// 38 SFT0I
    PUSH STS;
    JUMP __sharc_vec_38;
    NOP;
    NOP;
// 39 SFT1I
    PUSH STS;
    JUMP __sharc_vec_39;
    NOP;
    NOP;
// 40 SFT2I
    PUSH STS;
    JUMP __sharc_vec_40;
    NOP;
    NOP;
// 41 SFT3I
    PUSH STS;
    JUMP __sharc_vec_41;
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
// Reset entry. Establishes the ABI machine state (docs/abi.md), clears .bss, calls main and
// stores its result in __sharc_exit_code, then idles.
// _start is weak: in a program with native 40-bit objects the linker adds imdw.s, whose
// _start makes their blocks 40 bits wide and continues at __sharc_start (docs/abi.md).
    .weak _start;
    .global __sharc_start;
    .type _start, @function;
_start:
__sharc_start:
    // MODE1: CBUFEN (bit 24) and RND32 (bit 16) set; everything else clear: no
    // saturation, round to nearest, SISD, primary registers, interrupts disabled
    // (PGR Table A-1).
    MODE1 = 0x01010000;
    // Pushing the status stack clears BDCST1 (23), BDCST9 (22), PEYEN (21), ALUSAT (13),
    // TRUNC (15), BR0 (1),
    // BR8 (0) and the secondary-register selections SRCU (2), SRD1H (3), SRD1L (4),
    // SRD2H (5), SRD2L (6), SRRFH (7), SRRFL (10), so handlers start in the ABI mode.
    MMASK = 0x00E0A4FF;
    NOP;
    // Start-up sets the registers the ABI then keeps fixed (sharc-loopcheck's ABI check).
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
    // Interrupt vector table in internal RAM (SYSCTL.IIVT, bit 2; HWR 7-27: the default for
    // all boot modes, set here as well for loads that do not go through the boot kernel).
    // SYSCTL is the IOP register at 0x30024 (HWR B-1); one cycle of effect latency.
    R0 = DM(0x30024);
    R0 = BSET R0 BY 2;
    DM(0x30024) = R0;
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
    // Alternate DAG registers used by fast interrupt handlers (docs/abi.md): DAG1 low half
    // and both DAG2 halves (SRD1L, SRD2H, SRD2L: MODE1 bits 4-6, PGR A-4) get the same
    // constant M registers and zero L registers. One instruction of latency after the MODE1
    // write (PGR 6-29).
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
    // Enable interrupts (individual sources stay masked in IMASK/LIRPTL).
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
// broadcast, saturation, truncation and secondary-register modes before the first store
// (in SIMD mode a store also writes the PEy complement into the next word, PGR 3-41;
// BDCST9/BDCST1 are MODE1 bits 22/23, PGR Table A-1), then enter the dispatcher with the
// interrupt number in R0 and the interrupted R0 pushed. POP STS restores MODE1.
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
__sharc_vec_32:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 32;
    NOP;
__sharc_vec_33:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 33;
    NOP;
__sharc_vec_34:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 34;
    NOP;
__sharc_vec_35:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 35;
    NOP;
__sharc_vec_36:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 36;
    NOP;
__sharc_vec_37:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 37;
    NOP;
__sharc_vec_38:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 38;
    NOP;
__sharc_vec_39:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 39;
    NOP;
__sharc_vec_40:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 40;
    NOP;
__sharc_vec_41:
    BIT CLR MODE1 0x00E0A4FF;
    BIT SET MODE1 0x01010000;
    NOP;
    DM(I7, M7) = R0;
    JUMP __sharc_dispatch (DB);
    R0 = 41;
    NOP;

// Common interrupt dispatcher. Entry: status stack pushed, ABI MODE1 bits set, R0 = interrupt
// number, the interrupted R0 pushed.
// Saves the caller-saved state (docs/abi.md), clears every L register so compiled code sees
// linear DAGs, and calls handler(irq) from __sharc_isr_table if one is installed.
// DAG1 registers go through R1 (saved first, restored last): a DAG1 register is not the data
// of an I7 access (same DAG, PGR 9-13, 9-56, 6-15; sharc-as rule R1).
    .global __sharc_dispatch;
    .type __sharc_dispatch, @function;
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
    POP STS;
    RTI;
