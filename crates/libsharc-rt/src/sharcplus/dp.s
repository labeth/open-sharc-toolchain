// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
// libsharc-rt for SHARC+ (-mcpu=adsp-2156x): the binary64 helpers of -fdouble64 that the
// SHARC+ core computes natively (SHARC+ Core Programming Reference rev 1.5, "PRM", Table 3-13
// pp. 3-23..3-25), replacing their softdouble.c versions; the others (division, square root,
// 64-bit integer and fixed-point conversions) stay in softdouble.c.
//
// A double is a register pair Fx:y, high word in the odd register (PRM 3-25). The ABI
// (docs/abi.md) passes a double in R4 (low) and R8 (high), a second one on the stack at
// DM(1, I6) (low) and DM(2, I6) (high), and returns it in R0 (low) and R1 (high), which is
// F1:0. Pairs other than F1:0 have a callee-saved odd half; F5:4 is used with R5 saved.
//
// Not the bits of softdouble.c: the hardware flushes denormal inputs and results to zero,
// returns all ones for a NaN input and rounds per MODE1.TRUNC (PRM 3-23, ch. 20); the sir
// interpreter models softdouble (docs/open-questions.md #sp-double).

    .section .text;

// double __sharc_dadd(double a, double b): F1:0 = F5:4 + F1:0 (PRM 20-22).
    .global __sharc_dadd;
    .type __sharc_dadd, @function;
__sharc_dadd:
    DM(I7, M7) = R5;
    R0 = DM(1, I6);
    R1 = DM(2, I6);
    R5 = R8;
    I12 = DM(-1, I6);
    F1:0 = F5:4 + F1:0;
    R5 = DM(-2, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_dadd, . - __sharc_dadd;

// double __sharc_dsub(double a, double b): F1:0 = F5:4 - F1:0 (PRM 20-23).
    .global __sharc_dsub;
    .type __sharc_dsub, @function;
__sharc_dsub:
    DM(I7, M7) = R5;
    R0 = DM(1, I6);
    R1 = DM(2, I6);
    R5 = R8;
    I12 = DM(-1, I6);
    F1:0 = F5:4 - F1:0;
    R5 = DM(-2, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_dsub, . - __sharc_dsub;

// double __sharc_dmul(double a, double b): F1:0 = F5:4 * F1:0 (PRM 23-2; MRF or MRB is
// scratch, PRM 3-25, both caller-saved).
    .global __sharc_dmul;
    .type __sharc_dmul, @function;
__sharc_dmul:
    DM(I7, M7) = R5;
    R0 = DM(1, I6);
    R1 = DM(2, I6);
    R5 = R8;
    I12 = DM(-1, I6);
    F1:0 = F5:4 * F1:0;
    R5 = DM(-2, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_dmul, . - __sharc_dmul;

// double __sharc_f2d(float f): F1:0 = CVT F4 (PRM 20-35).
    .global __sharc_f2d;
    .type __sharc_f2d, @function;
__sharc_f2d:
    I12 = DM(-1, I6);
    F1:0 = CVT F4;
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_f2d, . - __sharc_f2d;

// float __sharc_d2f(double a): F0 = CVT F5:4 (PRM 20-36).
    .global __sharc_d2f;
    .type __sharc_d2f, @function;
__sharc_d2f:
    DM(I7, M7) = R5;
    R5 = R8;
    I12 = DM(-1, I6);
    F0 = CVT F5:4;
    R5 = DM(-2, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_d2f, . - __sharc_d2f;

// double __sharc_i2d(int v): F1:0 = FLOAT R4 (PRM 20-33).
    .global __sharc_i2d;
    .type __sharc_i2d, @function;
__sharc_i2d:
    I12 = DM(-1, I6);
    F1:0 = FLOAT R4;
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_i2d, . - __sharc_i2d;

// int __sharc_d2i(double a): R0 = TRUNC F5:4, rounding toward zero as C requires (PRM 20-30).
    .global __sharc_d2i;
    .type __sharc_d2i, @function;
__sharc_d2i:
    DM(I7, M7) = R5;
    R5 = R8;
    I12 = DM(-1, I6);
    R0 = TRUNC F5:4;
    R5 = DM(-2, I6);
    JUMP (M14, I12) (DB);
    NOP;
    RFRAME;
    .size __sharc_d2i, . - __sharc_d2i;
