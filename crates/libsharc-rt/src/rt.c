// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt: run-time helpers called by sharc-cc (docs/abi.md "Run-time helper
 * routines") and a minimal string library.
 *
 * Every helper computes exactly the bits that the sir interpreter defines for the
 * operation it implements (sir::arith, sir::interp::convert); the test suite checks this
 * in the simulator. C identifiers get a leading underscore in assembly, so the C function
 * `_sharc_udiv` is the assembly symbol `__sharc_udiv`.
 *
 * The helpers must not use the operations they implement: no `/` or `%`, no 64-bit
 * multiply, divide, shift or comparison, no float division or square root.
 */

typedef unsigned int u32;
typedef int i32;
typedef unsigned long long u64;
typedef long long i64;

/* A 64-bit value and its two words, least significant first (docs/abi.md). */
typedef union {
    u64 v;
    u32 w[2];
} w64;

typedef union {
    float f;
    u32 u;
} fbits;

/* ------------------------------------------------------------------ 32-bit division */

/* Restoring division. x / 0 gives all ones with remainder x. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) static u32 udivmod(u32 n, u32 d, u32 *rem)
{
    u32 q = 0, r = 0;
    int i;
    if (d == 0) {
        *rem = n;
        return 0xFFFFFFFFu;
    }
    for (i = 31; i >= 0; i--) {
        u32 top = r >> 31;
        r = (r << 1) | ((n >> i) & 1u);
        q = q << 1;
        if (top || r >= d) {
            r = r - d;
            q = q | 1u;
        }
    }
    *rem = r;
    return q;
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) u32 _sharc_udiv(u32 x, u32 y)
{
    u32 r;
    return udivmod(x, y, &r);
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) u32 _sharc_urem(u32 x, u32 y)
{
    u32 r;
    udivmod(x, y, &r);
    return r;
}

/* Magnitudes, then C signs: the quotient is negative when the signs differ, the
 * remainder has the sign of the dividend. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) i32 _sharc_sdiv(i32 x, i32 y)
{
    u32 r;
    u32 ax = x < 0 ? 0u - (u32)x : (u32)x;
    u32 ay = y < 0 ? 0u - (u32)y : (u32)y;
    u32 q = udivmod(ax, ay, &r);
    if ((x < 0) != (y < 0))
        q = 0u - q;
    return (i32)q;
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) i32 _sharc_srem(i32 x, i32 y)
{
    u32 r;
    u32 ax = x < 0 ? 0u - (u32)x : (u32)x;
    u32 ay = y < 0 ? 0u - (u32)y : (u32)y;
    udivmod(ax, ay, &r);
    if (x < 0)
        r = 0u - r;
    return (i32)r;
}

/* ------------------------------------------------------------------ 64-bit integers */

// TRLC-LINKS: REQ-TC-217
int _sharc_ucmp64(u64 a, u64 b)
{
    w64 x, y;
    x.v = a;
    y.v = b;
    if (x.w[1] != y.w[1])
        return x.w[1] < y.w[1] ? -1 : 1;
    if (x.w[0] != y.w[0])
        return x.w[0] < y.w[0] ? -1 : 1;
    return 0;
}

// TRLC-LINKS: REQ-TC-217
int _sharc_scmp64(i64 a, i64 b)
{
    w64 x, y;
    x.v = (u64)a;
    y.v = (u64)b;
    if (x.w[1] != y.w[1])
        return (i32)x.w[1] < (i32)y.w[1] ? -1 : 1;
    if (x.w[0] != y.w[0])
        return x.w[0] < y.w[0] ? -1 : 1;
    return 0;
}

/* Shift counts are taken modulo 64. */
// TRLC-LINKS: REQ-TC-217
u64 _sharc_shl64(u64 a, int n)
{
    w64 x, r;
    x.v = a;
    n = n & 63;
    if (n == 0)
        return a;
    if (n >= 32) {
        r.w[1] = x.w[0] << (n - 32);
        r.w[0] = 0;
    } else {
        r.w[1] = (x.w[1] << n) | (x.w[0] >> (32 - n));
        r.w[0] = x.w[0] << n;
    }
    return r.v;
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_lshr64(u64 a, int n)
{
    w64 x, r;
    x.v = a;
    n = n & 63;
    if (n == 0)
        return a;
    if (n >= 32) {
        r.w[0] = x.w[1] >> (n - 32);
        r.w[1] = 0;
    } else {
        r.w[0] = (x.w[0] >> n) | (x.w[1] << (32 - n));
        r.w[1] = x.w[1] >> n;
    }
    return r.v;
}

// TRLC-LINKS: REQ-TC-217
i64 _sharc_ashr64(i64 a, int n)
{
    w64 x, r;
    x.v = (u64)a;
    n = n & 63;
    if (n == 0)
        return a;
    if (n >= 32) {
        r.w[0] = (u32)((i32)x.w[1] >> (n - 32));
        r.w[1] = (u32)((i32)x.w[1] >> 31);
    } else {
        r.w[0] = (x.w[0] >> n) | (x.w[1] << (32 - n));
        r.w[1] = (u32)((i32)x.w[1] >> n);
    }
    return (i64)r.v;
}

/* Kept for objects compiled before 64-bit multiplication was inline. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) u64 _sharc_mul64(u64 a, u64 b)
{
    return a * b;
}

/* 64-bit restoring division; x / 0 gives all ones with remainder x. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) static u64 udivmod64(u64 n, u64 d, u64 *rem)
{
    w64 nn, dd, q, r;
    int i;
    nn.v = n;
    dd.v = d;
    if ((dd.w[0] | dd.w[1]) == 0) {
        *rem = n;
        return ~(u64)0;
    }
    q.v = 0;
    r.v = 0;
    for (i = 63; i >= 0; i--) {
        u32 top = r.w[1] >> 31;
        u32 bit = (i >= 32 ? nn.w[1] >> (i - 32) : nn.w[0] >> i) & 1u;
        r.w[1] = (r.w[1] << 1) | (r.w[0] >> 31);
        r.w[0] = (r.w[0] << 1) | bit;
        q.w[1] = (q.w[1] << 1) | (q.w[0] >> 31);
        q.w[0] = q.w[0] << 1;
        if (top || _sharc_ucmp64(r.v, dd.v) >= 0) {
            r.v = r.v - dd.v;
            q.w[0] = q.w[0] | 1u;
        }
    }
    *rem = r.v;
    return q.v;
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) u64 _sharc_udiv64(u64 x, u64 y)
{
    u64 r;
    return udivmod64(x, y, &r);
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) u64 _sharc_urem64(u64 x, u64 y)
{
    u64 r;
    udivmod64(x, y, &r);
    return r;
}

// TRLC-LINKS: REQ-TC-217
static int neg64(i64 x)
{
    w64 a;
    a.v = (u64)x;
    return (a.w[1] >> 31) != 0;
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) i64 _sharc_sdiv64(i64 x, i64 y)
{
    u64 r;
    int nx = neg64(x), ny = neg64(y);
    u64 ax = nx ? 0 - (u64)x : (u64)x;
    u64 ay = ny ? 0 - (u64)y : (u64)y;
    u64 q = udivmod64(ax, ay, &r);
    if (nx != ny)
        q = 0 - q;
    return (i64)q;
}

// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) i64 _sharc_srem64(i64 x, i64 y)
{
    u64 r;
    int nx = neg64(x), ny = neg64(y);
    u64 ax = nx ? 0 - (u64)x : (u64)x;
    u64 ay = ny ? 0 - (u64)y : (u64)y;
    udivmod64(ax, ay, &r);
    if (nx)
        r = 0 - r;
    return (i64)r;
}

/* ------------------------------------------------------------------ float helpers */

#define F_NAN 0xFFFFFFFFu

// TRLC-LINKS: REQ-TC-217
static u32 f_pack(u32 sign, int e, u32 m)
{
    /* m: 24-bit significand with the hidden bit; e: unbiased exponent. */
    if (e > 127)
        return sign | 0x7F800000u; /* round to nearest: infinity */
    if (e < -126)
        return sign; /* post-rounded tiny results flush to zero (PGR 11-24) */
    return sign | ((u32)(e + 127) << 23) | (m & 0x7FFFFFu);
}

/* Division with at least one special operand (sir::arith::fdiv): __sharc_fdiv (assembly
 * below) computes every quotient of two normal operands itself and jumps here only when a
 * biased exponent is 0 (zero; denormals flush) or 255 (infinity, NaN). Then the result is
 * NaN (a NaN operand, inf / inf, 0 / 0), +-infinity (inf / finite, x / 0) or +-zero
 * (0 / x, finite / inf), with no estimate or correction code: a timing analysis sees no
 * path through normal-operand arithmetic here. Not for two normal operands (it would
 * return zero). */
// TRLC-LINKS: REQ-TC-056, REQ-TC-217
float _sharc_fdiv_special(float a, float b)
{
    fbits x, y, r;
    u32 sign, ma, mb;
    int ea, eb;
    x.f = a;
    y.f = b;
    sign = (x.u ^ y.u) & 0x80000000u;
    ea = (int)((x.u >> 23) & 0xFFu);
    eb = (int)((y.u >> 23) & 0xFFu);
    ma = x.u & 0x7FFFFFu;
    mb = y.u & 0x7FFFFFu;
    if ((ea == 255 && ma) || (eb == 255 && mb) || (ea == 255 && eb == 255)
        || (ea == 0 && eb == 0))
        r.u = F_NAN;
    else if (ea == 255 || eb == 0)
        r.u = sign | 0x7F800000u;
    else /* ea == 0 or eb == 255 */
        r.u = sign;
    return r.f;
}

/* __sharc_fdiv(a in R4, b in R8) -> R0, for two normal operands (biased exponents 1-254;
 * otherwise it jumps to _sharc_fdiv_special with the arguments untouched). Correctly
 * rounded (sir::arith::fdiv):
 *   e = ea - eb; ma, mb the 24-bit significands; if ma < mb: ma = 2 ma, e = e - 1, so the
 *   quotient significand q = floor(ma 2^23 / mb) has 24 bits.
 *   Estimate: D = mb 2^-23 in [1, 2); RECIPS seed (8 bits, PGR 11-41) and two
 *   Newton-Raphson steps of the PGR 11-41 sequence give N / D with N = ma, about 1 ulp
 *   off; q0 = FIX of it (round to nearest).
 *   Exact remainder r = ma 2^23 - q0 mb (true value small, so the 32-bit products modulo
 *   2^32 are exact), corrected until 0 <= r < mb, which makes q = floor(...) exact whatever
 *   the seed's accuracy. |q0 - q| <= 7, so each correction loop runs at most 7 times
 *   (tests/fdiv_bound.rs in sharc-cc; measured worst 4). The subtraction may overflow (the operands are taken modulo
 *   2^32), and LT/GE then test AN xor AV (PGR table 4-37 note 2), so a PASS gives the
 *   sign of the wrapped difference.
 *   Round to nearest even: up iff 2 r - mb + (q & 1) > 0.
 *   Result: FLOAT q BY (e - 23) with the sign of a XOR b; FLOAT with a scale factor rounds
 *   the (exact, at most 25-bit) value, gives +-infinity on overflow and +-zero below the
 *   smallest normal (PGR 11-39), as f_pack does.
 * Registers: R0-R2, R4, R8, R12 (caller-saved); R3, R5 saved on the stack. */
asm(
"    .global __sharc_fdiv;\n"
"    .type __sharc_fdiv, @function;\n"
"__sharc_fdiv:\n"
"    R2 = FEXT R4 BY 23:8;\n"
"    R0 = FEXT R8 BY 23:8;\n"
"    R1 = 0xFD;\n"
"    R12 = R2 - 1;\n"
"    COMPU(R12, R1);\n"
"    IF GT JUMP __sharc_fdiv_special;\n"
"    R12 = R0 - 1;\n"
"    COMPU(R12, R1);\n"
"    IF GT JUMP __sharc_fdiv_special;\n"
"    R2 = R2 - R0, DM(I7, M7) = R3;\n"
"    R3 = R4 XOR R8, DM(I7, M7) = R5;\n"
"    I12 = DM(-1, I6);\n"
"    R1 = FEXT R4 BY 0:23;\n"
"    R1 = BSET R1 BY 23;\n"
"    R5 = FEXT R8 BY 0:23;\n"
"    R5 = BSET R5 BY 23;\n"
"    R0 = R2 - 1;\n"
"    COMPU(R1, R5);\n"
"    IF LT R1 = R1 + R1, R2 = R0;\n"
"    R12 = 0x3F800000;\n"
"    R12 = R12 OR FDEP R8 BY 0:23;\n"
"    F4 = FLOAT R1;\n"
"    R8 = 0x40000000;\n"
"    F0 = RECIPS F12;\n"
"    F12 = F0 * F12;\n"
"    F4 = F0 * F4, F0 = F8 - F12;\n"
"    F12 = F0 * F12;\n"
"    F4 = F0 * F4, F0 = F8 - F12;\n"
"    F4 = F0 * F4;\n"
"    R0 = FIX F4;\n"
"    R4 = LSHIFT R1 BY 23;\n"
"    R12 = R0 * R5 (SSI);\n"
"    R4 = R4 - R12;\n"
"    R4 = PASS R4;\n"
"    IF LT JUMP .L__sharc_fdiv_lo;\n"
"    COMP(R4, R5);\n"
"    IF GE JUMP .L__sharc_fdiv_hi;\n"
".L__sharc_fdiv_round:\n"
"    R12 = FEXT R0 BY 0:1;\n"
"    R4 = R4 + R4;\n"
"    R4 = R4 - R5;\n"
"    R4 = R4 + R12;\n"
"    IF GT R0 = R0 + 1;\n"
"    R12 = 0x17;\n"
"    R2 = R2 - R12;\n"
"    R3 = PASS R3;\n"
"    IF LT R0 = -R0;\n"
"    F0 = FLOAT R0 BY R2;\n"
"    R3 = DM(-2, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R5 = DM(-3, I6);\n"
"    RFRAME;\n"
/* Corrections, out of line: q0 too large (r < 0) or too small (r >= mb). */
".L__sharc_fdiv_lo:\n"
"    R0 = R0 - 1;\n"
"    R4 = R4 + R5;\n"
"    IF LT JUMP .L__sharc_fdiv_lo;\n"
"    JUMP .L__sharc_fdiv_round;\n"
".L__sharc_fdiv_hi:\n"
"    R0 = R0 + 1;\n"
"    R4 = R4 - R5;\n"
"    COMP(R4, R5);\n"
"    IF GE JUMP .L__sharc_fdiv_hi;\n"
"    JUMP .L__sharc_fdiv_round;\n"
"    .size __sharc_fdiv, . - __sharc_fdiv;\n"
);

/* Shared prologue and epilogue routines for -Os functions (sharc-cc frame.rs,
 * docs/abi.md "Shared save and restore"). The callee-saved data registers in the order
 * R3 R5 R6 R7 R9 R10 R11 R13 R14 R15 (sharc-cc mir::SHARED_SAVE); register k of that
 * order lives at DM(-2 - k, I6), as with inline saves.
 *   CALL __sharc_save_r<n> (after the prologue lowered I7): saves the first n, RTS.
 *   JUMP __sharc_restore_r<n> (instead of the return sequence): restores the first n and
 *   returns as the inline epilogue does (I12 = DM(-1, I6); JUMP (M14, I12) (DB); RFRAME).
 * Each entry falls through to the next smaller one. Uses no other register. */
asm(
"    .global __sharc_save_r10, __sharc_save_r9, __sharc_save_r8, __sharc_save_r7;\n"
"    .global __sharc_save_r6, __sharc_save_r5, __sharc_save_r4, __sharc_save_r3;\n"
"    .global __sharc_save_r2, __sharc_save_r1;\n"
"    .type __sharc_save_r10, @function;\n"
"__sharc_save_r10:\n"
"    DM(-11, I6) = R15;\n"
"__sharc_save_r9:\n"
"    DM(-10, I6) = R14;\n"
"__sharc_save_r8:\n"
"    DM(-9, I6) = R13;\n"
"__sharc_save_r7:\n"
"    DM(-8, I6) = R11;\n"
"__sharc_save_r6:\n"
"    DM(-7, I6) = R10;\n"
"__sharc_save_r5:\n"
"    DM(-6, I6) = R9;\n"
"__sharc_save_r4:\n"
"    DM(-5, I6) = R7;\n"
"__sharc_save_r3:\n"
"    DM(-4, I6) = R6;\n"
"__sharc_save_r2:\n"
"    DM(-3, I6) = R5;\n"
"__sharc_save_r1:\n"
"    RTS (DB);\n"
"    DM(-2, I6) = R3;\n"
"    NOP;\n"
"    .size __sharc_save_r10, . - __sharc_save_r10;\n"
"    .global __sharc_restore_r10, __sharc_restore_r9, __sharc_restore_r8;\n"
"    .global __sharc_restore_r7, __sharc_restore_r6, __sharc_restore_r5;\n"
"    .global __sharc_restore_r4, __sharc_restore_r3, __sharc_restore_r2;\n"
"    .global __sharc_restore_r1;\n"
"    .type __sharc_restore_r10, @function;\n"
"__sharc_restore_r10:\n"
"    R15 = DM(-11, I6);\n"
"__sharc_restore_r9:\n"
"    R14 = DM(-10, I6);\n"
"__sharc_restore_r8:\n"
"    R13 = DM(-9, I6);\n"
"__sharc_restore_r7:\n"
"    R11 = DM(-8, I6);\n"
"__sharc_restore_r6:\n"
"    R10 = DM(-7, I6);\n"
"__sharc_restore_r5:\n"
"    R9 = DM(-6, I6);\n"
"__sharc_restore_r4:\n"
"    R7 = DM(-5, I6);\n"
"__sharc_restore_r3:\n"
"    R6 = DM(-4, I6);\n"
"__sharc_restore_r2:\n"
"    R5 = DM(-3, I6);\n"
"__sharc_restore_r1:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R3 = DM(-2, I6);\n"
"    RFRAME;\n"
"    .size __sharc_restore_r10, . - __sharc_restore_r10;\n"
"    .global __sharc_restore_r0;\n"
"    .type __sharc_restore_r0, @function;\n"
"__sharc_restore_r0:\n"
"    I12 = DM(-1, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size __sharc_restore_r0, . - __sharc_restore_r0;\n"
);

/* The callee-saved index registers I0 I1 I2 I3 I5 I8 I9 I10 I11 I14 I15 (sharc-cc
 * mir::SHARED_ISAVE), register k at DM(-k, I4): the prologue sets I4 = I6 - 2 - n_r (just
 * below the data registers) and calls __sharc_save_i<n>; the epilogue sets I4 the same way
 * and calls __sharc_restore_i<n> before jumping to __sharc_restore_r<n_r>. A DAG1 register
 * cannot be the data of a DAG1 access ("the Ureg may not be from the same DAG as Ia",
 * PGR 9-13, 6-15), so I0-I3 and I5 go through R2; I8-I15 are stored directly. Uses I4 and
 * R2 (both caller-saved, free in a prologue and an epilogue). */
asm(
"    .global __sharc_save_i11, __sharc_save_i10, __sharc_save_i9, __sharc_save_i8;\n"
"    .global __sharc_save_i7, __sharc_save_i6, __sharc_save_i5, __sharc_save_i4;\n"
"    .global __sharc_save_i3, __sharc_save_i2, __sharc_save_i1;\n"
"    .type __sharc_save_i11, @function;\n"
"__sharc_save_i11:\n"
"    DM(-10, I4) = I15;\n"
"__sharc_save_i10:\n"
"    DM(-9, I4) = I14;\n"
"__sharc_save_i9:\n"
"    DM(-8, I4) = I11;\n"
"__sharc_save_i8:\n"
"    DM(-7, I4) = I10;\n"
"__sharc_save_i7:\n"
"    DM(-6, I4) = I9;\n"
"__sharc_save_i6:\n"
"    DM(-5, I4) = I8;\n"
"__sharc_save_i5:\n"
"    R2 = I5;\n"
"    DM(-4, I4) = R2;\n"
"__sharc_save_i4:\n"
"    R2 = I3;\n"
"    DM(-3, I4) = R2;\n"
"__sharc_save_i3:\n"
"    R2 = I2;\n"
"    DM(-2, I4) = R2;\n"
"__sharc_save_i2:\n"
"    R2 = I1;\n"
"    DM(-1, I4) = R2;\n"
"__sharc_save_i1:\n"
"    R2 = I0;\n"
"    RTS (DB);\n"
"    DM(0, I4) = R2;\n"
"    NOP;\n"
"    .size __sharc_save_i11, . - __sharc_save_i11;\n"
"    .global __sharc_restore_i11, __sharc_restore_i10, __sharc_restore_i9;\n"
"    .global __sharc_restore_i8, __sharc_restore_i7, __sharc_restore_i6;\n"
"    .global __sharc_restore_i5, __sharc_restore_i4, __sharc_restore_i3;\n"
"    .global __sharc_restore_i2, __sharc_restore_i1;\n"
"    .type __sharc_restore_i11, @function;\n"
"__sharc_restore_i11:\n"
"    I15 = DM(-10, I4);\n"
"__sharc_restore_i10:\n"
"    I14 = DM(-9, I4);\n"
"__sharc_restore_i9:\n"
"    I11 = DM(-8, I4);\n"
"__sharc_restore_i8:\n"
"    I10 = DM(-7, I4);\n"
"__sharc_restore_i7:\n"
"    I9 = DM(-6, I4);\n"
"__sharc_restore_i6:\n"
"    I8 = DM(-5, I4);\n"
"__sharc_restore_i5:\n"
"    R2 = DM(-4, I4);\n"
"    I5 = R2;\n"
"__sharc_restore_i4:\n"
"    R2 = DM(-3, I4);\n"
"    I3 = R2;\n"
"__sharc_restore_i3:\n"
"    R2 = DM(-2, I4);\n"
"    I2 = R2;\n"
"__sharc_restore_i2:\n"
"    R2 = DM(-1, I4);\n"
"    I1 = R2;\n"
"__sharc_restore_i1:\n"
"    R2 = DM(0, I4);\n"
"    RTS (DB);\n"
"    I0 = R2;\n"
"    NOP;\n"
"    .size __sharc_restore_i11, . - __sharc_restore_i11;\n"
);

/* Correctly rounded square root (sir::arith::fsqrt); sqrt(-0) = -0, negative inputs and
 * NaN give all ones. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) float _sharc_fsqrt(float a)
{
    fbits x, r, Y;
    u32 m, n32, q;
    int e, j, rem;
    float y, rs, sq;
    x.f = a;
    e = (int)((x.u >> 23) & 0xFFu);
    m = x.u & 0x7FFFFFu;
    if (e == 255 && m) {
        r.u = F_NAN;
        return r.f;
    }
    if (e == 0) {
        r.u = x.u & 0x80000000u;
        return r.f;
    }
    if (x.u >> 31) {
        r.u = F_NAN;
        return r.f;
    }
    if (e == 255) {
        r.u = 0x7F800000u;
        return r.f;
    }
    m = m | 0x800000u;
    e = e - 127;
    /* value = m * 2^(e - 23) = N * 2^(e - 23 - j) with N = m * 2^j, j in {23, 24} making
     * e - 23 - j even: N in [2^46, 2^48), so q = floor(sqrt(N)) has exactly 24 bits and the
     * result is q (rounded) * 2^((e - 23 - j) / 2). */
    j = ((e - 23) & 1) ? 23 : 24;
    /* Estimate sqrt(N) / 2^23 = sqrt(Y * 2^(j - 23)), Y = m * 2^-23 in [1, 2): reciprocal
     * square root by a linear seed (chord of 1/sqrt on [1, 2], at most 4.5 % high) and
     * three Newton-Raphson steps r = r (1.5 - 0.5 Y r^2), each squaring the error. */
    Y.u = 0x3F800000u | (m & 0x7FFFFFu);
    y = Y.f;
    rs = 1.2928932f - 0.29289322f * y;
    rs = rs * (1.5f - 0.5f * y * rs * rs);
    rs = rs * (1.5f - 0.5f * y * rs * rs);
    rs = rs * (1.5f - 0.5f * y * rs * rs);
    sq = y * rs;
    if (j == 24)
        sq = sq * 1.4142135f;
    q = (u32)(int)(sq * 8388608.0f);
    /* Exact remainder N - q^2 (true value below 2^27 in magnitude for an estimate within
     * a few units, so the products are taken modulo 2^32), then correct q. */
    n32 = m << j;
    rem = (int)(n32 - q * q);
    while (rem < 0) {
        q = q - 1;
        rem = rem + (int)(2u * q + 1u);
    }
    while (rem >= (int)(2u * q + 1u)) {
        rem = rem - (int)(2u * q + 1u);
        q = q + 1;
    }
    /* Nearest: sqrt(N) >= q + 1/2 iff N > q^2 + q (no ties: N is an integer). */
    e = ((e - 23 - j) >> 1) + 23; /* even: the arithmetic shift is exact */
    if ((u32)rem > q)
        q = q + 1;
    if (q >> 24) {
        q = q >> 1;
        e = e + 1;
    }
    r.u = f_pack(0, e, q);
    return r.f;
}

/* ------------------------------------------------------------------ 40-bit float helpers */

/* __f40 in memory (docs/abi.md, sir::arith::f40_words): word 0 = register bits 7-0 (the low 8
 * fraction bits) in its bits 31-24, word 1 = bits 39-8 (sign, 8-bit exponent, the top 23
 * fraction bits): the long-word image of PX. f40bits is the value taken apart: w[0] = bits
 * 39-8, w[1] = bits 7-0. Value fields: sign, biased exponent e (0: zero, denormals flush;
 * 255: infinity or NaN), 31-bit fraction. */
typedef union {
    __f40 f;
    u32 m[2];
} f40mem;

typedef struct {
    u32 w[2];
} f40bits;

#define F40_NAN_W0 0xFFFFFFFFu
#define F40_NAN_W1 0xFFu

// TRLC-LINKS: REQ-TC-217, REQ-TC-1520
__attribute__((hot)) static f40bits f40_split(__f40 a)
{
    f40mem v;
    f40bits r;
    v.f = a;
    r.w[0] = v.m[1];
    r.w[1] = v.m[0] >> 24;
    return r;
}

// TRLC-LINKS: REQ-TC-217, REQ-TC-1520
__attribute__((hot)) static __f40 f40_make(u32 w0, u32 w1)
{
    f40mem r;
    r.m[1] = w0;
    r.m[0] = w1 << 24;
    return r.f;
}

/* sign | e | 32-bit significand q (hidden bit 31) rounded already; e unbiased exponent of
 * bit 31. Overflow: infinity (round to nearest); below the smallest normal: zero. */
// TRLC-LINKS: REQ-TC-217
__attribute__((hot)) static __f40 f40_pack(u32 sign, int e, u32 q)
{
    u32 frac;
    if (e > 127)
        return f40_make(sign | 0x7F800000u, 0);
    if (e < -126)
        return f40_make(sign, 0);
    frac = q & 0x7FFFFFFFu;
    return f40_make(sign | ((u32)(e + 127) << 23) | (frac >> 8), frac);
}

/* Division with at least one special operand (sir::arith::fdiv, FMode::EXT):
 * __sharc_fdiv40 (assembly below) jumps here, with the arguments untouched, when a biased
 * exponent is 0 (zero; denormals flush) or 255 (infinity, NaN). The result is NaN (a NaN
 * operand, inf / inf, 0 / 0), +-infinity (inf / finite, x / 0) or +-zero (0 / x,
 * finite / inf). Not for two normal operands (it would return zero). */
// TRLC-LINKS: REQ-TC-217, REQ-TC-1580
__f40 _sharc_fdiv40_special(__f40 a, __f40 b)
{
    f40bits x, y;
    u32 sign, ma, mb;
    int ea, eb;
    x = f40_split(a);
    y = f40_split(b);
    sign = (x.w[0] ^ y.w[0]) & 0x80000000u;
    ea = (int)((x.w[0] >> 23) & 0xFFu);
    eb = (int)((y.w[0] >> 23) & 0xFFu);
    ma = ((x.w[0] & 0x7FFFFFu) << 8) | (x.w[1] & 0xFFu);
    mb = ((y.w[0] & 0x7FFFFFu) << 8) | (y.w[1] & 0xFFu);
    if ((ea == 255 && ma) || (eb == 255 && mb))
        return f40_make(F40_NAN_W0, F40_NAN_W1);
    if ((ea == 255 && eb == 255) || (ea == 0 && eb == 0))
        return f40_make(F40_NAN_W0, F40_NAN_W1);
    if (ea == 255 || eb == 0)
        return f40_make(sign | 0x7F800000u, 0);
    return f40_make(sign, 0); /* ea == 0 or eb == 255 */
}

/* The square root of an operand that is not a positive normal number (sir::arith::fsqrt,
 * FMode::EXT): __sharc_fsqrt40 jumps here with the argument untouched. sqrt(+-0) = +-0
 * (denormals flush), sqrt(+infinity) = +infinity, negative operands and NaN give all ones. */
// TRLC-LINKS: REQ-TC-217, REQ-TC-1581
__f40 _sharc_fsqrt40_special(__f40 a)
{
    f40bits x;
    u32 m;
    int e;
    x = f40_split(a);
    e = (int)((x.w[0] >> 23) & 0xFFu);
    m = ((x.w[0] & 0x7FFFFFu) << 8) | (x.w[1] & 0xFFu);
    if (e == 0)
        return f40_make(x.w[0] & 0x80000000u, 0);
    if (e == 255 && m == 0 && !(x.w[0] >> 31))
        return f40_make(0x7F800000u, 0);
    return f40_make(F40_NAN_W0, F40_NAN_W1);
}

/* Correctly rounded 40-bit division and square root (sir::arith::fdiv / fsqrt, FMode::EXT:
 * 32-bit significands, round to nearest even at the 40-bit boundary, denormal operands
 * zero, tiny results zero, NaN all ones), in assembly. They run with the ABI's MODE1
 * (RND32 set) and never write it: every float operation below rounds to 24 bits and reads
 * only the upper 32 bits of its operands (PGR 3-37), and the 32-bit significands are
 * handled as integers. docs/libm.md "Division and square root of the 40-bit format" has
 * the derivation; in short, with u = 2^-24 (one rounding of a 24-bit float operation):
 *
 * 1. A 24-bit float estimate from a seed and Newton-Raphson steps on the operands cut to
 *    24 bits: the quotient from RECIPS (|r0 B - 1| <= 2^-8, PGR 11-41) with two steps,
 *    relative error <= 2^-32 + 4.1 u; the root from RSQRTS (|y0 sqrt(a) - 1| <= 2^-4,
 *    PGR 11-43) with three steps, relative error <= 2^-27 + 4.1 u. As an integer G of 24
 *    bits (FIX) it is within 6.6 (quotient) or 5.6 (root) of Q / 2^8, Q the exact 32-bit
 *    result significand as a real number: the cut of the operands adds at most 2 or 1.
 * 2. The exact residual of 2^8 G in fixed point, where it is small: for the root
 *    N / 2^16 - G^2 (|.| < 2^28, so its low 32 bits are the value), for the quotient
 *    bits 47..16 of n - 2^8 G mb (|.| < 2^27, off by less than one unit, 2^-15 of the
 *    last place). Times the refined reciprocal (relative error <= 2^-16 squared plus
 *    3 u), in float, it gives d = Q - 2^8 G within 0.01: j = FIX(2 d) is within 0.51 of
 *    2 d, and q = 2^8 G + floor(j / 2) has Q - q in (-0.26, 0.76).
 * 3. So the correctly rounded significand is q or q + 1, and one exact 64-bit comparison
 *    decides: for the root q + 1 iff N > q^2 + q; for the quotient q + 1 iff
 *    2 n > (2 q + 1) mb, which is n > q mb + h with h = mb >> 1. Neither result is ever
 *    a midpoint (N is an integer; (2 q + 1) mb = 2 n would need 2^32 to divide mb), so
 *    there is no tie to break. Both sides are below 2^64 and differ by less than 2^33
 *    (2^34 doubled), so the sign of the difference of the high words, taken modulo
 *    2^32, is the sign of the difference.
 * The result significand lies in [2^31, 2^32 - 1] (a quotient or root never rounds up to
 * 2^32), so the exponent is known before the rounding. Nothing depends on the seed
 * tables beyond the documented accuracy (they are not published; sharc-cc
 * tests/f40_exact.rs runs this sequence with seeds over the whole range the accuracy
 * allows, and with twice the RSQRTS and eight times the RECIPS error), and there is no
 * loop.
 *
 * __sharc_fdiv40(a in R4, b in R8) -> F0. Registers: R0-R2, R4, R8, R12, PX, I12
 * (caller-saved); R3 (ma), R5 (mb), R6 (sign and exponent) saved on the stack.
 *   e = ea - eb, or one less when ma < mb (then the dividend is doubled): the biased
 *   result exponent minus one, R12, must be in 0..253, else the result is an infinity
 *   (above) or a zero (below) of the sign (.L__sharc_fdiv40_range).
 *   A = 1.ma or 2 x 1.ma, B = 1.mb cut to 24 bits; r1 = r0 (2 - B r0),
 *   q^ = (A r1) (2 - B r1) in [1, 2], r2 = r1 (2 - B r1); G = FIX(q^ 2^23).
 *   n = ma 2^32 (ma < mb) or ma 2^31; X = n / 2^16 - floor(G mb / 2^8) modulo 2^32;
 *   j = FIX(X r2 2^-14); q = 2^8 G + (j >> 1); q = q + 1 iff q mb + h < n. */
asm(
"    .global __sharc_fdiv40;\n"
"    .type __sharc_fdiv40, @function;\n"
"__sharc_fdiv40:\n"
"    R2 = FEXT R4 BY 23:8;\n"
"    R0 = FEXT R8 BY 23:8;\n"
"    R1 = 0xFD;\n"
"    R12 = R2 - 1, PX = R4;\n"
"    COMPU(R12, R1), I12 = DM(M7, I6);\n"
"    IF GT JUMP __sharc_fdiv40_special;\n"
"    R12 = R0 - 1;\n"
"    COMPU(R12, R1);\n"
"    IF GT JUMP __sharc_fdiv40_special;\n"
/* significands (MANT reads the upper 24 bits, PX1 holds the low 8), sign, exponent */
"    R12 = R2 - R0, DM(I7, M7) = R3;\n"
"    R3 = MANT F4, DM(I7, M7) = R5;\n"
"    R5 = MANT F8, DM(I7, M7) = R6;\n"
"    R6 = R4 XOR R8, R2 = PX1;\n"
"    R3 = R3 OR LSHIFT R2 BY -24;\n"
"    R6 = LSHIFT R6 BY -31;\n"
"    R6 = LSHIFT R6 BY 31;\n"
"    R0 = 126;\n"
"    R12 = R12 + R0, PX = R8;\n"
"    R0 = R12 - 1, R2 = PX1;\n"
"    R5 = R5 OR LSHIFT R2 BY -24;\n"
"    R1 = 0x3F800000;\n"
"    R2 = R1;\n"
"    R1 = R1 OR FDEP R8 BY 0:23;\n"
"    R8 = 0x40000000;\n"
"    COMPU(R3, R5);\n"
"    IF LT R2 = PASS R8, R12 = R0;\n"
"    R2 = R2 OR FDEP R4 BY 0:23;\n"
"    R0 = 0xFD;\n"
"    COMPU(R12, R0);\n"
"    IF GT JUMP .L__sharc_fdiv40_range;\n"
"    R6 = R6 OR FDEP R12 BY 23:8;\n"
/* estimate: F1 = B, F2 = A, F8 = 2.0 */
"    F4 = RECIPS F1;\n"
"    F12 = F1 * F4;\n"
"    F12 = F8 - F12;\n"
"    F4 = F4 * F12;\n"
"    F12 = F1 * F4;\n"
"    F0 = F2 * F4, F12 = F8 - F12;\n"
"    F0 = F0 * F12;\n"
"    F4 = F4 * F12;\n"
"    R1 = 23;\n"
"    R0 = FIX F0 BY R1;\n"
/* residual and correction */
"    R12 = R0 * R5 (UUF);\n"
"    R1 = R0 * R5 (UUI);\n"
"    R1 = LSHIFT R1 BY -8;\n"
"    R1 = R1 OR LSHIFT R12 BY 24;\n"
"    R12 = LSHIFT R3 BY 15;\n"
"    BTST R2 BY 23;\n"
"    IF SZ R12 = R12 + R12;\n"
"    R12 = R12 - R1;\n"
"    F12 = FLOAT R12;\n"
"    F12 = F12 * F4;\n"
"    R1 = -14;\n"
"    R12 = FIX F12 BY R1;\n"
"    R12 = ASHIFT R12 BY -1;\n"
"    R0 = LSHIFT R0 BY 8;\n"
"    R0 = R0 + R12;\n"
/* rounding: q + 1 iff q mb + h < n, compared as the high words of both sides (doubled
 * when n = ma 2^31) */
"    R1 = LSHIFT R5 BY -1;\n"
"    R12 = R0 * R5 (UUF);\n"
"    R4 = R0 * R5 (UUI), R5 = DM(-3, I6);\n"
"    R4 = R4 + R1;\n"
"    R12 = R12 + CI, R1 = R6;\n"
"    BTST R2 BY 23;\n"
"    IF NOT SZ R4 = R4 + R4;\n"
"    IF NOT SZ R12 = R12 + R12 + CI;\n"
"    R12 = R12 - R3, R3 = DM(-2, I6);\n"
"    R12 = PASS R12, R6 = DM(-4, I6);\n"
"    IF LT R0 = R0 + 1;\n"
/* pack through PX: the low 8 bits, then sign, exponent and the upper 23 fraction bits
 * (the hidden bit carries into the exponent field, which holds the exponent minus one) */
"    R2 = LSHIFT R0 BY 24;\n"
"    R0 = LSHIFT R0 BY -8;\n"
"    R0 = R0 + R1, PX1 = R2;\n"
"    PX2 = R0;\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = PX;\n"
"    RFRAME;\n"
/* exponent out of range, out of line: R12 the biased result exponent minus one (negative:
 * the result flushes to zero; above 253: infinity), R6 the sign; a fixed-point result
 * clears the low 8 bits of the register */
".L__sharc_fdiv40_range:\n"
"    R0 = 0x7F800000;\n"
"    R12 = PASS R12, R3 = DM(-2, I6);\n"
"    IF LT R0 = R0 - R0;\n"
"    R0 = R0 OR R6, R5 = DM(-3, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    R6 = DM(-4, I6);\n"
"    RFRAME;\n"
"    .size __sharc_fdiv40, . - __sharc_fdiv40;\n"
);

/* __sharc_fsqrt40(a in R4) -> F0. Registers: R0-R2, R4, R8, R12, PX, I12 (caller-saved);
 * R3 (the significand m), R5 (the result exponent) saved on the stack.
 *   The operand's biased exponent E is odd for an even exponent: then N = m 2^31, else
 *   N = m 2^32, in [2^62, 2^64); the result is sqrt(N), 32 bits, with the biased exponent
 *   (E + 127) >> 1.
 *   F1 = the upper 24 bits of m with the exponent 44 or 45, so sqrt(F1) = sqrt(N) / 2^9;
 *   y = y (3 - F1 y^2) / 2 twice from the seed, then with t = F1 y, v = 3 - t y:
 *   g = t v = 2 sqrt(F1), y3 = y v (twice the refined reciprocal root); G = FIX(g).
 *   X = N / 2^16 - G^2 modulo 2^32; j = FIX(X y3 2^6); q = 2^8 G + (j >> 1);
 *   q = q + 1 iff q^2 + q < N. */
asm(
"    .global __sharc_fsqrt40;\n"
"    .type __sharc_fsqrt40, @function;\n"
"__sharc_fsqrt40:\n"
"    R0 = FEXT R4 BY 23:9;\n"
"    R1 = 0xFD;\n"
"    R12 = R0 - 1, PX = R4;\n"
"    COMPU(R12, R1), I12 = DM(M7, I6);\n"
"    IF GT JUMP __sharc_fsqrt40_special;\n"
/* R0 = the 23 fraction bits with bit 23 set for an even E; R5 = (E + 125) >> 1 at bit 23,
 * the result's biased exponent minus one; F1 = the scaled operand; R3 = m */
"    R0 = FEXT R4 BY 0:24;\n"
"    R0 = BTGL R0 BY 23, DM(I7, M7) = R3;\n"
"    R2 = R4 - R0, DM(I7, M7) = R5;\n"
"    R1 = 0x3E800000;\n"
"    R5 = (R2 + R1)/2;\n"
"    R1 = 0x55800000;\n"
"    R1 = R0 + R1, R2 = PX1;\n"
"    R3 = MANT F4;\n"
"    R3 = R3 OR LSHIFT R2 BY -24;\n"
/* estimate: F8 = 3.0, F2 = 0.5 */
"    F4 = RSQRTS F1;\n"
"    R8 = 0x40400000;\n"
"    R2 = 0x3F000000;\n"
"    F12 = F1 * F4;\n"
"    F12 = F12 * F4;\n"
"    F0 = F2 * F4, F12 = F8 - F12;\n"
"    F4 = F0 * F12;\n"
"    F12 = F1 * F4;\n"
"    F12 = F12 * F4;\n"
"    F0 = F2 * F4, F12 = F8 - F12;\n"
"    F4 = F0 * F12;\n"
"    F12 = F1 * F4;\n"
"    F0 = F12 * F4;\n"
"    F0 = F8 - F0;\n"
"    F12 = F12 * F0;\n"
"    F4 = F4 * F0;\n"
"    R0 = FIX F12;\n"
/* residual and correction */
"    R12 = R0 * R0 (SSI);\n"
"    R2 = LSHIFT R3 BY 15;\n"
"    BTST R1 BY 23;\n"
"    IF SZ R2 = R2 + R2;\n"
"    R12 = R2 - R12;\n"
"    F12 = FLOAT R12;\n"
"    F12 = F12 * F4;\n"
"    R8 = 6;\n"
"    R12 = FIX F12 BY R8;\n"
"    R12 = ASHIFT R12 BY -1;\n"
"    R0 = LSHIFT R0 BY 8;\n"
"    R0 = R0 + R12;\n"
/* rounding: q + 1 iff q^2 + q < N, compared as the high words (doubled when N = m 2^31) */
"    R12 = R0 * R0 (UUF), R4 = R5;\n"
"    R2 = R0 * R0 (UUI), R5 = DM(-3, I6);\n"
"    R2 = R2 + R0;\n"
"    R12 = R12 + CI;\n"
"    BTST R1 BY 23;\n"
"    IF NOT SZ R2 = R2 + R2;\n"
"    IF NOT SZ R12 = R12 + R12 + CI;\n"
"    R12 = R12 - R3, R3 = DM(-2, I6);\n"
"    R12 = PASS R12;\n"
"    IF LT R0 = R0 + 1;\n"
"    R2 = LSHIFT R0 BY 24;\n"
"    R0 = LSHIFT R0 BY -8;\n"
"    R0 = R0 + R4, PX1 = R2;\n"
"    PX2 = R0;\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = PX;\n"
"    RFRAME;\n"
"    .size __sharc_fsqrt40, . - __sharc_fsqrt40;\n"
);

/* The conversions of the 40-bit float that no instruction does (sir::interp::convert), for
 * __f40 and for double under -fdouble=40: 64-bit integers (to nearest even; back toward
 * zero, saturating, NaN 0), binary64 bits (exact widening; narrowing to nearest even, below
 * the smallest normal zero) and the fixed-point types (q31: exact, back FIX BY 31 to
 * nearest, saturating; uq32: exact, back clamped to [0, 1 - 2^-32], scaled by 2^32 and
 * truncated). Word arithmetic only: no 64-bit shift or comparison, no float conversion of
 * the kind being implemented. */

/* The fields of a 40-bit value: biased exponent, 31-bit fraction. */
// TRLC-LINKS: REQ-TC-1464
static int f40_exp(f40bits x)
{
    return (int)((x.w[0] >> 23) & 0xFFu);
}

// TRLC-LINKS: REQ-TC-1464
static u32 f40_frac(f40bits x)
{
    return ((x.w[0] & 0x7FFFFFu) << 8) | (x.w[1] & 0xFFu);
}

/* The 40-bit value nearest to sign * v (v a 64-bit magnitude), ties to even. */
// TRLC-LINKS: REQ-TC-1464
static __f40 u64_to_f40(u32 sign, u64 v)
{
    w64 x;
    u32 q, rest;
    int e = 63;
    x.v = v;
    if (x.w[0] == 0 && x.w[1] == 0)
        return f40_make(sign, 0);
    if (x.w[1] == 0) {
        x.w[1] = x.w[0];
        x.w[0] = 0;
        e = 31;
    }
    while (!(x.w[1] & 0x80000000u)) {
        x.w[1] = (x.w[1] << 1) | (x.w[0] >> 31);
        x.w[0] = x.w[0] << 1;
        e = e - 1;
    }
    q = x.w[1];
    rest = x.w[0];
    if (rest > 0x80000000u || (rest == 0x80000000u && (q & 1u))) {
        q = q + 1;
        if (q == 0) {
            q = 0x80000000u;
            e = e + 1;
        }
    }
    return f40_pack(sign, e, q);
}

// TRLC-LINKS: REQ-TC-1464
__f40 _sharc_ul2x(u64 v)
{
    return u64_to_f40(0, v);
}

// TRLC-LINKS: REQ-TC-1464
__f40 _sharc_l2x(i64 v)
{
    if (neg64(v))
        return u64_to_f40(0x80000000u, 0 - (u64)v);
    return u64_to_f40(0, (u64)v);
}

/* |x| toward zero as a 64-bit magnitude (x finite and nonzero); *sat when it is 2^64 or
 * more. */
// TRLC-LINKS: REQ-TC-1464
static u64 f40_mag64(f40bits x, int *sat)
{
    int e = f40_exp(x) - 127;
    u32 m = f40_frac(x) | 0x80000000u;
    w64 r;
    *sat = 0;
    r.v = 0;
    if (e < 0)
        return 0;
    if (e >= 64) {
        *sat = 1;
        return 0;
    }
    r.w[0] = m;
    if (e >= 31)
        r.v = _sharc_shl64(r.v, e - 31);
    else
        r.w[0] = m >> (31 - e);
    return r.v;
}

// TRLC-LINKS: REQ-TC-1464
i64 _sharc_x2l(__f40 a)
{
    f40bits x;
    int sat;
    u64 m;
    w64 lim;
    x = f40_split(a);
    if (f40_exp(x) == 0 || (f40_exp(x) == 255 && f40_frac(x)))
        return 0;
    m = f40_mag64(x, &sat);
    lim.w[0] = 0;
    lim.w[1] = 0x80000000u;
    if (x.w[0] >> 31) {
        if (sat || _sharc_ucmp64(m, lim.v) >= 0)
            return (i64)lim.v;
        return (i64)(0 - m);
    }
    if (sat || _sharc_ucmp64(m, lim.v) >= 0)
        return (i64)(lim.v - 1);
    return (i64)m;
}

// TRLC-LINKS: REQ-TC-1464
u64 _sharc_x2ul(__f40 a)
{
    f40bits x;
    int sat;
    u64 m;
    x = f40_split(a);
    if (f40_exp(x) == 0 || (f40_exp(x) == 255 && f40_frac(x)) || (x.w[0] >> 31))
        return 0;
    m = f40_mag64(x, &sat);
    if (sat)
        return ~(u64)0;
    return m;
}

/* binary64 bits to the 40-bit format: 53-bit significand rounded to 32 bits. */
// TRLC-LINKS: REQ-TC-1464
__f40 _sharc_d2x(u64 a)
{
    w64 x;
    u32 sign, q, rest;
    int e;
    x.v = a;
    sign = x.w[1] & 0x80000000u;
    e = (int)((x.w[1] >> 20) & 0x7FFu);
    if (e == 0x7FF) {
        if ((x.w[1] & 0xFFFFFu) || x.w[0])
            return f40_make(F40_NAN_W0, F40_NAN_W1);
        return f40_make(sign | 0x7F800000u, 0);
    }
    if (e == 0)
        return f40_make(sign, 0);
    /* significand bits 52..21 are q (hidden bit 31), bits 20..0 the rest */
    q = 0x80000000u | ((x.w[1] & 0xFFFFFu) << 11) | (x.w[0] >> 21);
    rest = x.w[0] & 0x1FFFFFu;
    e = e - 1023;
    if (rest > 0x100000u || (rest == 0x100000u && (q & 1u))) {
        q = q + 1;
        if (q == 0) {
            q = 0x80000000u;
            e = e + 1;
        }
    }
    return f40_pack(sign, e, q);
}

/* The 40-bit format to binary64 bits, exact; NaN the binary64 quiet NaN. */
// TRLC-LINKS: REQ-TC-1464
u64 _sharc_x2d(__f40 a)
{
    f40bits x;
    w64 r;
    int e;
    u32 f;
    x = f40_split(a);
    e = f40_exp(x);
    f = f40_frac(x);
    r.w[1] = x.w[0] & 0x80000000u;
    r.w[0] = 0;
    if (e == 255 && f) {
        r.w[1] = 0x7FF80000u;
        return r.v;
    }
    if (e == 255)
        r.w[1] = r.w[1] | 0x7FF00000u;
    else if (e != 0) {
        r.w[1] = r.w[1] | ((u32)(e + 1023 - 127) << 20) | (f >> 11);
        r.w[0] = f << 21;
    }
    return r.v;
}

// TRLC-LINKS: REQ-TC-1464
__f40 _sharc_q2x(_Fract q)
{
    union {
        _Fract q;
        i32 i;
    } b;
    b.q = q;
    return (__f40)b.i * 4.656612873077392578125e-10w; /* 2^-31, exact */
}

// TRLC-LINKS: REQ-TC-1464
__f40 _sharc_uq2x(unsigned _Fract q)
{
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    b.q = q;
    return (__f40)b.u * 2.3283064365386962890625e-10w; /* 2^-32, exact */
}

/* x 2^31 to nearest even, saturated to the q31 range; NaN all ones (FIX BY 31 with
 * ALUSAT, PGR 11-36). */
// TRLC-LINKS: REQ-TC-1464
_Fract _sharc_x2q(__f40 a)
{
    union {
        _Fract q;
        u32 u;
    } b;
    f40bits x;
    int e, sh;
    u32 m, neg, mag, rem, half;
    x = f40_split(a);
    e = f40_exp(x);
    neg = x.w[0] >> 31;
    b.u = 0;
    if (e == 255 && f40_frac(x)) {
        b.u = 0xFFFFFFFFu;
        return b.q;
    }
    if (e == 0)
        return b.q;
    /* |x| 2^31 = m 2^(e - 127), m with its hidden bit at 31 */
    m = f40_frac(x) | 0x80000000u;
    sh = 127 - e;
    if (sh <= 0) {
        b.u = neg ? 0x80000000u : 0x7FFFFFFFu;
        return b.q;
    }
    if (sh > 32)
        return b.q;
    if (sh == 32) {
        mag = (m > 0x80000000u) ? 1u : 0u;
    } else {
        mag = m >> sh;
        rem = m & ((1u << sh) - 1u);
        half = 1u << (sh - 1);
        if (rem > half || (rem == half && (mag & 1u)))
            mag = mag + 1;
    }
    if (neg)
        b.u = mag >= 0x80000000u ? 0x80000000u : 0 - mag;
    else
        b.u = mag >= 0x80000000u ? 0x7FFFFFFFu : mag;
    return b.q;
}

/* Clamped to [0, 1 - 2^-32] (NaN all ones), x 2^32 toward zero. */
// TRLC-LINKS: REQ-TC-1464
unsigned _Fract _sharc_x2uq(__f40 a)
{
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    f40bits x;
    int e, sh;
    x = f40_split(a);
    e = f40_exp(x);
    b.u = 0;
    if (e == 255 && f40_frac(x)) {
        b.u = 0xFFFFFFFFu;
        return b.q;
    }
    if (e == 0 || (x.w[0] >> 31))
        return b.q;
    /* x 2^32 = m 2^(e - 126) */
    sh = 126 - e;
    if (sh < 0)
        b.u = 0xFFFFFFFFu;
    else if (sh < 32)
        b.u = (f40_frac(x) | 0x80000000u) >> sh;
    return b.q;
}

/* 64-bit integers to float, correctly rounded: compress to 32 bits keeping a sticky bit
 * below the rounding position, convert (exact rounding of a 32-bit value), then scale by a
 * power of two (exact). */
// TRLC-LINKS: REQ-TC-217
static float u64_to_f(u64 v)
{
    w64 x;
    u32 t;
    int sh = 0;
    fbits scale;
    x.v = v;
    if (x.w[1] == 0)
        return (float)x.w[0];
    while (x.w[1]) {
        u32 lost = x.w[0] & 1u;
        x.w[0] = (x.w[0] >> 1) | (x.w[1] << 31) | lost;
        x.w[1] = x.w[1] >> 1;
        sh++;
    }
    t = x.w[0];
    scale.u = (u32)(127 + sh) << 23;
    return (float)t * scale.f;
}

// TRLC-LINKS: REQ-TC-217
float _sharc_ul2f(u64 v)
{
    return u64_to_f(v);
}

// TRLC-LINKS: REQ-TC-217
float _sharc_l2f(i64 v)
{
    if (neg64(v))
        return -u64_to_f(0 - (u64)v);
    return u64_to_f((u64)v);
}

/* float to 64-bit integers: toward zero, saturating, NaN gives 0. */
// TRLC-LINKS: REQ-TC-217
static u64 f_mag64(u32 u, int *sat)
{
    int e = (int)((u >> 23) & 0xFFu) - 127;
    u32 m = (u & 0x7FFFFFu) | 0x800000u;
    w64 r;
    *sat = 0;
    r.v = 0;
    if (e < 0)
        return 0;
    if (e >= 64) {
        *sat = 1;
        return 0;
    }
    r.w[0] = m;
    if (e >= 23)
        r.v = _sharc_shl64(r.v, e - 23);
    else
        r.w[0] = m >> (23 - e);
    return r.v;
}

// TRLC-LINKS: REQ-TC-217
i64 _sharc_f2l(float f)
{
    fbits x;
    int sat;
    u64 m;
    w64 lim;
    x.f = f;
    if (((x.u >> 23) & 0xFFu) == 255 && (x.u & 0x7FFFFFu))
        return 0;
    if (((x.u >> 23) & 0xFFu) == 0)
        return 0;
    m = f_mag64(x.u, &sat);
    lim.w[0] = 0;
    lim.w[1] = 0x80000000u;
    if (x.u >> 31) {
        if (sat || _sharc_ucmp64(m, lim.v) >= 0)
            return (i64)lim.v;
        return (i64)(0 - m);
    }
    if (sat || _sharc_ucmp64(m, lim.v) >= 0)
        return (i64)(lim.v - 1);
    return (i64)m;
}

// TRLC-LINKS: REQ-TC-217
u64 _sharc_f2ul(float f)
{
    fbits x;
    int sat;
    u64 m;
    x.f = f;
    if (((x.u >> 23) & 0xFFu) == 255 && (x.u & 0x7FFFFFu))
        return 0;
    if (((x.u >> 23) & 0xFFu) == 0 || (x.u >> 31))
        return 0;
    m = f_mag64(x.u, &sat);
    if (sat)
        return ~(u64)0;
    return m;
}

/* unsigned 0.32 fract <-> float (sir::interp::convert). */
// TRLC-LINKS: REQ-TC-217
float _sharc_uq2f(unsigned _Fract q)
{
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    fbits s;
    b.q = q;
    s.u = 0x2F800000u; /* 2^-32 */
    return (float)b.u * s.f;
}

// TRLC-LINKS: REQ-TC-217
unsigned _Fract _sharc_f2uq(float f)
{
    union {
        unsigned _Fract q;
        u32 u;
    } b;
    fbits hi, s;
    float c;
    hi.u = 0x3F7FFFFFu; /* 1 - 2^-24 */
    s.u = 0x4F800000u;  /* 2^32 */
    c = __builtin_fmax(__builtin_fmin(f, hi.f), 0.0f);
    b.u = (u32)(c * s.f);
    return b.q;
}

/* ------------------------------------------------------------------ string library */

// TRLC-LINKS: REQ-TC-475
void *memcpy(void *restrict d, const void *restrict s, unsigned n)
{
    int *dp = d;
    const int *sp = s;
    while (n--)
        *dp++ = *sp++;
    return d;
}

// TRLC-LINKS: REQ-TC-475
void *memmove(void *d, const void *s, unsigned n)
{
    int *dp = d;
    const int *sp = s;
    if (dp < sp) {
        while (n--)
            *dp++ = *sp++;
    } else {
        dp += n;
        sp += n;
        while (n--)
            *--dp = *--sp;
    }
    return d;
}

// TRLC-LINKS: REQ-TC-475
void *memset(void *d, int c, unsigned n)
{
    int *dp = d;
    while (n--)
        *dp++ = c;
    return d;
}

// TRLC-LINKS: REQ-TC-475
int memcmp(const void *a, const void *b, unsigned n)
{
    const unsigned *x = a, *y = b;
    for (; n; n--, x++, y++)
        if (*x != *y)
            return *x < *y ? -1 : 1;
    return 0;
}

// TRLC-LINKS: REQ-TC-475
unsigned strlen(const char *s)
{
    unsigned n = 0;
    while (s[n])
        n++;
    return n;
}

// TRLC-LINKS: REQ-TC-475
int strcmp(const char *a, const char *b)
{
    const unsigned char *x = (const unsigned char *)a;
    const unsigned char *y = (const unsigned char *)b;
    while (*x && *x == *y) {
        x++;
        y++;
    }
    return *x < *y ? -1 : *x > *y;
}

// TRLC-LINKS: REQ-TC-475
char *strcpy(char *d, const char *s)
{
    char *r = d;
    while ((*d++ = *s++) != 0)
        ;
    return r;
}

/* ------------------------------------------------------------------ interrupts */

/* Handlers called by the dispatcher in crt0.s, indexed by interrupt number (PGR Table
 * B-2). The dispatcher passes the number as the first argument. */
void (*_sharc_isr_table[42])(int);

// TRLC-LINKS: REQ-TC-060
void sharc_install_isr(int irq, void (*handler)(void))
{
    if (irq >= 0 && irq < 42)
        _sharc_isr_table[irq] = (void (*)(int))handler;
}
