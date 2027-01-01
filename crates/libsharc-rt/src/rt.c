// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt: run-time helpers called by sharc-cc (docs/abi.md "Run-time helper
 * routines") and the memory functions of <string.h>. The 40-bit float helpers are in rt40.c,
 * the string functions in string.c: a program without them links neither.
 *
 * Every helper computes exactly the bits that the sir interpreter defines for the
 * operation it implements (sir::arith, sir::interp::convert); the test suite checks this
 * in the simulator. C identifiers get a leading underscore in assembly, so the C function
 * `_sharc_udiv` is the assembly symbol `__sharc_udiv`.
 *
 * The helpers must not use the operations they implement: no `/` or `%`, no 64-bit
 * multiply, divide, shift or comparison, no float division or square root.
 *
 * Each part under a dashed heading compiles on its own with the declarations before the
 * first heading (libsharc_rt::rt_members): on a processor with little program memory a
 * program is linked with the parts it uses.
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

// TRLC-LINKS: REQ-TC-217
static int neg64(i64 x)
{
    w64 a;
    a.v = (u64)x;
    return (a.w[1] >> 31) != 0;
}

/* 64-bit helpers that the conversions call. */
int _sharc_ucmp64(u64 a, u64 b);
u64 _sharc_shl64(u64 a, int n);
u64 _sharc_lshr64(u64 a, int n);

/* ------------------------------------------------------------------ 32-bit division */

#ifndef __SHARC_PLUS__
/* R4 holds the residual, R8 the divisor, R12 the result sign. Align the
 * leading ones, then descend only the possible quotient bits. BSET updates
 * shifter flags, preserving COMPU for the conditional subtraction. Each
 * entry is self-contained so section collection can discard unused forms. */
#define DIV_MAGNITUDES \
"    R4 = ABS R4;\n" \
"    R8 = ABS R8;\n"
#define DIV_SIGNED_RETURN \
"    JUMP (M14, I12) (DB), R12 = PASS R12;\n" \
"    IF LT R0 = -R0;\n" \
"    RFRAME;\n"
#define DIV_UNSIGNED_RETURN \
"    JUMP (M14, I12) (DB);\n" \
"    NOP;\n" \
"    RFRAME;\n"
#define DIV_WORD(name, prepare, power, init, double_q, bit, finish, ret) \
asm( \
"    .global __sharc_" name ";\n" \
"    .type __sharc_" name ", @function;\n" \
"__sharc_" name ":\n" \
    prepare \
"    R1 = R8 - 1, I12 = DM(M7, I6);\n" \
"    R2 = R8 AND R1;\n" \
"    IF NE JUMP .Lalign_" name " (DB);\n" \
"    R2 = LEFTZ R8;\n" \
    power \
    ret \
".Lalign_" name ":\n" \
"    R1 = LEFTZ R4;\n" \
"    R2 = R2 - R1;\n" \
"    IF LT JUMP .Ldone_" name " (DB);\n" \
"    R8 = LSHIFT R8 BY R2;\n" \
    init \
"    R2 = R2 + 1;\n" \
"    LCNTR = R2, DO .Lstep_" name " UNTIL LCE;\n" \
    double_q \
"    COMPU(R4, R8);\n" \
    bit \
"    IF GE R4 = R4 - R8;\n" \
".Lstep_" name ":\n" \
"    R8 = LSHIFT R8 BY -1;\n" \
".Ldone_" name ":\n" \
    finish \
    ret \
"    .size __sharc_" name ", . - __sharc_" name ";\n" \
);
#define DIV_QUOT(name, prepare, ret) \
    DIV_WORD(name, prepare, \
        "    R1 = 31;\n    R2 = R2 - R1;\n    R0 = LSHIFT R4 BY R2;\n" \
        "    R8 = PASS R8;\n    IF EQ R0 = R8 - 1;\n", \
        "    R0 = R0 XOR R0;\n", "    R0 = R0 + R0;\n", \
        "    IF GE R0 = BSET R0 BY 0;\n", "", ret)
#define DIV_REM(name, prepare, ret) \
    DIV_WORD(name, prepare, "    R0 = R4 AND R1;\n", "    R0 = R4;\n", "", "", "    R0 = R4;\n", ret)
DIV_QUOT("sdiv", "    R12 = R4 XOR R8;\n" DIV_MAGNITUDES, DIV_SIGNED_RETURN)
DIV_REM("srem", "    R12 = R4;\n" DIV_MAGNITUDES, DIV_SIGNED_RETURN)
DIV_QUOT("udiv", "", DIV_UNSIGNED_RETURN)
DIV_REM("urem", "", DIV_UNSIGNED_RETURN)
#else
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
    if ((d & (d - 1u)) == 0) {
        /* LEFTZ (PGR 11-80) gives 31 - log2(d) for a single set bit. */
        u32 zeros;
        asm("%0 = LEFTZ %1;" : "=r"(zeros) : "r"(d));
        *rem = n & (d - 1u);
        return n >> (31u - zeros);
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
#endif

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

/* ------------------------------------------------------------------ float division */

/* Division with at least one special operand (sir::arith::fdiv): __sharc_fdiv (assembly
 * below) computes every quotient of two normal operands itself and jumps here only when a
 * biased exponent is 0 (zero; denormals flush) or 255 (infinity, NaN). Then the result is
 * NaN (a NaN operand, inf / inf, 0 / 0), +-infinity (inf / finite, x / 0) or +-zero
 * (0 / x, finite / inf), with no estimate or correction code: a timing analysis sees no
 * path through normal-operand arithmetic here. Not for two normal operands. */
// TRLC-LINKS: REQ-TC-056, REQ-TC-217
float _sharc_fdiv_special(float a, float b)
{
    fbits x, y, r;
    u32 sign, ax, ay;
    x.f = a;
    y.f = b;
    sign = (x.u ^ y.u) & 0x80000000u;
    ax = x.u & 0x7fffffffu;
    ay = y.u & 0x7fffffffu;
    /* With a special operand, equal exponents mean zero/zero or inf/inf.
     * For distinct non-NaN classes the larger exponent determines infinity. */
    if (ax > 0x7f800000u || ay > 0x7f800000u || (ax >> 23) == (ay >> 23))
        r.u = F_NAN;
    else if (ax > ay)
        r.u = sign | 0x7F800000u;
    else
        r.u = sign;
    return r.f;
}

#ifndef __SHARC_PLUS__
/* Match the compiler's exact inline division (isel/fdiv.rs). MANT gives
 * A << 8 and B << 8 for normal inputs, zero or -1 otherwise. Check before
 * touching the arguments, stack or RND32 so the special path can tail jump.
 *
 * Error bound for any RECIPS seed with |s*2B-1| <= 2^-8 (PGR 11-41).
 * Each normal 40-bit operation has relative error <= u = 2^-32. For
 * d1 = fl(s*2B), |d1-1| < 2^-8 + 2u. Then d2 = fl(d1*fl(2-d1))
 * differs from 1 by < 2^-16 + 4u, since d1*(2-d1) = 1-(d1-1)^2.
 * Divide the numerator chain by the denominator chain: the estimate
 * divided by A/B is (1-(d2-1)^2) times four rounding factors (three
 * numerator products and the last subtraction) divided by two (the
 * denominator products). The first subtraction cancels. The squared
 * error is < 2u, and (1+u)^4/(1-u)^2 < 1+7u, likewise > 1-7u with
 * signs reversed. Thus the relative error is < 9u for every A and B.
 *
 * Unequal 24-bit significands cannot cross a power of two (relative
 * gap >= 2^-24); for A=B either scale works. Q=A*2^k/B <= 2^24, so the
 * scaled error is < 9/256. For q=TRUNC(estimate*2^k), -1/2 < Q-q < 3/2.
 * Thus -B < 2*(A*2^k-q*B) < 3B fits signed 32 bits even when products
 * wrap. Increment iff this remainder exceeds B. Equality would require
 * 2^(k+1) to divide B, impossible for k >= 23 and B < 2^24. */
asm(
"    .global __sharc_fdiv;\n"
"    .type __sharc_fdiv, @function;\n"
"__sharc_fdiv:\n"
"    R1 = MANT F4, I12 = DM(M7, I6);\n"
"    R2 = MANT F8;\n"
"    R0 = MAX(R1, R2);\n"
"    R0 = R0 + 1;\n"
"    IF GE JUMP __sharc_fdiv_special (DB);\n"
"    R0 = LOGB F4;\n"
"    R12 = LOGB F8;\n"
"    R2 = LSHIFT R2 BY -7, DM(I7, M7) = R3;\n"
"    F5 = F4 * F8, DM(I7, M7) = R5;\n" /* XOR bits could be a NaN in COPYSIGN. */
"    R3 = R0 - R12;\n"
"    F12 = FLOAT R2;\n"
"    BIT CLR MODE1 0x10000;\n"
"    R1 = LSHIFT R1 BY -7;\n"
"    F0 = RECIPS F12;\n"
"    F4 = FLOAT R1;\n"
"    R8 = 0x40000000;\n"
"    F12 = F0 * F12;\n"
"    F4 = F0 * F4, F0 = F8 - F12;\n"
"    F12 = F0 * F12;\n"
"    F4 = F0 * F4, F0 = F8 - F12;\n"
"    R8 = 23;\n"
"    F4 = F0 * F4;\n"
"    R0 = LOGB F4;\n"
"    R8 = R8 - R0;\n"
"    R0 = TRUNC F4 BY R8;\n"
"    BIT SET MODE1 0x10000;\n"
"    R1 = LSHIFT R1 BY R8;\n"
"    R12 = R0 * R2 (SSI);\n"
"    R2 = LSHIFT R2 BY -1;\n"
"    R1 = R1 - R12;\n"
"    COMP(R1, R2);\n"
"    IF GT R0 = R0 + 1;\n"
"    R3 = R3 - R8;\n"
"    F0 = FLOAT R0 BY R3, R3 = DM(-2, I6);\n"
"    JUMP (M14, I12) (DB);\n"
"    F0 = F0 COPYSIGN F5, R5 = DM(-3, I6);\n"
"    RFRAME;\n"
"    .size __sharc_fdiv, . - __sharc_fdiv;\n"
);
#else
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
"    R12 = R2 - 1, I12 = DM(M7, I6);\n"
"    COMPU(R12, R1);\n"
"    IF GT JUMP __sharc_fdiv_special;\n"
"    R12 = R0 - 1;\n"
"    COMPU(R12, R1);\n"
"    IF GT JUMP __sharc_fdiv_special;\n"
"    R2 = R2 - R0, DM(I7, M7) = R3;\n"
"    R3 = R4 XOR R8, DM(I7, M7) = R5;\n"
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
#endif

/* ------------------------------------------------------------------ combined frame */

/* Keep the extra entries out of programs with only small frames. The last
 * index transfer fits in the delay slots of the jump to the data helper. */
#ifndef __SHARC_PLUS__
asm(
"    .extern __sharc_save_r10, __sharc_restore_r10;\n"
"    .global __sharc_save_r15, __sharc_save_r14, __sharc_save_r13;\n"
"__sharc_save_r15:\n"
"    R2 = I5;\n"
"    DM(-16, I6) = R2;\n"
"__sharc_save_r14:\n"
"    R2 = I3;\n"
"    DM(-15, I6) = R2;\n"
"__sharc_save_r13:\n"
"    R2 = I2;\n"
"    DM(-14, I6) = R2;\n"
"    R2 = I1;\n"
"    DM(-13, I6) = R2;\n"
"    JUMP __sharc_save_r10 (DB);\n"
"    R2 = I0;\n"
"    DM(-12, I6) = R2;\n"
"    .global __sharc_restore_r15, __sharc_restore_r14, __sharc_restore_r13;\n"
"__sharc_restore_r15:\n"
"    R2 = DM(-16, I6);\n"
"    I5 = R2;\n"
"__sharc_restore_r14:\n"
"    R2 = DM(-15, I6);\n"
"    I3 = R2;\n"
"__sharc_restore_r13:\n"
"    R2 = DM(-14, I6);\n"
"    I2 = R2;\n"
"    R2 = DM(-13, I6);\n"
"    I1 = R2;\n"
"    JUMP __sharc_restore_r10 (DB);\n"
"    R2 = DM(-12, I6);\n"
"    I0 = R2;\n"
);
#endif

/* ------------------------------------------------------------------ shared save and restore */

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
#ifndef __SHARC_PLUS__
"    RTS (DB);\n"
"    DM(-3, I6) = R5;\n"
"    DM(-2, I6) = R3;\n"
#else
"    DM(-3, I6) = R5;\n"
#endif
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
#ifndef __SHARC_PLUS__
"    RTS (DB);\n"
"    R2 = I0;\n"
"    DM(0, I4) = R2;\n"
#else
"    R2 = I0;\n"
"    RTS (DB);\n"
"    DM(0, I4) = R2;\n"
"    NOP;\n"
#endif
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
#ifndef __SHARC_PLUS__
"    RTS (DB);\n"
"    R2 = DM(0, I4);\n"
"    I0 = R2;\n"
#else
"    R2 = DM(0, I4);\n"
"    RTS (DB);\n"
"    I0 = R2;\n"
"    NOP;\n"
#endif
"    .size __sharc_restore_i11, . - __sharc_restore_i11;\n"
);

/* ------------------------------------------------------------------ float square root */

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

/* ------------------------------------------------------------------ 64-bit and unsigned fract conversions */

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

/* ------------------------------------------------------------------ memory functions */

/* Leaf functions, docs/abi.md: R4 = destination, R8 = source/value, R12 = word count.
 * Only caller-saved registers. A SIMD normal-word move transfers [i,i+1] (PGR 6-26,
 * table 6-4), even walking backwards. Keep one instruction after each PEYEN change
 * (PGR 4-40). Never enter a zero-trip hardware loop (PGR 4-45).
 * __SHARC_INTERNAL_SIMD__: SIMD accesses reach internal memory only (sharc-isa chip.rs). */
// Assembly implementations of memcpy and memmove for REQ-TC-475.
void *memcpy(void *restrict, const void *restrict, unsigned);
void *memmove(void *, const void *, unsigned);
asm(
#ifdef __SHARC_INTERNAL_SIMD__
/* Short forward copies need neither an SDRAM check nor a mode switch.
 * One scalar word in flight also handles external memory. Keep this entry
 * independent so a memcpy-only link can drop the backward walk. */
"    .global _memcpy;\n"
"    .type _memcpy, @function;\n"
"_memcpy:\n"
"    R1 = LSHIFT R12 BY -4;\n"
"    IF NOT SZ JUMP .Lcpy_large (DB);\n"
"    R0 = PASS R4, I4 = R8;\n"
"    R1 = R12 - 1, I13 = R4;\n"
".Lcpy_scalar:\n"
"    I12 = DM(-1, I6);\n"
"    IF GE R2 = DM(I4, M6);\n"
"    IF LE JUMP .Lcpy_end;\n"
"    LCNTR = R1, DO .Lcpy_word UNTIL LCE;\n"
".Lcpy_word:\n"
"    R2 = DM(I4, M6), PM(I13, M14) = R2;\n"
".Lcpy_end:\n"
"    IF GE PM(I13, M14) = R2;\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
".Lcpy_large:\n"
"    R2 = R4 OR R8;\n"
"    R2 = LSHIFT R2 BY -21;\n"
"    IF NOT SZ JUMP .Lcpy_scalar (DB);\n"
"    R1 = R12 - 1;\n"
"    BTST R12 BY 0;\n"
"    IF NOT SZ R2 = DM(I4, M6);\n"
"    IF NOT SZ PM(I13, M14) = R2;\n"
"    R1 = LSHIFT R12 BY -1;\n"
"    M4 = 2;\n"
"    M12 = 2;\n"
"    R1 = R1 - 1, I12 = DM(M7, I6);\n"
"    BIT SET MODE1 0x200000;\n"
"    NOP;\n"
"    R2 = DM(I4, M4);\n"
"    LCNTR = R1, DO .Lcpy_pair UNTIL LCE;\n"
".Lcpy_pair:\n"
"    R2 = DM(I4, M4), PM(I13, M12) = R2;\n"
"    PM(I13, M12) = R2;\n"
"    BIT CLR MODE1 0x200000;\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
"    .size _memcpy, . - _memcpy;\n"
#endif
"    .global _memmove;\n"
"    .type _memmove, @function;\n"
"_memmove:\n"
"    R1 = LSHIFT R12 BY -1;\n"
"    IF SZ JUMP .Lcopy_small (DB);\n"
"    COMPU(R4, R8), I4 = R8;\n"
"    I13 = R4;\n"
"    IF LE JUMP .Lcopy_forward;\n"
/* Start the backwards walk at the final pair. */
"    R2 = R12 - 1;\n"
"    R2 = R2 - 1;\n"
"    R8 = R8 + R2;\n"
"    R2 = R4 + R2, I4 = R8;\n"
"    M4 = -2;\n"
"    JUMP .Lcopy_pairs (DB);\n"
"    I13 = R2;\n"
"    M12 = -2;\n"
#ifndef __SHARC_INTERNAL_SIMD__
"    .size _memmove, . - _memmove;\n"
"    .global _memcpy;\n"
"    .type _memcpy, @function;\n"
"_memcpy:\n"
"    R1 = LSHIFT R12 BY -1;\n"
"    IF SZ JUMP .Lcopy_small (DB);\n"
"    I4 = R8;\n"
"    I13 = R4;\n"
#endif
".Lcopy_forward:\n"
"    M4 = 2;\n"
"    M12 = 2;\n"
".Lcopy_pairs:\n"
"    I12 = DM(-1, I6);\n"
#ifdef __SHARC_INTERNAL_SIMD__
/* External SDRAM only services the explicit lane there (PGR 4-103). */
"    R2 = R4 OR R8;\n"
"    R2 = LSHIFT R2 BY -21;\n"
"    IF NOT SZ JUMP .Lcopy_external;\n"
#endif
"    R1 = R1 - 1;\n"
"    BIT SET MODE1 0x200000;\n"
"    IF EQ JUMP .Lcopy_last (DB);\n"
"    NOP;\n"
"    R2 = DM(I4, M4);\n"
/* Store the previous pair while loading the next. No read beyond either end. */
"    LCNTR = R1, DO .Lcopy_body UNTIL LCE;\n"
".Lcopy_body:\n"
"    R2 = DM(I4, M4), PM(I13, M12) = R2;\n"
".Lcopy_last:\n"
"    PM(I13, M12) = R2;\n"
"    BIT CLR MODE1 0x200000;\n"
"    NOP;\n"
"    BTST R12 BY 0;\n"
"    IF SZ JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
"    RFRAME;\n"
/* After the backwards loop both pointers are one below the low word. */
"    R8 = M4;\n"
"    R8 = LSHIFT R8 BY -31;\n"
"    M4 = R8;\n"
"    M12 = R8;\n"
"    R2 = DM(M4, I4);\n"
"    PM(M12, I13) = R2;\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    NOP;\n"
".Lcopy_small:\n"
"    I12 = DM(-1, I6);\n"
"    R12 = PASS R12;\n"
#ifdef __SHARC_INTERNAL_SIMD__
/* 09000014: no conditional memory access in either branch delay slot. */
"    IF NE R2 = DM(I4, M5);\n"
"    IF NE PM(I13, M13) = R2;\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
"    RFRAME;\n"
".Lcopy_external:\n"
/* The backward pair starts one word below the last scalar word. */
"    R2 = M4;\n"
"    R2 = ASHIFT R2 BY -1;\n"
"    BTST R2 BY 31;\n"
"    IF SZ JUMP .Lcopy_direction (DB);\n"
"    M4 = R2;\n"
"    M12 = R2;\n"
"    MODIFY(I4, 1);\n"
"    MODIFY(I13, 1);\n"
".Lcopy_direction:\n"
"    LCNTR = R12, DO .Lcopy_word UNTIL LCE;\n"
"    R2 = DM(I4, M4);\n"
".Lcopy_word:\n"
"    PM(I13, M12) = R2;\n"
"    JUMP (M14, I12) (DB);\n"
"    R0 = R4;\n"
#else
"    R0 = R4;\n"
"    IF NE R2 = DM(I4, M5);\n"
"    JUMP (M14, I12) (DB);\n"
"    IF NE PM(I13, M13) = R2;\n"
#endif
"    RFRAME;\n"
#ifdef __SHARC_INTERNAL_SIMD__
"    .size _memmove, . - _memmove;\n"
#else
"    .size _memcpy, . - _memcpy;\n"
#endif
);

/* ------------------------------------------------------------------ memory fill */
void *memset(void *, int, unsigned);
asm(
"    .global _memset;\n"
"    .type _memset, @function;\n"
"_memset:\n"
"    I12 = DM(-1, I6);\n"
"    R1 = LSHIFT R12 BY -1;\n"
"    IF SZ JUMP .Lfill_tail (DB);\n"
"    R0 = PASS R4, I4 = R4;\n"
"    BTST R12 BY 0;\n"
#ifdef __SHARC_INTERNAL_SIMD__
"    R2 = LSHIFT R4 BY -21;\n"
"    IF NOT SZ JUMP .Lfill_external (DB);\n"
"    BTST R12 BY 0;\n"
#endif
"    S8 = R8;\n"
"    BIT SET MODE1 0x200000;\n"
"    M4 = 2;\n"
"    LCNTR = R1, DO .Lfill_body UNTIL LCE;\n"
".Lfill_body:\n"
"    DM(I4, M4) = R8;\n"
"    BIT CLR MODE1 0x200000;\n"
#ifdef __SHARC_INTERNAL_SIMD__
"    NOP;\n"
".Lfill_tail:\n"
"    IF NOT SZ DM(I4, M5) = R8;\n"
"    JUMP (M14, I12) (DB);\n"
"    RFRAME;\n"
"    NOP;\n"
".Lfill_external:\n"
"    LCNTR = R12, DO .Lfill_word UNTIL LCE;\n"
".Lfill_word:\n"
"    DM(I4, M6) = R8;\n"
"    JUMP (M14, I12) (DB);\n"
"    RFRAME;\n"
"    NOP;\n"
#else
".Lfill_tail:\n"
/* Keep two instructions between the mode change and any external store
 * (ADSP-21489 anomaly 09000022). The frame itself is in internal DM. */
"    JUMP (M14, I12) (DB);\n"
"    RFRAME;\n"
"    IF NOT SZ DM(I4, M5) = R8;\n"
#endif
"    .size _memset, . - _memset;\n"
);

/* ------------------------------------------------------------------ memory comparison */
/* Compare four words per pass. Either lane can terminate the loop. Replay
 * just the differing group in address order to find the first mismatch. */
// Assembly implementation of memcmp for REQ-TC-475.
int memcmp(const void *, const void *, unsigned);
asm(
"    .global _memcmp;\n"
"    .type _memcmp, @function;\n"
"_memcmp:\n"
"    R1 = LSHIFT R12 BY -2;\n"
"    IF SZ JUMP .Lcmp_tail (DB);\n"
"    I4 = R4;\n"
"    I13 = R8;\n"
#ifdef __SHARC_INTERNAL_SIMD__
"    R2 = R4 OR R8;\n"
"    R2 = LSHIFT R2 BY -21;\n"
"    IF NOT SZ JUMP .Lcmp_scalar;\n"
#endif
"    M4 = 2;\n"
"    BIT SET MODE1 0x200000;\n"
"    M12 = 2;\n"
"    R0 = R0 XOR R0;\n"
"    LCNTR = R1, DO .Lcmp_pair UNTIL LCE;\n"
"    IF NE JUMP .Lcmp_diff (LA);\n"
"    R4 = DM(I4, M4), R8 = PM(I13, M12);\n"
"    R0 = R4 XOR R8, R1 = DM(I4, M4), R2 = PM(I13, M12);\n"
"    IF EQ R0 = R1 XOR R2;\n"
/* A SIMD jump requires both conditions. Exchange and combine the lane
 * differences so that even one unequal word sets NE in both lanes. */
"    R1 = S0;\n"
".Lcmp_pair:\n"
"    R0 = R0 OR R1;\n"
"    IF NE JUMP .Lcmp_diff;\n"
"    BIT CLR MODE1 0x200000;\n"
"    NOP;\n"
".Lcmp_tail:\n"
"    R12 = FEXT R12 BY 0:2;\n"
".Lcmp_scalar:\n"
"    I12 = DM(-1, I6);\n"
"    R0 = 0;\n"
"    IF SZ JUMP .Lcmp_done;\n"
".Lcmp_word:\n"
"    R4 = DM(I4, M6), R8 = PM(I13, M14);\n"
"    COMPU(R4, R8);\n"
"    IF NE JUMP .Lcmp_order;\n"
"    R12 = R12 - 1;\n"
"    IF NE JUMP .Lcmp_word;\n"
".Lcmp_done:\n"
"    JUMP (M14, I12) (DB);\n"
"    NOP;\n"
"    RFRAME;\n"
".Lcmp_order:\n"
"    R0 = 1;\n"
"    JUMP (M14, I12) (DB);\n"
"    IF LT R0 = -R0;\n"
"    RFRAME;\n"
".Lcmp_diff:\n"
"    BIT CLR MODE1 0x200000;\n"
"    NOP;\n"
"    R12 = 4;\n"
"    BTST R12 BY 2;\n"
"    JUMP .Lcmp_scalar (DB);\n"
"    MODIFY(I4, -4);\n"
"    MODIFY(I13, -4);\n"
"    .size _memcmp, . - _memcmp;\n"
);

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
