// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt: the 40-bit float helpers called by sharc-cc (docs/abi.md "Run-time helper
 * routines"): division, square root and the conversions. The rules of rt.c hold here: the exact
 * bits of the sir interpreter, and no use of the operation being implemented. */

typedef unsigned int u32;
typedef int i32;
typedef unsigned long long u64;
typedef long long i64;

/* rt.c */
u64 _sharc_shl64(u64 a, int n);
int _sharc_ucmp64(u64 a, u64 b);

/* A 64-bit value and its two words, least significant first (docs/abi.md). */
typedef union {
    u64 v;
    u32 w[2];
} w64;

// TRLC-LINKS: REQ-TC-217
static int negative64(i64 x)
{
    w64 a;
    a.v = (u64)x;
    return (a.w[1] >> 31) != 0;
}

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
    if (negative64(v))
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
