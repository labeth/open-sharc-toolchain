// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* Internal declarations shared by the conversion and stdio members of libsharc-rt
 * (docs/stdio.md). Not installed: the driver splices this text in place of the
 * `#include "libc.h"` line. The members that include it use only integer operations, so the
 * same C builds with the host cc for the host tests; the float and __f40 interfaces live in
 * members of their own (strtof.c, strtof40.c, ftoa.c) and reach the values through their
 * bits. */
#ifndef SHARC_LIBC_H
#define SHARC_LIBC_H

typedef unsigned int sc_u32;
typedef unsigned long long sc_u64;

/* ------------------------------------------------------------------ floating values */

#define SC_ZERO 0
#define SC_NUM 1
#define SC_INF 2
#define SC_NAN 3

/* A floating value taken apart: class, sign, and for SC_NUM the significand m with its
 * hidden bit at p - 1 (p = 24 for float, 32 for the 40-bit format) and the exponent e:
 * the value is (-1)^neg * m * 2^e. */
struct sc_fp {
    int cls;
    int neg;
    int p;
    sc_u32 m;
    int e;
};

/* An IEEE single encoding (a subnormal reads as zero, as the hardware reads it). */
void __sharc_fp_from32(struct sc_fp *v, sc_u32 bits);
/* A 40-bit value from its two memory words (bits 7-0 in bits 31-24 of w0, then bits 39-8). */
void __sharc_fp_from40(struct sc_fp *v, sc_u32 w0, sc_u32 w1);
/* The encodings of a value of precision 24 or 32 (cls, neg, m, e as above, in range). */
sc_u32 __sharc_fp_to32(const struct sc_fp *v);
void __sharc_fp_to40(const struct sc_fp *v, sc_u32 *w0, sc_u32 *w1);

/* Reads the longest initial subject sequence of a floating number at s (C11 7.22.1.3:
 * white space, sign, decimal or hexadecimal digits with an optional exponent, INF,
 * INFINITY, NAN, NAN(chars)) and rounds its exact value once to p significant bits
 * (24 or 32), to nearest, ties to even, with an unbounded exponent; a rounded value
 * above the format's range is infinity, below 2^-126 zero (no subnormals). Returns the
 * end of the sequence, or s when there is none (then v is +0). */
const char *__sharc_scanfp(const char *s, int p, struct sc_fp *v);

/* ------------------------------------------------------------------ exact decimals */

/* A finite value as an exact decimal fraction in base 10^9: SC_NI integer limbs and
 * SC_NF fraction limbs, most significant first. Every float and 40-bit value has at most
 * 39 integer digits (< 2^128) and 157 fraction digits (2^-157 is the smallest step), so
 * the representation is exact. Digit position k is the 10^k place. */
#define SC_NI 6
#define SC_NF 18
#define SC_NL (SC_NI + SC_NF)
#define SC_B 1000000000u
#define SC_NOPOS (-10000)

struct sc_dec {
    sc_u32 d[SC_NL];
};

/* x = m * 2^e exactly (m < 2^32, -157 <= e <= 104). */
void __sharc_dec_set(struct sc_dec *x, sc_u32 m, int e);
/* Rounds x to keep the digit positions >= k: SC_RNEAR to nearest with ties to even,
 * SC_RDOWN toward zero, SC_RUP away from zero. */
#define SC_RNEAR 0
#define SC_RDOWN 1
#define SC_RUP 2
void __sharc_dec_round(struct sc_dec *x, int k, int mode);
/* The position of the leading (lowest) nonzero digit; SC_NOPOS when x is zero. */
int __sharc_dec_lead(const struct sc_dec *x);
int __sharc_dec_low(const struct sc_dec *x);

/* ------------------------------------------------------------------ output */

struct sc_sink;
struct sc_spec;

/* Formats one floating argument, given as its words w0 (and w1 when ext: a 40-bit value). */
typedef void (*sc_fp_arg)(struct sc_sink *s, const struct sc_spec *sp, int ext, sc_u32 w0,
                          sc_u32 w1);

/* Where formatted characters go: SC_COUNT counts only, SC_BUF writes [p, end),
 * SC_UNBOUNDED writes from p on, SC_HOOK calls __sharc_putchar. n counts every character.
 * fp formats floating arguments for __sharc_vformat; 0 in the integer-only functions. */
#define SC_COUNT 0
#define SC_BUF 1
#define SC_UNBOUNDED 2
#define SC_HOOK 3
struct sc_sink {
    char *p;
    char *end;
    int n;
    int kind;
    sc_fp_arg fp;
};
void __sharc_put(struct sc_sink *s, int c);
/* Prints positions hi down to lo of x (zeros outside its range). */
void __sharc_dec_emit(struct sc_sink *s, const struct sc_dec *x, int hi, int lo);

/* A conversion specification: flags, width, precision (< 0: none), conversion letter. */
#define SC_FMINUS 1
#define SC_FPLUS 2
#define SC_FSPACE 4
#define SC_FHASH 8
#define SC_FZERO 16
struct sc_spec {
    int flags;
    int width;
    int prec;
    int conv;
};
/* One %e %E %f %F %g %G %a %A conversion of v, padded to the field width. */
void __sharc_fmt_fp(struct sc_sink *s, const struct sc_spec *sp, const struct sc_fp *v);

/* printf modes: the formats of double and long double arguments (bit set: 40-bit, two
 * stack words; clear: float, one word). */
#define SC_D40 1
#define SC_LD40 2
int __sharc_vformat(struct sc_sink *s, const char *fmt, __builtin_va_list ap, int mode);
int __sharc_vsnprintf_m(char *buf, unsigned n, const char *fmt, __builtin_va_list ap,
                        int mode);
int __sharc_vsprintf_m(char *buf, const char *fmt, __builtin_va_list ap, int mode);
int __sharc_vprintf_m(const char *fmt, __builtin_va_list ap, int mode);

/* The shortest decimal that reads back as v (docs/stdio.md), into buf as snprintf does. */
int __sharc_shortest(char *buf, unsigned n, const struct sc_fp *v);

/* The output hook (putchar_hook.c holds the default, which drops the character). */
int __sharc_putchar(int c);

#endif
