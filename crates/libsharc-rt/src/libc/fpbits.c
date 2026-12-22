// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* The float and 40-bit encodings taken apart and put together (struct sc_fp, libc.h).
 * float: sign, 8-bit exponent, 23-bit fraction; the 40-bit format: sign, 8-bit exponent,
 * 31-bit fraction, stored as word 0 = bits 7-0 in its bits 31-24 and word 1 = bits 39-8
 * (docs/abi.md).
 * Exponent field 0 is zero (a subnormal encoding reads as zero), 255 infinity or NaN. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1490
static void fp_split(struct sc_fp *v, sc_u32 sign, sc_u32 ex, sc_u32 frac, int p)
{
    v->neg = sign != 0;
    v->p = p;
    v->m = 0;
    v->e = 0;
    if (ex == 0) {
        v->cls = SC_ZERO;
    } else if (ex == 255) {
        v->cls = frac ? SC_NAN : SC_INF;
    } else {
        v->cls = SC_NUM;
        v->m = frac | (1u << (p - 1));
        v->e = (int)ex - 127 - (p - 1);
    }
}

// TRLC-LINKS: REQ-TC-1490
void __sharc_fp_from32(struct sc_fp *v, sc_u32 bits)
{
    fp_split(v, bits >> 31, (bits >> 23) & 0xFFu, bits & 0x7FFFFFu, 24);
}

// TRLC-LINKS: REQ-TC-1490
void __sharc_fp_from40(struct sc_fp *v, sc_u32 w0, sc_u32 w1)
{
    fp_split(v, w1 >> 31, (w1 >> 23) & 0xFFu, ((w1 & 0x7FFFFFu) << 8) | (w0 >> 24), 32);
}

/* The sign, biased exponent field and fraction of v in a format with p - 1 fraction bits:
 * NaN all ones (the SHARC's NaN), infinity exponent 255. */
// TRLC-LINKS: REQ-TC-1490
static sc_u32 fp_fields(const struct sc_fp *v, sc_u32 *ex, sc_u32 *frac)
{
    sc_u32 fmask = (1u << (v->p - 1)) - 1u;
    *ex = 0;
    *frac = 0;
    if (v->cls == SC_NAN) {
        *ex = 255;
        *frac = fmask;
        return 1;
    }
    if (v->cls == SC_INF) {
        *ex = 255;
    } else if (v->cls == SC_NUM) {
        *ex = (sc_u32)(v->e + (v->p - 1) + 127);
        *frac = v->m & fmask;
    }
    return v->neg ? 1u : 0u;
}

// TRLC-LINKS: REQ-TC-1490
sc_u32 __sharc_fp_to32(const struct sc_fp *v)
{
    sc_u32 ex, frac;
    sc_u32 s = fp_fields(v, &ex, &frac);
    return (s << 31) | (ex << 23) | frac;
}

// TRLC-LINKS: REQ-TC-1490
void __sharc_fp_to40(const struct sc_fp *v, sc_u32 *w0, sc_u32 *w1)
{
    sc_u32 ex, frac;
    sc_u32 s = fp_fields(v, &ex, &frac);
    *w1 = (s << 31) | (ex << 23) | (frac >> 8);
    *w0 = (frac & 0xFFu) << 24;
}
