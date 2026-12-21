// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* __sharc_strtof40 (strtod for the 40-bit format: <stdlib.h> maps strtod to
 * __sharc_strtod40 under -fdouble=40): correctly rounded to 32 significant bits straight
 * from the decimal (fpscan.c); overflow +-infinity, below 2^-126 after rounding +-0, NAN the
 * SHARC's NaN (all ones); no errno. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1495
__f40 __sharc_strtof40(const char *restrict s, char **restrict end)
{
    union {
        __f40 f;
        sc_u32 w[2];
    } b;
    struct sc_fp v;
    const char *p = __sharc_scanfp(s, 32, &v);
    if (end)
        *end = (char *)p;
    __sharc_fp_to40(&v, &b.w[0], &b.w[1]);
    return b.f;
}

// TRLC-LINKS: REQ-TC-1495
__f40 __sharc_strtod40(const char *restrict s, char **restrict end)
{
    return __sharc_strtof40(s, end);
}
