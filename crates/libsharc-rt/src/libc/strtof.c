// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* strtof (C11 7.22.1.3) and strtod of the default model, where double is float
 * (<stdlib.h> names __sharc_strtod40 for -fdouble=40): correctly rounded (fpscan.c);
 * overflow gives +-infinity and values below 2^-126 after rounding +-0 (no subnormals);
 * NAN gives the SHARC's NaN (all ones); no errno. */
#include "libc.h"

// TRLC-LINKS: REQ-TC-1495
float strtof(const char *restrict s, char **restrict end)
{
    union {
        float f;
        sc_u32 u;
    } b;
    struct sc_fp v;
    const char *p = __sharc_scanfp(s, 24, &v);
    if (end)
        *end = (char *)p;
    b.u = __sharc_fp_to32(&v);
    return b.f;
}

/* The default model's double is float: the same function under the double name (declared
 * with float here, so this object does not record a double format, docs/abi.md). */
// TRLC-LINKS: REQ-TC-1495
float strtod(const char *restrict s, char **restrict end)
{
    return strtof(s, end);
}
