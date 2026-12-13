// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* fminf, fmaxf, fdimf (C11 7.12.12). Exact. A NaN argument is treated as missing data:
 * the other argument is returned. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float fminf(float x, float y)
{
    if (x != x)
        return y;
    if (y != y)
        return x;
    if (x == y) /* -0 below +0 */
        return libm_asfloat(libm_asuint(x) | libm_asuint(y));
    return x < y ? x : y;
}

// TRLC-LINKS: REQ-TC-062
float fmaxf(float x, float y)
{
    if (x != x)
        return y;
    if (y != y)
        return x;
    if (x == y)
        return libm_asfloat(libm_asuint(x) & libm_asuint(y));
    return x > y ? x : y;
}

// TRLC-LINKS: REQ-TC-062
float fdimf(float x, float y)
{
    if (x != x || y != y)
        return x + y;
    return x > y ? x - y : 0.0f;
}
