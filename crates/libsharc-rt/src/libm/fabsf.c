// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* fabsf, copysignf (C11 7.12.7.2, 7.12.11.1). Exact; the sign bit only. */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float fabsf(float x)
{
    return libm_asfloat(libm_asuint(x) & 0x7fffffffu);
}

// TRLC-LINKS: REQ-TC-062
float copysignf(float x, float y)
{
    return libm_asfloat((libm_asuint(x) & 0x7fffffffu) | (libm_asuint(y) & 0x80000000u));
}
