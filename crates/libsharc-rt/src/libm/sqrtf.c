// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* sqrtf (C11 7.12.7.5). Correctly rounded: the compiler's square root (inline at -O2, the
 * run-time helper __sharc_fsqrt at -Os; docs/abi.md). */
#include "libm.h"

// TRLC-LINKS: REQ-TC-062
float sqrtf(float x)
{
    return __builtin_sqrtf(x);
}
