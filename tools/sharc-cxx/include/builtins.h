// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#ifdef __cplusplus
extern "C" float __builtin_fclipf(float, float) __attribute__((const));
#endif
// Reciprocal and reciprocal square root seeds (PGR 11-41, 11-43).
// TRLC-LINKS: REQ-TC-1641
static inline float frecipsf(float x) {
    float y;
    asm("%F0 = RECIPS %F1;" : "=r"(y) : "r"(x));
    return y;
}
// TRLC-LINKS: REQ-TC-1641
static inline float frsqrtsf(float x) {
    float y;
    asm("%F0 = RSQRTS %F1;" : "=r"(y) : "r"(x));
    return y;
}
// TRLC-LINKS: REQ-TC-1641
static inline float fclipf(float x, float limit) { return __builtin_fclipf(x, limit); }
