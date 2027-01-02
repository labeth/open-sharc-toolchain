// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#ifdef __cplusplus
extern "C" {
#endif
// Runs the constructors of all static objects. main() in C++ does so by itself. A program whose
// main() is in C calls this first, from a C++ function.
void sharc_run_constructors(void);

// The low word of the cycle counter of the core (EMUCLK, PGR A-31). Differences of two readings
// are right while less than 2^32 cycles pass.
// TRLC-LINKS: REQ-TC-1641
static inline unsigned sharc_cycles(void) {
    unsigned n;
    asm volatile("%0 = EMUCLK;" : "=r"(n));
    return n;
}
#ifdef __cplusplus
}
#endif
