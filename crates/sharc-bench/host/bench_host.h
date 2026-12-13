/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Host shim for building a benchmark kernel with the system C compiler (the x86 oracle,
 * crates/sharc-bench/src/host.rs). Included before the kernel with `-include`.
 *
 * - `__pm` / `__dm` (sharc-cc memory-space qualifiers, docs/abi.md) mean nothing on the host.
 * - `double` is `float` in sharc-cc's default mode (__DOUBLES_ARE_FLOATS__, docs/abi.md); the
 *   host build maps the keyword here and makes unsuffixed constants float with
 *   `-fsingle-precision-constant`, so both evaluate in binary32.
 * - The SHARC flushes denormal operands and results to zero (PGR 3-38); the host
 *   driver (host_main.c) sets FTZ and DAZ in MXCSR before the kernel. */
#ifndef SHARC_BENCH_HOST_H
#define SHARC_BENCH_HOST_H
/* Kernels that call the math library get cfront's built-in headers (written next to the
 * kernel, crates/sharc-bench/src/libm.rs), included here before `double` is mapped: they
 * mention `long double`. */
#ifdef SHARC_BENCH_LIBM
#include <math.h>
#include <sharc_math.h>
#endif
#define __pm
#define __dm
#define double float
#endif
