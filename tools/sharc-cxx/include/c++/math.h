// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
// The functions of the C compiler's math.h (docs/libm.md). double is single precision, so the
// names without f are overloads of the same functions.
#define M_E 2.7182818284590452354
#define M_LOG2E 1.4426950408889634074
#define M_LOG10E 0.43429448190325182765
#define M_LN2 0.69314718055994530942
#define M_LN10 2.30258509299404568402
#define M_PI 3.14159265358979323846
#define M_PI_2 1.57079632679489661923
#define M_PI_4 0.78539816339744830962
#define M_1_PI 0.31830988618379067154
#define M_2_PI 0.63661977236758134308
#define M_2_SQRTPI 1.12837916709551257390
#define M_SQRT2 1.41421356237309504880
#define M_SQRT1_2 0.70710678118654752440
#define HUGE_VALF __builtin_huge_valf()
#define HUGE_VAL HUGE_VALF
#define INFINITY HUGE_VALF
#define NAN __builtin_bit_cast(float, 0x7fc00000u)

extern "C" {
// No errno and no exception flags: a call changes nothing in memory.
#define __SHARC_PURE __attribute__((const))
__SHARC_PURE float fabsf(float), truncf(float), floorf(float), ceilf(float), roundf(float), rintf(float), nearbyintf(float), logbf(float);
__SHARC_PURE float sqrtf(float), expf(float), exp2f(float), logf(float), log2f(float), log10f(float), sinf(float), cosf(float);
__SHARC_PURE float tanf(float), atanf(float), asinf(float), acosf(float), sinhf(float), coshf(float), tanhf(float), asinhf(float);
__SHARC_PURE float acoshf(float), atanhf(float), cbrtf(float), expm1f(float), log1pf(float);
__SHARC_PURE float copysignf(float, float), fminf(float, float), fmaxf(float, float), fdimf(float, float), fmodf(float, float);
__SHARC_PURE float remainderf(float, float), nextafterf(float, float), atan2f(float, float), powf(float, float), hypotf(float, float);
__SHARC_PURE float exp10f(float), sinpif(float), cospif(float), ldexpf(float, int), scalbnf(float, int);
__SHARC_PURE int ilogbf(float);
__SHARC_PURE long lrintf(float), lroundf(float);
#undef __SHARC_PURE
float modff(float, float *), frexpf(float, int *), remquof(float, float, int *);
void sincosf(float, float *, float *);
}

// A call with an integer takes the double overload, as the standard says.
#define __SHARC_OVERLOAD(name) \
    inline float name(float x) { return name##f(x); } \
    inline double name(double x) { return name##f(x); } \
    template <class T> inline auto name(T x) -> decltype(double(x % 1)) { return name##f(x); }
#define __SHARC_OVERLOAD2(name) \
    inline float name(float x, float y) { return name##f(x, y); } \
    template <class T, class U> inline auto name(T x, U y) -> decltype(x * y * 1.0) { return name##f(x, y); }
__SHARC_OVERLOAD(fabs)
__SHARC_OVERLOAD(trunc)
__SHARC_OVERLOAD(floor)
__SHARC_OVERLOAD(ceil)
__SHARC_OVERLOAD(round)
__SHARC_OVERLOAD(rint)
__SHARC_OVERLOAD(nearbyint)
__SHARC_OVERLOAD(logb)
__SHARC_OVERLOAD(sqrt)
__SHARC_OVERLOAD(exp)
__SHARC_OVERLOAD(exp2)
__SHARC_OVERLOAD(log)
__SHARC_OVERLOAD(log2)
__SHARC_OVERLOAD(log10)
__SHARC_OVERLOAD(sin)
__SHARC_OVERLOAD(cos)
__SHARC_OVERLOAD(tan)
__SHARC_OVERLOAD(atan)
__SHARC_OVERLOAD(asin)
__SHARC_OVERLOAD(acos)
__SHARC_OVERLOAD(sinh)
__SHARC_OVERLOAD(cosh)
__SHARC_OVERLOAD(tanh)
__SHARC_OVERLOAD(asinh)
__SHARC_OVERLOAD(acosh)
__SHARC_OVERLOAD(atanh)
__SHARC_OVERLOAD(cbrt)
__SHARC_OVERLOAD(expm1)
__SHARC_OVERLOAD(log1p)
__SHARC_OVERLOAD2(copysign)
__SHARC_OVERLOAD2(fmin)
__SHARC_OVERLOAD2(fmax)
__SHARC_OVERLOAD2(fdim)
__SHARC_OVERLOAD2(fmod)
__SHARC_OVERLOAD2(remainder)
__SHARC_OVERLOAD2(nextafter)
__SHARC_OVERLOAD2(atan2)
__SHARC_OVERLOAD2(pow)
__SHARC_OVERLOAD2(hypot)
#undef __SHARC_OVERLOAD
#undef __SHARC_OVERLOAD2
// TRLC-LINKS: REQ-TC-1641
inline float ldexp(float x, int n) { return ldexpf(x, n); }
// TRLC-LINKS: REQ-TC-1641
inline float modf(float x, float *whole) { return modff(x, whole); }
// TRLC-LINKS: REQ-TC-1641
inline float frexp(float x, int *exponent) { return frexpf(x, exponent); }
// TRLC-LINKS: REQ-TC-1641
inline long lrint(float x) { return lrintf(x); }
// TRLC-LINKS: REQ-TC-1641
inline long lround(float x) { return lroundf(x); }
// TRLC-LINKS: REQ-TC-1641
inline bool isnan(float x) { return x != x; }
// TRLC-LINKS: REQ-TC-1641
inline bool isinf(float x) { return fabsf(x) == INFINITY; }
// TRLC-LINKS: REQ-TC-1641
inline bool isfinite(float x) { return fabsf(x) < INFINITY; }
// TRLC-LINKS: REQ-TC-1641
inline bool signbit(float x) { return __builtin_bit_cast(int, x) < 0; }
