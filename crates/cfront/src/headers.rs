// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
// SPDX-License-Identifier: MIT
//! Built-in freestanding headers (C11 clause 4p6 plus the fixed-point and
//! SHARC extension headers), written for the target model described in the
//! crate documentation. They are searched after the user include
//! directories.

// TRLC-LINKS: REQ-TC-051
/// Returns the text of a built-in header, if `name` is one.
pub fn builtin_header(name: &str) -> Option<&'static str> {
    HEADERS.iter().find(|(n, _)| *n == name).map(|(_, t)| *t)
}

/// Every built-in header: name and text.
const HEADERS: &[(&str, &str)] = &[
    ("stddef.h", STDDEF),
    ("stdint.h", STDINT),
    ("stdbool.h", STDBOOL),
    ("limits.h", LIMITS),
    ("float.h", FLOAT),
    ("stdarg.h", STDARG),
    ("iso646.h", ISO646),
    ("stdalign.h", STDALIGN),
    ("stdnoreturn.h", STDNORETURN),
    ("stdfix.h", STDFIX),
    ("sharc.h", SHARC),
    ("math.h", MATH),
    ("sharc_math.h", SHARC_MATH),
    ("stdio.h", STDIO),
    ("stdlib.h", STDLIB),
    ("sharc40.h", SHARC40),
];

/// Names of all built-in headers (the names of `HEADERS`, in the same order).
pub const BUILTIN_HEADERS: &[&str] = &[
    "stddef.h",
    "stdint.h",
    "stdbool.h",
    "limits.h",
    "float.h",
    "stdarg.h",
    "iso646.h",
    "stdalign.h",
    "stdnoreturn.h",
    "stdfix.h",
    "sharc.h",
    "math.h",
    "sharc_math.h",
    "stdio.h",
    "stdlib.h",
    "sharc40.h",
];

// TRLC-LINKS: REQ-TC-1530
const SHARC40: &str = r#"#ifndef __CFRONT_SHARC40_H
#define __CFRONT_SHARC40_H
/* Where arrays of floating data live, for source that is built with a 32-bit and with a
   40-bit double (docs/abi.md, "Native 40-bit objects"):

       double DOUBLE_DM x[N];           samples, in data memory
       double DOUBLE_PM h[T];           coefficients, in program memory
       double dot(const double DOUBLE_DM *x, const double DOUBLE_PM *h, int n);

   With a 40-bit double these are native 40-bit objects (__dm40, __pm40): one memory word a
   value, loaded and stored by one data-register move. With a 32-bit or a 64-bit double they
   are an ordinary object and a __pm object. F40_DM and F40_PM are for the type __f40. */
#define F40_DM __dm40
#define F40_PM __pm40
#if __SHARC_DOUBLE_BITS__ == 40
#define DOUBLE_DM __dm40
#define DOUBLE_PM __pm40
#else
#define DOUBLE_DM
#define DOUBLE_PM __pm
#endif
#if __SHARC_LONG_DOUBLE_BITS__ == 40
#define LONG_DOUBLE_DM __dm40
#define LONG_DOUBLE_PM __pm40
#else
#define LONG_DOUBLE_DM
#define LONG_DOUBLE_PM __pm
#endif
#endif
"#;

const STDDEF: &str = r#"#ifndef __CFRONT_STDDEF_H
#define __CFRONT_STDDEF_H
typedef int ptrdiff_t;
typedef unsigned int size_t;
typedef int wchar_t;
typedef long long max_align_t;
#define NULL ((void *)0)
#define offsetof(type, member) __builtin_offsetof(type, member)
#endif
"#;

const STDINT: &str = r#"#ifndef __CFRONT_STDINT_H
#define __CFRONT_STDINT_H
/* CHAR_BIT is 32: there are no 8- or 16-bit exact-width types. */
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef int int_least8_t;
typedef int int_least16_t;
typedef int int_least32_t;
typedef long long int_least64_t;
typedef unsigned int uint_least8_t;
typedef unsigned int uint_least16_t;
typedef unsigned int uint_least32_t;
typedef unsigned long long uint_least64_t;
typedef int int_fast8_t;
typedef int int_fast16_t;
typedef int int_fast32_t;
typedef long long int_fast64_t;
typedef unsigned int uint_fast8_t;
typedef unsigned int uint_fast16_t;
typedef unsigned int uint_fast32_t;
typedef unsigned long long uint_fast64_t;
typedef int intptr_t;
typedef unsigned int uintptr_t;
typedef long long intmax_t;
typedef unsigned long long uintmax_t;

#define INT32_MIN (-2147483647 - 1)
#define INT32_MAX 2147483647
#define UINT32_MAX 4294967295U
#define INT64_MIN (-9223372036854775807LL - 1)
#define INT64_MAX 9223372036854775807LL
#define UINT64_MAX 18446744073709551615ULL

#define INT_LEAST8_MIN INT32_MIN
#define INT_LEAST8_MAX INT32_MAX
#define UINT_LEAST8_MAX UINT32_MAX
#define INT_LEAST16_MIN INT32_MIN
#define INT_LEAST16_MAX INT32_MAX
#define UINT_LEAST16_MAX UINT32_MAX
#define INT_LEAST32_MIN INT32_MIN
#define INT_LEAST32_MAX INT32_MAX
#define UINT_LEAST32_MAX UINT32_MAX
#define INT_LEAST64_MIN INT64_MIN
#define INT_LEAST64_MAX INT64_MAX
#define UINT_LEAST64_MAX UINT64_MAX

#define INT_FAST8_MIN INT32_MIN
#define INT_FAST8_MAX INT32_MAX
#define UINT_FAST8_MAX UINT32_MAX
#define INT_FAST16_MIN INT32_MIN
#define INT_FAST16_MAX INT32_MAX
#define UINT_FAST16_MAX UINT32_MAX
#define INT_FAST32_MIN INT32_MIN
#define INT_FAST32_MAX INT32_MAX
#define UINT_FAST32_MAX UINT32_MAX
#define INT_FAST64_MIN INT64_MIN
#define INT_FAST64_MAX INT64_MAX
#define UINT_FAST64_MAX UINT64_MAX

#define INTPTR_MIN INT32_MIN
#define INTPTR_MAX INT32_MAX
#define UINTPTR_MAX UINT32_MAX
#define INTMAX_MIN INT64_MIN
#define INTMAX_MAX INT64_MAX
#define UINTMAX_MAX UINT64_MAX

#define PTRDIFF_MIN INT32_MIN
#define PTRDIFF_MAX INT32_MAX
#define SIG_ATOMIC_MIN INT32_MIN
#define SIG_ATOMIC_MAX INT32_MAX
#define SIZE_MAX UINT32_MAX
#define WCHAR_MIN INT32_MIN
#define WCHAR_MAX INT32_MAX
#define WINT_MIN INT32_MIN
#define WINT_MAX INT32_MAX

#define INT8_C(x) (x)
#define INT16_C(x) (x)
#define INT32_C(x) (x)
#define INT64_C(x) (x ## LL)
#define UINT8_C(x) (x ## U)
#define UINT16_C(x) (x ## U)
#define UINT32_C(x) (x ## U)
#define UINT64_C(x) (x ## ULL)
#define INTMAX_C(x) (x ## LL)
#define UINTMAX_C(x) (x ## ULL)
#endif
"#;

const STDBOOL: &str = r#"#ifndef __CFRONT_STDBOOL_H
#define __CFRONT_STDBOOL_H
#define bool _Bool
#define true 1
#define false 0
#define __bool_true_false_are_defined 1
#endif
"#;

const LIMITS: &str = r#"#ifndef __CFRONT_LIMITS_H
#define __CFRONT_LIMITS_H
#define CHAR_BIT 32
#define SCHAR_MIN (-2147483647 - 1)
#define SCHAR_MAX 2147483647
#define UCHAR_MAX 4294967295U
#define CHAR_MIN SCHAR_MIN
#define CHAR_MAX SCHAR_MAX
#define MB_LEN_MAX 1
#define SHRT_MIN (-2147483647 - 1)
#define SHRT_MAX 2147483647
#define USHRT_MAX 4294967295U
#define INT_MIN (-2147483647 - 1)
#define INT_MAX 2147483647
#define UINT_MAX 4294967295U
#define LONG_MIN (-2147483647L - 1)
#define LONG_MAX 2147483647L
#define ULONG_MAX 4294967295UL
#define LLONG_MIN (-9223372036854775807LL - 1)
#define LLONG_MAX 9223372036854775807LL
#define ULLONG_MAX 18446744073709551615ULL
#endif
"#;

const FLOAT: &str = r#"#ifndef __CFRONT_FLOAT_H
#define __CFRONT_FLOAT_H
/* IEEE single precision; subnormals are flushed to zero by the hardware. */
#define FLT_RADIX 2
#define FLT_ROUNDS 1
#define FLT_EVAL_METHOD 0
#define FLT_MANT_DIG 24
#define FLT_DIG 6
#define FLT_DECIMAL_DIG 9
#define FLT_MIN_EXP (-125)
#define FLT_MIN_10_EXP (-37)
#define FLT_MAX_EXP 128
#define FLT_MAX_10_EXP 38
#define FLT_MAX 3.40282347e+38F
#define FLT_EPSILON 1.19209290e-07F
#define FLT_MIN 1.17549435e-38F
#define FLT_TRUE_MIN 1.17549435e-38F
#define FLT_HAS_SUBNORM 0
/* double and long double: IEEE single (-fdouble=32, the default), the SHARC 40-bit extended
 * float (32-bit significand, the exponent range of float) or IEEE double (-fdouble=64), each
 * flushing subnormals to zero; the limits are exact (hexadecimal). The 40-bit format has
 * DBL_DIG 9, one below the C minimum of 10 (docs/abi.md). */
#if __SHARC_DOUBLE_BITS__ == 32
#define DBL_MANT_DIG 24
#define DBL_DIG 6
#define DBL_DECIMAL_DIG 9
#define DBL_MIN_EXP (-125)
#define DBL_MIN_10_EXP (-37)
#define DBL_MAX_EXP 128
#define DBL_MAX_10_EXP 38
#define DBL_MAX 0x1.fffffep+127
#define DBL_EPSILON 0x1p-23
#define DBL_MIN 0x1p-126
#define DBL_TRUE_MIN 0x1p-126
#define DBL_HAS_SUBNORM 0
#elif __SHARC_DOUBLE_BITS__ == 40
#define DBL_MANT_DIG 32
#define DBL_DIG 9
#define DBL_DECIMAL_DIG 11
#define DBL_MIN_EXP (-125)
#define DBL_MIN_10_EXP (-37)
#define DBL_MAX_EXP 128
#define DBL_MAX_10_EXP 38
#define DBL_MAX 0x1.fffffffep+127
#define DBL_EPSILON 0x1p-31
#define DBL_MIN 0x1p-126
#define DBL_TRUE_MIN 0x1p-126
#define DBL_HAS_SUBNORM 0
#elif __SHARC_DOUBLE_BITS__ == 64
#define DBL_MANT_DIG 53
#define DBL_DIG 15
#define DBL_DECIMAL_DIG 17
#define DBL_MIN_EXP (-1021)
#define DBL_MIN_10_EXP (-307)
#define DBL_MAX_EXP 1024
#define DBL_MAX_10_EXP 308
#define DBL_MAX 0x1.fffffffffffffp+1023
#define DBL_EPSILON 0x1p-52
#define DBL_MIN 0x1p-1022
#define DBL_TRUE_MIN 0x1p-1022
#define DBL_HAS_SUBNORM 0
#endif
#if __SHARC_LONG_DOUBLE_BITS__ == 32
#define DECIMAL_DIG 9
#elif __SHARC_LONG_DOUBLE_BITS__ == 40
#define DECIMAL_DIG 11
#else
#define DECIMAL_DIG 17
#endif
#if __SHARC_LONG_DOUBLE_BITS__ == 32
#define LDBL_MANT_DIG 24
#define LDBL_DIG 6
#define LDBL_DECIMAL_DIG 9
#define LDBL_MIN_EXP (-125)
#define LDBL_MIN_10_EXP (-37)
#define LDBL_MAX_EXP 128
#define LDBL_MAX_10_EXP 38
#define LDBL_MAX 0x1.fffffep+127L
#define LDBL_EPSILON 0x1p-23L
#define LDBL_MIN 0x1p-126L
#define LDBL_TRUE_MIN 0x1p-126L
#define LDBL_HAS_SUBNORM 0
#elif __SHARC_LONG_DOUBLE_BITS__ == 40
#define LDBL_MANT_DIG 32
#define LDBL_DIG 9
#define LDBL_DECIMAL_DIG 11
#define LDBL_MIN_EXP (-125)
#define LDBL_MIN_10_EXP (-37)
#define LDBL_MAX_EXP 128
#define LDBL_MAX_10_EXP 38
#define LDBL_MAX 0x1.fffffffep+127L
#define LDBL_EPSILON 0x1p-31L
#define LDBL_MIN 0x1p-126L
#define LDBL_TRUE_MIN 0x1p-126L
#define LDBL_HAS_SUBNORM 0
#elif __SHARC_LONG_DOUBLE_BITS__ == 64
#define LDBL_MANT_DIG 53
#define LDBL_DIG 15
#define LDBL_DECIMAL_DIG 17
#define LDBL_MIN_EXP (-1021)
#define LDBL_MIN_10_EXP (-307)
#define LDBL_MAX_EXP 1024
#define LDBL_MAX_10_EXP 308
#define LDBL_MAX 0x1.fffffffffffffp+1023L
#define LDBL_EPSILON 0x1p-52L
#define LDBL_MIN 0x1p-1022L
#define LDBL_TRUE_MIN 0x1p-1022L
#define LDBL_HAS_SUBNORM 0
#endif
#endif
"#;

const STDARG: &str = r#"#ifndef __CFRONT_STDARG_H
#define __CFRONT_STDARG_H
typedef __builtin_va_list va_list;
#define va_start(ap, last) __builtin_va_start(ap, last)
#define va_arg(ap, type) __builtin_va_arg(ap, type)
#define va_end(ap) __builtin_va_end(ap)
#define va_copy(dest, src) __builtin_va_copy(dest, src)
#endif
"#;

const ISO646: &str = r#"#ifndef __CFRONT_ISO646_H
#define __CFRONT_ISO646_H
#define and &&
#define and_eq &=
#define bitand &
#define bitor |
#define compl ~
#define not !
#define not_eq !=
#define or ||
#define or_eq |=
#define xor ^
#define xor_eq ^=
#endif
"#;

const STDALIGN: &str = r#"#ifndef __CFRONT_STDALIGN_H
#define __CFRONT_STDALIGN_H
#define alignas _Alignas
#define alignof _Alignof
#define __alignas_is_defined 1
#define __alignof_is_defined 1
#endif
"#;

const STDNORETURN: &str = r#"#ifndef __CFRONT_STDNORETURN_H
#define __CFRONT_STDNORETURN_H
#define noreturn _Noreturn
#endif
"#;

const STDFIX: &str = r#"#ifndef __CFRONT_STDFIX_H
#define __CFRONT_STDFIX_H
/* ISO/IEC TR 18037 fixed-point types on this target:
   all _Fract sizes are 1.31 signed (0.32 unsigned), one word;
   _Accum is the 80-bit multiplier accumulator, s16.63 (unsigned 16.64), three words. */
#define fract _Fract
#define accum _Accum
#define sat _Sat
#define SFRACT_FBIT 31
#define FRACT_FBIT 31
#define LFRACT_FBIT 31
#define USFRACT_FBIT 32
#define UFRACT_FBIT 32
#define ULFRACT_FBIT 32
#define SACCUM_FBIT 63
#define ACCUM_FBIT 63
#define LACCUM_FBIT 63
#define USACCUM_FBIT 64
#define UACCUM_FBIT 64
#define ULACCUM_FBIT 64
#define SACCUM_IBIT 16
#define ACCUM_IBIT 16
#define LACCUM_IBIT 16
#define USACCUM_IBIT 16
#define UACCUM_IBIT 16
#define ULACCUM_IBIT 16
#define FRACT_MIN (-0.5r - 0.5r)
#define FRACT_MAX 0.9999999995343387126922607421875r
#define FRACT_EPSILON 0.0000000004656612873077392578125r
#define SFRACT_MIN (-0.5hr - 0.5hr)
#define SFRACT_MAX 0.9999999995343387126922607421875hr
#define SFRACT_EPSILON 0.0000000004656612873077392578125hr
#define LFRACT_MIN (-0.5lr - 0.5lr)
#define LFRACT_MAX 0.9999999995343387126922607421875lr
#define LFRACT_EPSILON 0.0000000004656612873077392578125lr
#define UFRACT_MAX 0.99999999976716935634613037109375ur
#define UFRACT_EPSILON 0.00000000023283064365386962890625ur
#define USFRACT_MAX 0.99999999976716935634613037109375uhr
#define USFRACT_EPSILON 0.00000000023283064365386962890625uhr
#define ULFRACT_MAX 0.99999999976716935634613037109375ulr
#define ULFRACT_EPSILON 0.00000000023283064365386962890625ulr
#define ACCUM_MIN (-65536.0k)
#define ACCUM_MAX 65536.0k
#define ACCUM_EPSILON 0.000000000000000000108420217248550443400745280086994171142578125k
#define UACCUM_MAX 65536.0uk
#define UACCUM_EPSILON 0.0000000000000000000542101086242752217003726400434970855712890625uk
#endif
"#;

const SHARC: &str = r#"#ifndef __CFRONT_SHARC_H
#define __CFRONT_SHARC_H
/* Address-space qualifiers: objects in program memory (PM) or data memory (DM). */
#define pm __pm
#define dm __dm
/* System register numbers for __builtin_sysreg_* (integer constant expressions). */
#define SYSREG_MODE1 0
#define SYSREG_MODE2 1
#define SYSREG_IMASK 2
#define SYSREG_IRPTL 3
#define SYSREG_LIRPTL 4
#define SYSREG_MMASK 5
#define SYSREG_ASTATX 6
#define SYSREG_ASTATY 7
#define SYSREG_STKYX 8
#define SYSREG_STKYY 9
#define SYSREG_USTAT1 10
#define SYSREG_USTAT2 11
#define SYSREG_USTAT3 12
#define SYSREG_USTAT4 13
#define SYSREG_FLAGS 14
#define SYSREG_IMASKP 15
#define SYSREG_LCNTR 16
/* Installs a handler for the interrupt with bit number irq_bit (run-time library). */
void sharc_install_isr(int irq_bit, void (*handler)(void));
#endif
"#;

const MATH: &str = r#"#ifndef __CFRONT_MATH_H
#define __CFRONT_MATH_H
/* C11 7.12 for the float functions of libsharc-rt's libm (docs/libm.md): every function has
 * a stated error bound and gives the same bits in every build mode (-ffast-math does not
 * change them). The format has no subnormals (PGR 11-6): a subnormal encoding reads as zero
 * and results below 2^-126 are flushed. No errno, no exception flags. In the default mode
 * double is float, and the double names are the float functions (object-like macros, so
 * &sin works); with -fdouble=40 they are the 40-bit functions __sharc_<name>40 of the same
 * library, and with -fdouble=64 the plain names, which are not provided: a double call
 * fails to link with the function named. The long double names follow long double's format
 * (the last block of this header). */
typedef float float_t;
typedef double double_t;

/* constant expressions folded by the compiler (an overflowing product, 0/0) */
#define INFINITY (1e30f * 1e30f)
#define NAN (0.0f / 0.0f)
#define HUGE_VALF INFINITY
#define HUGE_VAL ((double)INFINITY)
#define HUGE_VALL ((long double)INFINITY)
#define FP_NAN 0
#define FP_INFINITE 1
#define FP_ZERO 2
#define FP_SUBNORMAL 3
#define FP_NORMAL 4
#define FP_ILOGB0 (-2147483647 - 1)
#define FP_ILOGBNAN (-2147483647 - 1)
#define MATH_ERRNO 1
#define MATH_ERREXCEPT 2
#define math_errhandling 0

#ifndef __STRICT_ANSI__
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
#endif

/* classification: float through the encoding, other types through compares */
static inline int __sharc_fpclassifyf(float __x)
{
    union { float __f; unsigned __u; } __v;
    __v.__f = __x;
    unsigned __a = __v.__u & 0x7fffffffu;
    return __a > 0x7f800000u ? FP_NAN : __a == 0x7f800000u ? FP_INFINITE
         : __a < 0x00800000u ? FP_ZERO : FP_NORMAL;
}
static inline int __sharc_signbitf(float __x)
{
    union { float __f; unsigned __u; } __v;
    __v.__f = __x;
    return (int)(__v.__u >> 31);
}
static inline int __sharc_fpclassifyd(long double __x)
{
    return __x != __x ? FP_NAN : (__x - __x) != (__x - __x) ? FP_INFINITE
         : __x == 0 ? FP_ZERO : FP_NORMAL;
}
static inline int __sharc_signbitd(long double __x)
{
    return __x < 0 || (__x == 0 && 1 / __x < 0);
}
#define fpclassify(x) _Generic((x), float: __sharc_fpclassifyf, default: __sharc_fpclassifyd)(x)
#define signbit(x) _Generic((x), float: __sharc_signbitf, default: __sharc_signbitd)(x)
#define isnan(x) (fpclassify(x) == FP_NAN)
#define isinf(x) (fpclassify(x) == FP_INFINITE)
#define isfinite(x) (fpclassify(x) >= FP_ZERO)
#define isnormal(x) (fpclassify(x) == FP_NORMAL)
static inline int __sharc_isunordered(long double __x, long double __y)
{
    return __x != __x || __y != __y;
}
#define isunordered(x, y) __sharc_isunordered((x), (y))
#define isgreater(x, y) ((x) > (y))
#define isgreaterequal(x, y) ((x) >= (y))
#define isless(x, y) ((x) < (y))
#define islessequal(x, y) ((x) <= (y))
static inline int __sharc_islessgreater(long double __x, long double __y)
{
    return __x < __y || __x > __y;
}
#define islessgreater(x, y) __sharc_islessgreater((x), (y))

/* __const__: no pointer argument, no errno, no exception flags, no state: a call reads and
 * writes no program memory (sir `call.nomem`; stores and loads around it stay in registers). */
float fabsf(float) __attribute__((__const__));
float copysignf(float, float) __attribute__((__const__));
float fminf(float, float) __attribute__((__const__));
float fmaxf(float, float) __attribute__((__const__));
float fdimf(float, float) __attribute__((__const__));
float truncf(float) __attribute__((__const__));
float floorf(float) __attribute__((__const__));
float ceilf(float) __attribute__((__const__));
float roundf(float) __attribute__((__const__));
float rintf(float) __attribute__((__const__));
float nearbyintf(float) __attribute__((__const__));
long lrintf(float) __attribute__((__const__));
long lroundf(float) __attribute__((__const__));
float modff(float, float *);
float frexpf(float, int *);
float ldexpf(float, int) __attribute__((__const__));
float scalbnf(float, int) __attribute__((__const__));
float scalblnf(float, long) __attribute__((__const__));
float logbf(float) __attribute__((__const__));
int ilogbf(float) __attribute__((__const__));
float fmodf(float, float) __attribute__((__const__));
float remainderf(float, float) __attribute__((__const__));
float nextafterf(float, float) __attribute__((__const__));
float sqrtf(float) __attribute__((__const__));
float expf(float) __attribute__((__const__));
float exp2f(float) __attribute__((__const__));
float exp10f(float) __attribute__((__const__));
float logf(float) __attribute__((__const__));
float log2f(float) __attribute__((__const__));
float log10f(float) __attribute__((__const__));
float sinf(float) __attribute__((__const__));
float cosf(float) __attribute__((__const__));
float tanf(float) __attribute__((__const__));
void sincosf(float, float *, float *);
float atanf(float) __attribute__((__const__));
float atan2f(float, float) __attribute__((__const__));
float asinf(float) __attribute__((__const__));
float acosf(float) __attribute__((__const__));
float sinhf(float) __attribute__((__const__));
float coshf(float) __attribute__((__const__));
float tanhf(float) __attribute__((__const__));
float asinhf(float) __attribute__((__const__));
float acoshf(float) __attribute__((__const__));
float atanhf(float) __attribute__((__const__));
float powf(float, float) __attribute__((__const__));
float hypotf(float, float) __attribute__((__const__));
float cbrtf(float) __attribute__((__const__));
float expm1f(float) __attribute__((__const__));
float log1pf(float) __attribute__((__const__));
float sinpif(float) __attribute__((__const__));
float cospif(float) __attribute__((__const__));

/* inline forms of the functions that are single instructions */
#define fabsf(x) __builtin_fabsf(x)
#define sqrtf(x) __builtin_sqrtf(x)

/* Inline forms of fminf, fmaxf and floorf with the library's results bit for bit (a call in
 * a loop costs a hardware loop and the promotion of the loop's state). fminf and fmaxf are
 * the library's C (libsharc-rt libm/fminmax.c): a NaN argument is missing data, -0 is below
 * +0. floorf: |x| < 2^23 truncates (TRUNC, exact), steps down when that rounded up, and takes
 * x's sign (-0 and negative flushed inputs give -0, as the library's floorf); larger
 * magnitudes, infinities and NaNs are integral already and return x. */
static inline unsigned __sharc_m_asuint(float __x)
{
    union { float __f; unsigned __u; } __v;
    __v.__f = __x;
    return __v.__u;
}
static inline float __sharc_m_asfloat(unsigned __u)
{
    union { float __f; unsigned __u; } __v;
    __v.__u = __u;
    return __v.__f;
}
/* Each test of the library's C is a select here, the first test's last (it takes
 * precedence), so the code needs no branch. */
static inline float __sharc_fminf(float __x, float __y)
{
    float __e = __sharc_m_asfloat(__sharc_m_asuint(__x) | __sharc_m_asuint(__y));
    float __r = __x < __y ? __x : __y;
    __r = __x == __y ? __e : __r;
    __r = __y != __y ? __x : __r;
    return __x != __x ? __y : __r;
}
static inline float __sharc_fmaxf(float __x, float __y)
{
    float __e = __sharc_m_asfloat(__sharc_m_asuint(__x) & __sharc_m_asuint(__y));
    float __r = __x > __y ? __x : __y;
    __r = __x == __y ? __e : __r;
    __r = __y != __y ? __x : __r;
    return __x != __x ? __y : __r;
}
static inline float __sharc_floorf(float __x)
{
    float __a = __builtin_fabsf(__x);
    float __t = (float)(int)(__a < 8388608.0f ? __x : 0.0f);
    __t = __t > __x ? __t - 1.0f : __t;
    __t = __builtin_copysignf(__t, __x);
    return __a < 8388608.0f ? __t : __x;
}
#ifdef __FAST_MATH__
/* -ffast-math: no NaN arguments (as GCC's -ffinite-math-only): one MIN or MAX, which also
 * flushes a denormal argument to zero */
#define fminf(x, y) __builtin_fmin((x), (y))
#define fmaxf(x, y) __builtin_fmax((x), (y))
#else
#define fminf(x, y) __sharc_fminf((x), (y))
#define fmaxf(x, y) __sharc_fmaxf((x), (y))
#endif
#define floorf(x) __sharc_floorf(x)

#ifdef __DOUBLES_ARE_FLOATS__
#define fabs fabsf
#define fmin fminf
#define fmax fmaxf
#define fdim fdimf
#define trunc truncf
#define floor floorf
#define ceil ceilf
#define round roundf
#define rint rintf
#define nearbyint nearbyintf
#define lrint lrintf
#define lround lroundf
#define modf modff
#define frexp frexpf
#define ldexp ldexpf
#define scalbn scalbnf
#define logb logbf
#define ilogb ilogbf
#define fmod fmodf
#define remainder remainderf
#define nextafter nextafterf
#define sqrt sqrtf
#define copysign copysignf
#define exp expf
#define exp2 exp2f
#define exp10 exp10f
#define log logf
#define log2 log2f
#define log10 log10f
#define sin sinf
#define cos cosf
#define tan tanf
#define sincos sincosf
#define atan atanf
#define atan2 atan2f
#define asin asinf
#define acos acosf
#define sinh sinhf
#define cosh coshf
#define tanh tanhf
#define asinh asinhf
#define acosh acoshf
#define atanh atanhf
#define pow powf
#define hypot hypotf
#define cbrt cbrtf
#define expm1 expm1f
#define log1p log1pf
#define sinpi sinpif
#define cospi cospif
#elif __SHARC_DOUBLE_BITS__ == 40
/* -fdouble=40: the double functions are the 40-bit ones, __sharc_<name>40 (object-like
 * macros, so &sin works; one symbol per function and format, so code built for another double
 * cannot bind to them). The run-time library provides them (docs/libm.md, "The 40-bit
 * functions"); fabs and sqrt are inline (below). */
#define fabs __sharc_fabs40
#define copysign __sharc_copysign40
#define fmin __sharc_fmin40
#define fmax __sharc_fmax40
#define fdim __sharc_fdim40
#define trunc __sharc_trunc40
#define floor __sharc_floor40
#define ceil __sharc_ceil40
#define round __sharc_round40
#define rint __sharc_rint40
#define nearbyint __sharc_nearbyint40
#define lrint __sharc_lrint40
#define lround __sharc_lround40
#define modf __sharc_modf40
#define frexp __sharc_frexp40
#define ldexp __sharc_ldexp40
#define scalbn __sharc_scalbn40
#define scalbln __sharc_scalbln40
#define logb __sharc_logb40
#define ilogb __sharc_ilogb40
#define fmod __sharc_fmod40
#define remainder __sharc_remainder40
#define remquo __sharc_remquo40
#define nextafter __sharc_nextafter40
#define sqrt __sharc_sqrt40
#define exp __sharc_exp40
#define exp2 __sharc_exp240
#define exp10 __sharc_exp1040
#define log __sharc_log40
#define log2 __sharc_log240
#define log10 __sharc_log1040
#define sin __sharc_sin40
#define cos __sharc_cos40
#define tan __sharc_tan40
#define sincos __sharc_sincos40
#define atan __sharc_atan40
#define atan2 __sharc_atan240
#define asin __sharc_asin40
#define acos __sharc_acos40
#define sinh __sharc_sinh40
#define cosh __sharc_cosh40
#define tanh __sharc_tanh40
#define pow __sharc_pow40
#define hypot __sharc_hypot40
#define cbrt __sharc_cbrt40
#define expm1 __sharc_expm140
#define log1p __sharc_log1p40
#define sinpi __sharc_sinpi40
#define cospi __sharc_cospi40
double __sharc_fabs40(double) __attribute__((__const__));
double __sharc_copysign40(double, double) __attribute__((__const__));
double __sharc_fmin40(double, double) __attribute__((__const__));
double __sharc_fmax40(double, double) __attribute__((__const__));
double __sharc_fdim40(double, double) __attribute__((__const__));
double __sharc_trunc40(double) __attribute__((__const__));
double __sharc_floor40(double) __attribute__((__const__));
double __sharc_ceil40(double) __attribute__((__const__));
double __sharc_round40(double) __attribute__((__const__));
double __sharc_rint40(double) __attribute__((__const__));
double __sharc_nearbyint40(double) __attribute__((__const__));
long __sharc_lrint40(double) __attribute__((__const__));
long __sharc_lround40(double) __attribute__((__const__));
double __sharc_modf40(double, double *);
double __sharc_frexp40(double, int *);
double __sharc_ldexp40(double, int) __attribute__((__const__));
double __sharc_scalbn40(double, int) __attribute__((__const__));
double __sharc_scalbln40(double, long) __attribute__((__const__));
double __sharc_logb40(double) __attribute__((__const__));
int __sharc_ilogb40(double) __attribute__((__const__));
double __sharc_fmod40(double, double) __attribute__((__const__));
double __sharc_remainder40(double, double) __attribute__((__const__));
double __sharc_remquo40(double, double, int *);
double __sharc_nextafter40(double, double) __attribute__((__const__));
double __sharc_sqrt40(double) __attribute__((__const__));
double __sharc_exp40(double) __attribute__((__const__));
double __sharc_exp240(double) __attribute__((__const__));
double __sharc_exp1040(double) __attribute__((__const__));
double __sharc_log40(double) __attribute__((__const__));
double __sharc_log240(double) __attribute__((__const__));
double __sharc_log1040(double) __attribute__((__const__));
double __sharc_sin40(double) __attribute__((__const__));
double __sharc_cos40(double) __attribute__((__const__));
double __sharc_tan40(double) __attribute__((__const__));
void __sharc_sincos40(double, double *, double *);
double __sharc_atan40(double) __attribute__((__const__));
double __sharc_atan240(double, double) __attribute__((__const__));
double __sharc_asin40(double) __attribute__((__const__));
double __sharc_acos40(double) __attribute__((__const__));
double __sharc_sinh40(double) __attribute__((__const__));
double __sharc_cosh40(double) __attribute__((__const__));
double __sharc_tanh40(double) __attribute__((__const__));
double __sharc_pow40(double, double) __attribute__((__const__));
double __sharc_hypot40(double, double) __attribute__((__const__));
double __sharc_cbrt40(double) __attribute__((__const__));
double __sharc_expm140(double) __attribute__((__const__));
double __sharc_log1p40(double) __attribute__((__const__));
double __sharc_sinpi40(double) __attribute__((__const__));
double __sharc_cospi40(double) __attribute__((__const__));
/* inline forms: a call of fabs is one instruction, of sqrt the correctly rounded 40-bit
 * square root (__sharc_fsqrt40); &fabs and &sqrt still name the library's functions */
#define __sharc_fabs40(x) __builtin_fabsf40(x)
#define __sharc_sqrt40(x) __builtin_sqrtf40(x)
#define asinh __sharc_asinh40
#define acosh __sharc_acosh40
#define atanh __sharc_atanh40
double __sharc_asinh40(double) __attribute__((__const__));
double __sharc_acosh40(double) __attribute__((__const__));
double __sharc_atanh40(double) __attribute__((__const__));
#else
/* double functions under -fdouble64: declared, not provided (a call fails to link with
 * the function named) */
double fabs(double);
double floor(double);
double ceil(double);
double trunc(double);
double round(double);
double fmod(double, double);
double sqrt(double);
double exp(double);
double log(double);
double pow(double, double);
double sin(double);
double cos(double);
double tan(double);
double atan2(double, double);
#endif

/* The long double names (sinl, expl, ...) by long double's format. 32 bits: the float
 * functions. 40 bits (-fdouble=40 or -flong-double=40): the 40-bit functions
 * __sharc_<name>40, the ones double has under -fdouble=40. 64 bits (-fdouble=64): the plain
 * names, declared and not provided (a call fails to link with the function named). The names
 * are object-like macros, so &sinl works. At 32 bits this block adds names only, no code. At
 * 40 bits modfl and sincosl, which store through pointers to long double, are inline
 * functions over the mapped ones. */
#if __SHARC_LONG_DOUBLE_BITS__ == 32
#define fabsl fabsf
#define copysignl copysignf
#define fminl fminf
#define fmaxl fmaxf
#define fdiml fdimf
#define truncl truncf
#define floorl floorf
#define ceill ceilf
#define roundl roundf
#define rintl rintf
#define nearbyintl nearbyintf
#define lrintl lrintf
#define lroundl lroundf
#define frexpl frexpf
#define ldexpl ldexpf
#define scalbnl scalbnf
#define scalblnl scalblnf
#define logbl logbf
#define ilogbl ilogbf
#define fmodl fmodf
#define remainderl remainderf
#define nextafterl nextafterf
#define sqrtl sqrtf
#define expl expf
#define exp2l exp2f
#define exp10l exp10f
#define logl logf
#define log2l log2f
#define log10l log10f
#define sinl sinf
#define cosl cosf
#define tanl tanf
#define atanl atanf
#define atan2l atan2f
#define asinl asinf
#define acosl acosf
#define sinhl sinhf
#define coshl coshf
#define tanhl tanhf
#define asinhl asinhf
#define acoshl acoshf
#define atanhl atanhf
#define powl powf
#define hypotl hypotf
#define cbrtl cbrtf
#define expm1l expm1f
#define log1pl log1pf
#define sinpil sinpif
#define cospil cospif
#define modfl modff
#define sincosl sincosf
#elif __SHARC_LONG_DOUBLE_BITS__ == 40
#if __SHARC_DOUBLE_BITS__ == 40
/* declared above, for double: the same format */
typedef double __sharc_ld40_t;
#else
typedef long double __sharc_ld40_t;
long double __sharc_fabs40(long double) __attribute__((__const__));
long double __sharc_copysign40(long double, long double) __attribute__((__const__));
long double __sharc_fmin40(long double, long double) __attribute__((__const__));
long double __sharc_fmax40(long double, long double) __attribute__((__const__));
long double __sharc_fdim40(long double, long double) __attribute__((__const__));
long double __sharc_trunc40(long double) __attribute__((__const__));
long double __sharc_floor40(long double) __attribute__((__const__));
long double __sharc_ceil40(long double) __attribute__((__const__));
long double __sharc_round40(long double) __attribute__((__const__));
long double __sharc_rint40(long double) __attribute__((__const__));
long double __sharc_nearbyint40(long double) __attribute__((__const__));
long __sharc_lrint40(long double) __attribute__((__const__));
long __sharc_lround40(long double) __attribute__((__const__));
long double __sharc_modf40(long double, long double *);
long double __sharc_frexp40(long double, int *);
long double __sharc_ldexp40(long double, int) __attribute__((__const__));
long double __sharc_scalbn40(long double, int) __attribute__((__const__));
long double __sharc_scalbln40(long double, long) __attribute__((__const__));
long double __sharc_logb40(long double) __attribute__((__const__));
int __sharc_ilogb40(long double) __attribute__((__const__));
long double __sharc_fmod40(long double, long double) __attribute__((__const__));
long double __sharc_remainder40(long double, long double) __attribute__((__const__));
long double __sharc_nextafter40(long double, long double) __attribute__((__const__));
long double __sharc_sqrt40(long double) __attribute__((__const__));
long double __sharc_exp40(long double) __attribute__((__const__));
long double __sharc_exp240(long double) __attribute__((__const__));
long double __sharc_exp1040(long double) __attribute__((__const__));
long double __sharc_log40(long double) __attribute__((__const__));
long double __sharc_log240(long double) __attribute__((__const__));
long double __sharc_log1040(long double) __attribute__((__const__));
long double __sharc_sin40(long double) __attribute__((__const__));
long double __sharc_cos40(long double) __attribute__((__const__));
long double __sharc_tan40(long double) __attribute__((__const__));
void __sharc_sincos40(long double, long double *, long double *);
long double __sharc_atan40(long double) __attribute__((__const__));
long double __sharc_atan240(long double, long double) __attribute__((__const__));
long double __sharc_asin40(long double) __attribute__((__const__));
long double __sharc_acos40(long double) __attribute__((__const__));
long double __sharc_sinh40(long double) __attribute__((__const__));
long double __sharc_cosh40(long double) __attribute__((__const__));
long double __sharc_tanh40(long double) __attribute__((__const__));
long double __sharc_pow40(long double, long double) __attribute__((__const__));
long double __sharc_hypot40(long double, long double) __attribute__((__const__));
long double __sharc_cbrt40(long double) __attribute__((__const__));
long double __sharc_expm140(long double) __attribute__((__const__));
long double __sharc_log1p40(long double) __attribute__((__const__));
long double __sharc_sinpi40(long double) __attribute__((__const__));
long double __sharc_cospi40(long double) __attribute__((__const__));
long double __sharc_asinh40(long double) __attribute__((__const__));
long double __sharc_acosh40(long double) __attribute__((__const__));
long double __sharc_atanh40(long double) __attribute__((__const__));
#define __sharc_fabs40(x) __builtin_fabsf40(x)
#define __sharc_sqrt40(x) __builtin_sqrtf40(x)
#endif
#define fabsl __sharc_fabs40
#define copysignl __sharc_copysign40
#define fminl __sharc_fmin40
#define fmaxl __sharc_fmax40
#define fdiml __sharc_fdim40
#define truncl __sharc_trunc40
#define floorl __sharc_floor40
#define ceill __sharc_ceil40
#define roundl __sharc_round40
#define rintl __sharc_rint40
#define nearbyintl __sharc_nearbyint40
#define lrintl __sharc_lrint40
#define lroundl __sharc_lround40
#define frexpl __sharc_frexp40
#define ldexpl __sharc_ldexp40
#define scalbnl __sharc_scalbn40
#define scalblnl __sharc_scalbln40
#define logbl __sharc_logb40
#define ilogbl __sharc_ilogb40
#define fmodl __sharc_fmod40
#define remainderl __sharc_remainder40
#define nextafterl __sharc_nextafter40
#define sqrtl __sharc_sqrt40
#define expl __sharc_exp40
#define exp2l __sharc_exp240
#define exp10l __sharc_exp1040
#define logl __sharc_log40
#define log2l __sharc_log240
#define log10l __sharc_log1040
#define sinl __sharc_sin40
#define cosl __sharc_cos40
#define tanl __sharc_tan40
#define atanl __sharc_atan40
#define atan2l __sharc_atan240
#define asinl __sharc_asin40
#define acosl __sharc_acos40
#define sinhl __sharc_sinh40
#define coshl __sharc_cosh40
#define tanhl __sharc_tanh40
#define powl __sharc_pow40
#define hypotl __sharc_hypot40
#define cbrtl __sharc_cbrt40
#define expm1l __sharc_expm140
#define log1pl __sharc_log1p40
#define sinpil __sharc_sinpi40
#define cospil __sharc_cospi40
#define asinhl __sharc_asinh40
#define acoshl __sharc_acosh40
#define atanhl __sharc_atanh40
static inline long double __sharc_ld40_modf(long double __x, long double *__ip)
{
    __sharc_ld40_t __i;
    long double __r = __sharc_modf40(__x, &__i);
    *__ip = __i;
    return __r;
}
static inline void __sharc_ld40_sincos(long double __x, long double *__s, long double *__c)
{
    __sharc_ld40_t __ls, __lc;
    __sharc_sincos40(__x, &__ls, &__lc);
    *__s = __ls;
    *__c = __lc;
}
#define modfl __sharc_ld40_modf
#define sincosl __sharc_ld40_sincos
#else
long double fabsl(long double);
long double copysignl(long double, long double);
long double fminl(long double, long double);
long double fmaxl(long double, long double);
long double fdiml(long double, long double);
long double truncl(long double);
long double floorl(long double);
long double ceill(long double);
long double roundl(long double);
long double rintl(long double);
long double nearbyintl(long double);
long lrintl(long double);
long lroundl(long double);
long double modfl(long double, long double *);
long double frexpl(long double, int *);
long double ldexpl(long double, int);
long double scalbnl(long double, int);
long double scalblnl(long double, long);
long double logbl(long double);
int ilogbl(long double);
long double fmodl(long double, long double);
long double remainderl(long double, long double);
long double nextafterl(long double, long double);
long double sqrtl(long double);
long double expl(long double);
long double exp2l(long double);
long double exp10l(long double);
long double logl(long double);
long double log2l(long double);
long double log10l(long double);
long double sinl(long double);
long double cosl(long double);
long double tanl(long double);
void sincosl(long double, long double *, long double *);
long double atanl(long double);
long double atan2l(long double, long double);
long double asinl(long double);
long double acosl(long double);
long double sinhl(long double);
long double coshl(long double);
long double tanhl(long double);
long double powl(long double, long double);
long double hypotl(long double, long double);
long double cbrtl(long double);
long double expm1l(long double);
long double log1pl(long double);
long double sinpil(long double);
long double cospil(long double);
long double asinhl(long double);
long double acoshl(long double);
long double atanhl(long double);
#endif
#endif
"#;

const SHARC_MATH: &str = r#"#ifndef __CFRONT_SHARC_MATH_H
#define __CFRONT_SHARC_MATH_H
/* Fast tier (docs/libm.md): branch-free static inline approximations for audio-rate loops,
 * float only, the same in every build mode. Errors are measured on the host over dense
 * grids (tests/libm_host.rs) and stated per function; they are absolute or relative, not
 * ulps. Polynomials are minimax fits (scripts/libm/fit.py). Divisions use a reciprocal from
 * an integer seed and three Newton steps, so the results do not depend on the RECIPS table. */

static inline float __sharc_fast_asfloat(unsigned __u)
{
    union { float __f; unsigned __u; } __v;
    __v.__u = __u;
    return __v.__f;
}
static inline unsigned __sharc_fast_asuint(float __x)
{
    union { float __f; unsigned __u; } __v;
    __v.__f = __x;
    return __v.__u;
}

/* 2^x, x clamped to [-126, 127]: relative error below 2^-22. */
static inline float exp2f_fast(float __x)
{
    __x = __builtin_fmin(__builtin_fmax(__x, -126.0f), 127.0f);
    float __k = (__x + 0x1.8p+23f) - 0x1.8p+23f; /* rint */
    float __f = __x - __k; /* [-1/2, 1/2] */
    float __p = 1.0f + __f * (0x1.62e42ap-1f + __f * (0x1.ebf9bcp-3f + __f * (0x1.c6b754p-5f
              + __f * (0x1.3cea94p-7f + __f * 0x1.5bba0ep-10f))));
    return __p * __sharc_fast_asfloat((unsigned)((int)__k + 127) << 23);
}

/* log2 x for x > 0 (x below 2^-126 reads as 2^-126; finite x only): absolute error below
 * 2^-22. */
static inline float log2f_fast(float __x)
{
    unsigned __ix = __sharc_fast_asuint(__builtin_fmax(__x, 0x1p-126f));
    unsigned __t = __ix - 0x3f3504f3u; /* 1/sqrt(2) */
    float __e = (float)((int)__t >> 23);
    float __u = __sharc_fast_asfloat(__ix - (__t & 0xff800000u)) - 1.0f; /* [-0.29, 0.41] */
    return __e + __u * (0x1.715472p+0f + __u * (-0x1.7155bap-1f + __u * (0x1.ec7b64p-2f
           + __u * (-0x1.70baaep-2f + __u * (0x1.25968ep-2f + __u * (-0x1.001244p-2f
           + __u * (0x1.e5283p-3f + __u * -0x1.2a7cc4p-3f)))))));
}

/* sin(2 pi ph), ph in turns, |ph| < 2^22: absolute error below 2^-22; odd, |y| <= 1. */
static inline float sin2pif_fast(float __ph)
{
    float __a = 2.0f * (__ph - ((__ph + 0x1.8p+23f) - 0x1.8p+23f)); /* half turns, [-1, 1] */
    unsigned __s = __sharc_fast_asuint(__a) & 0x80000000u;
    float __m = __builtin_fabsf(__a);
    float __t = __builtin_fmin(__m, 1.0f - __m); /* [0, 1/2] */
    float __t2 = __t * __t;
    float __y = __t * (0x1.921fb4p+1f + __t2 * (-0x1.4abbb6p+2f + __t2 * (0x1.46676ep+1f
              + __t2 * (-0x1.3232f8p-1f + __t2 * 0x1.3c4afep-4f))));
    return __sharc_fast_asfloat(__sharc_fast_asuint(__y) ^ __s);
}

/* cos(2 pi ph), |ph| < 2^21: as sin2pif_fast(ph + 1/4). */
static inline float cos2pif_fast(float __ph)
{
    return sin2pif_fast(__ph + 0.25f);
}

/* 1/d for finite nonzero d with |d| in [2^-125, 2^125]: relative error below 2^-22. */
static inline float recipf_fast(float __d)
{
    unsigned __s = __sharc_fast_asuint(__d) & 0x80000000u;
    float __a = __builtin_fabsf(__d);
    float __y = __sharc_fast_asfloat(0x7ef311c3u - __sharc_fast_asuint(__a));
    __y = __y * (2.0f - __a * __y);
    __y = __y * (2.0f - __a * __y);
    __y = __y * (2.0f - __a * __y);
    return __sharc_fast_asfloat(__sharc_fast_asuint(__y) ^ __s);
}

/* 1/sqrt(x) for positive normal x: relative error below 2^-22. */
static inline float rsqrtf_fast(float __x)
{
    float __h = 0.5f * __x;
    float __y = __sharc_fast_asfloat(0x5f3759dfu - (__sharc_fast_asuint(__x) >> 1));
    __y = __y * (1.5f - __h * __y * __y);
    __y = __y * (1.5f - __h * __y * __y);
    __y = __y * (1.5f - __h * __y * __y);
    return __y;
}

/* tanh x: |x| < 0.55 an odd minimax polynomial (relative accuracy near 0), above
 * 1 - 2/(e^(2|x|) + 1) with |x| clamped to 9 (tanh 9 = 1 - 3e-8); both computed and one
 * selected by a mask, without a branch. Absolute error below 2^-21, odd, |y| <= 1,
 * monotone up to 2^-23 absolute. */
static inline float tanhf_fast(float __x)
{
    unsigned __s = __sharc_fast_asuint(__x) & 0x80000000u;
    float __a = __builtin_fmin(__builtin_fabsf(__x), 9.0f);
    float __z = __a * __a;
    float __p = __a + __a * __z * (-0x1.55554ap-2f + __z * (0x1.110d26p-3f + __z * (-0x1.b92876p-5f
              + __z * (0x1.593cd8p-6f + __z * -0x1.9b2f28p-8f))));
    float __e = exp2f_fast(__a * 0x1.715476p+1f); /* e^(2a) */
    float __q = 1.0f - 2.0f * recipf_fast(__e + 1.0f);
    unsigned __m = (unsigned)-(int)(__a < 0.55f);
    unsigned __y = (__sharc_fast_asuint(__p) & __m) | (__sharc_fast_asuint(__q) & ~__m);
    return __sharc_fast_asfloat(__y | __s);
}

/* x (27 + x^2) / (27 + 9 x^2), x clamped to [-3, 3] (value 1 and slope 0 there: C1); a
 * cubic soft clipper. Relative error below 2^-21 against the rational, odd, monotone up to
 * 2^-21 absolute (rounding noise near the flat ends). */
static inline float softclipf_fast(float __x)
{
    __x = __builtin_fmin(__builtin_fmax(__x, -3.0f), 3.0f);
    float __x2 = __x * __x;
    return __x * (27.0f + __x2) * recipf_fast(27.0f + 9.0f * __x2);
}

/* 10^(db/20) (exp2f_fast(db log2(10)/20)) */
static inline float db_to_gainf(float __db)
{
    return exp2f_fast(__db * 0x1.542a5ap-3f);
}

/* 20 log10 g (20 log10(2) log2f_fast(g)) */
static inline float gain_to_dbf(float __g)
{
    return 0x1.815182p+2f * log2f_fast(__g);
}

/* frequency in Hz of MIDI note n (A4 = 69 = 440 Hz) */
static inline float mtof_fast(float __n)
{
    return 440.0f * exp2f_fast((__n - 69.0f) * 0x1.555556p-4f);
}
#endif
"#;

const STDIO: &str = r#"#ifndef __CFRONT_STDIO_H
#define __CFRONT_STDIO_H
/* libsharc-rt's freestanding subset of C11 7.21 (docs/stdio.md): formatted output into a
 * buffer (snprintf, sprintf) or through the output hook __sharc_putchar (printf, puts,
 * putchar), which a program defines to reach its UART; the default hook drops the
 * characters. No FILE streams and no input. %d %i %u %o %x %X %c %s %p %% %e %f %g %a, with
 * flags, width and precision; floating digits are exact (rounded once, ties to even).
 * A floating argument has the format of double (long double for %L...), so each model has its
 * own functions: the plain names when double and long double are float (the default),
 * __sharc_<name>40 with -fdouble=40, __sharc_<name>_ld40 with -flong-double=40 alone, and
 * __sharc_<name>64 for binary64, which the library does not provide (such a call fails to
 * link by that name). */
#include <stddef.h>
#define EOF (-1)
/* A program without floating conversions can define __SHARC_INTEGER_PRINTF__ (before the
 * include, or with -D) to use functions that do not link the float formatter. */
#ifdef __SHARC_INTEGER_PRINTF__
#define printf __sharc_iprintf
#define vprintf __sharc_viprintf
#define sprintf __sharc_siprintf
#define vsprintf __sharc_vsiprintf
#define snprintf __sharc_sniprintf
#define vsnprintf __sharc_vsniprintf
#elif __SHARC_DOUBLE_BITS__ == 40 && __SHARC_LONG_DOUBLE_BITS__ == 40
#define printf __sharc_printf40
#define vprintf __sharc_vprintf40
#define sprintf __sharc_sprintf40
#define vsprintf __sharc_vsprintf40
#define snprintf __sharc_snprintf40
#define vsnprintf __sharc_vsnprintf40
#elif __SHARC_DOUBLE_BITS__ == 32 && __SHARC_LONG_DOUBLE_BITS__ == 40
#define printf __sharc_printf_ld40
#define vprintf __sharc_vprintf_ld40
#define sprintf __sharc_sprintf_ld40
#define vsprintf __sharc_vsprintf_ld40
#define snprintf __sharc_snprintf_ld40
#define vsnprintf __sharc_vsnprintf_ld40
#elif __SHARC_DOUBLE_BITS__ != 32 || __SHARC_LONG_DOUBLE_BITS__ != 32
#define printf __sharc_printf64
#define vprintf __sharc_vprintf64
#define sprintf __sharc_sprintf64
#define vsprintf __sharc_vsprintf64
#define snprintf __sharc_snprintf64
#define vsnprintf __sharc_vsnprintf64
#endif
int printf(const char *restrict __fmt, ...);
int vprintf(const char *restrict __fmt, __builtin_va_list __ap);
int sprintf(char *restrict __s, const char *restrict __fmt, ...);
int vsprintf(char *restrict __s, const char *restrict __fmt, __builtin_va_list __ap);
int snprintf(char *restrict __s, size_t __n, const char *restrict __fmt, ...);
int vsnprintf(char *restrict __s, size_t __n, const char *restrict __fmt,
              __builtin_va_list __ap);
int putchar(int __c);
int puts(const char *__s);
/* The output hook: printf, puts and putchar write each character with it. */
int __sharc_putchar(int __c);
/* The shortest decimal that reads back as x (11 significant digits at most for the 40-bit
 * format, 9 for float), written as snprintf writes; returns the length it needs. */
int __sharc_ftoa_shortestf(char *__s, size_t __n, float __x);
int __sharc_ftoa_shortest40(char *__s, size_t __n, __f40 __x);
#endif
"#;

const STDLIB: &str = r#"#ifndef __CFRONT_STDLIB_H
#define __CFRONT_STDLIB_H
/* libsharc-rt's number conversions of C11 7.22.1 (docs/stdio.md): correctly rounded strtof
 * and strtod, read straight into their format (decimal and hexadecimal, INF, NAN); overflow
 * gives +-HUGE_VAL, values below the smallest normal +-0 (no subnormals); no errno. strtod
 * is the float function by default, __sharc_strtod40 (the 40-bit one, also named
 * __sharc_strtof40) with -fdouble=40 and __sharc_strtod64 for binary64, which the library
 * does not provide. atof and strtold are macros. */
#include <stddef.h>
#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1
float strtof(const char *restrict __s, char **restrict __end);
__f40 __sharc_strtof40(const char *restrict __s, char **restrict __end);
#if __SHARC_DOUBLE_BITS__ == 40
#define strtod __sharc_strtod40
#elif __SHARC_DOUBLE_BITS__ == 64
#define strtod __sharc_strtod64
#endif
double strtod(const char *restrict __s, char **restrict __end);
#if __SHARC_LONG_DOUBLE_BITS__ == 32
#define strtold(__s, __end) ((long double)strtof((__s), (__end)))
#elif __SHARC_LONG_DOUBLE_BITS__ == 40
#define strtold(__s, __end) ((long double)__sharc_strtof40((__s), (__end)))
#else
long double __sharc_strtold64(const char *restrict __s, char **restrict __end);
#define strtold __sharc_strtold64
#endif
#define atof(__s) strtod((__s), (char **)0)
long strtol(const char *restrict __s, char **restrict __end, int __base);
unsigned long strtoul(const char *restrict __s, char **restrict __end, int __base);
int atoi(const char *__s);
long atol(const char *__s);
#endif
"#;
