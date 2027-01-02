// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
// A char has 32 bits, so there is no int8_t and no int16_t.
typedef int int_least8_t;
typedef int int_least16_t;
typedef int int_least32_t;
typedef int int_fast8_t;
typedef int int_fast16_t;
typedef int int_fast32_t;
typedef int int32_t;
typedef int intptr_t;
typedef long long int_least64_t;
typedef long long int_fast64_t;
typedef long long int64_t;
typedef long long intmax_t;
typedef unsigned uint_least8_t;
typedef unsigned uint_least16_t;
typedef unsigned uint_least32_t;
typedef unsigned uint_fast8_t;
typedef unsigned uint_fast16_t;
typedef unsigned uint_fast32_t;
typedef unsigned uint32_t;
typedef unsigned uintptr_t;
typedef unsigned long long uint_least64_t;
typedef unsigned long long uint_fast64_t;
typedef unsigned long long uint64_t;
typedef unsigned long long uintmax_t;
#define INT32_MAX 2147483647
#define INT32_MIN (-2147483647 - 1)
#define UINT32_MAX 4294967295u
#define INT64_MAX 9223372036854775807LL
#define INT64_MIN (-9223372036854775807LL - 1)
#define UINT64_MAX 18446744073709551615ULL
#define INTPTR_MAX INT32_MAX
#define INTPTR_MIN INT32_MIN
#define UINTPTR_MAX UINT32_MAX
#define PTRDIFF_MAX INT32_MAX
#define PTRDIFF_MIN INT32_MIN
#define SIZE_MAX UINT32_MAX
#define INT32_C(x) x
#define UINT32_C(x) x##U
#define INT64_C(x) x##LL
#define UINT64_C(x) x##ULL
