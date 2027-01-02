// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
// The headers of this directory are for C++. C has those of sharc-cc.
typedef unsigned size_t;
typedef int ptrdiff_t;
typedef long long max_align_t;
#define NULL __null
#define offsetof(T, member) __builtin_offsetof(T, member)
