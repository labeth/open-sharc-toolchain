// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#include <stddef.h>
#define EXIT_SUCCESS 0
#define EXIT_FAILURE 1
#define RAND_MAX 2147483647
#define heap_space_unused __sharc_heap_space_unused
extern "C" {
int rand();
void srand(unsigned);
int __sharc_heap_space_unused(int);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
[[noreturn]] void abort();
[[noreturn]] void exit(int);
float strtof(const char *, char **);
long strtol(const char *, char **, int);
unsigned long strtoul(const char *, char **, int);
int atoi(const char *);
long atol(const char *);
}
// TRLC-LINKS: REQ-TC-1641
inline int abs(int x) { return x < 0 ? -x : x; }
// TRLC-LINKS: REQ-TC-1641
inline long abs(long x) { return x < 0 ? -x : x; }
// TRLC-LINKS: REQ-TC-1641
inline long long abs(long long x) { return x < 0 ? -x : x; }
// TRLC-LINKS: REQ-TC-1641
inline float abs(float x) { return __builtin_fabsf(x); }
// TRLC-LINKS: REQ-TC-1641
inline double abs(double x) { return __builtin_fabsf(x); }
