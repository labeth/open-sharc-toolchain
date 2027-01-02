// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
#pragma once
#include <stddef.h>
#define EOF (-1)
extern "C" {
int printf(const char *, ...);
int sprintf(char *, const char *, ...);
int snprintf(char *, size_t, const char *, ...);
int putchar(int);
int puts(const char *);
// A program defines this to send the characters somewhere (docs/stdio.md).
int __sharc_putchar(int);
}
