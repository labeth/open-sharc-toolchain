/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Csmith run-time for the SHARC compiler bug hunt: every integer type the generated code names
 * is at least 32 bits (SHARC: char, short and int are all 32 bits), so int8/16 map to int32 with
 * int32 limits, for the x86 oracle (gcc -m32) and the SHARC build alike. No I/O: the checksum
 * goes to the global bh_crc, and bh_done is set to 0x600d. */
#ifndef BH_CSMITH_H
#define BH_CSMITH_H
typedef int int8_t; typedef unsigned int uint8_t;
typedef int int16_t; typedef unsigned int uint16_t;
typedef int int32_t; typedef unsigned int uint32_t;
typedef long long int64_t; typedef unsigned long long uint64_t;
typedef unsigned int size_t;
#define INT8_MIN (-2147483647-1)
#define INT8_MAX 2147483647
#define UINT8_MAX 4294967295U
#define INT16_MIN (-2147483647-1)
#define INT16_MAX 2147483647
#define UINT16_MAX 4294967295U
#define INT32_MIN (-2147483647-1)
#define INT32_MAX 2147483647
#define UINT32_MAX 4294967295U
#define INT64_MIN (-9223372036854775807LL-1)
#define INT64_MAX 9223372036854775807LL
#define UINT64_MAX 18446744073709551615ULL
#ifndef NULL
#define NULL ((void *)0)
#endif
#define CHAR_BIT_BH 32
#define STATIC static
#define UNDEFINED(v) (v)
#define LOG_INDEX
#define LOG_EXEC
#define FUNC_NAME(x) (safe_##x)
#include "safe_math.h"
#undef FUNC_NAME
#define INT_BIT 32
#define _CSMITH_BITFIELD(x) (((x)>INT_BIT)?((x)%INT_BIT):(x))
#define printf(...) ((void)0)
#define assert(x) ((void)0)

volatile unsigned int bh_crc;
volatile unsigned int bh_done;
#ifdef BH_HOST
void bh_report(unsigned int crc);
#endif

static uint32_t crc32_tab[256];
static uint32_t crc32_context = 0xFFFFFFFFUL;

/* TRLC-LINKS: REQ-TC-052 */
static void crc32_gentab(void)
{
    uint32_t crc;
    const uint32_t poly = 0xEDB88320UL;
    int i, j;
    for (i = 0; i < 256; i++) {
        crc = i;
        for (j = 8; j > 0; j--) {
            if (crc & 1)
                crc = (crc >> 1) ^ poly;
            else
                crc >>= 1;
        }
        crc32_tab[i] = crc;
    }
}

/* TRLC-LINKS: REQ-TC-052 */
static void crc32_byte(uint32_t b)
{
    crc32_context = ((crc32_context >> 8) & 0x00FFFFFF) ^ crc32_tab[(crc32_context ^ b) & 0xFF];
}

/* TRLC-LINKS: REQ-TC-052 */
static void crc32_8bytes(uint64_t val)
{
    crc32_byte((val >> 0) & 0xff);
    crc32_byte((val >> 8) & 0xff);
    crc32_byte((val >> 16) & 0xff);
    crc32_byte((val >> 24) & 0xff);
    crc32_byte((val >> 32) & 0xff);
    crc32_byte((val >> 40) & 0xff);
    crc32_byte((val >> 48) & 0xff);
    crc32_byte((val >> 56) & 0xff);
}

/* TRLC-LINKS: REQ-TC-052 */
static void transparent_crc(uint64_t val, char *vname, int flag)
{
    (void)vname;
    (void)flag;
    crc32_8bytes(val);
}

/* TRLC-LINKS: REQ-TC-052 */
static void platform_main_begin(void) {}

/* TRLC-LINKS: REQ-TC-052 */
static void platform_main_end(uint32_t crc, int flag)
{
    (void)flag;
    bh_crc = crc;
    bh_done = 0x600d;
#ifdef BH_HOST
    bh_report(crc);
#endif
}
#endif
