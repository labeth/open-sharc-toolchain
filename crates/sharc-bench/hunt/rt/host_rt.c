/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* SPDX-License-Identifier: GPL-3.0-or-later */
/* x86 (gcc -m32 -ffreestanding -nostdlib) start-up for the oracle build: prints the checksum
 * as 8 hex digits and a newline, exits 0. */
typedef unsigned int u32;
int main(void);
/* TRLC-LINKS: REQ-TC-052 */
static void sys3(int n, int a, const void *b, int c)
{
    int r;
    __asm__ volatile("int $0x80" : "=a"(r) : "a"(n), "b"(a), "c"(b), "d"(c) : "memory");
    (void)r;
}
/* TRLC-LINKS: REQ-TC-052 */
void bh_report(u32 crc)
{
    char s[9];
    int i;
    for (i = 0; i < 8; i++)
        s[i] = "0123456789abcdef"[(crc >> (28 - 4 * i)) & 15];
    s[8] = '\n';
    sys3(4, 1, s, 9);
}
/* TRLC-LINKS: REQ-TC-052 */
void *memcpy(void *d, const void *s, unsigned n)
{
    char *a = d;
    const char *b = s;
    while (n--)
        *a++ = *b++;
    return d;
}
/* TRLC-LINKS: REQ-TC-052 */
void *memset(void *d, int c, unsigned n)
{
    char *a = d;
    while (n--)
        *a++ = (char)c;
    return d;
}
/* TRLC-LINKS: REQ-TC-052 */
void _start(void)
{
    main();
    sys3(1, 0, 0, 0);
    for (;;) {}
}
