/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* SPDX-License-Identifier: GPL-3.0-or-later */
/* Hosted x86-64 start-up of the coverage build that steers EMI mutation (hunt.py): the
 * checksum as 8 hex digits and a newline on stdout. */
long write(int fd, const void *buf, unsigned long n);
/* TRLC-LINKS: REQ-TC-052 */
void bh_report(unsigned int crc)
{
    char s[9];
    int i;
    for (i = 0; i < 8; i++)
        s[i] = "0123456789abcdef"[(crc >> (28 - 4 * i)) & 15];
    s[8] = '\n';
    write(1, s, 9);
}
