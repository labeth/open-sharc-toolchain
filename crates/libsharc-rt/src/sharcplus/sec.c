// ENGMODEL-OWNER-UNIT: FU-TC-RT
// SPDX-License-Identifier: MIT
/* libsharc-rt for SHARC+ (-mcpu=adsp-2156x): System Event Controller (SEC) dispatch.
 *
 * All system interrupts reach the core as one core interrupt, SECI (15, SHARC+ Core
 * Programming Reference rev 1.5 "PRM" Table 4-46 p. 4-72). crt0 registers
 * sharc_sec_dispatch for it with the ordinary dispatcher; it follows the handshake of the
 * ADSP-2156x Hardware Reference ("HWR") 6-18 "Core/SEC Handshake Requirements": read the
 * source ID, write it back as the acknowledge, run the handler, write the ID to SEC_END.
 *
 * Addresses: the core's copy of SEC_CSID is the core MMR SHDBG_SECI_ID (0x300EB, PRM Table
 * 35-4 p. 35-7; a write acknowledges, PRM 32-37); the SEC registers are system MMRs at byte
 * addresses (HWR register list: SEC0_GCTL 0x31089000, SEC0_END 0x3108900C, SEC0_CCTL0
 * 0x31089400, SEC0_SCTL[n] 0x31089800 + 8 n). A normal-word access to a byte address is a
 * 32-bit access (PRM 6-2). Pointers here are those addresses as integers: C code is
 * word-addressed (CHAR_BIT 32), so no pointer arithmetic is done on them. */

#define SECI_ID ((volatile unsigned *)0x300EBu)
#define SEC0_GCTL ((volatile unsigned *)0x31089000u)
#define SEC0_END ((volatile unsigned *)0x3108900Cu)
#define SEC0_CCTL0 ((volatile unsigned *)0x31089400u)

/* Number of SEC sources the table covers (the ADSP-2156x has fewer; HWR 6-1). */
#define SEC_SOURCES 256

void (*_sharc_sec_table[SEC_SOURCES])(int);

/* Table of the core interrupt handlers (rt.c), filled by sharc_install_isr. */
extern void (*_sharc_isr_table[42])(int);

/* SEC_SCTL[sid]: core target 1 = the SHARC core (CTG, bits 27-24), source enable SEN (2),
 * interrupt enable IEN (0) (HWR Table 6-29). */
// TRLC-LINKS: REQ-TC-092
static volatile unsigned *sec_sctl(int sid)
{
    return (volatile unsigned *)(0x31089800u + 8u * (unsigned)sid);
}

// TRLC-LINKS: REQ-TC-092
void sharc_sec_dispatch(int irq)
{
    unsigned sid = *SECI_ID;
    void (*h)(int);
    (void)irq;
    *SECI_ID = sid;
    h = sid < SEC_SOURCES ? _sharc_sec_table[sid] : 0;
    if (h)
        h((int)sid);
    *SEC0_END = sid;
}

/* SEC_GCTL.EN (bit 0, HWR Table 6-26) and SEC_CCTL0.EN (bit 0, HWR Table 6-8); SECI goes
 * through the ordinary dispatcher. */
// TRLC-LINKS: REQ-TC-092
void sharc_sec_init(void)
{
    *SEC0_GCTL = 1u;
    *SEC0_CCTL0 = 1u;
    _sharc_isr_table[15] = sharc_sec_dispatch;
}

/* Register handler(sid) for system source sid and enable the source for the SHARC core. */
// TRLC-LINKS: REQ-TC-092
void sharc_install_sec_isr(int sid, void (*handler)(int))
{
    if (sid < 0 || sid >= SEC_SOURCES)
        return;
    _sharc_sec_table[sid] = handler;
    *sec_sctl(sid) = (1u << 24) | (1u << 2) | 1u;
}
