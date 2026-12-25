/* What every program here has: the timer interrupts it every @ cycles (the test puts numbers
 * there), and `result` counts the results that an interrupt changed. */
#include <sharc.h>
#include <stdfix.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

int result, ticks;

#define START() \
    do { \
        sharc_install_isr(TIMER, tick); \
        __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22); \
        asm("TPERIOD = @; TCOUNT = @; BIT SET MODE2 0x20;"); \
    } while (0)
#define OFF() __builtin_sysreg_bit_clr(SYSREG_MODE1, 1u << 12)
#define ON() __builtin_sysreg_bit_set(SYSREG_MODE1, 1u << 12)
