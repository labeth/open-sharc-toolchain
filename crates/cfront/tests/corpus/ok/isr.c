#include <sharc.h>
#include <stdbool.h>

volatile int ticks;
volatile bool flag;

#pragma interrupt
void timer_isr(void)
{
    ticks++;
    flag = true;
}

void __attribute__((interrupt)) sport_isr(void) { ticks += 2; }

static void on_timer(void) { flag = true; }

void __attribute__((noreturn)) idle_loop(void)
{
    sharc_install_isr(4, on_timer);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 4);
    __builtin_sysreg_bit_set(SYSREG_MODE1, 0x1000);
    for (;;) {
        __builtin_idle();
        if (flag) {
            flag = false;
            unsigned m = __builtin_sysreg_read(SYSREG_MODE1);
            __builtin_sysreg_write(SYSREG_MODE1, m & ~1u);
        }
    }
}
