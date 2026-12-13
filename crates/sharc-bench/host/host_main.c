/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Host driver for the x86 oracle (crates/sharc-bench/src/host.rs): sets flush-to-zero and
 * denormals-are-zero, runs bench_init() and bench_run(), prints the first N words of out[]
 * (N from argv[1]) as hexadecimal, one per line. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

void bench_init(void);
void bench_run(void);
extern float out[];

/* TRLC-LINKS: REQ-TC-071 */
int main(int argc, char **argv)
{
    if (argc != 2)
        return 2;
    long n = strtol(argv[1], NULL, 10);
    /* MXCSR bit 15 FTZ, bit 6 DAZ. */
    _mm_setcsr(_mm_getcsr() | 0x8040u);
    bench_init();
    bench_run();
    for (long i = 0; i < n; i++) {
        unsigned int w;
        memcpy(&w, &out[i], sizeof w);
        printf("%08x\n", w);
    }
    return 0;
}
