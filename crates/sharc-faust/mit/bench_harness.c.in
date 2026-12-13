/* SPDX-License-Identifier: MIT */

/* ---- sharc-bench harness (MIT, this repository) ---- */
#define BENCH_B 32
#define BENCH_NBLK 8
#define BENCH_NIN @nin@
#define BENCH_NOUT @nout@
static @name@ bench_dsp;
static float bench_in[BENCH_NIN > 0 ? BENCH_NIN : 1][BENCH_B * BENCH_NBLK];
static float bench_buf[BENCH_NOUT][BENCH_B];
float out[BENCH_B * BENCH_NBLK * BENCH_NOUT];
static unsigned bench_rng = 12345u;
static float bench_rnd(void)
{
    bench_rng = bench_rng * 1664525u + 1013904223u;
    return (float)(int)(bench_rng >> 9) * (1.0f / 4194304.0f) - 1.0f;
}

void bench_init(void)
{
    for (int c = 0; c < BENCH_NIN; c++)
        for (int i = 0; i < BENCH_B * BENCH_NBLK; i++)
            bench_in[c][i] = 0.5f * bench_rnd();
    init@name@(&bench_dsp, 48000);
}

void bench_run(void)
{
    float *ins[BENCH_NIN > 0 ? BENCH_NIN : 1];
    float *outs[BENCH_NOUT];
    for (int c = 0; c < BENCH_NOUT; c++)
        outs[c] = bench_buf[c];
    for (int b = 0; b < BENCH_NBLK; b++) {
        for (int c = 0; c < BENCH_NIN; c++)
            ins[c] = &bench_in[c][b * BENCH_B];
        compute@name@(&bench_dsp, BENCH_B, ins, outs);
        for (int i = 0; i < BENCH_B; i++)
            for (int c = 0; c < BENCH_NOUT; c++)
                out[(b * BENCH_B + i) * BENCH_NOUT + c] = bench_buf[c][i];
    }
}
