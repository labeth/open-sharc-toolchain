/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: direct FIR, 128 taps (short cabinet IR / zero-latency head), doubled history so each
 * output is one contiguous dot product.
 * Source: the project's own C (research kernel set, research/piano-dsp
 * kernel/k/fir.c). Relicensed to GPL-3.0-or-later as a compiler benchmark (docs/third-party.md).
 * Size: 32-sample blocks x 8, 128 taps. */
#define B 32
#define NBLK 8
#define NT 128
static float h[NT];
static float hist[2 * NT];
static int pos;
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
void fir_process(const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        pos = pos == 0 ? NT - 1 : pos - 1;
        hist[pos] = in[i];
        hist[pos + NT] = in[i];
        const float *x = hist + pos;
        float acc = 0.0f;
        for (int k = 0; k < NT; k++) acc += h[k] * x[k];
        o[i] = acc;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int k = 0; k < NT; k++) h[k] = rnd() * 0.05f;
    for (int k = 0; k < 2 * NT; k++) hist[k] = 0;
    pos = 0;
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++) fir_process(inbuf + b * B, out + b * B, B);
}
