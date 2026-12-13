/* User kernel: fir_cab.c with the coefficients declared for PM data (`__pm`), so the two
 * loads of a tap use the DM and the PM bus on different memory blocks (PGR 4-110).
 * Otherwise identical to fir_cab.c (same outputs).
 *
 * fir_cab.c: direct-form float FIR over a linear history buffer (cabinet impulse response).
 * Source: the project's own DSP code (the algorithm: history `[N-1 old samples | B new
 * samples]`, y[t] = sum h[k] x[t-k], shifted once per block), written here in C. Taps: a
 * typical cabinet impulse response length (512-2048).
 *
 * Size: 32-sample block x 512 taps. */
#define B 32
#define TAPS 512

float __pm h[TAPS]; /* coefficients in PM data (block 2): the PM bus, no block conflict */
float hist[TAPS - 1 + B];
float x[B];
float out[B];
unsigned seed = 99u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void fir_process(const float *in, float *y)
{
    for (int i = 0; i < B; i++)
        hist[TAPS - 1 + i] = in[i];
    for (int t = 0; t < B; t++) {
        const float *p = &hist[TAPS - 1 + t];
        float acc = 0.0f;
        for (int k = 0; k < TAPS; k++)
            acc += h[k] * p[-k];
        y[t] = acc;
    }
    for (int i = 0; i < TAPS - 1; i++)
        hist[i] = hist[i + B];
}

void bench_init(void)
{
    for (int k = 0; k < TAPS; k++)
        h[k] = rnd() * (1.0f / 64.0f);
    for (int i = 0; i < TAPS - 1 + B; i++)
        hist[i] = rnd();
    for (int i = 0; i < B; i++)
        x[i] = rnd();
}

void bench_run(void)
{
    fir_process(x, out);
}
