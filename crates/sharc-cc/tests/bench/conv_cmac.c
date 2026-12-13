/* User kernel: uniformly partitioned convolution (UPOLS), the frequency-domain complex
 * multiply-accumulate over all partitions (separate real/imaginary arrays, rotating
 * frequency-domain delay line).
 * Source: the project's own DSP reference code (Upols::block, the MAC loop), written here in
 * C with the same operations in the same order.
 *
 * Size: B = 32 (B + 2 = 34 bins), 64 partitions (a 2048-sample cabinet IR). */
#define B 32
#define BINS (B + 2)
#define P 64

float fdl_r[P][BINS], fdl_i[P][BINS];
float hr[P][BINS], hi[P][BINS];
float out[2 * BINS]; /* yr, then yi */
int head = 5;
unsigned seed = 6502u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void cmac(float *yr, float *yi)
{
    for (int k = 0; k < BINS; k++) {
        yr[k] = 0.0f;
        yi[k] = 0.0f;
    }
    for (int p = 0; p < P; p++) {
        int s = (head + p) % P;
        const float *xr = fdl_r[s], *xi = fdl_i[s];
        const float *br = hr[p], *bi = hi[p];
        for (int k = 0; k < BINS; k++) {
            float ar = xr[k], ai = xi[k];
            yr[k] += ar * br[k] - ai * bi[k];
            yi[k] += ar * bi[k] + ai * br[k];
        }
    }
}

void bench_init(void)
{
    for (int p = 0; p < P; p++)
        for (int k = 0; k < BINS; k++) {
            fdl_r[p][k] = rnd();
            fdl_i[p][k] = rnd();
            hr[p][k] = 0.125f * rnd();
            hi[p][k] = 0.125f * rnd();
        }
}

void bench_run(void)
{
    cmac(out, out + BINS);
}
