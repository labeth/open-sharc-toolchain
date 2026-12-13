/* User kernel: the residual 1x1 of wn1x1.c written as two output channels per pass, the
 * shape of the project's own hand-written SIMD kernel (PEx channel 2j,
 * PEy channel 2j + 1, the input broadcast to both, the weights
 * fetched as pairs from PM). Weights are stored as pairs, wp[j][i][lane] = w[2j + lane][i],
 * in PM data. Same operations in the same order per channel as wn1x1.c, so the same `out`.
 * Size: channels 16, 32 frames (8192 MACs). */
#define C 16
#define N 32

float __pm wp[C * C]; /* [o / 2][i][o % 2] */
float b[C];
float z[N * C];
float out[N * C];
unsigned seed = 2718u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int k = 0; k < C * C; k++) {
        int o = k / C, i = k % C;
        wp[(o / 2) * 2 * C + 2 * i + o % 2] = 0.125f * rnd();
    }
    for (int o = 0; o < C; o++)
        b[o] = 0.0625f * rnd();
    for (int k = 0; k < N * C; k++) {
        z[k] = rnd();
        out[k] = 0.5f * rnd();
    }
}

void bench_run(void)
{
    for (int t = 0; t < N; t++) {
        const float *zt = &z[t * C];
        float *yt = &out[t * C];
        for (int o = 0; o < C; o += 2) {
            const float __pm *wj = &wp[o * C];
            float s0 = yt[o] + b[o];
            float s1 = yt[o + 1] + b[o + 1];
            for (int i = 0; i < C; i++) {
                float zi = zt[i];
                s0 += wj[2 * i] * zi;
                s1 += wj[2 * i + 1] * zi;
            }
            yt[o] = s0;
            yt[o + 1] = s1;
        }
    }
}
