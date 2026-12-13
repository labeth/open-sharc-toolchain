/* User kernel: the residual 1x1 of wn1x1.c with the weights stored input-major,
 * wt[i][o] = w[o][i] (neighbouring output channels at neighbouring addresses), in PM data:
 * the plain loop nest a compiler can run two output channels per pass without changing the
 * order of any channel's sum. Same `out` as wn1x1.c.
 * Size: channels 16, 32 frames (8192 MACs). */
#define C 16
#define N 32

float __pm wt[C * C]; /* [i][o] */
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
        wt[i * C + o] = 0.125f * rnd();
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
        for (int o = 0; o < C; o++) {
            float s = yt[o] + b[o];
            for (int i = 0; i < C; i++)
                s += wt[i * C + o] * zt[i];
            yt[o] = s;
        }
    }
}
