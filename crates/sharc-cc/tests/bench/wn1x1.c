/* User kernel: the residual 1x1 of a NAM WaveNet layer alone (the third pass of the
 * project's own WaveNet DSP code, reference WaveNet::step),
 * over a block of frames:
 * y[t][o] = x[t][o] + b[o] + sum_i w[o][i] z[t][i], in the reference order (bias first, then
 * i upwards). Weights row-major [o][i], as in wavenet_layers.c.
 * Size: channels 16, 32 frames (8192 MACs). */
#define C 16
#define N 32

float w[C * C];
float b[C];
float z[N * C];
float out[N * C]; /* x on entry, y on exit */
unsigned seed = 2718u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int k = 0; k < C * C; k++)
        w[k] = 0.125f * rnd();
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
                s += w[o * C + i] * zt[i];
            yt[o] = s;
        }
    }
}
