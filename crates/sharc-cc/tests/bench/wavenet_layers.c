/* User kernel: NAM WaveNet layers (non-gated, tanh), per frame: dilated convolution over a
 * circular history + bias + input mixin, the DSP tanh, the head sum and the residual 1x1.
 * Source: the project's own DSP reference code (WaveNet::step, Ring, tanh_dsp), written here
 * in C with the same operations in the same order (rings are power-of-two sized and masked
 * instead of taken modulo).
 *
 * Size: "standard" channels 16, kernel 3, 4 layers with dilations 1, 8, 64, 512, 32 frames
 * (per frame and layer: 768 conv + 16 mixin + 256 1x1 MACs, 16 tanh). */
#define C 16
#define K 3
#define L 4
#define N 32

const float TANH_C[8] = {
    7.0f, 0.9999957f, 0.12302094f, 0.0022768945f, 3.9294965e-6f,
    0.45633946f, 0.021071778f, 0.0001423397f,
};

float tanh_dsp(float x)
{
    const float *c = TANH_C;
    if (x < -c[0]) x = -c[0];
    if (x > c[0]) x = c[0];
    float x2 = x * x;
    float p = ((c[4] * x2 + c[3]) * x2 + c[2]) * x2 + c[1];
    float q = ((c[7] * x2 + c[6]) * x2 + c[5]) * x2 + 1.0f;
    return (p * x) / q;
}

const int dil[L] = {1, 8, 64, 512};
const int frames[L] = {4, 32, 256, 2048}; /* power of two >= dil * (K - 1) + 1 */
float ring0[4 * C], ring1[32 * C], ring2[256 * C], ring3[2048 * C];
float *ring[L] = {ring0, ring1, ring2, ring3};
int pos[L];
float conv_w[L][C * C * K]; /* [o][i][tap] */
float conv_b[L][C];
float mixin[L][C];
float w1[L][C * C];
float b1[L][C];
float rech[C];
float head_w[C];
float x[N];
float out[N + C];
float cur[C], z[C], a[C], head[C];
unsigned seed = 1515u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

float wavenet_step(float xin)
{
    for (int o = 0; o < C; o++) {
        cur[o] = rech[o] * xin;
        head[o] = 0.0f;
    }
    for (int l = 0; l < L; l++) {
        int m = frames[l] - 1;
        float *r = ring[l];
        pos[l] = (pos[l] + 1) & m;
        for (int i = 0; i < C; i++)
            r[pos[l] * C + i] = cur[i];
        for (int o = 0; o < C; o++) {
            float s = conv_b[l][o];
            const float *w = &conv_w[l][o * C * K];
            for (int i = 0; i < C; i++) {
                for (int t = 0; t < K; t++) {
                    int back = dil[l] * (K - 1 - t);
                    s += w[i * K + t] * r[((pos[l] - back) & m) * C + i];
                }
            }
            s += mixin[l][o] * xin;
            z[o] = s;
        }
        for (int o = 0; o < C; o++)
            a[o] = tanh_dsp(z[o]);
        for (int o = 0; o < C; o++)
            head[o] += a[o];
        for (int o = 0; o < C; o++) {
            float s = cur[o] + b1[l][o];
            for (int i = 0; i < C; i++)
                s += w1[l][o * C + i] * a[i];
            cur[o] = s;
        }
    }
    float y = 0.0f;
    for (int i = 0; i < C; i++)
        y += head_w[i] * head[i];
    return y;
}

void bench_init(void)
{
    for (int l = 0; l < L; l++) {
        for (int k = 0; k < C * C * K; k++)
            conv_w[l][k] = 0.125f * rnd();
        for (int k = 0; k < C * C; k++)
            w1[l][k] = 0.125f * rnd();
        for (int o = 0; o < C; o++) {
            conv_b[l][o] = 0.0625f * rnd();
            mixin[l][o] = 0.5f * rnd();
            b1[l][o] = 0.0625f * rnd();
        }
        for (int k = 0; k < frames[l] * C; k++)
            ring[l][k] = 0.25f * rnd();
        pos[l] = 0;
    }
    for (int o = 0; o < C; o++) {
        rech[o] = rnd();
        head_w[o] = 0.25f * rnd();
    }
    for (int i = 0; i < N; i++)
        x[i] = rnd();
}

void bench_run(void)
{
    for (int i = 0; i < N; i++)
        out[i] = wavenet_step(x[i]);
    for (int o = 0; o < C; o++)
        out[N + o] = cur[o];
}
