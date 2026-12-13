/* User kernel: one biquad over a block with coefficients and state in locals (the engine's
 * per-block filter call).
 * Source: the project's own DSP code (bq_block); same loop and denormal flush, with its
 * fabs helper inlined.
 *
 * Size: 32-sample block (DSP_BLOCK), 8 filters per block. */
typedef unsigned int uint32_t;
#define N 32
#define NF 8

typedef struct biquad {
    float b0, b1, b2, a1, a2;
    float z1, z2;
} biquad;

float dm_fabs(float x) { return x < 0.0f ? -x : x; }

void bq_block(biquad *f, const float *x, float *y, uint32_t n)
{
    float b0 = f->b0, b1 = f->b1, b2 = f->b2, a1 = f->a1, a2 = f->a2;
    float z1 = f->z1, z2 = f->z2, in, out;
    uint32_t i;
    for (i = 0; i < n; i++) {
        in = x[i];
        out = b0 * in + z1;
        z1 = b1 * in - a1 * out + z2;
        z2 = b2 * in - a2 * out;
        y[i] = out;
    }
    if (dm_fabs(z1) < 1e-20f) z1 = 0.0f;
    if (dm_fabs(z2) < 1e-20f) z2 = 0.0f;
    f->z1 = z1;
    f->z2 = z2;
}

float buf[N];
float out[N + 2 * NF];
biquad flt[NF];
unsigned seed = 777u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int i = 0; i < N; i++)
        buf[i] = rnd();
    for (int k = 0; k < NF; k++) {
        flt[k].b0 = 0.25f + 0.125f * rnd();
        flt[k].b1 = 0.5f * rnd();
        flt[k].b2 = 0.25f * rnd();
        flt[k].a1 = 0.5f * rnd();
        flt[k].a2 = 0.25f + 0.25f * rnd();
        flt[k].z1 = 0.0f;
        flt[k].z2 = 0.0f;
    }
}

void bench_run(void)
{
    for (int k = 0; k < NF; k++)
        bq_block(&flt[k], buf, buf, N);
    for (int i = 0; i < N; i++)
        out[i] = buf[i];
    for (int k = 0; k < NF; k++) {
        out[N + 2 * k] = flt[k].z1;
        out[N + 2 * k + 1] = flt[k].z2;
    }
}
