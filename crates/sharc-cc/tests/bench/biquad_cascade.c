/* User kernel: biquad cascade, transposed direct form II, coefficients and state through a
 * struct of pointers.
 * Source: the project's own DSP code (biquad_process); same loop, same operations in the
 * same order.
 * Size: one 32-sample block through 8 sections (an EQ plus cabinet-style filter chain). */
#define N 32
#define NSEC 8

typedef struct {
    int nsec;
    const float *coef; /* 5 per section: b0, b1, b2, a1, a2 */
    float *st;         /* 2 per section */
} biquad_state;

void biquad_process(biquad_state *s, const float *in, float *out, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        const float *c = s->coef;
        float *z = s->st;
        for (int k = 0; k < s->nsec; k++) {
            float y = c[0] * x + z[0];
            z[0] = c[1] * x - c[3] * y + z[1];
            z[1] = c[2] * x - c[4] * y;
            x = y;
            c += 5;
            z += 2;
        }
        out[i] = x;
    }
}

float in[N];
float coef[5 * NSEC];
float out[N + 2 * NSEC]; /* the block, then the final state */
float st[2 * NSEC];
biquad_state bq;
unsigned seed = 12345u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int i = 0; i < N; i++)
        in[i] = rnd();
    for (int k = 0; k < NSEC; k++) {
        /* stable sections: |a2| < 1, |a1| < 1 + a2 */
        coef[5 * k + 0] = 0.25f + 0.125f * rnd();
        coef[5 * k + 1] = 0.5f * rnd();
        coef[5 * k + 2] = 0.25f * rnd();
        coef[5 * k + 3] = 0.5f * rnd();
        coef[5 * k + 4] = 0.25f + 0.25f * rnd();
        st[2 * k] = 0.0f;
        st[2 * k + 1] = 0.0f;
    }
    bq.nsec = NSEC;
    bq.coef = coef;
    bq.st = st;
}

void bench_run(void)
{
    biquad_process(&bq, in, out, N);
    for (int k = 0; k < 2 * NSEC; k++)
        out[N + k] = st[k];
}
