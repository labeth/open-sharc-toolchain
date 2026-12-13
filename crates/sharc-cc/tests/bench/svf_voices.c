/* User kernel: state-variable filter (trapezoidal, Simper/Zavalishin) ticked per sample for
 * every synth voice.
 * Source: the project's own DSP code (svf_tick); same operations in the same order.
 *
 * Size: 16 voices x 32 samples, low-pass output summed onto a bus. */
#define N 32
#define NV 16

typedef struct svf {
    float g, k, a1, a2, a3;
    float ic1, ic2;
} svf;

void svf_tick(svf *f, float x, float *lp, float *bp, float *hp)
{
    float v3 = x - f->ic2;
    float v1 = f->a1 * f->ic1 + f->a2 * v3;
    float v2 = f->ic2 + f->a2 * f->ic1 + f->a3 * v3;
    f->ic1 = 2.0f * v1 - f->ic1;
    f->ic2 = 2.0f * v2 - f->ic2;
    *lp = v2;
    *bp = v1;
    *hp = x - f->k * v1 - v2;
}

float osc[NV][N];
float out[N + 2 * NV + 1];

svf flt[NV];
unsigned seed = 4242u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int v = 0; v < NV; v++) {
        for (int i = 0; i < N; i++)
            osc[v][i] = rnd();
        /* coefficients as svf_design makes them, from exact g and k */
        float g = 0.125f + 0.0625f * rnd();
        flt[v].g = g;
        flt[v].k = 1.0f + 0.5f * rnd();
        flt[v].a1 = 1.0f / (1.0f + g * (g + flt[v].k));
        flt[v].a2 = g * flt[v].a1;
        flt[v].a3 = g * flt[v].a2;
        flt[v].ic1 = 0.0f;
        flt[v].ic2 = 0.0f;
    }
}

void bench_run(void)
{
    float lp, bp, hp;
    for (int i = 0; i < N; i++)
        out[i] = 0.0f;
    float hpsum = 0.0f;
    for (int v = 0; v < NV; v++) {
        for (int i = 0; i < N; i++) {
            svf_tick(&flt[v], osc[v][i], &lp, &bp, &hp);
            out[i] += lp;
            hpsum += hp + bp;
        }
    }
    for (int v = 0; v < NV; v++) {
        out[N + 2 * v] = flt[v].ic1;
        out[N + 2 * v + 1] = flt[v].ic2;
    }
    out[N + 2 * NV] = hpsum;
}
