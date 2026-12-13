/* User kernel: the audio graph's per-node block loops: gain ramp, wet/dry crossfade with a
 * per-sample weight ramp, and accumulation onto the destination bus.
 * Source: the project's own DSP code (run_node, gr_apply); the same loops and operations in
 * the same order.
 *
 * Size: 32-sample block (DSP_BLOCK), 24 nodes, one output each. */
typedef unsigned int uint32_t;
#define DSP_BLOCK 32
#define NODES 24

typedef struct gramp { float cur, tgt; } gramp;

void gr_apply(gramp *g, const float *x, float *y, uint32_t n)
{
    float c = g->cur, d = (g->tgt - g->cur) / (float)n;
    uint32_t i;
    for (i = 0; i < n; i++) {
        y[i] = x[i] * c;
        c += d;
    }
    g->cur = g->tgt;
}

void xfade(float *o, const float *dry, float w0, float w1)
{
    float dw = (w1 - w0) / (float)DSP_BLOCK;
    float w = w0;
    uint32_t k;
    for (k = 0; k < DSP_BLOCK; k++) {
        o[k] = o[k] * w + dry[k] * (1.0f - w);
        w += dw;
    }
}

void accumulate(float *dst, const float *src)
{
    uint32_t k;
    for (k = 0; k < DSP_BLOCK; k++)
        dst[k] += src[k];
}

float src[NODES][DSP_BLOCK];
float tmp[DSP_BLOCK];
float out[DSP_BLOCK];
gramp gr[NODES];
float wet0[NODES], wet1[NODES];
unsigned seed = 31337u;

float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

void bench_init(void)
{
    for (int n = 0; n < NODES; n++) {
        for (int k = 0; k < DSP_BLOCK; k++)
            src[n][k] = rnd();
        gr[n].cur = 0.5f + 0.25f * rnd();
        gr[n].tgt = 0.5f + 0.25f * rnd();
        wet0[n] = 0.5f + 0.5f * rnd();
        wet1[n] = 0.5f + 0.5f * rnd();
    }
    for (int k = 0; k < DSP_BLOCK; k++)
        out[k] = 0.0f;
}

void bench_run(void)
{
    for (int n = 0; n < NODES; n++) {
        gr_apply(&gr[n], src[n], tmp, DSP_BLOCK);
        xfade(tmp, src[n], wet0[n], wet1[n]);
        accumulate(out, tmp);
    }
}
