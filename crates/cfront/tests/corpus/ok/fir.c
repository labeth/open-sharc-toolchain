/* FIR filter with circular delay line, typical DSP code. */
#include <stdint.h>
#include <stddef.h>
#include <sharc.h>

#define NTAPS 32
#define BLOCK 64

static pm float coeffs[NTAPS] = {
    0.01f, 0.02f, 0.03f, 0.04f, 0.05f, 0.06f, 0.07f, 0.08f,
};
static float delay[NTAPS];
static int dly_idx;

typedef struct {
    const pm float *h;
    float *d;
    int n;
    int idx;
} fir_state_t;

static fir_state_t st = { coeffs, delay, NTAPS, 0 };

void fir_block(const float *in, float *out, size_t n, fir_state_t *s)
{
    for (size_t i = 0; i < n; i++) {
        float acc = 0.0f;
        s->d[s->idx] = in[i];
        int k = s->idx;
#pragma loop_count(32, 32, 32)
        for (int t = 0; t < s->n; t++) {
            acc += s->h[t] * s->d[k];
            k = __builtin_circindex(k, -1, (unsigned)s->n);
        }
        s->idx = __builtin_circindex(s->idx, 1, s->n);
        out[i] = acc;
    }
}

float buf_in[BLOCK], buf_out[BLOCK];

void process(void)
{
    fir_block(buf_in, buf_out, BLOCK, &st);
    float *p = __builtin_circptr(delay, 1, delay, NTAPS);
    *p = 0;
    (void)dly_idx;
}
