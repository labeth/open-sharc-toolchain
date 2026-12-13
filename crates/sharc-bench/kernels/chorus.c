/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: interpolated modulated delay (chorus): 2048-sample buffer, quadrature
 * LFO by rotation, linear interpolation, feedback, dry/wet.
 * Source: the project's own DSP reference code (ModDelay::chorus), written here in C
 * (research kernel set).
 * Relicensed to GPL-3.0-or-later as a compiler benchmark (docs/third-party.md).
 * The delay buffer starts filled with noise (a running effect), so the delayed path reaches out[]
 * within the measured samples; the research kernel started from silence.
 * Size: 32-sample blocks x 8. */
#define B 32
#define NBLK 8
#define LEN 2048
typedef struct { float *buf; int w; float base, depth, c, s, cw, sw, fb, dry, wet; } md_state;
static float dbuf[LEN];
static md_state st;
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
void md_process(md_state *m, const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float v = in[i];
        float s = m->s;
        float c2 = m->c * m->cw - m->s * m->sw;
        float s2 = m->s * m->cw + m->c * m->sw;
        m->c = c2; m->s = s2;
        float d = m->base + m->depth * s;
        int di = (int)d;
        float fr = d - (float)di;
        int i0 = (m->w - di) & (LEN - 1);
        int i1 = (m->w - di - 1) & (LEN - 1);
        float a = m->buf[i0];
        float b = m->buf[i1];
        float r = a + fr * (b - a);
        m->buf[m->w] = v + m->fb * r;
        m->w = (m->w + 1) & (LEN - 1);
        o[i] = m->dry * v + m->wet * r;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int k = 0; k < LEN; k++) dbuf[k] = rnd() * 0.5f;
    st.buf = dbuf; st.w = 0;
    st.base = 0.012f * 48000.0f; st.depth = 0.003f * 48000.0f;
    st.c = 1.0f; st.s = 0.0f; st.cw = 0.99999726f; st.sw = 0.00010472f;
    st.fb = 0.3f; st.dry = 0.7f; st.wet = 0.7f;
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++) md_process(&st, inbuf + b * B, out + b * B, B);
}
