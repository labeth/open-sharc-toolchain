/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: 8-line feedback delay network reverb core: one-pole damping per line,
 * normalised Hadamard mix (fast Walsh-Hadamard), per-line decay gains, dry/wet; line lengths
 * 1031..3169 (mutually prime).
 * Source: the project's own DSP reference code (Fdn), written here in C (research kernel
 * set).
 * Relicensed to GPL-3.0-or-later as a compiler benchmark (docs/third-party.md).
 * The delay lines start filled with noise (a reverb tail in progress), so the network reaches
 * out[] within the measured samples; the research kernel started from silence.
 * Size: 32-sample blocks x 8. */
#define B 32
#define NBLK 8
#define NL 8
static const int flen[NL] = {1031, 1327, 1523, 1801, 2053, 2381, 2713, 3169};
static float mem[1031 + 1327 + 1523 + 1801 + 2053 + 2381 + 2713 + 3169];
typedef struct { float *line[NL]; int len[NL]; int pos[NL]; float damp[NL]; float g[NL]; float c, dry, wet; } fdn_state;
static fdn_state st;
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
void fdn_process(fdn_state *f, const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float v = in[i];
        float d[NL];
        float sum = 0.0f;
        for (int l = 0; l < NL; l++) {
            float r = f->line[l][f->pos[l]];
            f->damp[l] = r + f->c * (f->damp[l] - r);
            d[l] = f->damp[l];
            sum += d[l];
        }
        for (int h = 1; h < NL; h *= 2)
            for (int a = 0; a < NL; a += 2 * h)
                for (int j = a; j < a + h; j++) {
                    float p = d[j], q = d[j + h];
                    d[j] = p + q;
                    d[j + h] = p - q;
                }
        for (int l = 0; l < NL; l++) {
            f->line[l][f->pos[l]] = f->g[l] * 0.35355339f * d[l] + v;
            int p = f->pos[l] + 1;
            f->pos[l] = p == f->len[l] ? 0 : p;
        }
        o[i] = f->dry * v + f->wet * 0.125f * sum;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    float *p = mem;
    for (int l = 0; l < NL; l++) {
        st.line[l] = p; st.len[l] = flen[l]; st.pos[l] = 0; st.damp[l] = 0;
        st.g[l] = 0.9f - 0.01f * l;
        for (int k = 0; k < flen[l]; k++) p[k] = rnd() * 0.1f;
        p += flen[l];
    }
    st.c = 0.3f; st.dry = 1.0f; st.wet = 0.3f;
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++) fdn_process(&st, inbuf + b * B, out + b * B, B);
}
