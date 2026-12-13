/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: one NAM-style WaveNet layer step, 4 channels, kernel 3, dilation 8:
 * dilated conv + input mix + bias, tanh as a 2/2 rational in x^2 on [-5,5], residual 1x1 and
 * head accumulation.
 * Source: the project's own DSP reference code (tanh_wn, WaveNet layer), written here in C
 * (research kernel set).
 * Relicensed to GPL-3.0-or-later as a compiler benchmark (docs/third-party.md).
 * Size: 32-sample blocks x 8. */
#define B 32
#define NBLK 8
#define C 4
#define K 3
#define DIL 8
#define HL 32              /* history length per channel, power of two > (K-1)*DIL */
static float W[C][C][K];
static float W1[C][C];
static float bias[C], mixw[C];
static float hh[C][HL];
static int hp;
static float head[C];
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
static float tanh_wn(float x)
{
    if (x > 5.0f) x = 5.0f;
    if (x < -5.0f) x = -5.0f;
    float x2 = x * x;
    float num = x * (1.0f + x2 * (0.1218f + x2 * 0.0019f));
    float den = 1.0f + x2 * (0.4552f + x2 * 0.0236f);
    return num / den;
}

/* TRLC-LINKS: REQ-TC-071 */
void wn_process(const float *in, float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        float z[C], a[C];
        for (int c = 0; c < C; c++) {
            float acc = bias[c] + mixw[c] * x;
            for (int j = 0; j < C; j++)
                for (int k = 0; k < K; k++)
                    acc += W[c][j][k] * hh[j][(hp - k * DIL) & (HL - 1)];
            z[c] = acc;
        }
        for (int c = 0; c < C; c++) a[c] = tanh_wn(z[c]);
        int np = (hp + 1) & (HL - 1);
        float y = 0.0f;
        for (int c = 0; c < C; c++) {
            float r = hh[c][hp];
            for (int j = 0; j < C; j++) r += W1[c][j] * a[j];
            hh[c][np] = r;
            head[c] += a[c];
            y += r;
        }
        hp = np;
        o[i] = y;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int c = 0; c < C; c++) {
        for (int j = 0; j < C; j++) { for (int k = 0; k < K; k++) W[c][j][k] = rnd() * 0.3f; W1[c][j] = rnd() * 0.3f; }
        bias[c] = rnd() * 0.1f; mixw[c] = rnd(); head[c] = 0;
        for (int t = 0; t < HL; t++) hh[c][t] = 0;
    }
    hp = 0;
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++) wn_process(inbuf + b * B, out + b * B, B);
}
