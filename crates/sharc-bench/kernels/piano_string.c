/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: piano notes as coupled digital waveguide strings.
 * Clean-room: written from the published algorithms only, not from any piano synthesiser's
 * source code.
 *  - J. O. Smith, "Physical Audio Signal Processing" (2010): the single-delay-loop string, the
 *    lossless scattering junction of N strings at a common bridge (v_J = 2 sum(R_i v_i+) /
 *    (sum R_i + R_b), v_i- = v_J - v_i+), the hammer as a mass on a felt spring.
 *  - J.-P. Thiran (1971); D. A. Jaffe and J. O. Smith, Computer Music Journal 7(2) 1983:
 *    first-order allpass fractional delay a = (1 - d) / (1 + d), d in [0.5, 1.5).
 *  - V. Valimaki et al., JAES 44(5) 1996; B. Bank et al., EURASIP JASP 2003(10): one-pole loss
 *    filter H(z) = g (1 + a) / (1 + a z^-1).
 *  - J. Rauhala and V. Valimaki, IEEE Signal Processing Letters 13(5) 2006: dispersion as a
 *    cascade of identical first-order allpasses (a + z^-1) / (1 + a z^-1).
 *  - A. Chaigne and A. Askenfelt, JASA 95(2) 1994: felt force K c^p for compression c > 0
 *    (p = 3 here).
 * Each sample: per string a delay-line read, the Thiran tuning allpass, ND dispersion
 * sections and the loss filter; the bridge junction of the three strings of a note; the
 * hammer while it may be in contact.
 * Size: 4 notes x 3 unison strings x 12 dispersion sections; 32-sample blocks x 8. */
#define B 32
#define NBLK 8
#define NV 4
#define NS 3
#define ND 12
#define LEN 1024 /* delay buffer per string, a power of two above the longest loop */

typedef struct {
    float buf[LEN];
    int w;          /* next write position */
    int n;          /* integer part of the loop delay */
    float th_a;     /* tuning allpass coefficient */
    float th_x, th_y;
    float ds_a;     /* dispersion allpass coefficient */
    float ds[ND + 1]; /* ds[k]: previous input of section k; ds[ND]: previous output */
    float lp_b, lp_a, lp_y; /* loss filter y = b x - a y1 */
} wg_string;

typedef struct {
    wg_string s[NS];
    float kj;   /* junction gain 2 R / (NS R + R_b) */
    int hp;     /* strike position: taps behind the write position */
    float ys;   /* string displacement at the strike point */
    float yh, vh; /* hammer displacement and velocity (per sample) */
    float kf, inv_m, inv_2r;
} note;

static note notes[NV];
float out[B * NBLK];

static const float f0[NV] = {65.406f, 130.81f, 261.63f, 523.25f};
static const float detune[NS] = {-0.0008f, 0.0f, 0.0009f};

/* One first-order allpass y = a (x - y1) + x1 (a + z^-1) / (1 + a z^-1). */
/* TRLC-LINKS: REQ-TC-071 */
static float string_tick(wg_string *s)
{
    float x = s->buf[(s->w - s->n) & (LEN - 1)];
    float y = s->th_a * (x - s->th_y) + s->th_x;
    s->th_x = x;
    s->th_y = y;
    x = y;
    float a = s->ds_a;
    for (int k = 0; k < ND; k++) {
        y = a * (x - s->ds[k + 1]) + s->ds[k];
        s->ds[k] = x;
        x = y;
    }
    s->ds[ND] = x;
    y = s->lp_b * x - s->lp_a * s->lp_y;
    s->lp_y = y;
    return y;
}

/* TRLC-LINKS: REQ-TC-071 */
static float note_tick(note *nt)
{
    float o[NS];
    float sum = 0.0f;
    for (int j = 0; j < NS; j++) {
        o[j] = string_tick(&nt->s[j]);
        sum += o[j];
    }
    float vj = nt->kj * sum;
    /* Hammer: the travelling wave at the strike point drives the string displacement there;
     * the felt pushes back only while compressed. */
    wg_string *s0 = &nt->s[1];
    nt->ys += s0->buf[(s0->w - nt->hp) & (LEN - 1)];
    float c = nt->yh - nt->ys;
    float f = 0.0f;
    if (c > 0.0f)
        f = nt->kf * c * c * c;
    nt->vh -= f * nt->inv_m;
    nt->yh += nt->vh;
    float inj = f * nt->inv_2r;
    for (int j = 0; j < NS; j++) {
        wg_string *s = &nt->s[j];
        s->buf[s->w] = vj - o[j] + inj;
        s->w = (s->w + 1) & (LEN - 1);
    }
    return vj;
}

/* TRLC-LINKS: REQ-TC-071 */
void piano_process(float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float y = 0.0f;
        for (int v = 0; v < NV; v++)
            y += note_tick(&notes[v]);
        o[i] = y;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int v = 0; v < NV; v++) {
        note *nt = &notes[v];
        float da = -0.15f - 0.05f * (float)v;
        float la = -0.05f - 0.02f * (float)v;
        float g = 0.9985f - 0.0005f * (float)v;
        for (int j = 0; j < NS; j++) {
            wg_string *s = &nt->s[j];
            for (int k = 0; k < LEN; k++)
                s->buf[k] = 0.0f;
            for (int k = 0; k <= ND; k++)
                s->ds[k] = 0.0f;
            /* Loop delay fs / f0 less the low-frequency phase delays of the dispersion
             * cascade ((1 - a) / (1 + a) each) and of the loss filter (-a / (1 + a)); the
             * rest is an integer delay and a Thiran fraction in [0.5, 1.5). */
            float total = 48000.0f / (f0[v] * (1.0f + detune[j]));
            float rest = total - (float)ND * (1.0f - da) / (1.0f + da) + la / (1.0f + la);
            int n = (int)(rest - 0.5f);
            float d = rest - (float)n;
            s->n = n;
            s->w = 0;
            s->th_a = (1.0f - d) / (1.0f + d);
            s->th_x = 0.0f;
            s->th_y = 0.0f;
            s->ds_a = da;
            s->lp_a = la;
            s->lp_b = g * (1.0f + la);
            s->lp_y = 0.0f;
        }
        nt->kj = 2.0f / ((float)NS + 0.35f);
        nt->hp = nt->s[1].n / 8;
        nt->ys = 0.0f;
        nt->yh = 0.0f;
        nt->vh = 0.02f + 0.005f * (float)v;
        nt->kf = 4000.0f;
        nt->inv_m = 0.05f;
        nt->inv_2r = 0.5f;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++)
        piano_process(out + b * B, B);
}
