/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: longitudinal modes of piano strings driven by the transverse motion.
 * Clean-room: written from the published algorithms only, not from any piano synthesiser's
 * source code.
 *  - B. Bank and L. Sujbert, "Generation of longitudinal vibrations in piano strings: from
 *    physics to sound synthesis", JASA 117(4) 2005: the longitudinal motion is excited by the
 *    square of the transverse motion (tension modulation) and is synthesised as a bank of
 *    second-order resonators at the longitudinal modal frequencies.
 *  - Transverse modes with stiffness inharmonicity f_k = k f0 sqrt(1 + B k^2) (H. Fletcher,
 *    JASA 36(1) 1964), here to first order in B k^2; initial amplitudes sin(k pi x0) / k for a
 *    strike at x0 = 1/8, by the Chebyshev recurrence.
 *  - Two-pole resonator y[n] = 2 r cos(w) y[n-1] - r^2 y[n-2] + g x[n] (J. O. Smith,
 *    "Introduction to Digital Filters", 2007); cos(w) by its Taylor polynomial in bench_init.
 * Size: 2 notes x (16 transverse + 12 longitudinal modes); 32-sample blocks x 8. */
#define B 32
#define NBLK 8
#define NV 2
#define NT 16
#define NL 12

typedef struct {
    float t1[NT], t2[NT], tc1[NT], tc2[NT]; /* transverse: states and coefficients */
    float l1[NL], l2[NL], lc1[NL], lc2[NL]; /* longitudinal */
    float lg;                               /* drive gain y^2 -> longitudinal */
} voice;

static voice vo[NV];
float out[B * NBLK];

static const float f0[NV] = {55.0f, 110.0f};

/* cos(w) for 0 <= w <= pi: Taylor polynomial of degree 16 (error below 2e-7 at pi). */
/* TRLC-LINKS: REQ-TC-071 */
static float cos_taylor(float w)
{
    float x2 = w * w;
    float t = 1.0f;
    float s = 1.0f;
    for (int k = 1; k <= 8; k++) {
        t = -t * x2 / (float)((2 * k - 1) * (2 * k));
        s += t;
    }
    return s;
}

/* TRLC-LINKS: REQ-TC-071 */
static void resonator(float f, float r, float *c1, float *c2)
{
    float w = 6.2831853f * f / 48000.0f;
    *c1 = 2.0f * r * cos_taylor(w);
    *c2 = r * r;
}

/* TRLC-LINKS: REQ-TC-071 */
void longit_process(float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float acc = 0.0f;
        for (int v = 0; v < NV; v++) {
            voice *p = &vo[v];
            float y = 0.0f;
            for (int k = 0; k < NT; k++) {
                float t = p->tc1[k] * p->t1[k] - p->tc2[k] * p->t2[k];
                p->t2[k] = p->t1[k];
                p->t1[k] = t;
                y += t;
            }
            float d = p->lg * y * y;
            float z = 0.0f;
            for (int m = 0; m < NL; m++) {
                float l = p->lc1[m] * p->l1[m] - p->lc2[m] * p->l2[m] + d;
                p->l2[m] = p->l1[m];
                p->l1[m] = l;
                z += l;
            }
            acc += y + 0.1f * z;
        }
        o[i] = acc;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    /* sin(pi / 8) and cos(pi / 8): strike position 1/8 of the length. */
    const float s1 = 0.38268343f, c1 = 0.92387953f;
    for (int v = 0; v < NV; v++) {
        voice *p = &vo[v];
        float binh = 0.0004f;
        float sp = 0.0f, sk = s1; /* sin((k - 1) pi / 8), sin(k pi / 8) */
        for (int k = 0; k < NT; k++) {
            float kk = (float)(k + 1);
            float f = kk * f0[v] * (1.0f + 0.5f * binh * kk * kk);
            resonator(f, 0.9999f - 0.00002f * kk, &p->tc1[k], &p->tc2[k]);
            /* Free decay from a displacement at n = -1 (t1) and zero at n = -2 (t2). */
            p->t1[k] = sk / kk;
            p->t2[k] = 0.0f;
            float sn = 2.0f * c1 * sk - sp;
            sp = sk;
            sk = sn;
        }
        /* Longitudinal fundamental near 16 f0, harmonic series, faster decay. */
        for (int m = 0; m < NL; m++) {
            float fl = (float)(m + 1) * 16.3f * f0[v];
            resonator(fl, 0.9995f - 0.0001f * (float)m, &p->lc1[m], &p->lc2[m]);
            p->l1[m] = 0.0f;
            p->l2[m] = 0.0f;
        }
        p->lg = 0.002f;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++)
        longit_process(out + b * B, B);
}
