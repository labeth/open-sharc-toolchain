/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: parametric EQ whose coefficients are recomputed every block (a swept
 * peaking band), as a plug-in does when a parameter is automated: for each of 8 peaking
 * sections the cookbook formulas (R. Bristow-Johnson, "Cookbook formulae for audio EQ biquad
 * filter coefficients"): A = 10^(gain/40) by powf, w0 = 2 pi f0 / fs, sinf(w0), cosf(w0),
 * alpha = sin(w0) / (2 Q), normalised by a0; then the block through the transposed direct
 * form II cascade.
 * Source: the project's own C.
 * Size: 8 sections, 32-sample blocks x 8 (64 coefficient set-ups). */
#include <math.h>
#define B 32
#define NBLK 8
#define NSEC 8
static float cf[NSEC][5]; /* b0 b1 b2 a1 a2 */
static float z[NSEC][2];
static float inbuf[B * NBLK];
float out[B * NBLK + 5 * NSEC];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
static void peaking(float *c, float f0, float q, float gain_db)
{
    float A = powf(10.0f, gain_db / 40.0f);
    float w0 = 6.2831853f * f0 / 48000.0f;
    float sn = sinf(w0), cs = cosf(w0);
    float alpha = sn / (2.0f * q);
    float a0 = 1.0f + alpha / A;
    c[0] = (1.0f + alpha * A) / a0;
    c[1] = -2.0f * cs / a0;
    c[2] = (1.0f - alpha * A) / a0;
    c[3] = -2.0f * cs / a0;
    c[4] = (1.0f - alpha / A) / a0;
}

/* TRLC-LINKS: REQ-TC-071 */
void eq_block(const float *in, float *o, int blk)
{
    for (int k = 0; k < NSEC; k++)
        peaking(cf[k], 60.0f * (float)(k + 1) * (1.0f + 0.1f * (float)blk), 0.7f + 0.3f * (float)k,
                -6.0f + 1.5f * (float)k + 0.25f * (float)blk);
    for (int i = 0; i < B; i++) {
        float x = in[i];
        for (int k = 0; k < NSEC; k++) {
            float y = cf[k][0] * x + z[k][0];
            z[k][0] = cf[k][1] * x - cf[k][3] * y + z[k][1];
            z[k][1] = cf[k][2] * x - cf[k][4] * y;
            x = y;
        }
        o[i] = x;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int k = 0; k < NSEC; k++) { z[k][0] = 0.0f; z[k][1] = 0.0f; }
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++)
        eq_block(inbuf + b * B, out + b * B, b);
    /* the last coefficients too, so every set-up result is checked */
    for (int k = 0; k < NSEC; k++)
        for (int j = 0; j < 5; j++)
            out[B * NBLK + 5 * k + j] = cf[k][j];
}
