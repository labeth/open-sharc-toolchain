/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: waveshaper with 2x oversampling and a tanh curve: polyphase interpolation
 * FIR (8 taps per phase), y = tanhf_fast(x) at the high rate, decimation FIR (16 taps) once per
 * output. The curve is tanhf_fast (<sharc_math.h>, absolute error below 2^-21).
 * Source: the project's own C (shaper_os2.c with the soft clipper replaced by tanh).
 * Size: 32-sample blocks x 8. */
#include <sharc_math.h>
#define OS 2
#define B 32
#define NBLK 8
#define PT 8
#define NT (PT * OS)
static float hu[NT], hd[NT];
static float xh[2 * PT];
static int xp;
static float yh[2 * NT];
static int yp;
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
void ws_process(const float *in, float *o, float drive, int n)
{
    for (int i = 0; i < n; i++) {
        xp = xp == 0 ? PT - 1 : xp - 1;
        xh[xp] = in[i] * drive;
        xh[xp + PT] = in[i] * drive;
        const float *x = xh + xp;
        for (int p = 0; p < OS; p++) {
            float acc = 0.0f;
            for (int k = 0; k < PT; k++) acc += hu[p + OS * k] * x[k];
            float y = tanhf_fast(acc);
            yp = yp == 0 ? NT - 1 : yp - 1;
            yh[yp] = y;
            yh[yp + NT] = y;
        }
        const float *y = yh + yp;
        float acc = 0.0f;
        for (int k = 0; k < NT; k++) acc += hd[k] * y[k];
        o[i] = acc;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int k = 0; k < NT; k++) { hu[k] = rnd() * 0.1f + 0.1f; hd[k] = rnd() * 0.05f + 1.0f / NT; }
    for (int k = 0; k < 2 * PT; k++) xh[k] = 0;
    for (int k = 0; k < 2 * NT; k++) yh[k] = 0;
    xp = 0; yp = 0;
    for (int i = 0; i < B * NBLK; i++) inbuf[i] = rnd();
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++) ws_process(inbuf + b * B, out + b * B, 2.5f, B);
}
