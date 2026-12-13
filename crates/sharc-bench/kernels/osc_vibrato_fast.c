/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: sine oscillators with per-sample vibrato: an LFO in turns, the pitch
 * factor 2^(depth sin(2 pi lfo)) per sample, a phase accumulator wrapped to [0, 1), the
 * output sin(2 pi phase). Functions: exp2f_fast and sin2pif_fast (<sharc_math.h>, about 2^-22; phase in turns).
 * Source: the project's own C.
 * Size: 2 voices, 32-sample blocks x 8. */
#include <sharc_math.h>
#define B 32
#define NBLK 8
#define NV 2
typedef struct { float ph, inc, lph, linc, depth, amp; } voice;
static voice vo_[NV];
float out[B * NBLK];

/* TRLC-LINKS: REQ-TC-071 */
void osc_process(float *o, int n)
{
    for (int i = 0; i < n; i++) {
        float y = 0.0f;
        for (int v = 0; v < NV; v++) {
            voice *vo = &vo_[v];
            float f = exp2f_fast(vo->depth * sin2pif_fast(vo->lph));
            y += vo->amp * sin2pif_fast(vo->ph);
            vo->ph += vo->inc * f;
            if (vo->ph >= 1.0f)
                vo->ph -= 1.0f;
            vo->lph += vo->linc;
            if (vo->lph >= 1.0f)
                vo->lph -= 1.0f;
        }
        o[i] = y;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int v = 0; v < NV; v++) {
        vo_[v].ph = 0.0f;
        vo_[v].inc = (220.0f + 110.0f * (float)v) / 48000.0f;
        vo_[v].lph = 0.125f * (float)v;
        vo_[v].linc = 5.5f / 48000.0f * 64.0f; /* a fast LFO, so 256 samples cover it */
        vo_[v].depth = 0.02f;                  /* about a quarter tone */
        vo_[v].amp = 0.5f;
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++)
        osc_process(out + b * B, B);
}
