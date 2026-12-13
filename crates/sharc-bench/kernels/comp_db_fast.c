/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Benchmark kernel: feed-forward compressor with the gain computed in dB per sample: peak
 * envelope (one-pole attack and release), level in dB, threshold and ratio, gain back to
 * linear. dB conversions by gain_to_dbf and db_to_gainf (<sharc_math.h>, relative error about 1e-6).
 * Source: the project's own C (the textbook feed-forward design: D. Giannoulis, M. Massberg
 * and J. D. Reiss, "Digital dynamic range compressor design - a tutorial and analysis",
 * JAES 60(6) 2012, log-domain gain computer).
 * Size: 32-sample blocks x 8. */
#include <sharc_math.h>
#define B 32
#define NBLK 8
static float env;
static float inbuf[B * NBLK];
float out[B * NBLK];
static unsigned rng = 12345u;
/* TRLC-LINKS: REQ-TC-071 */
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (float)(int)(rng >> 9) * (1.0f / 4194304.0f) - 1.0f; }

/* TRLC-LINKS: REQ-TC-071 */
void comp_process(const float *in, float *o, int n, float thresh, float slope, float att, float rel)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        float a = __builtin_fabsf(x);
        float c = a > env ? att : rel;
        env = a + c * (env - a);
        float level = gain_to_dbf(env + 1e-9f);
        float over = level - thresh;
        float gr = over > 0.0f ? -over * slope : 0.0f;
        o[i] = x * db_to_gainf(gr);
    }
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    env = 0.0f;
    /* A burst envelope: loud and quiet blocks. */
    for (int i = 0; i < B * NBLK; i++)
        inbuf[i] = rnd() * ((i / B) % 2 == 0 ? 0.9f : 0.05f);
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int b = 0; b < NBLK; b++)
        comp_process(inbuf + b * B, out + b * B, B, -18.0f, 0.75f, 0.5f, 0.995f);
}
