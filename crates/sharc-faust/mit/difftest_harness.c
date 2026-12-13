/* SPDX-License-Identifier: MIT */

/* ---- faust difftest harness (MIT, this repository; scripts/faust/difftest.py) ---- */
#define DT_B 32
#define DT_L @frames@
#define DT_NSIG 4
#define DT_NSET @nset@
#define DT_NIN @nin@
#define DT_NOUT @nout@
#define DT_MAXZ 128
#define DT_P 436
static @name@ dt_dsp __attribute__((section(".ext2")));
float out[DT_NSET * DT_NSIG * DT_L * DT_NOUT] __attribute__((section(".ext2")));
static float dt_ibuf[DT_NIN > 0 ? DT_NIN : 1][DT_B];
static float dt_obuf[DT_NOUT][DT_B];
static float dt_pl[DT_NIN > 0 ? DT_NIN : 1][DT_P];
struct dt_zone { float *z; float init, lo, hi; int button; };
static struct dt_zone dt_zones[DT_MAXZ];
static int dt_nz;
static unsigned dt_rng;
static float dt_u(void)
{
    dt_rng = dt_rng * 1664525u + 1013904223u;
    return (float)(int)(dt_rng >> 8) * (1.0f / 16777216.0f);
}
static void dt_add(float *z, float init, float lo, float hi, int button)
{
    if (dt_nz < DT_MAXZ) {
        dt_zones[dt_nz].z = z;
        dt_zones[dt_nz].init = init;
        dt_zones[dt_nz].lo = lo;
        dt_zones[dt_nz].hi = hi;
        dt_zones[dt_nz].button = button;
        dt_nz++;
    }
}
static void dt_box(void *ui, const char *l) { (void)ui; (void)l; }
static void dt_close(void *ui) { (void)ui; }
static void dt_button(void *ui, const char *l, float *z) { (void)ui; (void)l; dt_add(z, 0.0f, 0.0f, 1.0f, 1); }
static void dt_slider(void *ui, const char *l, float *z, float init, float lo, float hi, float st)
{
    (void)ui; (void)l; (void)st;
    dt_add(z, init, lo, hi, 0);
}
static void dt_bar(void *ui, const char *l, float *z, float lo, float hi)
{
    (void)ui; (void)l; (void)z; (void)lo; (void)hi;
}
static void dt_decl(void *ui, float *z, const char *k, const char *v) { (void)ui; (void)z; (void)k; (void)v; }

/* Setting 0: the defaults; setting s > 0: every slider uniform in its range. */
static void dt_params(int s)
{
    for (int k = 0; k < dt_nz; k++) {
        if (dt_zones[k].button)
            continue;
        float v = dt_zones[k].init;
        if (s > 0)
            v = dt_zones[k].lo + dt_u() * (dt_zones[k].hi - dt_zones[k].lo);
        *dt_zones[k].z = v;
    }
}
static void dt_buttons(float v)
{
    for (int k = 0; k < dt_nz; k++)
        if (dt_zones[k].button)
            *dt_zones[k].z = v;
}

/* Sine of pi * p for p in [-1, 1): a parabola, + - * and fabsf only. */
static float dt_sin(float p) { return 4.0f * p * (1.0f - fabsf(p)); }

static float dt_ph[DT_NIN > 0 ? DT_NIN : 1], dt_inc;
static void dt_start(int g)
{
    dt_inc = 2.0f * 20.0f / @rate@.0f;
    for (int c = 0; c < DT_NIN; c++) {
        dt_ph[c] = 0.0f;
        for (int k = 0; k < DT_P; k++)
            dt_pl[c][k] = g == 3 ? dt_u() - 0.5f : 0.0f;
    }
}
/* Frame i of signal g on input channel c. */
static float dt_sig(int g, int c, int i)
{
    float a = 1.0f - 0.125f * (float)c;
    if (g == 0)
        return i == c ? 1.0f : 0.0f;
    if (g == 1) {
        float p = dt_ph[c] + dt_inc;
        if (p >= 1.0f)
            p = p - 2.0f;
        dt_ph[c] = p;
        return 0.5f * a * dt_sin(p);
    }
    if (g == 2)
        return a * (dt_u() - 0.5f);
    int k = i % DT_P;
    int k1 = k + 1 == DT_P ? 0 : k + 1;
    float y = dt_pl[c][k];
    dt_pl[c][k] = 0.498f * (y + dt_pl[c][k1]);
    return a * y;
}

static UIGlue dt_ui = {0, dt_box, dt_box, dt_box, dt_close, dt_button, dt_button, dt_slider,
                       dt_slider, dt_slider, dt_bar, dt_bar, dt_decl};

void bench_init(void)
{
    dt_rng = 12345u;
    init@name@(&dt_dsp, @rate@);
    buildUserInterface@name@(&dt_dsp, &dt_ui);
}

static void dt_block(int base, int g, int i0)
{
    float *ins[DT_NIN > 0 ? DT_NIN : 1];
    float *outs[DT_NOUT];
    for (int c = 0; c < DT_NIN; c++) {
        ins[c] = dt_ibuf[c];
        for (int i = 0; i < DT_B; i++)
            dt_ibuf[c][i] = dt_sig(g, c, i0 + i);
    }
    for (int c = 0; c < DT_NOUT; c++)
        outs[c] = dt_obuf[c];
    dt_buttons(i0 < DT_L / 2 ? 1.0f : 0.0f);
    compute@name@(&dt_dsp, DT_B, ins, outs);
    for (int i = 0; i < DT_B; i++)
        for (int c = 0; c < DT_NOUT; c++)
            out[(base + i0 + i) * DT_NOUT + c] = dt_obuf[c][i];
}

void bench_run(void)
{
    for (int s = 0; s < DT_NSET; s++)
        for (int g = 0; g < DT_NSIG; g++) {
            dt_params(s);
            instanceClear@name@(&dt_dsp);
            dt_start(g);
            for (int i0 = 0; i0 < DT_L; i0 += DT_B) {
                dt_inc = dt_inc * @ratio@f;
                dt_block((s * DT_NSIG + g) * DT_L, g, i0);
            }
        }
}
