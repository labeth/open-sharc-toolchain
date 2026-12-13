/* ENGMODEL-OWNER-UNIT: FU-TC-BENCH */
/* Double-precision kernel (build with -fdouble64): a cascade of low-frequency biquads and a DC
 * blocker with coefficients and state in double, float samples in and out. The precision case
 * of design study research/compiler-ideas/sharcplus (C): low cut-off frequencies at 48 kHz,
 * where float coefficients near a1 = -2, a2 = 1 lose the response. On SHARC+ the 64-bit
 * operations are hardware (sharc-cc dp.rs); on the 2146x they are soft-double calls.
 * Coefficients: RBJ low-pass, Q 0.7071, 20/40/80/160 Hz at 48 kHz (host double).
 * Size: 32-sample block, 4 sections. */
#define N 32
#define NS 4

typedef struct {
    double b0, b1, b2, a1, a2;
    double z1, z2;
} bqd;

static const double coef[NS][5] = {
    { 1.7103058908716714e-06, 3.4206117817433428e-06, 1.7103058908716714e-06, -1.9962976017691223, 0.9963044429926857 },
    { 6.828594198269291e-06, 1.3657188396538582e-05, 6.828594198269291e-06, -1.992595228750302, 0.992622543127095 },
    { 2.7213807988313326e-05, 5.442761597662665e-05, 2.7213807988313326e-05, -1.9851906578962613, 0.9852995131282146 },
    { 0.00010805808154678029, 0.00021611616309356058, 0.00010805808154678029, -1.9703828983741987, 0.9708151307003857 },
};

float buf[N];
float out[N + 2 * NS + 1];
bqd sec[NS];
double dc_x1, dc_y1;
unsigned seed = 4242u;

/* TRLC-LINKS: REQ-TC-071 */
float rnd(void)
{
    seed = seed * 1664525u + 1013904223u;
    return (float)((int)(seed >> 21) - 1024) * (1.0f / 1024.0f);
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_init(void)
{
    for (int i = 0; i < N; i++)
        buf[i] = rnd();
    for (int k = 0; k < NS; k++) {
        sec[k].b0 = coef[k][0];
        sec[k].b1 = coef[k][1];
        sec[k].b2 = coef[k][2];
        sec[k].a1 = coef[k][3];
        sec[k].a2 = coef[k][4];
        sec[k].z1 = 1e-3 * (double)rnd();
        sec[k].z2 = 1e-3 * (double)rnd();
    }
    dc_x1 = 0.0;
    dc_y1 = 0.25;
}

/* Transposed direct form II, state in double. */
/* TRLC-LINKS: REQ-TC-071 */
void bq_double(bqd *f, float *x, int n)
{
    double b0 = f->b0, b1 = f->b1, b2 = f->b2, a1 = f->a1, a2 = f->a2;
    double z1 = f->z1, z2 = f->z2;
    for (int i = 0; i < n; i++) {
        double in = x[i];
        double y = b0 * in + z1;
        z1 = b1 * in - a1 * y + z2;
        z2 = b2 * in - a2 * y;
        x[i] = (float)y;
    }
    f->z1 = z1;
    f->z2 = z2;
}

/* y = x - x1 + R y1 */
/* TRLC-LINKS: REQ-TC-071 */
void dc_block(const float *x, float *y, int n)
{
    double x1 = dc_x1, y1 = dc_y1;
    for (int i = 0; i < n; i++) {
        double v = x[i];
        double r = v - x1 + 0.9995 * y1;
        x1 = v;
        y1 = r;
        y[i] = (float)r;
    }
    dc_x1 = x1;
    dc_y1 = y1;
}

/* TRLC-LINKS: REQ-TC-071 */
void bench_run(void)
{
    for (int k = 0; k < NS; k++)
        bq_double(&sec[k], buf, N);
    dc_block(buf, out, N);
    for (int k = 0; k < NS; k++) {
        out[N + 2 * k] = (float)(sec[k].z1 * 1e3);
        out[N + 2 * k + 1] = (float)(sec[k].z2 * 1e3);
    }
    out[N + 2 * NS] = (float)dc_y1;
}
