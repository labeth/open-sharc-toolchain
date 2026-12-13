#include <stdfix.h>

fract gain = 0.5r;
sat fract limit = FRACT_MAX;
long fract lf = -0.25lr;
unsigned fract uf = 0.75ur;
accum macc;

fract mul(fract a, fract b) { return a * b; }
fract scale(fract a, int n) { return a * n; }
float tofloat(fract a) { return a + 0.0f; }
accum mac(const fract *x, const fract *y, int n)
{
    accum acc = 0;
    for (int i = 0; i < n; i++)
        acc += x[i] * y[i];
    return acc;
}
int cmp(fract a) { return a < 0.25r && a > -0.5r && a != 0; }
fract neg(fract a) { return -a; }
fract shift(fract a) { return a >> 2; }
_Static_assert(sizeof(fract) == 1 && sizeof(accum) == 3, "sizes");
accum mac2(accum a, fract x, fract y) { return __builtin_msub(__builtin_mac(a, x, y), x, 0.5r); }
fract sat2(accum a, fract x) { return __builtin_mul_fract_rnd(__builtin_acc_sat_fract(a), x); }
