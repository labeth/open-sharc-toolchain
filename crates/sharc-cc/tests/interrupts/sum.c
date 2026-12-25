/* A sum of products above 1 lives in all 80 bits of MRF. */
_Fract a[64], b[64];
void tick(void) { ticks++; }
__attribute__((noinline)) _Fract sum(const _Fract *x, const _Fract *y, int n)
{
    _Accum s = 0;
    for (int i = 0; i < n; i++)
        s = __builtin_mac(s, x[i], y[i]);
    return __builtin_acc_sat_fract(s);
}
int main(void)
{
    for (int i = 0; i < 64; i++)
        a[i] = 0.75r, b[i] = 0.5r;
    _Fract right = sum(a, b, 64);
    START();
    for (int i = 0; i < 1000; i++)
        result += sum(a, b, 64) != right;
    return 0;
}
