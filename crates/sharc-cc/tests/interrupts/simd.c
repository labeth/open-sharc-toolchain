/* SIMD code (S0 to S15) in the program and in the handler. */
float u[64], v[64], s1[64], s2[64];
volatile float sink;
__attribute__((noinline)) float dot(const float *restrict a, const float *restrict b, int n)
{
    float s = 0;
    for (int i = 0; i < n; i++)
        s += a[i] * b[i];
    return s;
}
void tick(void) { ticks++, sink = dot(s1, s2, 64); }
int main(void)
{
    for (int i = 0; i < 64; i++)
        u[i] = i, v[i] = 64 - i, s1[i] = 3 * i, s2[i] = i & 7;
    float right = dot(u, v, 64);
    START();
    for (int i = 0; i < 300; i++)
        result += dot(u, v, 64) != right;
    return 0;
}
