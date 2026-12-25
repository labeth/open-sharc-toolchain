/* 40-bit arithmetic, and a handler that saves R3, R5 and more itself, with 32-bit stores. */
volatile float p = 1.1f, q = 0.7f;
int w[10];
void tick(void)
{
    int a = w[0], b = w[1], c = w[2], d = w[3], e = w[4];
    int f = w[5], g = w[6], h = w[7], i = w[8], j = w[9];
    ticks++;
    w[0] = b ^ c, w[1] = c + d, w[2] = d ^ e, w[3] = e + f, w[4] = f ^ g;
    w[5] = g + h, w[6] = h ^ i, w[7] = i + j, w[8] = j ^ a, w[9] = a + b;
}
__attribute__((noinline)) float wide(float x, float y)
{
    __f40 a = x, b = y;
    for (int i = 0; i < 40; i++) {
        a = a * (__f40)0.75f + b;
        b = b * (__f40)0.5f + a * (__f40)0.3f;
    }
    return (float)((a - (__f40)(float)a) * (__f40)16777216.0f);
}
int main(void)
{
    float right = wide(p, q);
    START();
    for (int i = 0; i < 300; i++)
        result += wide(p, q) != right;
    return 0;
}
