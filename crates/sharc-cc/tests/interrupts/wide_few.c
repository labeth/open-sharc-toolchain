/* 40-bit arithmetic, and a handler that needs two registers. */
volatile float p = 1.1f, q = 0.7f;
void tick(void) { ticks++; }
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
