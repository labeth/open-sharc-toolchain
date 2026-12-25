/* A ring buffer (B registers) in the program and in the handler. */
float c1[16], d1[16], c2[16], d2[16];
volatile float sink;
__attribute__((noinline)) float filter(const float *restrict c, const float *restrict d, int at)
{
    float s = 0;
    for (int i = 0; i < 16; i++) {
        s += c[i] * d[at];
        at = (at + 1) & 15;
    }
    return s;
}
void tick(void) { ticks++, sink = filter(c2, d2, 5); }
int main(void)
{
    for (int i = 0; i < 16; i++)
        c1[i] = i, d1[i] = i * i, c2[i] = 1, d2[i] = 1000 + i;
    float right = filter(c1, d1, 3);
    START();
    for (int i = 0; i < 1000; i++)
        result += filter(c1, d1, 3) != right;
    return 0;
}
