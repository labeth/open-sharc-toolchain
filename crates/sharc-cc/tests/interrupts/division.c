/* An inline division works with all 40 bits of its registers. */
volatile float p = 1.1f, q = 0.7f;
void tick(void) { ticks++; }
__attribute__((noinline)) float divide(float x, float y) { return x / y; }
int main(void)
{
    START();
    for (int i = 1; i < 4000; i++) {
        float x = p + i, y = q + i * 3;
        OFF();
        float right = divide(x, y);
        ON();
        result += divide(x, y) != right;
    }
    return 0;
}
