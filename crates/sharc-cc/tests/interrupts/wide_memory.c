/* 40-bit values go to memory and back through PX, in the program and in the handler. */
__f40 u[16], v[16], x[16], y[16];
__attribute__((noinline)) void copy(__f40 *restrict a, const __f40 *restrict b, int n)
{
    for (int i = 0; i < n; i++)
        a[i] = b[i] + (__f40)1.0f;
}
void tick(void) { ticks++, copy(x, y, 8); }
int main(void)
{
    for (int i = 0; i < 16; i++)
        v[i] = i, y[i] = 100 + i;
    START();
    for (int i = 0; i < 300; i++) {
        copy(u, v, 16);
        for (int k = 0; k < 16; k++)
            result += (int)u[k] != k + 1;
    }
    return 0;
}
