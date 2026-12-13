int classify(int x)
{
    switch (x) {
    case 0:
        return 0;
    case 1: case 2:
        x++;
        /* fall through */
    case 'z':
        break;
    default:
        x = -x;
    }
    {
        int i = 0;
loop:
        if (i < 10) { i++; goto loop; }
        x += i;
    }
    do x--; while (x > 100);
    while (1) { if (x) break; else continue; }
    for (;;) break;
    for (int i = 0, j = 10; i < j; i++, j--) ;
    switch (x) { }
    return x;
}

void asm_test(void)
{
    asm("nop;");
    __asm__ volatile("r0 = r1;" : : : "r0");
    int out;
    __asm__("%0 = 1;" : "=d"(out) : "d"(out));
}
