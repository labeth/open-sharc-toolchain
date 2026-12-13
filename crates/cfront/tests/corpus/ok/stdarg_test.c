#include <stdarg.h>
#include <stddef.h>
int vsum(int n, ...)
{
    va_list ap, aq;
    va_start(ap, n);
    va_copy(aq, ap);
    int s = 0;
    for (int i = 0; i < n; i++)
        s += va_arg(ap, int);
    double d = va_arg(aq, double);
    va_end(aq);
    va_end(ap);
    return s + (int)d;
}
int call(void) { return vsum(3, 1, 2, 3) + vsum(1, 2.5f); }
