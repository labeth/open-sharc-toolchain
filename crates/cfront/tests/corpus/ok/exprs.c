#include <limits.h>
#include <stdint.h>
int a[10], *p = a + 3, *q = &a[9];
long diff = &a[9] - &a[3];
unsigned u = UINT_MAX;
int64_t big = INT64_MAX;
uint64_t ubig = 0xffffffffffffffffULL;
int neg = -2147483647 - 1;
double d = 1.0 / 3;
float f = (float)1e10;
int conds = (1 ? 2 : 3) + (0 ? 4 : 5);
char c = 'A' + 1;
const char *msg = "hello" " " "world";
int arr2[2][3] = { { 1, 2, 3 }, { 4, 5, 6 } };
int (*pa)[3] = arr2;
_Static_assert(sizeof(int[sizeof(long long)]) == 2, "ll");
_Static_assert((-1 >> 1) == -1, "arith shift");
_Static_assert((1u << 31) == 0x80000000u, "shift");
_Static_assert(UINT32_MAX + 1 == 0, "wrap");
_Static_assert(-1 < 0u == 0, "usual conversions");
_Static_assert(-1LL < 0u, "ll vs unsigned");
_Static_assert(sizeof(1 ? (char)1 : 2LL) == 2, "cond type");
_Static_assert(!0 && !!5 == 1, "logical");

int f1(int x, int y)
{
    int r = 0;
    r += x * y / 3 % 7;
    r -= x << 2 | y >> 1 ^ ~x & y;
    r = x > y ? x : y;
    r = (x, y);
    r *= r++ + ++r - r-- - --r;
    r = r && x || !y;
    r <<= 1; r >>= 1; r &= 3; r |= 4; r ^= 5; r %= 6; r /= 2;
    int *pp = &r;
    *pp = pp[0] + 0[pp];
    pp += 1; pp -= 1; pp++; pp--;
    unsigned char uc = 200;
    r = uc + 1;
    return r + (int)sizeof r + (int)sizeof(int[4]);
}

int fptr(int (*cb)(int, int)) { return cb(1, 2) + (*cb)(3, 4); }
int use(void) { return fptr(f1) + fptr(&f1); }
