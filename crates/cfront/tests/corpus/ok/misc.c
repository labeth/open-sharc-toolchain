#include <iso646.h>
#include <stdbool.h>
#include <stdalign.h>
#define CAT(a, b) a ## b
#define STR(x) #x
#define XSTR(x) STR(x)
#define MAX(a, b) ((a) > (b) ? (a) : (b))
int CAT(foo, bar) = MAX(1, 2);
const char *s = XSTR(__LINE__);
const char *file = __FILE__;
bool b = true and not false;
alignas(2) int aa;
int g(void) { return _Generic(aa, int: 1, default: 0) + (int)alignof(int); }
int lit(void) { return 0x7fffffff + 017 + 0b101 + 10u + 10l + 10ul + 10ll + 10ull; }
int wc = L'x';
unsigned u16 = u'x';
int *nullp = 0;
void *vp = (void *)0;
int string_index(void) { return "abc"[1] + *"xyz"; }
int ptrcmp(int *a, int *b) { return a < b || a == 0 || 0 != b || a == (void *)0; }
float conv(int i, unsigned u, long long ll) { return i + u + ll + 0.5f; }
