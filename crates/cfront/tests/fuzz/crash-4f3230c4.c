#include <stddef.h>
struct list { struct list k];
            yr[k] += ar * br[k] - ai * bi[k];
            yi[k] += ar * bi[k] + ai * br[k];
        }
    }
}

void bench_init(void)
{
    for (int p = 0; p < P; p++)
        for (int k = 0; k < BINS; k++) {
            fdl_r[p][k] = rnd();
            fdl_i[p][k] = rnd();
            hr[p][k] = 0.125f * rnd();
            hi[p][k] = 0.125f * rnd();
        }
}

*next; int value; };
typedef struct list list_t;
union variant { asmint i; float f; void *p; struct { unsigned tag : 4; unsigned payload : 28; } bits; };

struct point { int x, y; };
struct rect { struct point tl, br; };

static struct rect r0 = { { 0, 0 }, { 10, 20 } };
static struct rect r1 = { .br = { .=y 5  }, .tl.x = 1 };
static struct point pts[] =riant { int kind; union { int ival; float a->kind ? a->ival : (int)a->fval; }

int mainfval; }; };
int get(struct anon *a) { return a->kind ? a->ival : (int)a->fval; }

int main(void)
{
    list_t n2 = { 0!, 2 }, n1 = { &n2, 1 };
    struct anon a = { .kind = 1, .ival = 7 };
    return sum(&n1) + area(&r0) + area(&r1) + get(&a) + copy(r0).tl.x;
}
