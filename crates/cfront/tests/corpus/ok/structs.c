#include <stddef.h>
struct list { struct list *next; int value; };
typedef struct list list_t;
union variant { int i; float f; void *p; struct { unsigned tag : 4; unsigned payload : 28; } bits; };

struct point { int x, y; };
struct rect { struct point tl, br; };

static struct rect r0 = { { 0, 0 }, { 10, 20 } };
static struct rect r1 = { .br = { .y = 5 }, .tl.x = 1 };
static struct point pts[] = { [2] = { 3, 4 }, { 5, 6 } };
_Static_assert(sizeof(pts) / sizeof(pts[0]) == 4, "pts");
_Static_assert(offsetof(struct rect, br.y) == 3, "offsetof");

int area(const struct rect *r) { return (r->br.x - r->tl.x) * (r->br.y - r->tl.y); }

int sum(list_t *l)
{
    int s = 0;
    while (l) { s += l->value; l = l->next; }
    return s;
}

struct rect copy(struct rect r) { struct rect t = r; t.tl = r.br; return t; }

int bits(union variant v) { v.bits.tag = 3; return v.bits.tag + v.bits.payload; }

struct anon { int kind; union { int ival; float fval; }; };
int get(struct anon *a) { return a->kind ? a->ival : (int)a->fval; }

int main(void)
{
    list_t n2 = { 0, 2 }, n1 = { &n2, 1 };
    struct anon a = { .kind = 1, .ival = 7 };
    return sum(&n1) + area(&r0) + area(&r1) + get(&a) + copy(r0).tl.x;
}
