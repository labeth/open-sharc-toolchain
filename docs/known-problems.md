# Known problems

Correct programs for the twenty known faults, from which the releases so far (v0.1.0, v0.2.0, v0.3.0, v0.3.1, v0.3.2)
make wrong code. The README says what triggers each fault. To run one:
`sharc-cc -O2 program.c -o program.elf`, then let it run in the simulator's debugger to the end of
`main` and print `result` ("Run it on the simulator" in the README).

What a program says of `-O2` and `-Os` is what all five releases gave, for the ADSP-2146x where no
processor is named. Programs 1 to 10 were not run with these releases for the ADSP-2156x, programs
11 to 20 were.

## 1. A program that stops for ever

`result` is 8. With `-O2`: the program never gets that far. With `-Os`: right.

```c
struct meter {
    unsigned n, period, count, ids[24];
    float peak[24], square[24];
} s;
float in[64][32];
int reports;

void report(void) { reports++; }

static float magnitude(float x) { return x < 0.0f ? -x : x; }
static float larger(float a, float b) { return a < b ? b : a; }

static void measure(unsigned i)
{
    const float *x = in[s.ids[i]];
    float peak = s.peak[i], square = s.square[i];
    for (unsigned k = 0; k < 32; k++) {
        peak = larger(peak, magnitude(x[k]));
        square += x[k] * x[k];
    }
    s.peak[i] = peak;
    s.square[i] = square;
}

__attribute__((noinline)) void meters(void)
{
    if (s.n == 0 || s.period == 0)
        return;
    for (unsigned i = 0; i < s.n; i++)
        measure(i);
    if (++s.count >= s.period)
        report();
}

int result;

int main(void)
{
    s.n = 3;
    s.period = 1;
    s.ids[1] = 1;
    s.ids[2] = 2;
    meters();
    result = 7 + reports;
    return 0;
}
```

## 2. A loop that does not run

`result` is 2. With `-O2`: 0. With `-Os`: wrong too.

```c
volatile int seen, first = 1, last = 0x7fffffff;

int rounds(int i, int n)
{
    int count = 0;
    for (; i <= n; i++) {
        if (count == 2)
            break;
        count++;
        seen = i;
    }
    return count;
}

int result;

int main(void)
{
    result = rounds(first, last);
    return 0;
}
```

## 3. An index from the round before

`result` is 2. With `-O2`: 0. With `-Os`: wrong too.

```c
int in[2] = { 100, 5 };
struct { int word[256]; } d;
volatile int two = 2;

int f(int n)
{
    int last = 0, sum = 0;
    for (int i = 0; i < n; i++) {
        int now = in[i] & 255;
        int k = now < 10 ? last : 0;
        d.word[k] = i + 1;
        sum += d.word[100];
        last = now;
    }
    return sum;
}

int result;

int main(void)
{
    result = f(two);
    return 0;
}
```

## 4. A variable that changes in memory

`result` is 100. With `-O2`: 25. With `-Os`: wrong too.

```c
float st[19] = { 1.0f }, out[8];
volatile int two = 2;

/* Only reads st. */
__attribute__((noinline)) float f(int n)
{
    float p = st[0], a1 = st[1], a2 = st[2], a3 = st[3], a4 = st[4], a5 = st[5], a6 = st[6];
    float a7 = st[7], a8 = st[8], a9 = st[9], b1 = st[10], b2 = st[11], b3 = st[12], b4 = st[13];
    float b5 = st[14], b6 = st[15], b7 = st[16], b8 = st[17], b9 = st[18];
    for (int i = 0; i < n; i++) {
        float x = p * 0.5f + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9
                + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9;
        if (x > 0.1f)
            out[i] = x - p;
        p = x;
    }
    return p;
}

int result;

int main(void)
{
    f(two);
    result = (int)(st[0] * 100.0f);
    return 0;
}
```

## 5. An unsigned counter past the middle

`result` is 0. With `-O2`: 256. With `-Os`: right.

```c
float st[64];
volatile int two = 2;

__attribute__((noinline)) void f(float *st, int n)
{
    for (int i = 0; i < n; i++) {
        float s = st[i + 8];
        const float *q = st + i;
        for (unsigned j = 0x7ffffff6u; j < 0x8000000au; j++) {
            s = s * 0.5f + *q;
            q++;
        }
        st[i + 8] = s;
    }
}

int result;

int main(void)
{
    st[8] = 1.0f;
    f(st, two);
    result = (int)(st[9] * 1048576.0f);
    return 0;
}
```

## 6. Two pointers to one word

`result` is 3. With `-O2`: 0. With `-Os`: wrong too.

```c
int w;
volatile int one = 1, none = 0;

__attribute__((noinline)) int f(int *a, int *b, int n, int m)
{
    int s = 0;
    for (int k = 0; k < n; k++) {
        if (k & m)
            *a = k + 5;
        else
            *a = s + 3;
        s += *b;
        *b = *a;
    }
    return s;
}

int result;

int main(void)
{
    result = f(&w, &w, one, none);
    return 0;
}
```

## 7. A store in the test of a loop

`result` is 1. With `-O2`: 6. With `-Os`: right.

```c
int m[8];
volatile int zero = 0, one = 1;

__attribute__((noinline)) void f(int n, int *p, int *w)
{
    for (int k = 0; *p = k, p++, k < n; k++)
        *w += 1;
}

int result;

int main(void)
{
    m[1] = 5;
    f(one, &m[zero], &m[one]);
    result = m[1];
    return 0;
}
```

## 8. A bound that the loop overwrites

`result` is 8. With `-O2`: 0. With `-Os`: right.

```c
int m[8];
volatile int zero = 0, two = 2;

__attribute__((noinline)) void f(int *n, int *out)
{
    for (int k = 0; out[k] = 4, k < *n; k++)
        ;
}

int result;

int main(void)
{
    m[2] = 2;
    f(&m[two], &m[zero]);
    result = m[3] + m[4];
    return 0;
}
```

## 9. A bound that an inner loop overwrites

`result` is 0. With `-O2`: 4. With `-Os`: right.

```c
int m[8];
volatile int zero = 0, two = 2;

__attribute__((noinline)) void f(int *n, int *out, int width)
{
    for (int k = 0; k < *n; k++) {
        int j;
        for (j = 0; j < width; j++)
            out[j] = k;
        out[j] = 1;
    }
}

int result;

int main(void)
{
    m[2] = 5;
    f(&m[two], &m[zero], two);
    result = m[0];
    return 0;
}
```

## 10. Structures that overlap

`result` is 8. With `-O2`: 2. With `-Os`: right.

```c
union pair { int i[4]; long long d[2]; } all[4];
volatile int zero = 0, one = 1, two = 2;

__attribute__((noinline)) long long f(union pair *p, union pair *w, int n)
{
    long long s = 0;
    for (int k = 0; k < n; k++) {
        s += p->d[1];
        p->i[0] = w->i[1];
        w->i[0] += 1;
        p++;
    }
    return s;
}

int result;

int main(void)
{
    all[1].i[1] = 7;
    f(all + zero, all + one, two);
    result = all[1].i[0];
    return 0;
}
```

## 11. A ring beside steps of 31

`result` is 1403696. With `-O2`: 3803720, on both processors. With `-Os`: right.

```c
int x[512];
int *volatile ring = &x[31], *volatile from = &x[0];
volatile int size = 31, rounds = 16, place = 0;

__attribute__((noinline)) int f(int *b, int n, int *q, int r, int p)
{
    int s = 0;
    for (int i = 0; i < r; i++) {
        int v = *q;
        s += v;
        b[p] = v + 7;
        q += 31;
        p = p + 1 >= n ? 0 : p + 1;
    }
    return s;
}

int result;

int main(void)
{
    for (int i = 0; i < 512; i++)
        x[i] = i;
    result = f(ring, size, from, rounds, place) + x[32] * 100000;
    return 0;
}
```

## 12. A store wider than its step

`result` is 56. With `-O2`: 0, on both processors, from v0.2.0 on; v0.1.0 is right. With `-Os`: right.

```c
int x[64], y[64];
__f40 d[16], e[16];
int *volatile a = x, *volatile b = x, *volatile c = y;
volatile int many = 8;

__attribute__((noinline)) void f(int *a, int *b, int *c, int n)
{
    for (int k = 0; k < n; k++) {
        e[k] = d[k];
        int v = b[k];
        v = v * 2 + 1;
        v = v * 2 + 1;
        v = v * 2 + 1;
        a[k] = v;
        c[k] = b[k];
    }
}

int result;

int main(void)
{
    f(a, b, c, many);
    for (int k = 0; k < 8; k++)
        result += y[k];
    return 0;
}
```

## 13. A count that ends before it starts

`result` is 12345678. With `-O2`: 0 on the ADSP-2146x, right on the ADSP-2156x. With `-Os`: right.

```c
#define START 2147483640

float in[8], out[8], c[16], z[16];
float *volatile in_ = in, *volatile out_ = out, *volatile c_ = c, *volatile z_ = z;
volatile int many = 8, last = -2147483647 - 1 + 4;

__attribute__((noinline)) void f(float *in, float *out, float *c, float *z, int n, int K)
{
    for (int i = 0; i < n; i++) {
        float x = in[i];
        for (int k = START; k < K; k++) {
            float y = x * c[k - START] + z[k - START];
            z[k - START] = x - y * 0.5f;
            x = y;
        }
        out[i] = x;
    }
}

int result;

int main(void)
{
    for (int i = 0; i < 8; i++)
        in[i] = i + 1;
    for (int i = 0; i < 16; i++)
        c[i] = 2;
    f(in_, out_, c_, z_, many, last);
    for (int i = 0; i < 8; i++)
        result = result * 10 + (int)out[i];
    return 0;
}
```

## 14. Sections that write before they read

`result` is 540. With `-O2`: 12 on the ADSP-2156x, right on the ADSP-2146x. With `-Os`: right.

```c
float x[4] = {1, 2, 3, 4}, y[4], s[2] = {10, 20}, a[2] = {2, 3};
float *volatile x_ = x, *volatile y_ = y, *volatile s_ = s, *volatile a_ = a;
volatile int many = 4, sections = 2;

__attribute__((noinline)) void f(float *x, float *y, float *s, float *a, int n, int ns)
{
    float *src = x;
    for (int k = 0; k < ns; k++) {
        float z = s[k];
        for (int i = 0; i < n; i++) {
            y[i] = z;
            z = src[i] * a[k];
        }
        s[k] = z;
        src = y;
    }
}

int result;

int main(void)
{
    f(x_, y_, s_, a_, many, sections);
    result = (int)y[3];
    return 0;
}
```

## 15. A state word read in the loop

`result` is 3. With `-O2`: 67 on the ADSP-2156x, right on the ADSP-2146x. With `-Os`: right.

```c
float y[40], s[2] = {1, 2};
float *volatile y_ = y, *volatile s_ = s;
volatile int many = 40, sections = 2;

__attribute__((noinline)) void f(float *y, float *s, int n, int ns)
{
    for (int k = 0; k < ns; k++) {
        float z = s[k];
        for (int i = 0; i < n; i++) {
            y[i] = y[i] + s[k];
            z = z + 1.0f;
        }
        s[k] = z;
    }
}

int result;

int main(void)
{
    f(y_, s_, many, sections);
    result = (int)y[39];
    return 0;
}
```

## 16. A word that an interrupt handler writes

`result` is 7. With `-O2` and with `-Os`: 0, on both processors. The loop never writes the word, but
the code writes back the value from before the loop.

`total` is neither volatile nor atomic. It counts as a fault all the same: the loop never writes the
word, and a compiler may not add a write that the program does not make (C11 5.1.2.4, note 13).

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

int total;
int *volatile where = &total;
volatile int many = 4000;

/* The timer's interrupt, which comes once while f runs. */
void tick(void)
{
    *(volatile int *)&total = 7;
    asm("BIT CLR MODE2 0x20;");
}

__attribute__((noinline)) void f(int *p, int n)
{
    for (int i = 0; i < n; i++)
        if (i * i == 7)
            *p += i;
}

int result;

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 1000; TCOUNT = 1000; BIT SET MODE2 0x20;");
    f(where, many);
    result = total;
    return 0;
}
```

## 17. A word that takes the place of the stack

`result` is 7. With `-O2` and with `-Os`: another number, on both processors.

`f` keeps more values than there are registers. The compiler puts some of them back into the words
of `state` they came from, in every round of the loop, although the program stores there only after the
loop. The words are `volatile` here, so not one store may be added. Without `volatile` on `w` the
same happens. With `SHARC_CC_NO_SPILL_HOME=1` in the environment of `sharc-cc`, `result` is 7.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

#define ALL(X) X(0) X(1) X(2) X(3) X(4) X(5) X(6) X(7) X(8) X(9) X(10) X(11) X(12) \
    X(13) X(14) X(15) X(16) X(17) X(18) X(19)
#define LOAD(k) unsigned x##k = s->w[k];
#define NEXT(k) x##k = x##k * 3 + k;
#define STORE(k) s->w[k] = x##k;

struct state {
    volatile unsigned w[20];
    volatile int stop;
} state;
struct state *volatile where = &state;

unsigned result;
int ticks;

/* The timer's interrupt: the first writes a word, the third reads it and ends f. */
void tick(void)
{
    volatile unsigned *word = &state.w[19];
    ticks++;
    if (ticks == 1)
        *word = 7;
    if (ticks == 3) {
        result = *word;
        state.stop = 1;
        asm("BIT CLR MODE2 0x20;");
    }
}

__attribute__((noinline)) void f(struct state *s)
{
    ALL(LOAD)
    while (!s->stop) {
        ALL(NEXT)
    }
    ALL(STORE)
}

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 1000; TCOUNT = 1000; BIT SET MODE2 0x20;");
    f(where);
    return 0;
}
```

## 18. Two `volatile` accesses in the wrong order

The order of `volatile` accesses is what the other side sees: an interrupt handler, the DMA, the
other processor, a register of the chip. The compiler may swap two of them when they go to
different addresses and no jump or call stands between them. An assembly statement between the two,
`asm("NOP;");`, kept the order in both programs, in all five releases, at `-O2` and `-Os`.

Two stores: `result` is 0. With `-O2` on the ADSP-2146x: 1, the mailbox is full before its word is
there. With `-Os` and on the ADSP-2156x: right.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

struct mailbox { volatile int kind, word, full; } box;
struct mailbox *volatile where = &box;
volatile int one = 1;
int result;

/* The timer's interrupt: a full mailbox must have its word. */
void tick(void)
{
    if (box.full && !box.word)
        result = 1;
}

__attribute__((noinline)) void put(struct mailbox *m, int a, int b)
{
    m->word = a * b + a * 7;
    m->full = 1;
}

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 211; TCOUNT = 211; BIT SET MODE2 0x20;");
    for (int k = 0; k < 2000; k++) {
        put(where, one, one);
        box.full = 0;
        box.word = 0;
    }
    asm("BIT CLR MODE2 0x20;");
    return 0;
}
```

A store and a load: `result` is 0. With `-O2` and with `-Os` on the ADSP-2156x: 1, the load comes
before the store. On the ADSP-2146x: right.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

struct talk { volatile int kind, asked, spare, late; } talk;
struct talk *volatile where = &talk;
volatile int one = 1;
int result;

/* The timer's interrupt: who comes before the question says so. */
void tick(void)
{
    if (!talk.asked)
        talk.late = 1;
}

/* A `late` that was set before the store of `asked` is seen by the load after it. */
__attribute__((noinline)) int ask(struct talk *t, int a)
{
    t->asked = a * 3;
    return t->late;
}

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 223; TCOUNT = 223; BIT SET MODE2 0x20;");
    for (int k = 0; k < 2000; k++) {
        int seen = ask(where, one);
        if (talk.late && !seen)
            result = 1;
        talk.late = 0;
        talk.asked = 0;
    }
    asm("BIT CLR MODE2 0x20;");
    return 0;
}
```

## 19. A copy of a `volatile` structure

`result` is 1. With `-O2` and with `-Os`: 0, on both processors. `m = box;` reads the words of `box`
like ordinary memory, so they are read once before the loop, and the loop waits for a message that
it can never see. Copying member by member, `m.full = box.full, m.word = box.word;`, gave 1 in all
five releases, at `-O2` and `-Os`, on both processors.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

struct message { int word, full; };
volatile struct message box;

/* The timer's interrupt, which comes once while f runs. */
void tick(void)
{
    box.word = 7;
    box.full = 1;
    asm("BIT CLR MODE2 0x20;");
}

/* Whether a message came; gives up after n rounds. */
__attribute__((noinline)) int f(int n)
{
    struct message m;
    do
        m = box;
    while (!m.full && n--);
    return m.full;
}

int result;
volatile int many = 4000;

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 1000; TCOUNT = 1000; BIT SET MODE2 0x20;");
    result = f(many);
    return 0;
}
```

## 20. An array in a `volatile` structure

`result` is 7. With `-O2` and with `-Os`: 0, on both processors. The elements of an array in a
`volatile` structure are `volatile` (C11 6.5.2.3 and 6.7.3), but the compiler takes them for
ordinary words. With `volatile` at the members, `struct { volatile int full, words[4]; } box;`, or
with `*(volatile int *)&box.words[2]` in the loop, all five releases gave 7, at `-O2` and `-Os`, on
both processors.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

volatile struct { int full, words[4]; } box;

/* The timer's interrupt, which comes once while f runs. */
void tick(void)
{
    box.words[2] = 7;
    asm("BIT CLR MODE2 0x20;");
}

/* Waits for the word; gives up after n rounds. */
__attribute__((noinline)) int f(int n)
{
    int seen;
    do
        seen = box.words[2];
    while (!seen && n--);
    return seen;
}

int result;
volatile int many = 4000;

int main(void)
{
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 1000; TCOUNT = 1000; BIT SET MODE2 0x20;");
    result = f(many);
    return 0;
}
```
