# Known problems

Correct programs for thirty-seven faults, from which v0.1.0, v0.2.0, v0.3.0, v0.3.1 and v0.3.2
make wrong code. v0.4.0 is the first release that compiles all of them right: the test `known_problems` of
`sharc-cc` runs each at `-O0`, `-O2`, `-Os` and with `-ffast-math`, and for the ADSP-2156x. The ways
round are for these releases. The README says what triggers each fault. To run one:
`sharc-cc -O2 program.c -o program.elf`, then let it run in the simulator's debugger to the end of
`main` and print `result` ("Run it on the simulator" in the README).

What a program says of `-O2` and `-Os` is what all five releases gave, for the ADSP-2146x where no
processor is named; in them `-O0` is the same as `-O2`. Programs 1 to 10 were not run with these
releases for the ADSP-2156x, programs 11 to 37 were.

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

`result` is 1400286. With `-O2`: 3800310, on both processors. With `-Os`: right.

```c
int x[128];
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
    for (int i = 0; i < 128; i++)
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

`f` keeps more values than there are registers. These releases put some of them back into the words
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
other processor, a register of the chip. These releases may swap two of them when they go to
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

`result` is 1. With `-O2` and with `-Os`: 0, on both processors. `m = box;` read the words of `box`
like ordinary memory: once, before the loop, which then waited for a message that it could never
see. Copying member by member, `m.full = box.full, m.word = box.word;`, gave 1 in all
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
`volatile` structure are `volatile` (C11 6.5.2.3 and 6.7.3), but these releases take them for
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

## 21. A word read before a call that changes it

`result` is 31672. With `-O2` and with `-Os`: 30444, on both processors. The loop reads `word`
before the call, but the compiler moved the read behind the test, and so behind the call. It does
so when only the work behind the test needs the word, the work is long enough, and the numbers
tested are products or `&` with a factor that stays the same in every round.

Way around: set the environment variable `SIR_EVGATE=0` for `sharc-cc`. With it `result` was 31672
with all five releases, at `-O2` and `-Os`, on both processors.

```c
int word = 1, out[4], result;
volatile int one = 1;
__attribute__((noinline)) void change(void) { word += 100; }
__attribute__((noinline)) void f(int n, int g, int h, int *to)
{
    for (int i = 0; i < n; i++) {
        int x = word;
        change();
        int a = ((((x ^ i) + 3) ^ 5) + (x >> 2)) * g;
        int b = ((((x + i) ^ 9) + 7) ^ (x << 1)) * h;
        if (a | b) {
            to[0] += a;
            to[1] ^= b;
        }
    }
}
int main(void)
{
    f(20 * one, one, 2 * one, out);
    result = out[0] + out[1];
    return 0;
}
```

## 22. An interrupt changes a result of the code that it interrupts

An interrupt whose handler is installed with `sharc_install_isr` (or `sharc_install_sec_isr`) goes
through a routine of the run-time library that saves the registers and calls the handler. In all
five releases, on both processors, it does not keep all that the interrupted code needs:

- R0, R1, R2, R4, R8 and R12 lose the lowest 8 of their 40 bits. Compiled code uses all 40 for
  `/` on `float` and for the 40-bit types.
- MRF and MRB lose their top 16 bits, which a sum of products (`__builtin_mac`) needs once it
  passes 1.
- PX, the B registers (ring buffers), the registers S0 to S15 (SIMD) and USTAT1 to USTAT4 are not
  saved at all. They change when the handler uses them, which compiled C can do.
- A handler that uses R3, R5 to R7, R9 to R11 or R13 to R15 saves them itself, but also without the
  lowest 8 bits.

No wrong code is needed for this in your own functions: a handler that only counts is enough for the
first two. The error is rare and depends on the moment of the interrupt.
The three programs below were run with all five releases. Programs for 40-bit arithmetic and for PX
were wrong with all five as well, one for SIMD code with v0.3.2, the only release it was run with.
Handlers with the `interrupt` attribute were not run; their code has the same gaps for the data
registers and for MRF and MRB.

**Way around in these releases:** switch interrupts off while such code runs. They are not lost, they wait:

```
__builtin_sysreg_bit_clr(SYSREG_MODE1, 1u << 12);
float got = divide(x, y);
__builtin_sysreg_bit_set(SYSREG_MODE1, 1u << 12);
```

The calculation has to be in a function of its own that is not inlined, because the compiler may
move a calculation across these two lines. With this change all three programs below gave 0 with all
five releases, at `-O2` and `-Os`, on both processors. Keep the function short, since every interrupt
waits for its end.

Each program counts in `result` how many of its results an interrupt changed.

A division. `result` is 0. With `-O2`: 12 on the ADSP-2146x and 9 on the ADSP-2156x. With `-Os`: 0.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

int result;
volatile int ticks;
volatile float p = 1.1f, q = 0.7f;

/* The timer's interrupt, about every 449 cycles. */
void tick(void) { ticks++; }

__attribute__((noinline)) float divide(float x, float y) { return x / y; }

/* Counts the quotients that differ from the one computed with interrupts off. */
int main(void)
{
    int wrong = 0;
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 449; TCOUNT = 449; BIT SET MODE2 0x20;");
    for (int i = 1; i < 4000; i++) {
        float x = p + i, y = q + i * 3;
        __builtin_sysreg_bit_clr(SYSREG_MODE1, 1u << 12);
        float right = divide(x, y);
        __builtin_sysreg_bit_set(SYSREG_MODE1, 1u << 12);
        wrong += divide(x, y) != right;
    }
    asm("BIT CLR MODE2 0x20;");
    result = wrong;
    return 0;
}
```

A sum of products. `result` is 0. With `-O2`: 11 on the ADSP-2146x and 7 on the ADSP-2156x. With
`-Os`: 10 and 7.

```c
#include <sharc.h>
#include <stdfix.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

int result;
volatile int ticks;
_Fract a[64], b[64];

/* The timer's interrupt, about every thousand cycles. */
void tick(void) { ticks++; }

/* A sum of products, which passes 1 on the way and is cut to the range of _Fract at its end. */
__attribute__((noinline)) _Fract sum(const _Fract *x, const _Fract *y, int n)
{
    _Accum s = 0;
    for (int i = 0; i < n; i++)
        s = __builtin_mac(s, x[i], y[i]);
    return __builtin_acc_sat_fract(s);
}

/* Counts the sums that differ from the one computed before the timer started. */
int main(void)
{
    int wrong = 0;
    for (int i = 0; i < 64; i++) {
        a[i] = 0.75r;
        b[i] = 0.5r;
    }
    _Fract right = sum(a, b, 64);
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 997; TCOUNT = 997; BIT SET MODE2 0x20;");
    for (int i = 0; i < 1000; i++)
        wrong += sum(a, b, 64) != right;
    asm("BIT CLR MODE2 0x20;");
    result = wrong;
    return 0;
}
```

A ring buffer in the program and in the handler. `result` is 0. With `-O2`: 43 on the ADSP-2146x and
48 on the ADSP-2156x. With `-Os`: 0.

```c
#include <sharc.h>

#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif

int result;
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

/* The timer's interrupt, about every thousand cycles. */
void tick(void) { sink = filter(c2, d2, 5); }

/* Counts the sums that differ from the one computed before the timer started. */
int main(void)
{
    int wrong = 0;
    for (int i = 0; i < 16; i++) {
        c1[i] = i;
        d1[i] = i * i;
        c2[i] = 1;
        d2[i] = 1000 + i;
    }
    float right = filter(c1, d1, 3);
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 997; TCOUNT = 997; BIT SET MODE2 0x20;");
    for (int i = 0; i < 1000; i++)
        wrong += filter(c1, d1, 3) != right;
    asm("BIT CLR MODE2 0x20;");
    result = wrong;
    return 0;
}
```

## 23. A word read after it is overwritten

`result` is 828. With `-O2` and with `-Os`: 0, on both processors. The loop reads a word and then
writes a new value to the same place. The compiler put both into one instruction,
`DM(I4, M6) = R2, R0 = PM(I13, M14)`, as if every instruction read memory before it writes. But the
access over the DM bus comes before the one over the PM bus, so the read gets the new value. The
other way round, a load over DM and a store over PM, is right. This order follows from the rules for
two accesses to one memory block. For the ADSP-2146x the Programming Reference 2.4, page 7-20, says:
"conflict is always resolved in favor of DM, with the PM access occurring in the second cycle". For
the ADSP-2156x the SHARC+ Core Programming Reference 1.5, page 7-14, lists the DM bus before the PM
bus. Neither shows an example in which both reach the same word.

The simulator of that time (`open-sharc-sim`) did the PM access first, and there this program
prints 828 with these releases too. The 0 comes from the simulator with the order of the manuals.

Way around: a barrier between the read and the write, `asm("" : : : "memory");`. With it `result`
was 828 in both simulators with all five releases, at `-O2` and `-Os`, on both processors. Making
`write` a pointer to `volatile` did not help.

```c
int result;
int line[12], out[8];
volatile int rounds = 1;

/* A delay: each round reads the oldest word, and then writes the newest one. */
__attribute__((noinline)) int delay(int *write, const int *read, int *to, int n)
{
    int last = 0;
    for (int i = 0; i < n; i++) {
        to[0] = last;
        int old = read[0];
        write[0] = last;
        last = old + i;
        write += 1, read += 1, to += 1;
    }
    return last;
}

int main(void)
{
    for (int i = 0; i < 12; i++)
        line[i] = 100 + i;
    for (int i = 0; i < 8; i++)
        result += delay(line + i, line + i, out + i, rounds);
    return 0;
}
```

## 24. A ring buffer that is changed in place

`result` is 36. With `-O2`: 1033, on both processors. With `-Os`: right. The position goes back to
0 at the end of the buffer, and the compiler keeps such a ring in an index register of the
processor, which goes back by itself. To save an instruction these releases read the next word before
the step to it, as `DM(1, I4)`. That address does not go back: after the last word the program read the
word behind the buffer, here the 1000, in place of the first one.

By reading the compiler, a write could in the same way reach the word before the buffer. No program
that does so has been seen.

Way around: set the environment variable `SHARC_CC_SLOTPAIR=norebase` for
`sharc-cc`. With it `result` was 36 with all five releases, at `-O2` and `-Os`, on both processors.

```c
int result;
float line[5] = {1, 2, 3, 4, 1000}, in[8] = {1, 1, 1, 1, 1, 1, 1, 1};

/* A delay line of `size` words in place: each round reads a word, and writes it back changed. */
__attribute__((noinline)) float delay(float *restrict words, const float *restrict from,
                                      int n, int at, int size)
{
    float sum = 0;
    for (int i = 0; i < n; i++) {
        float mixed = words[at] + from[i];
        words[at] = mixed + from[i];
        sum += mixed;
        if (++at >= size)
            at = 0;
    }
    return sum;
}

int main(void)
{
    /* Only the first four words are the delay line. */
    result = delay(line, in, 8, 0, 4);
    return 0;
}
```

## 25. A sum made in an inner loop

`result` is 1. With `-O2` and with `-Os`: 9, on both processors.

The inner loop computes `with` again from `sum` in each of its rounds. The compiler puts both into
one register, so each round adds to the sum of the round before.

The way round: make the variable that is set in the inner loop `volatile`, here `volatile int
with;`. With it our program gave the right result with all five releases, on both processors, at
`-O2` and `-Os`.

```c
int result;
int list[] = {5, 3, 1};
volatile int rounds = 1;

/* Adds the last word of each group to `sum`. A group ends with the word 1. */
__attribute__((noinline)) int ends(const int *next, int n)
{
    int sum = 0;
    for (int i = 0; i < n; i++) {
        int with, word;
        do {
            word = *next++;
            with = sum + word;
        } while (word > 1);
        sum = with;
    }
    return sum;
}

int main(void)
{
    result = ends(list, rounds);
    return 0;
}
```

## 26. An array index stepped before it is used

`result` is 7. With `-O2` and with `-Os`: 14, on both processors.

`word` is the address of `table[at]` before the step. The compiler forms the address only where it
is used, and by then `at` has its next value. A comparison or a conversion of the old value of a
counter can go wrong in the same way.

The way round: read the element before the step, `float value = table[at]; at += steps[i]; sum +=
value;`. With it our program gave the right result with all five releases, on both processors, at
`-O2` and `-Os`.

```c
int result;
float table[] = {1, 2, 4, 8};
int steps[] = {1, 1, 1};
volatile int rounds = 3;

__attribute__((noinline)) float add(const float *table, const int *steps, int n)
{
    int at = 0;
    float sum = 0;
    for (int i = 0; i < n; i++) {
        const float *word = &table[at];
        at += steps[i];
        sum += *word;
    }
    return sum;
}

int main(void)
{
    result = add(table, steps, rounds);
    return 0;
}
```

## 27. A value kept from the round before

`result` is 9. With `-O2`: 12, on both processors. With `-Os`: right.

`last` is the value of `at` before the step that ends the loop. The compiler moves the copy behind
the test, where `at` is already stepped.

The way round: a `for` loop that steps at its end, `for (at = step; at < limit; at += step) last =
at;`. With it our program gave the right result with all five releases, on both processors, at `-O2`
and `-Os`.

```c
int result;
volatile int step = 3, limit = 10;

/* The largest multiple of `step` below `limit`. */
__attribute__((noinline)) int largest(int step, int limit)
{
    int at = 0, last = 0;
    while ((at += step) < limit)
        last = at;
    return last;
}

int main(void)
{
    result = largest(step, limit);
    return 0;
}
```

## 28. A byte of a 40-bit value just stored

`result` is 6. With `-O2`: 3, on both processors, from v0.3.0 on; v0.1.0 and v0.2.0 are right. With
`-Os`: right.

A 40-bit value takes two words. The test for overlap in front of the loop looks at the first one
only, and `*byte` is in the second. So each round reads what the round before has stored.

The way round: make the byte pointer one to `volatile`, `volatile unsigned char *byte`. With it our
program gave the right result with all five releases, on both processors, at `-O2` and `-Os`.

```c
int result;
__f40 to[4], from[16];
volatile int one = 1, rounds = 3;

/* Each round stores `to[at]` and then reads a byte of it. */
__attribute__((noinline)) int copy(int at, unsigned char *byte, int n)
{
    int sum = 0;
    for (int i = 0; i < n; i++) {
        to[at] = from[i];
        sum += *byte;
    }
    return sum;
}

int main(void)
{
    for (int i = 0; i < 16; i++)
        ((int *)&from[i])[1] = i + 1;
    result = copy(one, (unsigned char *)&to[1] + 1, rounds);
    return 0;
}
```

## 29. A 40-bit value read once before the loop

`result` is 4. With `-O2`: 2, on both processors. With `-Os`: 2 with v0.1.0, right from v0.2.0 on.

The loop writes the second word of `value` through `to`. The test for overlap in front of the loop
does not cover `value`, which the compiler then reads once only.

The way round: make the byte pointer one to `volatile`, `volatile unsigned char *to`. With it our
program gave the right result with v0.2.0 to v0.3.2, on both processors, at `-O2` and `-Os`. With
v0.1.0 it still gave 2; no way round is known there.

```c
int result;
struct state {
    int word, other;
    __f40 value;
    int room[4];
} state;
struct state *volatile where = &state;
volatile int rounds = 2;

/* The second word that is written is a part of `value`: 1 becomes 2. */
__attribute__((noinline)) int run(struct state *s, unsigned char *to, int n)
{
    __f40 sum = 0;
    for (int i = 0; i < n; i++) {
        *to++ = s->word;
        sum += s->value;
    }
    return (int)sum;
}

int main(void)
{
    state.word = 0x40000000;
    state.value = 1;
    result = run(where, (unsigned char *)&where->value + 1, rounds);
    return 0;
}
```

## 30. A function that a handler and `main` both call

`result` is 0. On the ADSP-2146x 63 with `-O2` and 67 with `-Os`. On the ADSP-2156x: right.

The compiler copies the coefficients, which do not fit into the registers, to a table at a fixed
address, one for all calls. The handler's call writes its own coefficients there, and the
interrupted call goes on with them.

The way round: give the handler a function of its own, a copy of `f` under another name. With it our
program gave the right result with all five releases, on both processors, at `-O2` and `-Os`.

```c
/* The timer's handler and `main` use the same function, each with coefficients of its own. */
#include <sharc.h>
#ifdef __ADSP2156x__
#define TIMER 22
#else
#define TIMER 32
#endif
float x[64], mine[20], other[20];
int result;
int ticks;
volatile float sink;

__attribute__((noinline)) float f(const float *x, const float *k)
{
    float a = k[0], b = k[1], c = k[2], d = k[3], e = k[4], g = k[5], h = k[6];
    float l = k[7], m = k[8], o = k[9], p = k[10], q = k[11], a2 = k[12], b2 = k[13];
    float c2 = k[14], d2 = k[15], e2 = k[16], g2 = k[17], h2 = k[18], l2 = k[19];
    float s = 0;
    for (int i = 0; i < 64; i++) {
        s = s * a + x[i] * 0.3f;
        s = s * b + 0.7f;
        s = s * c + 1.1f;
        s = s * d + 0.11f;
        s = s * e + 0.13f;
        s = s * g + h;
        s = s * l + m;
        s = s * o + p;
        s = s * q + a2;
        s = s * b2 + c2;
        s = s * d2 + e2;
        s = s * g2 + h2;
        s = s * l2 + 0.17f;
    }
    return s;
}

void tick(void)
{
    ticks++;
    sink = f(x, other);
}

int main(void)
{
    for (int i = 0; i < 64; i++)
        x[i] = 0.01f * i;
    for (int i = 0; i < 20; i++) {
        mine[i] = 0.5f + 0.01f * i;
        other[i] = 0.9f - 0.01f * i;
    }
    float right = f(x, mine);
    sharc_install_isr(TIMER, tick);
    __builtin_sysreg_bit_set(SYSREG_IMASK, 1u << 22);
    asm("TPERIOD = 7919; TCOUNT = 7919; BIT SET MODE2 0x20;");
    int wrong = 0;
    for (int i = 0; i < 200; i++)
        wrong += f(x, mine) != right;
    result = ticks < 10 ? 1000 : wrong;
    return 0;
}
```

## 31. The second half of a 64-bit value

`result` is 12. With `-O2`: 10, on both processors. With `-Os`: right.

The compiler passes on what it knows of a variable to the function that gets its address. It does
not see that a store of 64 bits changes the second word too, and `second` returns the old 5.

The way round: store the two halves one by one, `a.half[0] = (int)word; a.half[1] = (int)(word >>
32);`. With it our program gave the right result with all five releases, on both processors, at
`-O2` and `-Os`.

```c
int result;
union both {
    long long whole;
    int half[2];
};
volatile int seven = 7;

__attribute__((noinline)) int second(const union both *p) { return p->half[1]; }

int main(void)
{
    union both a;
    long long word = seven;
    word |= word << 32;
    a.half[1] = 5;
    result = second(&a);
    a.whole = word;
    result += second(&a);
    return 0;
}
```

## 32. An array of characters longer than its text

`result` is 0. With `-O2` and with `-Os`: 9, on both processors.

C sets the rest of the array to 0. The compiler left it as it was.

The way round: name the characters, `char text[8] = {'a', 'b'};`, or make the array `static` where
that is right. With it our program gave the right result with all five releases, on both processors,
at `-O2` and `-Os`.

```c
int result;
volatile int seven = 7;

/* Leaves other values where the array of `last` will be. */
__attribute__((noinline)) void fill(void)
{
    volatile int words[32];
    for (int i = 0; i < 32; i++)
        words[i] = 9;
}

__attribute__((noinline)) int last(int i)
{
    char text[8] = "ab";
    return text[i];
}

int main(void)
{
    fill();
    result = last(seven);
    return 0;
}
```

## 33. `unsigned _Fract` divided by an integer

`result` is 1. With `-O2` and with `-Os`: 0, on both processors.

The compiler divides as if the value were signed, so a value of 0.5 or more goes wrong.

The way round: divide the bits as an unsigned integer, with `union { unsigned _Fract value; unsigned
bits; } half;`, `half.value = x; half.bits /= (unsigned)two;`. With it our program gave the right
result with all five releases, on both processors, at `-O2` and `-Os`. The divisor must be above 0.
An unsigned divisor alone, `x / (unsigned)two`, still gave 0.

```c
int result;
volatile unsigned _Fract x = 0.75ur;
volatile int two = 2;

int main(void)
{
    unsigned _Fract half = x / two;
    result = half == 0.375ur;
    return 0;
}
```

## 34. A second initialiser for the same member

`result` is 0. With `-O2` and with `-Os`: 2, on both processors.

The last one counts, and what it does not name is 0. The compiler kept 2 from the first one.

The way round: name each member once. With it our program gave the right result with all five
releases, on both processors, at `-O2` and `-Os`.

```c
int result;
struct pair { int a, b; };
struct pair list[1] = {[0] = {1, 2}, [0] = {3}};

int main(void)
{
    result = list[0].b;
    return 0;
}
```

## 35. Constants of `unsigned _Accum`

`result` is 1. With `-O2` and with `-Os`: 0, on both processors.

The constant becomes twice its value.

The way round: a signed constant in a variable that is `volatile`, `volatile _Accum quarter = 0.25k;
unsigned _Accum a = quarter;`. With it our program gave the right result with all five releases, on
both processors, at `-O2` and `-Os`. Another suffix alone, `0.25k`, `0.25ur` or `0.25f`, still gave
0.

```c
#include <stdfix.h>
int result;
volatile int zero;

int main(void)
{
    unsigned _Accum a = 0.25uk;
    if (zero)
        a = 0;
    _Fract f = a;
    result = f == 0.25r;
    return 0;
}
```

## 36. `_Fract` compared with an integer

`result` is 3. With `-O2` and with `-Os`: 2, on both processors.

The compiler turns the integer into a `_Fract` first, which cannot hold 1 or -2 and takes the
nearest value it has. It should compare the values as they are.

The way round: compare the bits as 64-bit integers. With `static long long scaled(_Fract value) {
union { _Fract value; int bits; } word; word.value = value; return word.bits; }` write `scaled(x) <
(long long)one << 31`; for an integer that can be negative `(long long)less * (1LL << 31)`. With it
our program gave the right result with all five releases, on both processors, at `-O2` and `-Os`. A
conversion to `float` still gave 2.

```c
#include <stdfix.h>
int result;
volatile _Fract x = FRACT_MAX, y = -1.0r;
volatile int one = 1, less = -2;

int main(void)
{
    result = (x < one) + 2 * (y > less);
    return 0;
}
```

## 37. One value kept in two variables

`result` is 5005. All five releases give 0, with `-O2` and `-Os`, on both processors.

`last` and `kept` get the same value in each round and are read only after the loop. The compiler
moves such a copy behind the loop and reads it there from the other one. It moved both, so each
read the other's value from before the loop. The way round: keep one variable in the loop, and copy
it after the loop.

```c
int p[8] = {5, 42, 79, 116, 153, 190, 227, 264}, result;
volatile int rounds = 10;
__attribute__((noinline)) int f(const int *p, int n)
{
    int last = 0, kept = 0, at = 0, i = 0;
    while (++i < n) {
        last = p[at];
        at = (at + 2) & 7;
        kept = last;
    }
    return 1000 * last + kept;
}
int main(void)
{
    result = f(p, rounds);
    return 0;
}
```
