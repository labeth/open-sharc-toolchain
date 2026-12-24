# Known problems

Ten correct programs from which every release so far (v0.1.0, v0.2.0, v0.3.0, v0.3.1, v0.3.2)
makes wrong code for the ADSP-2146x. The README says what triggers each fault. To run one:
`sharc-cc -O2 program.c -o program.elf`, then let it run in the simulator's debugger to the end of
`main` and print `result` ("Run it on the simulator" in the README).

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
