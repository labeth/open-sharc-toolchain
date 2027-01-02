// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <new>

namespace {
int events;
void event(int n) { put(1000 * ++events + n); }

struct Shape {
    virtual int area() const = 0;
    virtual int sides() const { return 0; }
    virtual ~Shape() { event(1); }
};
struct Named {
    int id;
    explicit Named(int id) : id(id) {}
    virtual int name() { return id; }
    virtual ~Named() { event(2); }
};
struct Square : Shape, Named {
    int side;
    explicit Square(int s) : Named(s + 100), side(s) { event(3); }
    int area() const override { return side * side; }
    int sides() const override { return 4; }
    int name() override { return Named::name() * 2 + side; }
    ~Square() override { event(4); }
};
struct Dot final : Shape {
    int area() const override { return 1; }
};

// Calls through both bases need an adjusted `this`, and so does the destructor.
void dispatch() {
    Shape *shapes[] = {new Square(hide(3)), new Dot, new (std::nothrow) Square(5)};
    for (Shape *s : shapes) put(s->area() * 10 + s->sides());
    Named *n = static_cast<Square *>(shapes[0]);
    put(n->name()), put(n->id), put(static_cast<Square *>(n)->side);
    delete n;
    delete shapes[1];
    shapes[2]->~Shape();
    ::operator delete(shapes[2]);
    Named *none = static_cast<Square *>(hide<Shape *>(nullptr));
    put(none == nullptr);
}

struct Counted {
    int value;
    Counted() : value(7) { event(10); }
    Counted(int v) : value(v) { event(11); }
    Counted(const Counted &o) : value(o.value + 1) { event(12); }
    Counted(Counted &&o) noexcept : value(o.value) { o.value = 0; event(13); }
    Counted &operator=(const Counted &o) { value = o.value + 100; return *this; }
    ~Counted() { event(20 + value % 10); }
};
__attribute__((noinline)) Counted pass(Counted c) { c.value *= 2; return c; }
__attribute__((noinline)) void fill(Counted *at, int n) { for (int i = 0; i < n; ++i) new (at + i) Counted(i); }

void lifetime() {
    Counted a(3);
    Counted b = pass(a);
    put(a.value), put(b.value);
    b = a, put(b.value);
    auto *list = new Counted[hide(3)];
    for (int i = 0; i < 3; ++i) put(list[i].value);
    delete[] list;
    alignas(Counted) char room[2 * sizeof(Counted)];
    fill(reinterpret_cast<Counted *>(room), 2);
    for (int i = 1; i >= 0; --i) reinterpret_cast<Counted *>(room)[i].~Counted();
    for (int i = 0; i < 2; ++i) {
        static Counted once(hide(50));
        put(once.value++);
    }
}

struct Small { int a; float b; };
struct Large { int a[6]; Small s; };
struct Mixed { bool on; char c; short s; Small inner[2]; unsigned char last; };
__attribute__((noinline)) Small makeSmall(int x) { return {x, x * .5f}; }
__attribute__((noinline)) Large makeLarge(Large l, int x) { l.a[x] = -x; l.s = makeSmall(x); return l; }
__attribute__((noinline)) int sum(Mixed m, Small s) {
    m.inner[1].a += s.a;
    return m.on + m.c + m.s + m.inner[0].a + m.inner[1].a + m.last;
}

void values() {
    Large l = {{1, 2, 3, 4, 5, 6}, {7, 8}};
    Large m = makeLarge(l, hide(2));
    for (int x : m.a) put(x);
    put(m.s.a), put(m.s.b), put(l.a[2]), put(l.s.a);
    Mixed x = {true, 'x', -3, {{1, 2}, {3, 4}}, 200};
    put(sum(x, makeSmall(9))), put(x.inner[1].a);
    Mixed y = x;
    y.inner[0] = {5, 6};
    put(sum(y, {1, 1}));
}

struct Nothing {};
struct Tagged : Nothing { [[no_unique_address]] Nothing tag; int x = 4; };
template <class T, int N> struct Ring {
    T data[N] = {};
    int at = 0;
    void push(T x) { data[at] = x; at = (at + 1) % N; }
    T &operator[](int i) { return data[(at + i) % N]; }
    static int made;
    Ring() { ++made; }
};
template <class T, int N> int Ring<T, N>::made = 5;
template <class... T> int total(T... x) { return (0 + ... + int(x)); }
template <class F> __attribute__((noinline)) int apply(F f, int x) {
    int first = f(x);
    return first * 2 + f(x + 1);
}
int twice(int x) { return 2 * x; }
int thrice(int x) { return 3 * x; }

void generic() {
    Ring<float, 3> r;
    Ring<int, 4> q;
    for (int i = 0; i < 5; ++i) r.push(i + .5f), q.push(i);
    for (int i = 0; i < 3; ++i) put(r[i]), put(q[i]);
    put(Ring<float, 3>::made + Ring<int, 4>::made);
    put(total(1, 2.5f, 'a', true, 10LL));
    int base = hide(10);
    put(apply([&](int x) { return base += x; }, 3)), put(base);
    put(apply([base](int x) { return base * x; }, 2));
    int (*functions[])(int) = {twice, thrice, [](int x) { return x - 1; }};
    for (auto *f : functions) put(hide(f)(20));
    int Small::*field = hide(1) ? &Small::a : nullptr;
    float Small::*other = &Small::b;
    Small s = {3, 4};
    put(s.*field), put(s.*hide(other)), put(field == nullptr);
    Tagged t[2];
    t[1].x = 9;
    put(t[0].x + t[1].x);
}

// Static objects: constants, constructors in order, and one that needs another.
struct Early { int x; Early(int v) : x(v * 2) {} };
Early early(21);
int later = early.x + hide(1);
struct Table { int square[8]; constexpr Table() : square() { for (int i = 0; i < 8; ++i) square[i] = i * i; } };
constexpr Table table;
int *const pointer = &later;
int list[] = {1, 2, 3, 4};
int *const middle = list + 2, *const behind = &list[4];
Small *const nowhere = nullptr;
struct Entry { const char *name; int (*f)(int); int *at; } entries[] = {{"one", twice, &list[1]}, {"two", thrice, list}};
void statics() {
    put(early.x), put(*pointer), put(table.square[hide(5)]);
    put(*middle), put(behind[-1]), put(int(behind - middle)), put(nowhere == nullptr);
    for (auto &e : entries) put(e.name[1] - 'a'), put(e.f(7)), put(*e.at);
}

Test tests[] = {{"objects: dispatch", dispatch}, {"objects: lifetime", lifetime}, {"objects: values", values},
                {"objects: generic", generic}, {"objects: statics", statics}};
} // namespace
