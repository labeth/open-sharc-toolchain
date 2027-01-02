// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdlib>
#include <iterator>
#include <limits>
#include <type_traits>
#include <utility>

namespace {
static_assert(std::is_same_v<std::decay_t<const int &>, int> && !std::is_same_v<char, signed char>);
static_assert(std::is_base_of_v<std::true_type, std::is_integral<char>> && !std::is_pointer_v<int>);
static_assert(std::is_same_v<std::conditional_t<true, int, float>, std::remove_cv_t<const volatile int>>);

void algorithms() {
    std::array<int, 12> a{};
    for (std::size_t i = 0; i < a.size(); ++i) a[i] = int(i * 7 % 12);
    std::sort(a.begin(), a.end());
    for (int x : a) put(x);
    std::sort(a.begin(), a.end(), [](int x, int y) { return x > y; });
    put(a.front()), put(a.back());
    std::reverse(a.begin(), a.end());
    put(int(std::lower_bound(a.begin(), a.end(), hide(5)) - a.begin()));
    put(int(std::find(a.begin(), a.end(), 9) - a.begin()));
    put(std::min(hide(3), 4)), put(std::max({hide(3), 9, 4})), put(std::clamp(hide(3.5f), 0.f, 1.f));
    put(std::any_of(a.begin(), a.end(), [](int x) { return x == 11; }));
    int out[6];
    std::transform(a.begin(), a.begin() + 6, out, [](int x) { return x * x; });
    std::copy(out, out + 3, out + 3);
    for (int x : out) put(x);
    std::fill(std::begin(out), std::end(out), 8);
    put(out[5]);
    std::pair<int, float> p{1, 2.f}, q = std::make_pair(3, 4.f);
    std::swap(p, q);
    put(p.first), put(q.second), put(q < p), put(std::exchange(p.first, 10)), put(p.first);
}

void numbers() {
    put(std::numeric_limits<int>::max()), put(std::numeric_limits<unsigned>::max());
    put(std::numeric_limits<float>::max()), put(std::numeric_limits<float>::epsilon());
    put(std::numeric_limits<float>::infinity()), put(std::numeric_limits<long long>::min());
    putRounded(std::sin(hide(1.f))), putRounded(float(std::pow(hide(2), .5))), putRounded(std::atan2(1.f, hide(2.f)));
    putRounded(std::hypot(3.f, hide(4.f))), putRounded(float(std::log10(hide(1000)))), putRounded(std::round(hide(2.5f)));
    put(std::abs(hide(-3))), put(std::abs(hide(-3.5f))), put(std::isnan(hide(1.f))), put(std::isfinite(hide(1.f) / 0.f));
    std::complex<float> z(hide(1.f), 2.f), w(3.f, -1.f);
    z = z * w + std::conj(z) - w;
    put(z.real()), put(z.imag()), putRounded(std::abs(z)), putRounded((z / w).imag()), put(z == w);
}

Test tests[] = {{"library: algorithms", algorithms}, {"library: numbers", numbers}};
} // namespace
