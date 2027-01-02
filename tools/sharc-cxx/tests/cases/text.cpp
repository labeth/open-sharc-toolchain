// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>

namespace {
void text() {
    char buffer[40];
    put(std::snprintf(buffer, sizeof buffer, "%s=%d, %.3f %c%%", "gain", hide(-12), hide(1.25), 'x'));
    for (const char *p = buffer; *p; ++p) put(int(*p));
    put(int(std::strlen(buffer))), put(std::strcmp("abc", "abd") < 0), put(int(std::strchr(buffer, '=') - buffer));
    put(std::atoi("-321")), put(int(std::strtol("7f", nullptr, 16))), put(std::strtof("2.5", nullptr));
    assert(hide(1) == 1);
    auto *p = static_cast<int *>(std::calloc(hide(4), sizeof(int)));
    put(p[3]), p[3] = 5, put(p[3]);
    std::free(p);
}

Test test("text", text);
} // namespace
