// SPDX-License-Identifier: GPL-3.0-or-later
#include "check.h"
#include <string.h>

#ifndef RESULTS // check.py gives the number of values
#define RESULTS 1
#endif

Test *Test::first;
extern "C" {
volatile unsigned results[RESULTS]; // the simulator reads them
unsigned resultCount;
}
#ifndef __SHARC__
#include <cstdio>
#include <cstdlib>
static const char *current;
#endif

void put(unsigned x) {
#ifndef __SHARC__
    std::printf("%s %u\n", current, x);
#endif
    if (resultCount < RESULTS)
        results[resultCount++] = x;
}
void put(float x) {
    unsigned bits;
    memcpy(&bits, &x, sizeof bits);
    put(x == x ? bits : 0x7fc00000u);
}

int main() {
    for (Test *t = Test::first; t; t = t->next) {
#ifndef __SHARC__
        current = t->name;
#endif
        t->run();
    }
#ifndef __SHARC__
    std::fflush(stdout);
    std::_Exit(73); // sharc-cxx destroys no static object
#endif
    return 73;
}
