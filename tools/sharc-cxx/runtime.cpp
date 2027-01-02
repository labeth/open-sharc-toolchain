// SPDX-License-Identifier: MIT
// ENGMODEL-OWNER-UNIT: FU-TC-CXX
// The functions behind new and delete. sharc-cxx links those that a program uses and does not
// define itself. There are no exceptions: without memory, the throwing forms end the program.
#include <new>
#include <stdlib.h>

// TRLC-LINKS: REQ-TC-1641
void *operator new(size_t words) {
    void *p = malloc(words ? words : 1);
    if (!p)
        abort();
    return p;
}
// TRLC-LINKS: REQ-TC-1641
void *operator new[](size_t words) { return operator new(words); }
// TRLC-LINKS: REQ-TC-1641
void *operator new(size_t words, const std::nothrow_t &) noexcept { return malloc(words ? words : 1); }
// TRLC-LINKS: REQ-TC-1641
void *operator new[](size_t words, const std::nothrow_t &) noexcept { return malloc(words ? words : 1); }
// TRLC-LINKS: REQ-TC-1641
void operator delete(void *p) noexcept { free(p); }
// TRLC-LINKS: REQ-TC-1641
void operator delete[](void *p) noexcept { free(p); }
// TRLC-LINKS: REQ-TC-1641
void operator delete(void *p, size_t) noexcept { free(p); }
// TRLC-LINKS: REQ-TC-1641
void operator delete[](void *p, size_t) noexcept { free(p); }
