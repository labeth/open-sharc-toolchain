/* SPDX-License-Identifier: GPL-3.0-or-later */
#include <stdbool.h>
struct Record {
    bool on;
    unsigned char kind;
    short level;
    unsigned low : 3, middle : 11, high : 18;
    int negative : 5;
    unsigned : 0;
    unsigned next : 1;
    float gain[2];
    const char *name;
};
int record_sum(const struct Record *r) {
    return r->on + 2 * r->kind + 3 * r->level + 5 * r->low + 7 * r->middle + 11 * r->high + 13 * r->negative
        + 17 * r->next + (int)(19 * r->gain[0]) + (int)(23 * r->gain[1]) + 29 * r->name[0];
}
void record_fill(struct Record *r, int x) {
    r->on = x;
    r->kind = x & 127;
    r->level = x % 1000;
    r->low = x;
    r->middle = x + 1;
    r->high = x + 2;
    r->negative = x % 15;
    r->next = x;
    r->gain[0] = x;
    r->gain[1] = x * .5f;
    r->name = "z";
}
