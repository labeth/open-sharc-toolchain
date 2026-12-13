/* SPDX-License-Identifier: MIT */

/* ---- faust difftest allocator (MIT, this repository; scripts/faust/difftest.py) ---- */
#define calloc dt_calloc
#define free dt_free
static float dt_heap[1 << 16] __attribute__((section(".ext2")));
static unsigned long dt_hp;
static void *dt_calloc(unsigned long n, unsigned long size)
{
    unsigned long words = (n * size + sizeof(float) - 1) / sizeof(float);
    if (dt_hp + words > sizeof dt_heap / sizeof dt_heap[0])
        return 0;
    void *p = &dt_heap[dt_hp];
    dt_hp += words;
    return p;
}
static void dt_free(void *p) { (void)p; }
