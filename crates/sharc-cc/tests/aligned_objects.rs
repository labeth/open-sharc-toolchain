// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Requested alignments (`__attribute__((aligned(n)))`, `_Alignas`, `#pragma align`) hold for
//! every kind of object: globals, statics, automatic objects, members, typedefs, arguments and
//! results, at every level and on every processor. Each program returns the number of the first
//! address or offset that is wrong.

use sharc_bench::simrun::run_c_program_opts;
use sharc_cc::driver::parse_args;

const CPUS: [&str; 4] = ["21469", "21371", "21489", "21569"];

// TRLC-LINKS: REQ-TC-051, REQ-TC-1523
/// `main` of `src` returns 0 at -O0, -O2 and -Os on every processor.
fn returns_zero(src: &str) {
    for cpu in CPUS {
        for level in ["-O0", "-O2", "-Os"] {
            let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), level.into()]).unwrap();
            let (r, ..) = run_c_program_opts(&[("a.c", src)], &o)
                .unwrap_or_else(|e| panic!("{cpu} {level}: {e}"));
            assert_eq!(r, 0, "{cpu} {level}: check {r} fails");
        }
    }
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn objects_of_static_storage() {
    returns_zero(
        r#"
        #define AT(p, n) (((unsigned)(p) & ((n) - 1u)) == 0u)
        int pad0 = 1;
        int data[3] __attribute__((aligned(16))) = {1, 2, 3};
        int pad1;
        __attribute__((aligned(64))) float bss[5];
        static char one __attribute__((__aligned__(8))) = 7;
        const int pad2 = 3;
        const int table[3] __attribute__((aligned(32))) = {4, 5, 6};
        int __pm pad3 = 1;
        int __pm pm[3] __attribute__((aligned(8))) = {7, 8, 9};
        extern int later[2] __attribute__((aligned(16)));
        int pad4 = 5;
        int later[2] = {1, 2};
        int many __attribute__((aligned(4))), plain, more __attribute__((aligned(8)));
        long long longest __attribute__((aligned));
        int *local(void) {
            static int pad = 1;
            static int kept[3] __attribute__((aligned(16))) = {1, 2, 3};
            kept[0] += pad;
            return kept;
        }
        int main(void) {
            if (!AT(data, 16)) return 1;
            if (!AT(bss, 64)) return 2;
            if (!AT(&one, 8)) return 3;
            if (!AT(table, 32)) return 4;
            if (!AT(pm, 8)) return 5;
            if (!AT(later, 16)) return 6;
            if (!AT(&many, 4) || !AT(&more, 8)) return 7;
            if (!AT(&longest, 2)) return 8;
            if (!AT(local(), 16) || local()[0] != 3) return 9;
            return data[2] + table[2] + pm[2] + pad0 + pad2 + pad3 + pad4 - 28;
        }"#,
    );
}

// TRLC-LINKS: REQ-TC-051, REQ-TC-1523
#[test]
fn automatic_objects() {
    returns_zero(
        r#"
        #define AT(p, n) (((unsigned)(p) & ((n) - 1u)) == 0u)
        __attribute__((noinline)) int sum(const int *p, int n) {
            int s = 0;
            for (int i = 0; i < n; i++) s += p[i];
            return s;
        }
        __attribute__((noinline)) int deep(int n) {
            int odd[3] = {n, n, n};
            int row[5] __attribute__((aligned(16)));
            _Alignas(8) int one = n;
            int two[2] __attribute__((aligned(2))) = {n, n};
            for (int i = 0; i < 5; i++) row[i] = i + n;
            if (!AT(row, 16)) return 1000;
            if (!AT(&one, 8)) return 2000;
            if (!AT(two, 2)) return 3000;
            if (sum(row, 5) != 10 + 5 * n || sum(odd, 3) != 3 * n) return 4000;
            if (one != n || sum(two, 2) != 2 * n) return 5000;
            return n ? deep(n - 1) : 0;
        }
        static inline int slot(int k) {
            int t[2] __attribute__((aligned(8))) = {k, k + 1};
            return AT(t, 8) ? sum(t, 2) : -1000;
        }
        int main(void) {
            int s = 0, r = deep(4);
            if (r) return r;
            for (int k = 0; k < 4; k++) s += slot(k);
            return s - 16;
        }"#,
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn members_and_types() {
    returns_zero(
        r#"
        #include <stddef.h>
        struct row { int tag; float v[3] __attribute__((aligned(4))); int after; };
        struct whole { int a, b, c; } __attribute__((aligned(8)));
        struct __attribute__((aligned(4))) front { int a; };
        struct held { int x; struct whole w; _Alignas(2) int y; };
        struct bits { unsigned a : 3; unsigned b : 3 __attribute__((aligned(2))); };
        struct marked {
            int a;
        #pragma align 4
            int b, c;
            int d;
        };
        union both { int i; int j[3] __attribute__((aligned(4))); };
        typedef int quad __attribute__((aligned(4)));
        struct typed { int a; quad b; quad *p; };
        int main(void) {
            if (offsetof(struct row, v) != 4 || offsetof(struct row, after) != 7) return 1;
            if (sizeof(struct row) != 8 || _Alignof(struct row) != 4) return 2;
            if (sizeof(struct whole) != 8 || _Alignof(struct whole) != 8) return 3;
            if (sizeof(struct front) != 4) return 4;
            if (offsetof(struct held, w) != 8 || offsetof(struct held, y) != 16) return 5;
            if (sizeof(struct held) != 24) return 6;
            if (sizeof(struct bits) != 4) return 7;
            if (offsetof(struct marked, b) != 4 || offsetof(struct marked, c) != 8) return 8;
            if (offsetof(struct marked, d) != 9) return 9;
            if (sizeof(union both) != 4) return 10;
            if (offsetof(struct typed, b) != 4 || offsetof(struct typed, p) != 5) return 11;
            return 0;
        }"#,
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn objects_and_values_of_aligned_types() {
    returns_zero(
        r#"
        #define AT(p, n) (((unsigned)(p) & ((n) - 1u)) == 0u)
        struct whole { int a, b, c; } __attribute__((aligned(8)));
        typedef int quad __attribute__((aligned(4)));
        #pragma align 16
        struct late { int a; } first;
        int pad = 1;
        quad q[3];
        struct whole w[3];
        __attribute__((noinline)) int arg(int k, struct whole s) {
            return AT(&s, 8) ? s.a + s.b + s.c - k : 1000;
        }
        __attribute__((noinline)) struct whole make(int k) {
            struct whole s = {k, k + 1, k + 2};
            return s;
        }
        int main(void) {
            int odd = 1;
            struct whole s = make(3);
            quad local = 4;
            if (!AT(&first, 16) || sizeof first != 1) return 12;
            if (!AT(q, 4) || !AT(&w[1], 8) || &w[1] - &w[0] != 1) return 13;
            if (!AT(&s, 8) || !AT(&local, 4)) return 14;
            if (arg(odd, s) != 11 || arg(1, make(1)) != 5) return 15;
            return pad - odd;
        }"#,
    );
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn an_alignment_is_a_power_of_two() {
    for bad in ["3", "-4", "0x100000000"] {
        for src in [
            format!("int a __attribute__((aligned({bad})));"),
            format!("_Alignas({bad}) int a;"),
            format!("struct s {{ int a __attribute__((aligned({bad}))); }} x;"),
        ] {
            let e = sharc_cc::driver::to_asm(&src, "a.c", &parse_args(&[]).unwrap());
            assert!(e.unwrap_err().contains("positive power of 2"), "{src}");
        }
    }
}
