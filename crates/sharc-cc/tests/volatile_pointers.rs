// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! Volatile objects that hold pointers: such a word goes between memory and an index register,
//! which no access through the same DAG may do (crate::dagsplit). Every shape of address, in both
//! memories, in loops and behind conditions, at every level and on every processor; and an
//! interrupt handler that uses them through helpers it takes in.

use sharc_bench::simrun::run_c_program_opts;
use sharc_cc::driver::{parse_args, to_asm};

const CPUS: [&str; 4] = ["21469", "21371", "21489", "21569"];
const LEVELS: [&str; 3] = ["-O0", "-O2", "-Os"];

const SHAPES: &str = r#"
typedef int (*op)(int);
struct node { int v; struct node *volatile next; };
int a[8] = {1, 2, 3, 4, 5, 6, 7, 8};
int __pm q[4] = {10, 20, 30, 40};
int *volatile slot[6];
int *volatile __pm pslot[6];
int __pm *volatile far[2];
int *volatile single;
op volatile hook;
struct node n2 = {7, 0}, n1 = {5, 0};
static int twice(int x) { return 2 * x; }
__attribute__((noinline)) int indexed(int i, int *p) { slot[i] = p; return *slot[i ^ 1]; }
__attribute__((noinline)) int in_pm(int i, int *p) { pslot[i] = p; return *pslot[i]; }
__attribute__((noinline)) int walk(int *volatile *s, int n) {
    int t = 0;
    while (n--) t = 3 * t + **s++;
    return t;
}
__attribute__((noinline)) void fill(int *volatile *d, int *volatile __pm *e, int *p, int n) {
    for (int i = 0; i < n; i++) { *d++ = p + i; *e++ = p + 2 * i; }
}
__attribute__((noinline)) void copy(int *volatile *d, int *volatile *s, int n) {
    for (int i = 0; i < n; i++) d[i] = s[n - 1 - i];
}
__attribute__((noinline)) int either(int c, int *volatile *s) { return c > 0 ? *s[c] : *s[0]; }
__attribute__((noinline)) int list(struct node *volatile *head) {
    int t = 0;
    for (struct node *n = *head; n; n = n->next) t = 10 * t + n->v;
    return t;
}
__attribute__((noinline)) int step(void) { single = single + 2; *single += 1; return *single++; }
int main(void) {
    int *volatile here[3] = {a, a + 1, a + 2};
    struct node *volatile head = &n1;
    slot[1] = a + 3;
    if (indexed(0, a + 5) != 4 || indexed(1, a + 6) != 6) return 1;
    if (in_pm(2, a + 4) != 5) return 2;
    fill(slot, pslot, a, 4);
    if (walk(slot, 4) != 58 || *pslot[3] != 7) return 3;
    copy(slot + 3, here, 3);
    if (*slot[3] != 3 || *slot[5] != 1) return 4;
    if (either(2, here) != 3 || either(-1, here) != 1) return 5;
    far[0] = q + 1;
    far[1] = far[0] + 2;
    if (*far[1] + *far[0] != 60) return 6;
    n1.next = &n2;
    if (list(&head) != 57) return 7;
    single = a;
    if (step() != 4 || single != a + 3) return 8;
    hook = twice;
    return hook(21) - 42;
}"#;

// TRLC-LINKS: REQ-TC-051, REQ-TC-455
#[test]
fn pointers_in_volatile_objects_keep_their_values() {
    for cpu in CPUS {
        for level in LEVELS {
            let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), level.into()]).unwrap();
            let (r, ..) = run_c_program_opts(&[("v.c", SHAPES)], &o)
                .unwrap_or_else(|e| panic!("{cpu} {level}: {e}"));
            assert_eq!(r, 0, "{cpu} {level}: check {r} fails");
        }
    }
}

const HANDLER: &str = r#"
volatile int acc;
int *volatile at;
#pragma no_vectorization
static int sum(const int *p, int n) {
    int s = 0;
    for (int i = 0; i < n; i++) s += p[i] * p[i];
    return s;
}
static int mix(int x) {
    int s = x;
    s = (s * 3) ^ (s >> 2);
    s = (s * 5) ^ (s >> 3);
    s = (s * 7) ^ (s >> 1);
    s = (s * 11) ^ (s >> 4);
    return s + sum(at, 4);
}
ATTR void handler(void) {
    at = at + 1;
    acc += mix(acc + 1);
}"#;

// TRLC-LINKS: REQ-TC-205, REQ-TC-1623
#[test]
fn a_handler_takes_in_scalar_helpers() {
    for attr in [
        "__attribute__((interrupt))",
        "__attribute__((interrupt(\"fast\")))",
        "#pragma interrupt\n",
    ] {
        check_handler(&HANDLER.replace("ATTR", attr), attr);
    }
}

// TRLC-LINKS: REQ-TC-205, REQ-TC-1623
/// The handler of `src` calls nothing and stays out of SIMD mode on every processor.
fn check_handler(src: &str, attr: &str) {
    for cpu in CPUS {
        for level in ["-O2", "-Os"] {
            let o = parse_args(&[format!("-mcpu=adsp-{cpu}"), level.into()]).unwrap();
            let text =
                to_asm(src, "h.c", &o).unwrap_or_else(|e| panic!("{cpu} {level} {attr}: {e}"));
            assert!(!text.contains("CJUMP"), "{cpu} {level} {attr}:\n{text}");
            assert!(
                !text.contains("PEYEN") && !text.contains("0x200000"),
                "{text}"
            );
        }
    }
}
