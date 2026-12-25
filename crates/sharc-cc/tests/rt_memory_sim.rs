// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The memory and string functions of libsharc-rt (rt.c, string.c), compiled at -Os and -O2 for both
//! processors and run in the `sharc` simulator, against a model of each on an array: every
//! small distance and length, overlapping where the function allows it. The translation
//! validation leaves several machine steps of these loops undecided
//! (docs/translation-validation.md), so these runs are what checks them.

mod simrun;
use sir::interp::Val;
use sir::Type;

/// The array of a call: the last destination ends at word 29.
const WORDS: usize = 32;

/// One call on the array `arena`, whose word `i` holds `i + 1`.
#[derive(Clone, Copy, Debug)]
struct Case {
    function: Function,
    /// The word the destination (or first) argument points to.
    d: usize,
    /// The word the source (or second) argument points to.
    s: usize,
    n: usize,
}

#[derive(Clone, Copy, Debug)]
#[repr(u32)]
enum Function {
    Memcpy,
    Memmove,
    Memset,
    Strcpy,
    Strlen,
    Strcmp,
    Memcmp,
}
use Function::{Memcmp, Memcpy, Memmove, Memset, Strcmp, Strcpy, Strlen};

const DRIVER: &str = "
int arena[32];
void *(*volatile f_memcpy)(void *restrict, const void *restrict, unsigned) = memcpy;
void *(*volatile f_memmove)(void *, const void *, unsigned) = memmove;
void *(*volatile f_memset)(void *, int, unsigned) = memset;
char *(*volatile f_strcpy)(char *, const char *) = strcpy;
unsigned (*volatile f_strlen)(const char *) = strlen;
int (*volatile f_strcmp)(const char *, const char *) = strcmp;
int (*volatile f_memcmp)(const void *, const void *, unsigned) = memcmp;

static int call(int f, int *d, int *s, int n)
{
    switch (f) {
    case 0: return (int *)f_memcpy(d, s, n) - arena;
    case 1: return (int *)f_memmove(d, s, n) - arena;
    case 2: return (int *)f_memset(d, 0x80000001, n) - arena;
    case 3: s[n] = 0; return (int *)f_strcpy((char *)d, (char *)s) - arena;
    case 4: s[n] = 0; return f_strlen((char *)s);
    case 5: s[n] = 0; return f_strcmp((char *)d, (char *)s);
    default: return f_memcmp(d, s, n);
    }
}

int go(int f, int d, int s, int n)
{
    for (int i = 0; i < 32; i++)
        arena[i] = f < 5 ? i + 1 : i % 4 + 1;
    if (f >= 5)
        arena[n * 4] = 0x80000000;
    return call(f, arena + d, arena + s, n);
}
";

/// The array before the call: counting up, or for the comparisons in runs of four words that
/// are alike except for one word with the sign bit.
fn before(c: &Case) -> [u32; WORDS] {
    let mut a: [u32; WORDS] = std::array::from_fn(|i| i as u32 + 1);
    if matches!(c.function, Strcmp | Memcmp) {
        a = std::array::from_fn(|i| i as u32 % 4 + 1);
        a[c.n * 4] = 0x8000_0000;
    }
    a
}

/// The order of the first words that differ, as -1, 0 or 1.
fn order(x: &[u32], y: &[u32]) -> u32 {
    x.cmp(y) as i32 as u32
}

/// The array after the call `c`, and its result (a pointer as the index of its word).
fn model(c: &Case) -> Vec<u32> {
    let Case { function, d, s, n } = *c;
    let mut a = before(c);
    if matches!(function, Strcpy | Strlen | Strcmp) {
        a[s + n] = 0;
    }
    let string = |a: &[u32], at: usize| {
        let end = a[at..].iter().position(|w| *w == 0).unwrap();
        a[at..=at + end].to_vec()
    };
    let result = match function {
        Memcpy | Memmove => {
            a.copy_within(s..s + n, d);
            d as u32
        }
        Memset => {
            a[d..d + n].fill(0x8000_0001);
            d as u32
        }
        Strcpy => {
            let text = string(&a, s);
            a[d..d + text.len()].copy_from_slice(&text);
            d as u32
        }
        Strlen => string(&a, s).len() as u32 - 1,
        Strcmp => order(&string(&a, d), &string(&a, s)),
        Memcmp => order(&a[d..d + n], &a[s..s + n]),
    };
    a.into_iter().chain([result]).collect()
}

/// The calls with the distances `d` and `s` and the length `n`: `memmove` and the comparisons
/// on ranges that may overlap, `memcpy` and `strcpy` on ranges that do not meet, in both
/// orders.
fn calls(d: usize, s: usize, n: usize) -> Vec<Case> {
    let one = |function, d, s| Case { function, d, s, n };
    // the string of strcmp's first argument ends inside the array, at the second's end
    let mut all = vec![
        one(Memmove, d, s),
        one(Memcmp, d, s),
        one(Strcmp, d.min(s), s),
        one(Memcpy, d + 8 + n, s),
        one(Strcpy, d + 8 + n, s),
    ];
    if d + n < s + 8 {
        all.extend([one(Memcpy, d, s + 8), one(Strcpy, d, s + 8)]);
    }
    if s == 0 {
        all.extend([one(Memset, d, 0), one(Strlen, 0, d)]);
    }
    all
}

/// Every distance and length up to 7 words.
fn cases() -> Vec<Case> {
    (0..8 * 8 * 8)
        .flat_map(|k| calls(k / 64, k / 8 % 8, k % 8))
        .collect()
}

/// Runs every case with the library compiled with `flags` and compares it with its model.
fn compare(cases: &[Case], flags: [&str; 2]) {
    let o = sharc_cc::driver::parse_args(&flags.map(String::from)).unwrap();
    let src = format!("{}{}{DRIVER}", libsharc_rt::RT_C, libsharc_rt::STRING_C);
    let asm = sharc_cc::driver::to_asm(&src, "rt.c", &o).unwrap();
    let l = simrun::build_for(&asm, "_go", o.cpu).unwrap();
    let arena = l.sym("_arena");
    for c in cases {
        let args = [c.function as u32, c.d as u32, c.s as u32, c.n as u32].map(Val::W);
        let (words, on_stack) = simrun::layout(&args, &[Type::I32; 4], 4);
        let (result, _, _, s) = simrun::run(&l, &words, on_stack).unwrap();
        let after = (arena..arena + WORDS as u32).map(|a| s.read_dm32(a).unwrap());
        let got: Vec<u32> = after.chain([result]).collect();
        assert_eq!(got, model(c), "{flags:?}: {c:?}");
    }
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-475
#[test]
fn memory_and_string_functions_at_both_levels_on_both_processors() {
    let cases = cases();
    assert_eq!(cases.len(), 3544);
    for cpu in ["-mcpu=adsp-2146x", "-mcpu=adsp-2156x"] {
        for level in ["-Os", "-O2"] {
            compare(&cases, [level, cpu]);
        }
    }
}
