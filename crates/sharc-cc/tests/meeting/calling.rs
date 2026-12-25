// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Random functions with a loop that reads words, calls a function that may write them, and only
//! then uses what it read: often behind a test of products with factors that stay the same in
//! every round. A read has to stay on its side of the call.

use super::Rng;

/// A calculation of a few steps with the value read and the round, enough of them to be worth a
/// test that leaves them out.
fn mixed(rng: &mut Rng, x: &str) -> String {
    (0..3 + rng.below(4)).fold(x.to_string(), |value, _| match rng.below(5) {
        0 => format!("(({value} ^ c) + {})", rng.below(9)),
        1 => format!("({value} + ({x} >> {}))", 1 + rng.below(3)),
        2 => format!("({value} ^ ({x} << 1))"),
        3 => format!("(({value} + c) ^ {})", 1 + rng.below(9)),
        _ => format!("({value} - {})", rng.below(9)),
    })
}

/// The C of calling function number `seed`, with the arguments of [`super::function`]'s.
pub fn calling(seed: u64) -> String {
    let rng = &mut Rng::new(seed ^ 0xCA77);
    let words = [
        "p[0]",
        "p[1]",
        "q[0]",
        "q[c]",
        "g[c & 3]",
        "st[3]",
        "out[c & 7]",
    ];
    let (read, changed) = (rng.pick(&words), rng.pick(&words));
    let changed = if rng.once_in(2) { read } else { changed };
    let own = rng.pick(&["", "st[3] ^= by;\n", "out[1]++;\n"]);
    let call = format!("change(&{changed}, {});\n", rng.pick(&["1", "c"]));
    let (first, then) = match rng.below(4) {
        0 => (call, String::new()),
        1 => (String::new(), format!("if (c & 1) {call}")),
        _ => (String::new(), call),
    };
    let [one, other] = [0; 2].map(|_| mixed(rng, "x"));
    let [to, too] = [0; 2].map(|_| rng.pick(&words));
    let test = rng.pick(&["u | v", "u || v", "u + v", "u"]);
    let step = rng.pick(&["c++", "c += 2"]);
    format!(
        "typedef unsigned T;\ntypedef T P;\nT st[64], out[64];\n\
         __attribute__((noinline)) void change(T *x, T by)\n{{\n*x += by + 100;\n{own}}}\n\
         T f(P *p, P *q, P *g, int *r, int n, int a, int z)\n{{\n\
         T h = r[1] & 1, s = 0;\nfor (int c = 0; c < n; {step}) {{\n\
         {first}T x = {read};\n{then}T u = {one} * a;\nT v = {other} * h;\n\
         if ({test}) {{\n{to} += u;\n{too} ^= v;\ns++;\n}}\n}}\nreturn s;\n}}\n"
    )
}
