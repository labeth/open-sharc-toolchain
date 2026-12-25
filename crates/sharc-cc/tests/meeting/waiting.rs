// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Random functions that hold more words than there are registers, in a loop that is stopped
//! from outside or never. What such a loop does not store in the source belongs to whoever
//! stops it.

use super::Rng;

/// What happens to kept value `k`: its load, its part of a round, and its store.
fn kept_value(rng: &mut Rng, (k, kept): (u64, u64), base: &str) -> [String; 3] {
    let (other, by) = (rng.below(kept), 1 + rng.below(5));
    let round = match rng.below(8) {
        0 => String::new(),
        1 => format!("if (k{other} & 1) k{k} += {by};\n"),
        2 => format!("k{k} ^= k{other} + {by};\n"),
        _ => format!("k{k} = k{k} * {by} + k{other};\n"),
    };
    let store = match rng.below(12) {
        0 => String::new(),
        1 => format!("if (a > 2) {base}[{k}] = k{k};\n"),
        _ => format!("{base}[{k}] = k{k};\n"),
    };
    [format!("T k{k} = {base}[{k}];\n"), round, store]
}

/// The head of the loop, a way out in its middle, and its end.
fn waiting_loop(rng: &mut Rng) -> [&'static str; 3] {
    match rng.below(5) {
        0 => ["while (1)", "if (r == 0) break;\n", ""],
        1 => ["for (c = 0; c < n; )", "", ""],
        2 => ["do", "", " while (!stop);"],
        _ => ["while (!stop)", "", ""],
    }
}

/// The C of waiting function number `seed`, with the arguments of [`super::function`]'s.
pub fn waiting(seed: u64) -> String {
    let rng = &mut Rng::new(seed ^ 0x3A17);
    let kept = 14 + rng.below(12);
    let base = rng.pick(&["p", "q", "g"]);
    let parts: Vec<_> = (0..kept)
        .map(|k| kept_value(rng, (k, kept), base))
        .collect();
    let [before, mut round, after] =
        [0, 1, 2].map(|n| parts.iter().map(|p| p[n].as_str()).collect::<String>());
    if rng.once_in(3) {
        let (at, x) = (rng.below(kept), rng.below(kept));
        round += &format!("if ((c & 3) == 2) {base}[{at}] = k{x};\n");
    }
    if rng.once_in(3) {
        let (x, y) = (rng.below(kept), rng.below(kept));
        round = format!("for (int u = 0; u < 9; u++) k{x} += k{y} >> 1;\n{round}");
    }
    let see = rng.pick(&["", "seen = c;\n"]);
    let [head, leave, end] = waiting_loop(rng);
    let sum: Vec<String> = (0..kept).map(|k| format!("k{k}")).collect();
    format!(
        "typedef unsigned T;\ntypedef T P;\nT st[64], out[64];\nvolatile int stop, seen;\n\
         T f(P *p, P *q, P *g, int *r, int n, int a, int z)\n{{\nunsigned c = 0;\n\
         {before}{head} {{\n{round}{see}{leave}c++;\n}}{end}\n{after}return {};\n}}\n",
        sum.join(" + ")
    )
}
