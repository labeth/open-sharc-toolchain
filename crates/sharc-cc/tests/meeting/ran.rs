// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! What a call of a random function does: its result, the memory it leaves and the words it
//! reaches, in the interpreter; and how two such runs differ.

use super::{calls, contents, Call, MIDDLE, OWN, OWN_WORDS, WORDS};
use sir::interp::{Interp, Touched, Val};
use sir::{Module, Space};
use std::collections::BTreeSet;

/// Where the array lies, away from the module's own data.
pub const ARRAY: u32 = 0x0020_0000;
/// Steps after which a function as lowered counts as endless.
pub const FUEL: u64 = 20_000;

/// What a call leaves: the result, and the words of the array that are not zero; the function's
/// own arrays follow it.
pub type Left = (u32, Vec<(u32, u32)>);

/// What a call leaves, and the words it stores and those it loads, numbered in the same way.
pub struct Ran {
    /// Whether the call ended; the rest of a call that did not is what it did so far.
    pub ended: bool,
    pub left: Left,
    pub stored: BTreeSet<u32>,
    pub loaded: BTreeSet<u32>,
}

/// Most words between two of one array that a run may read past.
const NEAR: u32 = 200;

impl Ran {
    /// The first word that only `got` stores, or that it loads outside the words that this run
    /// reaches near there. The function's own arrays may be loaded anywhere.
    fn trespass(&self, got: &Ran) -> Option<String> {
        let place = |k: u32| i64::from(k) - i64::from(MIDDLE);
        if let Some(k) = got.stored.difference(&self.stored).next() {
            return Some(format!("stores [{}]", place(*k)));
        }
        let reached: BTreeSet<u32> = self.loaded.union(&self.stored).copied().collect();
        let inside = |k: u32| {
            let (below, above) = (reached.range(..=k).next_back(), reached.range(k..).next());
            matches!((below, above), (Some(a), Some(b)) if b - a <= NEAR)
        };
        let shared = got.loaded.range(..WORDS);
        let outside = shared.into_iter().find(|k| !inside(**k));
        outside.map(|k| format!("loads [{}]", place(*k)))
    }
}

/// One bit pattern for every NaN: which operand's a NaN sum has is not fixed.
pub fn quiet(float: bool, x: u32) -> u32 {
    match float && f32::from_bits(x).is_nan() {
        true => f32::NAN.to_bits(),
        false => x,
    }
}

/// Runs `f` for call `c` with `fuel` steps; `None` when they are not enough.
pub fn run(m: &Module, (float, c): (bool, &Call), fuel: u64) -> Ran {
    let mut it = Interp::new(m);
    it.fuel = fuel;
    let (shared, own) = contents(float, c);
    for (k, x) in shared {
        it.mem(Space::Dm).write(ARRAY + k, x);
    }
    let arrays = OWN.map(|name| it.addr_of(&format!("_{name}")).expect("an array"));
    for (k, x) in arrays.iter().flat_map(|a| (*a..).zip(&own)) {
        it.mem(Space::Dm).write(k, *x);
    }
    it.touched = Some(Touched::default());
    let at = |p: i32| Val::W((ARRAY + MIDDLE).wrapping_add_signed(p));
    let [p, q, g, r] = c.places.map(at);
    let numbers = [c.n, c.a, c.z].map(Val::i32);
    let args: Vec<Val> = [p, q, g, r].into_iter().chain(numbers).collect();
    let result = match it.call("_f", &args) {
        Ok(v) => Some(v.expect("f returns a value")),
        Err(_) if it.fuel == 0 => None,
        Err(e) => panic!("interpreter: {e}"),
    };
    let touched = it.touched.take().unwrap();
    let memory = it.mem(Space::Dm);
    let own = arrays.into_iter().flat_map(|a| a..a + OWN_WORDS);
    let places: Vec<u32> = (ARRAY..ARRAY + WORDS).chain(own).collect();
    let among = |set: &BTreeSet<(Space, u32)>| {
        let numbered = (0..).zip(&places);
        let hit = numbered.filter(|(_, at)| set.contains(&(Space::Dm, **at)));
        hit.map(|(k, _)| k).collect()
    };
    let (stored, loaded) = (among(&touched.stored), among(&touched.loaded));
    let words = (0..).zip(places.iter().map(|at| quiet(float, memory.read(*at))));
    let words = words.filter(|w| w.1 != 0).collect();
    Ran {
        ended: result.is_some(),
        left: (result.map_or(0, |v| quiet(float, v.w())), words),
        stored,
        loaded,
    }
}

/// The calls of a function that end, or all for one that waits, and what each does.
pub struct Reference {
    pub float: bool,
    pub calls: Vec<(Call, Ran)>,
}

impl Reference {
    /// The calls of function `seed` in its text `c`, as its lowered form `m` runs them.
    pub fn new(m: &Module, (seed, c): (u64, &str)) -> Reference {
        let float = c.starts_with("typedef float");
        let all = calls(seed, c.contains("union")).into_iter();
        let ran = all.map(|call| (call, run(m, (float, &call), FUEL)));
        Reference {
            float,
            calls: ran
                .filter(|(_, ran)| ran.ended || c.contains("stop"))
                .collect(),
        }
    }

    /// The first call for which `again` does something else; it gets the call and whether it
    /// ends.
    pub fn fault(&self, again: impl Fn(&Call, bool) -> Ran) -> Option<String> {
        self.calls.iter().find_map(|(c, right)| {
            let got = again(c, right.ended);
            let how = match (right.ended, got.ended) {
                (true, false) => "does not end".into(),
                (false, true) => "ends".into(),
                (true, _) if got.left != right.left => difference(&right.left, &got.left),
                _ => right.trespass(&got)?,
            };
            Some(format!("{c:?}: {how}"))
        })
    }
}

/// What is not `right`: the result, and words by their place from the middle of the array.
fn difference(right: &Left, got: &Left) -> String {
    let only = |a: &Left, b: &Left| -> Vec<String> {
        let words = a.1.iter().filter(|w| !b.1.contains(w)).take(6);
        words
            .map(|(k, x)| format!("[{}]={x:#x}", i64::from(*k) - i64::from(MIDDLE)))
            .collect()
    };
    let (want, have) = (only(right, got), only(got, right));
    format!("right {:#x} {want:?}, got {:#x} {have:?}", right.0, got.0)
}
