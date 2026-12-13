// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! SHARC+ compile time against the ADSP-2146x time (REQ-TC-260), `sharc-faust compile-ratio`.
//!
//! Each times file has one line per compile: `NAME CPU SET rc=N WALL USER` (CPU adsp-2156x or
//! adsp-2146x, USER the user CPU seconds; later files override earlier ones for the same
//! compile). Every SHARC+ compile whose ADSP-2146x twin (same NAME and SET) is listed is checked
//! against FACTOR times the twin's user time plus PLUS seconds.

use std::collections::BTreeMap;

pub const USAGE: &str =
    "usage: sharc-faust compile-ratio TIMES... [--factor 3] [--plus 2] [--top N]";

/// (name, cpu, set) -> user seconds.
pub type Times = BTreeMap<(String, String, String), f64>;

// TRLC-LINKS: REQ-TC-260
/// Adds the compiles of one times file (`NAME CPU SET rc=N WALL USER` lines) to `times`.
pub fn load(text: &str, times: &mut Times) -> Result<(), String> {
    for line in text.lines() {
        let p: Vec<&str> = line.split_whitespace().collect();
        if p.len() >= 6 {
            let user = p[5]
                .parse()
                .map_err(|_| format!("bad user time in: {line}"))?;
            times.insert((p[0].into(), p[1].into(), p[2].into()), user);
        }
    }
    Ok(())
}

/// One SHARC+ compile against its twin.
#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    /// The SHARC+ time over the bound.
    pub ratio: f64,
    pub name: String,
    pub set: String,
    pub plus: f64,
    pub twin: f64,
}

// TRLC-LINKS: REQ-TC-260
/// Every SHARC+ compile with a twin, largest ratio to the bound first.
pub fn pairs(times: &Times, factor: f64, plus: f64) -> Vec<Row> {
    let mut rows: Vec<Row> = times
        .iter()
        .filter(|((_, cpu, _), _)| cpu == "adsp-2156x")
        .filter_map(|((name, _, set), &user)| {
            let twin = *times.get(&(name.clone(), "adsp-2146x".into(), set.clone()))?;
            Some(Row {
                ratio: user / (factor * twin + plus),
                name: name.clone(),
                set: set.clone(),
                plus: user,
                twin,
            })
        })
        .collect();
    rows.sort_by(|a, b| {
        (b.ratio, &b.name, &b.set)
            .partial_cmp(&(a.ratio, &a.name, &a.set))
            .unwrap_or(std::cmp::Ordering::Equal)
    });
    rows
}

/// The options of `compile-ratio`: (factor, plus, top) and the times files.
struct Opts {
    factor: f64,
    plus: f64,
    top: usize,
    files: Vec<String>,
}

// TRLC-LINKS: REQ-TC-260
fn number<T: std::str::FromStr>(opt: &str, v: Option<String>) -> Result<T, String> {
    v.and_then(|x| x.parse().ok())
        .ok_or_else(|| format!("{opt}: a number"))
}

// TRLC-LINKS: REQ-TC-260
fn parse(args: Vec<String>) -> Result<Opts, String> {
    let mut o = Opts {
        factor: 3.0,
        plus: 2.0,
        top: 10,
        files: Vec::new(),
    };
    let mut it = args.into_iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--factor" => o.factor = number(&a, it.next())?,
            "--plus" => o.plus = number(&a, it.next())?,
            "--top" => o.top = number(&a, it.next())?,
            _ if a.starts_with('-') => return Err(USAGE.into()),
            _ => o.files.push(a),
        }
    }
    if o.files.is_empty() {
        return Err(USAGE.into());
    }
    Ok(o)
}

// TRLC-LINKS: REQ-TC-260
/// The report of `compile-ratio` and whether a compile is over the bound.
pub fn main(args: Vec<String>) -> Result<(String, bool), String> {
    let o = parse(args)?;
    let mut times = Times::new();
    for f in &o.files {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
        load(&text, &mut times)?;
    }
    let rows = pairs(&times, o.factor, o.plus);
    let mut s = String::new();
    for r in rows.iter().take(o.top) {
        s += &format!(
            "{:.2} {:<48} {:<5} SHARC+ {:7.1} s  ADSP-2146x {:7.1} s\n",
            r.ratio, r.name, r.set, r.plus, r.twin
        );
    }
    let over = rows.iter().filter(|r| r.ratio > 1.0).count();
    let g = |x| crate::difftest::compare::fmt_g(x, 6);
    s += &format!(
        "compiles {}, over {} x + {} s: {over}\n",
        rows.len(),
        g(o.factor),
        g(o.plus)
    );
    Ok((s, over > 0))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-260
    #[test]
    fn twins_and_bound() {
        let mut t = Times::new();
        load(
            "a adsp-2146x O2 rc=0 1.0 1.0\na adsp-2156x O2 rc=0 6.0 6.0\n\
             b adsp-2156x O2 rc=0 9.0 9.0\nshort line\n",
            &mut t,
        )
        .unwrap();
        let rows = pairs(&t, 3.0, 2.0);
        assert_eq!(rows.len(), 1, "b has no twin");
        assert_eq!(rows[0].ratio, 6.0 / 5.0);
    }
}
