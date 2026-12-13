// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! Word comparisons and verdicts of the differential test, and the number formats of its
//! report.

use crate::json::Value;

/// Flag sets whose words must equal the x86 oracle's bit for bit.
pub const EXACT_SETS: &[&str] = &["O2", "Os"];
/// Verdicts of a run whose words were compared without a failure (`differs`: fast math,
/// beyond `close`).
pub const PASSING: &[&str] = &["exact", "close", "differs"];

// TRLC-LINKS: REQ-TC-070
fn as_float(w: u32) -> f64 {
    f64::from(f32::from_bits(w))
}

// TRLC-LINKS: REQ-TC-070
fn is_nan(w: u32) -> bool {
    (w & 0x7F80_0000) == 0x7F80_0000 && (w & 0x7F_FFFF) != 0
}

// TRLC-LINKS: REQ-TC-070
/// Equal words; any two NaNs are equal.
pub fn same(g: u32, r: u32) -> bool {
    g == r || (is_nan(g) && is_nan(r))
}

// TRLC-LINKS: REQ-TC-070
/// The error of word g against reference word r (infinite if either is not finite).
fn word_error(g: u32, r: u32) -> f64 {
    if same(g, r) {
        return 0.0;
    }
    let d = (as_float(g) - as_float(r)).abs();
    if d.is_finite() {
        d
    } else {
        f64::INFINITY
    }
}

// TRLC-LINKS: REQ-TC-070
fn finite_peak(words: &[u32]) -> f64 {
    words
        .iter()
        .map(|&w| as_float(w))
        .filter(|x| x.is_finite())
        .map(f64::abs)
        .fold(0.0, f64::max)
}

// TRLC-LINKS: REQ-TC-070
fn relative(err: f64, peak: f64) -> f64 {
    if peak > 0.0 {
        err / peak
    } else if err != 0.0 {
        f64::INFINITY
    } else {
        0.0
    }
}

// TRLC-LINKS: REQ-TC-070
/// Differing words, first differing index, max abs error, its ratio to the reference peak,
/// and the NaN/infinity words of each side (`diff`, `first`, `abs`, `rel`, `peak`,
/// `nonfinite`). The two must have the same length.
pub fn compare(got: &[u32], reference: &[u32]) -> Result<Value, String> {
    if got.len() != reference.len() {
        return Err(format!(
            "word counts differ: {} against {}",
            got.len(),
            reference.len()
        ));
    }
    let pairs = || got.iter().zip(reference).map(|(&g, &r)| (g, r));
    let diffs: Vec<usize> = pairs()
        .enumerate()
        .filter(|(_, (g, r))| !same(*g, *r))
        .map(|(k, _)| k)
        .collect();
    let err = pairs().map(|(g, r)| word_error(g, r)).fold(0.0, f64::max);
    let peak = finite_peak(reference);
    let nonfinite = |v: &[u32]| v.iter().filter(|&&w| !as_float(w).is_finite()).count();
    let num = |x: usize| Value::Num(x as f64);
    Ok(Value::Obj(vec![
        ("diff".into(), num(diffs.len())),
        (
            "first".into(),
            diffs.first().map_or(Value::Null, |&k| num(k)),
        ),
        ("abs".into(), Value::Num(err)),
        ("rel".into(), Value::Num(relative(err, peak))),
        ("peak".into(), Value::Num(peak)),
        (
            "nonfinite".into(),
            Value::Arr(vec![num(nonfinite(got)), num(nonfinite(reference))]),
        ),
    ]))
}

// TRLC-LINKS: REQ-TC-070
/// A number member of a comparison (0 when missing).
pub fn field(c: &Value, k: &str) -> f64 {
    c.get(k).and_then(Value::as_f64).unwrap_or(0.0)
}

// TRLC-LINKS: REQ-TC-070
/// `exact`, or for an exact set `MISMATCH`; for `fast`, `close` when within 1e-4 of the peak or
/// within 10 times the program's sensitivity to rounding (`sens`: what fast math does on x86,
/// or binary32 against binary64), else `differs`.
pub fn verdict(flagset: &str, c: &Value, sens: f64) -> &'static str {
    if field(c, "diff") == 0.0 {
        "exact"
    } else if EXACT_SETS.contains(&flagset) {
        "MISMATCH"
    } else if field(c, "rel") <= f64::max(1e-4, 10.0 * sens) {
        "close"
    } else {
        "differs"
    }
}

// TRLC-LINKS: REQ-TC-527
/// The verdict of a failed sharc-bench run from its message: CRASH (sharc-bench's crash
/// detector, a simulator stop, an exit code other than main's), TIMEOUT (the simulator's
/// instruction limit), NOFIT (the program does not fit the processor's memory map: a linker
/// region overflow) or FAIL (anything else: a compile or link error).
pub fn failure(err: &str) -> &'static str {
    if err.contains("crash: ") || err.contains("stopped: ") {
        return "CRASH";
    }
    if err.contains("timeout at pc") {
        return "TIMEOUT";
    }
    let overflow = err.match_indices("region ").any(|(k, m)| {
        let r = &err[k + m.len()..];
        let n = r.chars().take_while(|c| crate::text::is_word(*c)).count();
        n > 0 && r[n..].starts_with(" overflow")
    });
    if overflow {
        "NOFIT"
    } else {
        "FAIL"
    }
}

// TRLC-LINKS: REQ-TC-070
/// A decimal without trailing zeros after its point (and without the point then).
fn trim_zeros(s: &str) -> &str {
    match s.contains('.') {
        true => s.trim_end_matches('0').trim_end_matches('.'),
        false => s,
    }
}

// TRLC-LINKS: REQ-TC-070
/// C's `%.Pg` of a finite, non-zero `x`.
fn fmt_g_finite(x: f64, p: usize) -> String {
    let sci = format!("{:.*e}", p - 1, x);
    let (mant, exp) = sci.split_once('e').unwrap_or((&sci, "0"));
    let exp: i32 = exp.parse().unwrap_or(0);
    if exp < -4 || exp >= p as i32 {
        let sign = if exp < 0 { '-' } else { '+' };
        return format!("{}e{sign}{:02}", trim_zeros(mant), exp.abs());
    }
    let decimals = usize::try_from(p as i32 - 1 - exp).unwrap_or(0);
    trim_zeros(&format!("{x:.decimals$}")).to_string()
}

// TRLC-LINKS: REQ-TC-070
/// C's `%.Pg`.
pub fn fmt_g(x: f64, p: usize) -> String {
    match x {
        _ if x.is_nan() => "nan".into(),
        f64::INFINITY => "inf".into(),
        f64::NEG_INFINITY => "-inf".into(),
        0.0 => "0".into(),
        _ => fmt_g_finite(x, p.max(1)),
    }
}

// TRLC-LINKS: REQ-TC-070
/// A comparison in the report: `0`, or the error, its ratio to the peak and the word count.
pub fn fmt_err(c: &Value) -> String {
    if field(c, "diff") == 0.0 {
        return "0".into();
    }
    format!(
        "{} (rel {}, {} words)",
        fmt_g(field(c, "abs"), 2),
        fmt_g(field(c, "rel"), 2),
        field(c, "diff")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn g_format_is_cs() {
        let cases = [
            (0.000123456, "0.00012"),
            (1.0, "1"),
            (12.5, "12"),
            (123.0, "1.2e+02"),
            (0.0000123, "1.2e-05"),
            (0.5, "0.5"),
            (9.96, "10"),
            (f64::INFINITY, "inf"),
        ];
        for (x, s) in cases {
            assert_eq!(fmt_g(x, 2), s, "{x}");
        }
    }

    // TRLC-LINKS: REQ-TC-070
    #[test]
    fn nans_are_equal_and_errors_relative() {
        let nan1 = 0x7FC0_0000;
        let nan2 = 0xFFC0_0001;
        let c = compare(&[nan1, 0x3F80_0000], &[nan2, 0x4000_0000]).unwrap();
        let fields = ["diff", "first", "abs", "rel"].map(|k| field(&c, k));
        assert_eq!(fields, [1.0, 1.0, 1.0, 0.5]);
        let verdicts = [verdict("O2", &c, 0.0), verdict("fast", &c, 0.1)];
        assert_eq!(verdicts, ["MISMATCH", "close"]);
        assert!(compare(&[1], &[]).is_err());
    }

    // TRLC-LINKS: REQ-TC-527
    #[test]
    fn failures() {
        assert_eq!(failure("sharc-bench: crash: fetch at 0x0"), "CRASH");
        assert_eq!(failure("timeout at pc 0x90000"), "TIMEOUT");
        assert_eq!(failure("region seg_dmda overflow by 12 words"), "NOFIT");
        assert_eq!(failure("error: x"), "FAIL");
    }
}
