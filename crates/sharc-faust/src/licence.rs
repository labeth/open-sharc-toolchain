// ENGMODEL-OWNER-UNIT: FU-TC-BENCH
//! The licence gate (docs/faust.md, Licences): generated code carries the licences of the Faust
//! library functions it was built from (their `declare ... license` metadata, which Faust copies
//! into its output). Only code under the licences in [`ALLOWED`] is written; any other, or a
//! library function in no licence declaration and not in [`UNDECLARED`], stops the generator.

/// Licence strings Faust copies from the libraries' metadata that may enter generated code:
/// permissive, or the LGPL with the Faust exception, which frees the compiled code.
pub const ALLOWED: &[&str] = &["MIT-style STK-4.3 license", "LGPL with exception"];

/// The metadata keys of a licence: the libraries spell it both ways.
const KEYS: [&str; 2] = ["license", "licence"];

/// Library functions without their own `license` declaration whose licence was checked by hand
/// in the library source: the section header that covers them.
pub const UNDECLARED: &[(&str, &str)] = &[
    (
        "reverbs.lib/jcrev",
        "MIT-style STK-4.3 license (reverbs.lib, J. O. Smith's section header)",
    ),
    (
        "filters.lib/lowpass0_highpass1",
        "MIT-style STK-4.3 license (declared without the license key in filters.lib)",
    ),
];

/// A (key, value) pair: a metadata item, a licence note or a refusal.
pub type Pair = (String, String);

/// What the gate refused: (library function or metadata key, licence or reason), sorted.
#[derive(Debug)]
pub struct Refused(pub Vec<Pair>);

impl std::fmt::Display for Refused {
    // TRLC-LINKS: REQ-TC-055
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        for (k, v) in &self.0 {
            writeln!(f, "licence not allowed (docs/faust.md, Licences): {k}: {v}")?;
        }
        Ok(())
    }
}

const META: &str = "declare(m->metaInterface, \"";

// TRLC-LINKS: REQ-TC-055
/// A quoted string's text up to its closing quote (no escapes: `[^"]*`) and the rest after
/// the quote.
fn until_quote(s: &str) -> Option<(&str, &str)> {
    let q = s.find('"')?;
    Some((&s[..q], &s[q + 1..]))
}

// TRLC-LINKS: REQ-TC-055
/// Every `declare(m->metaInterface, "KEY", "VALUE")` of Faust's C metadata function.
pub fn metadata(code: &str) -> Vec<Pair> {
    let mut out = Vec::new();
    let mut rest = code;
    while let Some(k) = rest.find(META) {
        rest = &rest[k + META.len()..];
        let item = until_quote(rest).and_then(|(key, r)| {
            let r = r.strip_prefix(", \"")?;
            let (value, r) = until_quote(r)?;
            r.strip_prefix(')')?;
            Some((key.to_string(), value.to_string()))
        });
        out.extend(item);
    }
    out
}

// TRLC-LINKS: REQ-TC-055
/// `lib.lib/function` when `key` names a library function's metadata (`[a-z]+\.lib/[A-Za-z_0-9]+:`).
fn library_function(key: &str) -> Option<&str> {
    let lib = key.bytes().take_while(u8::is_ascii_lowercase).count();
    let rest = key[lib..].strip_prefix(".lib/").filter(|_| lib > 0)?;
    let name = rest
        .bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count();
    (name > 0 && rest[name..].starts_with(':')).then(|| &key[..lib + 5 + name])
}

// TRLC-LINKS: REQ-TC-055
/// Whether an entry declares a licence: by its key, or a function's whole entry is one
/// (`filters.lib/lowpass0_highpass1`, "MIT-style STK-4.3 license").
fn is_licence(key: &str, value: &str) -> bool {
    let bare = key.contains(".lib/") && !key.contains(':');
    let value = value.to_lowercase();
    KEYS.iter()
        .any(|k| key.ends_with(k) || (bare && value.contains(k)))
}

// TRLC-LINKS: REQ-TC-055
/// (licences by metadata key, library functions used, sorted) of the metadata.
fn library_metadata(code: &str) -> (Vec<Pair>, Vec<String>) {
    let meta = metadata(code);
    let mut licences: Vec<Pair> = Vec::new();
    for (k, v) in meta.iter().filter(|(k, v)| is_licence(k, v)) {
        match licences.iter_mut().find(|(k2, _)| k2 == k) {
            Some(slot) => slot.1.clone_from(v),
            None => licences.push((k.clone(), v.clone())),
        }
    }
    let mut used: Vec<String> = meta
        .iter()
        .filter_map(|(k, _)| library_function(k))
        .map(str::to_string)
        .collect();
    used.sort();
    used.dedup();
    (licences, used)
}

// TRLC-LINKS: REQ-TC-055
/// Sets the value of key `k` in `pairs` (appended when new).
fn set_pair(pairs: &mut Vec<Pair>, k: &str, v: &str) {
    match pairs.iter_mut().find(|(x, _)| x == k) {
        Some(slot) => v.clone_into(&mut slot.1),
        None => pairs.push((k.to_string(), v.to_string())),
    }
}

// TRLC-LINKS: REQ-TC-055
fn undeclared_note(f: &str) -> Option<&'static str> {
    UNDECLARED.iter().find(|(k, _)| *k == f).map(|(_, v)| *v)
}

// TRLC-LINKS: REQ-TC-055
/// The licences of the library code in `code` (sorted, then the hand-checked functions), or
/// what may not enter generated code.
pub fn check(code: &str) -> Result<Vec<Pair>, Refused> {
    let (licences, used) = library_metadata(code);
    let declared = |f: &str| {
        let lib = f.split('/').next().unwrap_or(f);
        let has = |k: String| licences.iter().any(|(x, _)| *x == k);
        KEYS.iter()
            .any(|key| has(format!("{f}:{key}")) || has(format!("{lib}/{key}")))
    };
    let mut bad: Vec<Pair> = licences
        .iter()
        .filter(|(_, v)| !ALLOWED.contains(&v.as_str()))
        .cloned()
        .collect();
    let why = "no licence declared and not checked by hand (UNDECLARED)";
    for f in used
        .iter()
        .filter(|f| !declared(f) && undeclared_note(f).is_none())
    {
        set_pair(&mut bad, f, why);
    }
    if !bad.is_empty() {
        bad.sort();
        return Err(Refused(bad));
    }
    let mut notes = licences;
    notes.sort();
    notes.dedup();
    notes.extend(
        used.iter()
            .filter_map(|f| undeclared_note(f).map(|n| (f.clone(), n.to_string()))),
    );
    Ok(notes)
}

// TRLC-LINKS: REQ-TC-055
/// The metadata of a SIR module (`; faust-sir declare("KEY", "VALUE")` lines, C escapes kept) in
/// the form of Faust's C metadata function, for [`check`].
pub fn sir_metadata_as_c(sir: &str) -> String {
    let items: Vec<String> = sir
        .lines()
        .filter_map(sir_declare)
        .map(|(k, v)| format!("declare(m->metaInterface, \"{k}\", \"{v}\")"))
        .collect();
    items.join("\n")
}

// TRLC-LINKS: REQ-TC-055
/// A C string literal's text with its escapes (`([^"\\]|\\.)*`) up to the closing quote, and
/// the rest after it.
fn escaped_until_quote(s: &str) -> Option<(&str, &str)> {
    let mut it = s.char_indices();
    while let Some((k, c)) = it.next() {
        match c {
            '"' => return Some((&s[..k], &s[k + 1..])),
            '\\' => {
                it.next()?;
            }
            _ => {}
        }
    }
    None
}

// TRLC-LINKS: REQ-TC-055
/// (key, value) of one `; faust-sir declare("KEY", "VALUE")` line.
fn sir_declare(line: &str) -> Option<(&str, &str)> {
    let r = line.strip_prefix("; faust-sir declare(\"")?;
    let (k, r) = escaped_until_quote(r)?;
    let (v, r) = escaped_until_quote(r.strip_prefix(", \"")?)?;
    (r == ")").then_some((k, v))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn meta(items: &[(&str, &str)]) -> String {
        items
            .iter()
            .map(|(k, v)| format!("\tm->declare(m->metaInterface, \"{k}\", \"{v}\");\n"))
            .collect()
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn allowed_licences_pass_with_notes() {
        let code = meta(&[
            ("filters.lib/lowpass:author", "Julius O. Smith III"),
            ("filters.lib/lowpass:license", "MIT-style STK-4.3 license"),
            ("maths.lib/license", "LGPL with exception"),
            ("maths.lib/name", "Faust Math Library"),
        ]);
        let notes = check(&code).unwrap();
        assert_eq!(notes.len(), 2);
        assert_eq!(notes[0].0, "filters.lib/lowpass:license");
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn gpl_and_undeclared_code_is_refused() {
        let code = meta(&[
            ("compressors.lib/FFcompressor_N_chan:license", "GPLv3"),
            ("analyzers.lib/amp_follower_ar:author", "Jonatan Liljedahl"),
        ]);
        let bad = check(&code).unwrap_err().0;
        assert_eq!(bad.len(), 2);
        assert_eq!(bad[0].0, "analyzers.lib/amp_follower_ar");
        assert_eq!(bad[1].1, "GPLv3");
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn both_spellings_and_names_with_capitals_are_seen() {
        let gpl = meta(&[
            ("envelopes.lib/license", "LGPL with exception"),
            ("envelopes.lib/parallelMax:licence", "GPL-3.0"),
        ]);
        let bad = check(&gpl).unwrap_err().0;
        let item = ("envelopes.lib/parallelMax:licence", "GPL-3.0");
        assert_eq!(bad, vec![(item.0.into(), item.1.into())]);
        let none = meta(&[("basics.lib/parallelMax:author", "a")]);
        assert_eq!(check(&none).unwrap_err().0[0].0, "basics.lib/parallelMax");
        let bare = meta(&[("basics.lib/f", "GPL-3.0 License")]);
        assert_eq!(check(&bare).unwrap_err().0[0].0, "basics.lib/f");
        assert!(check(&meta(&[("basics.lib/name", "Faust Basics")])).is_ok());
        let own = meta(&[("basics.lib/ifNc:licence", "MIT-style STK-4.3 license")]);
        assert_eq!(check(&own).unwrap().len(), 1);
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn hand_checked_functions_are_noted() {
        let code = meta(&[("reverbs.lib/jcrev:author", "Julius O. Smith III")]);
        let notes = check(&code).unwrap();
        assert_eq!(
            notes,
            vec![(UNDECLARED[0].0.into(), UNDECLARED[0].1.into())]
        );
    }

    // TRLC-LINKS: REQ-TC-055
    #[test]
    fn sir_metadata_keeps_escapes() {
        let sir = "; faust-sir declare(\"a\\\"b\", \"c\")\n; other\n";
        assert_eq!(
            sir_metadata_as_c(sir),
            "declare(m->metaInterface, \"a\\\"b\", \"c\")"
        );
    }
}
