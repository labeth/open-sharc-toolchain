// ENGMODEL-OWNER-UNIT: FU-TC-CFRONT
//! Corpus of C snippets: every `tests/corpus/ok/*.c` must translate
//! without errors; every `tests/corpus/err/*.c` must fail with each
//! message given in a `// ERROR: text` comment.

use std::path::Path;

use cfront::{parse, Diag, Options};

fn files(dir: &str) -> Vec<std::path::PathBuf> {
    let d = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus")
        .join(dir);
    let mut v: Vec<_> = std::fs::read_dir(d)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "c"))
        .collect();
    v.sort();
    v
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn ok_corpus() {
    let mut fails = Vec::new();
    for f in files("ok") {
        let src = std::fs::read_to_string(&f).unwrap();
        let opts = Options {
            double: if src.contains("// OPTION: double64") {
                cfront::FloatFormat::F64
            } else {
                cfront::FloatFormat::F32
            },
            ..Default::default()
        };
        if let Err(e) = parse(&src, f.to_str().unwrap(), &opts) {
            fails.push(format!(
                "{}:\n{}",
                f.display(),
                e.iter()
                    .map(|d| d.to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            ));
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n\n"));
}

// TRLC-LINKS: REQ-TC-051
#[test]
fn err_corpus() {
    let mut fails = Vec::new();
    for f in files("err") {
        let src = std::fs::read_to_string(&f).unwrap();
        let want: Vec<&str> = src
            .lines()
            .filter_map(|l| l.split_once("// ERROR: ").map(|x| x.1.trim()))
            .collect();
        assert!(!want.is_empty(), "{}: no ERROR markers", f.display());
        match parse(&src, f.to_str().unwrap(), &Options::default()) {
            Ok(_) => fails.push(format!("{}: translated without errors", f.display())),
            Err(e) => fails.extend(missing_errors(&f, &want, &e)),
        }
    }
    assert!(fails.is_empty(), "{}", fails.join("\n"));
}

/// A failure for each wanted error message of `f` that no error of `e` contains.
fn missing_errors(f: &Path, want: &[&str], e: &[Diag]) -> Vec<String> {
    want.iter()
        .filter(|w| !e.iter().any(|d| d.is_error() && d.msg.contains(**w)))
        .map(|w| {
            format!(
                "{}: missing error '{w}', got {:?}",
                f.display(),
                e.iter().map(|d| d.to_string()).collect::<Vec<_>>()
            )
        })
        .collect()
}
