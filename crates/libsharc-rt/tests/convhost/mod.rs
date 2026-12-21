// ENGMODEL-OWNER-UNIT: FU-TC-RT
//! The conversion core of libsharc-rt (`libsharc_rt::LIBC_HOST`, integer C only) built with
//! the system `cc` into `harness.c`, which answers one request line with one result line. A
//! missing `cc` is an error.
#![allow(dead_code)]

use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;

/// Builds the harness once per test process; returns its path.
pub fn harness() -> PathBuf {
    static H: OnceLock<PathBuf> = OnceLock::new();
    H.get_or_init(build).clone()
}

fn build() -> PathBuf {
    let dir =
        PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("convhost-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let mut args: Vec<String> = ["-O2", "-std=gnu11", "-w"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    std::fs::write(dir.join("libc.h"), libsharc_rt::LIBC_H).unwrap();
    for (file, src) in libsharc_rt::LIBC {
        if libsharc_rt::LIBC_HOST.contains(file) {
            let p = dir.join(file);
            std::fs::write(&p, src).unwrap();
            args.push(p.display().to_string());
        }
    }
    let h = dir.join("harness.c");
    std::fs::write(&h, include_str!("harness.c")).unwrap();
    args.push(h.display().to_string());
    let exe = dir.join("harness");
    args.extend([
        format!("-I{}", dir.display()),
        "-o".into(),
        exe.display().to_string(),
        "-lm".into(),
    ]);
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let out = Command::new(&cc)
        .args(&args)
        .output()
        .unwrap_or_else(|e| panic!("the conversion host tests need a C compiler ({cc}): {e}"));
    assert!(
        out.status.success(),
        "host build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    exe
}

/// Sends every request line and returns the answers, in order.
pub fn run(requests: &[String]) -> Vec<String> {
    let mut child = Command::new(harness())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let text: String = requests.iter().map(|r| format!("{r}\n")).collect();
    let writer = std::thread::spawn(move || {
        stdin.write_all(text.as_bytes()).unwrap();
    });
    let out = BufReader::new(child.stdout.take().unwrap());
    let lines: Vec<String> = out.lines().map(|l| l.unwrap()).collect();
    writer.join().unwrap();
    assert!(child.wait().unwrap().success());
    assert_eq!(
        lines.len(),
        requests.len(),
        "harness answered too few lines"
    );
    lines
}
