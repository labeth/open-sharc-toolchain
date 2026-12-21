// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! The kernel search cache of the `sharc-cc` command (REQ-TC-1400, docs/design/clocking.md
//! 4.25): by default it is kept per user (`$XDG_CACHE_HOME/sharc-cc/ksyn-cache`), and a
//! compile that replays it writes the listing a cold compile writes. `-fno-kernel-cache` and
//! `SIR_CLOCK_CACHE=0` write no cache, `-fkernel-cache=FILE` writes that file, a damaged or
//! truncated file is a miss, and a cache directory that cannot be written leaves the build as
//! without a cache. The band program of the clocking tests, its kernel kept
//! (`SIR_CLOCK_UNPROFILED=call`, clock_default.rs), compiled by the command in a directory
//! of the test's own, with `HOME` and `XDG_CACHE_HOME` there too.

mod clockk_bands;
mod simrun;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The listing and standard error of `sharc-cc -S -O2 f.sir` in `dir` with the per-user
/// cache in `xdg`, the extra arguments `args` and environment `env`.
fn compile((dir, xdg): (&Path, &Path), args: &[&str], env: &[(&str, &str)]) -> (String, String) {
    let out = dir.join("f.s");
    let _ = std::fs::remove_file(&out);
    let mut c = Command::new(env!("CARGO_BIN_EXE_sharc-cc"));
    for (k, _) in std::env::vars() {
        if k.starts_with("SIR_CLOCK") {
            c.env_remove(k);
        }
    }
    let o = c
        .env("SIR_CLOCK_UNPROFILED", "call")
        .env("HOME", dir)
        .env("XDG_CACHE_HOME", xdg)
        .envs(env.iter().copied())
        .args(["-S", "-O2"])
        .args(args)
        .arg(dir.join("f.sir"))
        .arg("-o")
        .arg(&out)
        .output()
        .expect("run sharc-cc");
    let err = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(o.status.success(), "{err}");
    (std::fs::read_to_string(&out).expect("listing"), err)
}

/// The per-user cache file under `xdg`.
fn user_file(xdg: &Path) -> PathBuf {
    xdg.join("sharc-cc").join("ksyn-cache")
}

// TRLC-LINKS: REQ-TC-1400
#[test]
fn a_warm_cache_gives_the_cold_listing() {
    let dir = std::env::temp_dir().join(format!("sharc-cc-kcache-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("dir");
    std::fs::write(dir.join("f.sir"), clockk_bands::module("pm").to_string()).expect("write");
    let x = |n: &str| dir.join(n);

    // Cold: no cache, by the option or by the setting.
    let (cold, cold_err) = compile((&dir, &x("off")), &["-fno-kernel-cache"], &[]);
    assert!(cold.contains("_ckf_"), "no kernel bound:\n{cold}");
    let (off, _) = compile((&dir, &x("off")), &[], &[("SIR_CLOCK_CACHE", "0")]);
    assert_eq!(off, cold);
    assert!(!x("off").exists(), "an opted-out compile made a cache");

    // The per-user default: written cold, replayed warm, the same listing; the warm
    // compile adds nothing.
    let (first, _) = compile((&dir, &x("user")), &[], &[]);
    assert_eq!(first, cold);
    let file = user_file(&x("user"));
    let len = std::fs::metadata(&file).expect("the per-user cache").len();
    assert!(len > 0);
    let (warm, warm_err) = compile((&dir, &x("user")), &[], &[]);
    assert_eq!(warm, cold);
    assert_eq!(warm_err, cold_err);
    assert_eq!(std::fs::metadata(&file).expect("cache").len(), len);

    // A file named by the option or the setting, over the default.
    let named = x("named");
    let arg = format!("-fkernel-cache={}", named.display());
    assert_eq!(compile((&dir, &x("other")), &[&arg], &[]).0, cold);
    assert!(std::fs::metadata(&named).expect("the named cache").len() > 0);
    let set = x("set").display().to_string();
    assert_eq!(
        compile((&dir, &x("other")), &[], &[("SIR_CLOCK_CACHE", &set)]).0,
        cold
    );
    assert!(x("set").exists() && !x("other").exists());

    // A damaged file (every line changed, the last cut short) is a miss.
    let text = std::fs::read_to_string(&file).expect("cache");
    let bad: String = text.lines().map(|l| format!("{l}0\n")).collect();
    std::fs::write(&file, &bad[..bad.len() - 7]).expect("damage");
    assert_eq!(compile((&dir, &x("user")), &[], &[]).0, cold);
    assert!(std::fs::metadata(&file).expect("cache").len() > len);

    // A cache directory that cannot be written: the build as without a cache.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let ro = x("ro");
        std::fs::create_dir_all(&ro).expect("dir");
        std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o555)).expect("chmod");
        let (l, err) = compile((&dir, &ro), &[], &[]);
        assert_eq!(l, cold);
        assert_eq!(err, cold_err);
        std::fs::set_permissions(&ro, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
