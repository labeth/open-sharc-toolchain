// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! `-fprofile-use=FILE` (crate::profile): functions the profile shows running are compiled
//! for speed, the rest for size, explicit attributes win; `@stem` qualifiers for static
//! functions; `-fprofile-hot-call` on the per-call maximum; `-Werror=profile` for stale lines.

use sharc_cc::driver::parse_args;

const SRC: &str = r#"
float a[64], b[64];
float dot(int n) { float s = 0; for (int k = 0; k < n; k++) s += a[k] * b[k]; return s; }
static float report(int n) { float s = 0; for (int k = 0; k < n; k++) s += a[k]; return s; }
float load(int n) { float s = 0; for (int k = 0; k < n; k++) s += b[k]; return s; }
__attribute__((cold)) float pinned(int n) { return dot(n); }
float user(int n) { return report(n) + pinned(n); }
"#;

fn sir_with(profile: &str, extra: &[&str]) -> Result<sir::Module, String> {
    let dir = std::env::temp_dir().join(format!("sharc-cc-profile-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("p{}.txt", extra.len()));
    std::fs::write(&path, profile).unwrap();
    let mut args: Vec<String> = vec![format!("-fprofile-use={}", path.display())];
    args.extend(extra.iter().map(|s| s.to_string()));
    args.extend(["-S".to_string(), "blk.c".to_string()]);
    let o = parse_args(&args)?;
    sharc_cc::c_to_sir(SRC, "dir/blk.c", &o)
}

// TRLC-LINKS: REQ-TC-052, REQ-TC-391
#[test]
fn profile_marks_hot_functions() {
    let p = "# sharc-profile v1\n_dot 5000 16 400\n_report@blk 300 16 20\n_report@other 0\n_pinned 900\n_load 40 1 40\n";
    let m = sir_with(p, &["-fprofile-hot=100"]).unwrap();
    let size = |n: &str| m.func(n).unwrap().attrs.opt_size;
    for (f, small, why) in [
        ("_dot", false, "hot"),
        ("_report", false, "the qualified line of this file counts"),
        ("_load", true, "below the threshold"),
        ("_user", true, "not in the profile"),
        ("_pinned", true, "explicit cold wins"),
    ] {
        assert_eq!(size(f), small, "{f}: {why}");
    }
    // A large single call makes a function hot.
    let m = sir_with(p, &["-fprofile-hot=100", "-fprofile-hot-call=30"]).unwrap();
    assert!(!m.func("_load").unwrap().attrs.opt_size);
}

// TRLC-LINKS: REQ-TC-391
#[test]
fn stale_profile_lines() {
    let p = "_gone@blk 10\n_dot 10\n";
    assert!(sir_with(p, &[]).is_ok());
    let e = sir_with(p, &["-Werror=profile"]).unwrap_err();
    assert!(e.contains("_gone@blk"), "{}", e);
}
