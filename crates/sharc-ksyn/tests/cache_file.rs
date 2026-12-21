// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The search cache file under builds that write it at once (REQ-TC-1400): processes and
//! threads appending together leave a file that reads whole, with every record.

use sharc_ksyn::cache;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Knobs the cache reads back (`cache::parse_knobs`).
const KNOBS: &str = "window=1;prog_w=0.0;noise=;rotation=0;pm_first=0;reach=0;share=;\
                     best_fit=0;stages=1;press=0;keep=0;pull=0;strict=0;min_room=0;pre=0;\
                     chunk=0;chunk_noise=;slack=0;single=0;short=0";

/// Records each writer appends.
const EACH: u64 = 60;

/// The records of writer `w`: a search's record of each even key, a beaten mark of each odd.
fn write(path: &Path, w: u64) {
    let knobs = cache::parse_knobs(KNOBS).expect("knobs");
    for i in 0..EACH {
        let key = w << 32 | i;
        if i % 2 == 0 {
            let r = cache::Record {
                ii: (i + 1) as i32,
                knobs: knobs.clone(),
                spills: Vec::new(),
            };
            cache::put(path, key, &r).expect("put");
        } else {
            cache::put_above(path, key, i as i32).expect("put_above");
        }
    }
}

/// Every record of writer `w` reads back from `path`.
fn check(path: &Path, w: u64) {
    for i in 0..EACH {
        let key = w << 32 | i;
        if i % 2 == 0 {
            assert_eq!(cache::get(path, key).map(|r| r.ii), Some((i + 1) as i32));
        } else {
            assert_eq!(cache::get_above(path, key), Some(i as i32));
        }
    }
}

// TRLC-LINKS: REQ-TC-1400
/// Four processes and four threads append to one cache file at once: no record is lost and
/// every line of the file is whole (as many lines as records).
#[test]
fn concurrent_writers_keep_every_record() {
    if let (Some(p), Some(w)) = (
        std::env::var_os("KSYN_CACHE_TEST_FILE"),
        std::env::var("KSYN_CACHE_TEST_WRITER").ok(),
    ) {
        write(Path::new(&p), w.parse().expect("writer"));
        return;
    }
    let dir = std::env::temp_dir().join(format!("ksyn-cache-file-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("dir");
    let path: PathBuf = dir.join("cache");
    let _ = std::fs::remove_file(&path);
    let me = std::env::current_exe().expect("test binary");
    let children: Vec<std::process::Child> = (0..4u64)
        .map(|w| {
            Command::new(&me)
                .args(["concurrent_writers_keep_every_record", "--exact", "--quiet"])
                .env("KSYN_CACHE_TEST_FILE", &path)
                .env("KSYN_CACHE_TEST_WRITER", w.to_string())
                .stdout(std::process::Stdio::null())
                .spawn()
                .expect("spawn writer")
        })
        .collect();
    std::thread::scope(|s| {
        for w in 4..8u64 {
            let path = &path;
            s.spawn(move || write(path, w));
        }
    });
    for mut c in children {
        assert!(c.wait().expect("writer").success());
    }
    for w in 0..8 {
        check(&path, w);
    }
    let text = std::fs::read_to_string(&path).expect("read");
    assert!(text.ends_with('\n'));
    assert_eq!(text.lines().count() as u64, 8 * EACH);
    let _ = std::fs::remove_dir_all(&dir);
}
