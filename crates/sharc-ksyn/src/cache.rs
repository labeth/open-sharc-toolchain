// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The search cache (docs/design/ksyn.md section 5): the key is an FNV-1a 64 hash of the
//! canonical description text, the CPU, the engine's hash ([`ENGINE`]) and the budget; the record is the
//! II and the knobs of the attempt that made the schedule, so a hit replays one attempt
//! instead of the search. A cache file holds one record per line, appended under a lock and
//! checked by a hash of its own, with the engine's hash so that the records of other engines
//! can be dropped when the file passes [`CAP`] (REQ-TC-1400). A line that does not check, a
//! torn last line among them, is skipped; a record that no longer replays is ignored (the
//! caller searches and stores again).

use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use crate::prep::Ctx;
use crate::rng::fnv;
use crate::sched::{Knobs, Schedule};
use crate::search::{self, Budget};

/// A cached search result.
#[derive(Clone, Debug)]
pub struct Record {
    pub ii: i32,
    pub knobs: Knobs,
    /// The spill rounds of the description the knobs schedule (REQ-TC-843).
    pub spills: Vec<Vec<crate::spill::Spill>>,
}

/// The engine's hash (REQ-TC-1276): FNV-1a 64 of the sources of this crate and of every crate
/// it links by path, and of the workspace's `Cargo.lock`, made by `build.rs`. In the key in
/// place of the crate's version, which an engine change need not raise: a record of another
/// engine is never replayed, so a warm cache gives what a cold search gives.
pub const ENGINE: &str = env!("KSYN_ENGINE_HASH");

// TRLC-LINKS: REQ-TC-782, REQ-TC-911, REQ-TC-1105, REQ-TC-1276
/// The cache key of searching `cx` with budget `b` (the description without `leave`).
pub fn key(cx: &Ctx, b: &Budget) -> u64 {
    key_of(cx, b, ENGINE)
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-911, REQ-TC-1105, REQ-TC-1276
/// [`key`] for the engine whose hash is `engine`.
fn key_of(cx: &Ctx, b: &Budget, engine: &str) -> u64 {
    let text = format!(
        "{}\n{:?}\nsharc-ksyn {}\n{} {} {} {} {} {} {:?}{}{}",
        crate::ksd::print(&cx.d.without_leave()),
        cx.m.cpu,
        engine,
        b.attempts,
        b.ii_span,
        b.seed,
        b.stages,
        b.climb,
        b.min_ii,
        b.fix,
        key_flags(cx, b),
        key_policy(b),
    );
    fnv(text.as_bytes())
}

// TRLC-LINKS: REQ-TC-975, REQ-TC-1013
/// The search's mode and policy in the key: the constructive core's mode, the spill rounds,
/// the robust rules, the pressure share, rematerialisation and [`search::SEARCH_POLICY`], so a
/// record made under another mode or an older search (a serial schedule, say) is never
/// replayed for a search that could do better. Non-swing keys keep policy `3` byte-identical.
fn key_policy(b: &Budget) -> String {
    let policy = if b.swing { search::SEARCH_POLICY } else { 3 };
    format!(
        " core {} spill {}x{} robust {} pressure {} remat {} policy {}",
        b.core, b.spill.0, b.spill.1, b.robust, b.pressure, b.remat, policy
    )
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-911, REQ-TC-914, REQ-TC-1062
/// Optional mode flags appended to the cache key only when active (byte-identical when off):
/// the core's effort budget among them ([`Budget::jobs`] never: it changes no result).
fn key_flags(cx: &Ctx, b: &Budget) -> String {
    let mut s = match b.exact {
        0 => String::new(),
        n => format!(" exact {n}"),
    };
    if cx.m.tf {
        s.push_str(" tf");
    }
    key_exact_flags(b, &mut s);
    if b.swing {
        key_swing_flags(b, &mut s);
    }
    if b.effort > 0 && b.core > 0 {
        s.push_str(&format!(" effort {}", b.effort));
    }
    s
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// Swing-mode cache key suffixes (when `b.exact > 0`, `chains`/`levels` are already emitted).
fn key_swing_flags(b: &Budget, s: &mut String) {
    s.push_str(" swing");
    match b.regp {
        0 => {}
        1 => s.push_str(" regp"),
        _ => s.push_str(" regp2"),
    }
    if b.descent > 0 {
        s.push_str(&format!(" descent {}", b.descent));
    }
    if b.exact == 0 && b.chains {
        s.push_str(" chains");
        if b.levels {
            s.push_str(" levels");
        }
    }
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-906, REQ-TC-908, REQ-TC-909, REQ-TC-910
/// Exact-phase cache key suffixes (appended only when `b.exact > 0`).
fn key_exact_flags(b: &Budget, s: &mut String) {
    if b.exact == 0 {
        return;
    }
    let flags = [
        (b.warm, " warm"),
        (b.chains, " chains"),
        (b.choose, " choose"),
        (b.levels && b.chains, " levels"),
    ];
    for (on, tag) in flags {
        if on {
            s.push_str(tag);
        }
    }
}

// TRLC-LINKS: REQ-TC-1400
/// The size past which an append compacts a cache file ([`put`]): the records of other
/// engines are dropped, then the oldest, until the file is at most half of it.
pub const CAP: u64 = 32 << 20;

/// What a cache file holds of a key: the search's record (the II and the knobs, as text) and
/// the II below which a race found the form beaten.
#[derive(Clone, Default)]
struct Entry {
    search: Option<String>,
    above: Option<i32>,
}

/// What this process has read of a cache file: which file it was (device and inode where the
/// platform has them), how many bytes of it (whole lines) and the entries of this engine.
#[derive(Default)]
struct Index {
    id: Option<(u64, u64)>,
    len: u64,
    entries: BTreeMap<u64, Entry>,
}

/// The cache files this process has read, by path.
static INDEX: OnceLock<Mutex<BTreeMap<PathBuf, Index>>> = OnceLock::new();

// TRLC-LINKS: REQ-TC-1400
/// The device and inode of a file, where the platform has them.
fn file_id(m: &std::fs::Metadata) -> Option<(u64, u64)> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Some((m.dev(), m.ino()))
    }
    #[cfg(not(unix))]
    {
        let _ = m;
        None
    }
}

// TRLC-LINKS: REQ-TC-1400
/// The check of a cache line: FNV-1a 64 of its key, engine and value.
fn check(head: &str, value: &str) -> u64 {
    fnv(format!("{head} {value}").as_bytes())
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-1400
/// One line of a cache file: `KEY ENGINE CHECK VALUE` and a newline, the key and the check in
/// 16 hex digits, the engine's hash ([`ENGINE`]) so that compaction can drop the records of
/// other engines, and the check ([`check`]) so that a torn or damaged line is never read.
fn line(key: u64, engine: &str, value: &str) -> String {
    let head = format!("{key:016x} {engine}");
    format!("{head} {:016x} {value}\n", check(&head, value))
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-1400
/// The key, engine and value of cache line `l` (without its newline); none when it does not
/// parse or its check does not match.
fn parse_line(l: &str) -> Option<(u64, &str, &str)> {
    let (k, rest) = l.split_once(' ')?;
    let (engine, rest) = rest.split_once(' ')?;
    let (c, value) = rest.split_once(' ')?;
    let key = u64::from_str_radix(k, 16).ok()?;
    let ok = k.len() == 16
        && u64::from_str_radix(c, 16).ok()? == check(&l[..k.len() + 1 + engine.len()], value);
    ok.then_some((key, engine, value))
}

impl Index {
    // TRLC-LINKS: REQ-TC-1400
    /// Reads the cache lines `text` into the index: the lines of this engine whose check
    /// matches, a later line of a key and kind over an earlier one.
    fn add(&mut self, text: &str) {
        for (key, engine, value) in text.lines().filter_map(parse_line) {
            if engine != ENGINE {
                continue;
            }
            let e = self.entries.entry(key).or_default();
            match value.strip_prefix("above ") {
                Some(ii) => e.above = ii.parse().ok().or(e.above),
                None => e.search = Some(value.to_string()),
            }
        }
    }
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-1400
/// What cache file `path` holds of `key` (none when the file does not exist or cannot be
/// read). The whole lines other writers appended since this process last read the file are
/// read first; the file is read again from the start when it is another file or shorter
/// (compacted). The last line may be one a writer is still writing: it is read once whole.
fn entry(path: &Path, key: u64) -> Option<Entry> {
    let mut f = File::open(path).ok()?;
    let m = f.metadata().ok()?;
    let mut all = INDEX.get_or_init(Default::default).lock().ok()?;
    let ix = all.entry(path.to_path_buf()).or_default();
    let id = file_id(&m);
    if ix.id != id || m.len() < ix.len {
        *ix = Index {
            id,
            ..Index::default()
        };
    }
    if m.len() > ix.len {
        f.seek(SeekFrom::Start(ix.len)).ok()?;
        let mut buf = Vec::new();
        f.take(m.len() - ix.len).read_to_end(&mut buf).ok()?;
        if let Some(end) = buf.iter().rposition(|&b| b == b'\n') {
            ix.add(&String::from_utf8_lossy(&buf[..=end]));
            ix.len += end as u64 + 1;
        }
    }
    ix.entries.get(&key).cloned()
}

// TRLC-LINKS: REQ-TC-782
/// The record of `key` in cache file `path`.
pub fn get(path: &Path, key: u64) -> Option<Record> {
    let line = entry(path, key)?.search?;
    let (ii, knobs) = line.split_once(' ')?;
    let spills = knobs
        .split(';')
        .find_map(|f| f.strip_prefix("spills="))
        .map_or(Some(Vec::new()), crate::spill::parse)?;
    Some(Record {
        ii: ii.parse().ok()?,
        knobs: parse_knobs(knobs)?,
        spills,
    })
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-1400
/// Stores `r` under `key` in cache file `path` (a later record of a key is read over an
/// earlier one). Appends one line under the file's lock ([`append`]), so builds that write
/// the file at once, threads or processes, lose no record.
pub fn put(path: &Path, key: u64, r: &Record) -> std::io::Result<()> {
    let spills = if r.spills.is_empty() {
        String::new()
    } else {
        format!(";spills={}", crate::spill::text(&r.spills))
    };
    let value = format!("{} {}{spills}", r.ii, knobs_text(&r.knobs));
    append(path, &line(key, ENGINE, &value), CAP)
}

// TRLC-LINKS: REQ-TC-1272
/// What cache file `path` records of a form a race beat under `key` (a line `above II`):
/// its core's sweep has no schedule below the II. None when the file has a search's record
/// of the key (it says more).
pub fn get_above(path: &Path, key: u64) -> Option<i32> {
    let e = entry(path, key)?;
    e.search.is_none().then_some(e.above)?
}

// TRLC-LINKS: REQ-TC-1272, REQ-TC-1400
/// Records in cache file `path` that the form with `key` has no schedule in its core's sweep
/// below `ii`; a search's record of the key is kept (it says more, and is read first).
pub fn put_above(path: &Path, key: u64, ii: i32) -> std::io::Result<()> {
    if entry(path, key).is_some_and(|e| e.search.is_some()) {
        return Ok(());
    }
    append(path, &line(key, ENGINE, &format!("above {ii}")), CAP)
}

// TRLC-LINKS: REQ-TC-1400
/// `path` with `suffix` after its file name.
fn beside(path: &Path, suffix: &str) -> PathBuf {
    let mut p = path.as_os_str().to_owned();
    p.push(suffix);
    PathBuf::from(p)
}

// TRLC-LINKS: REQ-TC-1400
/// Appends cache line `text` to the cache file `path`, holding the file's lock (`PATH.lock`,
/// an advisory lock of a file made beside it and kept). A last line a writer left torn is
/// ended first, so the new line reads whole; a file the line would take past `cap` is
/// compacted ([`compact`]).
fn append(path: &Path, text: &str, cap: u64) -> std::io::Result<()> {
    let lock = OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(beside(path, ".lock"))?;
    lock.lock()?;
    let mut f = OpenOptions::new()
        .create(true)
        .read(true)
        .append(true)
        .open(path)?;
    let len = f.metadata()?.len();
    let mut out = String::new();
    if len > 0 {
        let mut last = [0u8];
        f.seek(SeekFrom::End(-1))?;
        f.read_exact(&mut last)?;
        if last[0] != b'\n' {
            out.push('\n');
        }
    }
    out.push_str(text);
    if len + out.len() as u64 > cap {
        return compact(path, &mut f, (text, cap));
    }
    f.write_all(out.as_bytes())
}

// TRLC-LINKS: REQ-TC-1400
/// Rewrites cache file `path` (open as `f`, its lock held) with line `text` after its lines:
/// the lines [`kept`] keeps, the oldest dropped until the file is at most half `cap`. Written
/// beside the file and renamed over it, so a reader reads the old file or the new one whole.
fn compact(path: &Path, f: &mut File, (text, cap): (&str, u64)) -> std::io::Result<()> {
    let mut old = Vec::new();
    f.seek(SeekFrom::Start(0))?;
    f.read_to_end(&mut old)?;
    let old = String::from_utf8_lossy(&old);
    let kept = kept(old.lines().chain(text.lines()));
    let mut size: u64 = kept.iter().map(|l| l.len() as u64 + 1).sum();
    let mut from = 0;
    while size > cap / 2 && from + 1 < kept.len() {
        size -= kept[from].len() as u64 + 1;
        from += 1;
    }
    let out: String = kept[from..].iter().map(|l| format!("{l}\n")).collect();
    let tmp = beside(path, ".tmp");
    std::fs::write(&tmp, out)?;
    std::fs::rename(&tmp, path)
}

// TRLC-LINKS: REQ-TC-1400
/// The cache lines of `lines` a compaction keeps, in their order: the lines of this engine
/// whose check matches, the last of each key and kind, and no beaten mark of a key a
/// search's record has.
fn kept<'a>(lines: impl DoubleEndedIterator<Item = &'a str>) -> Vec<&'a str> {
    let mut searched = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut kept: Vec<&str> = Vec::new();
    for l in lines.rev() {
        let Some((key, engine, value)) = parse_line(l) else {
            continue;
        };
        let above = value.starts_with("above ");
        let shadowed = above && searched.contains(&key);
        if engine != ENGINE || shadowed || !seen.insert((key, above)) {
            continue;
        }
        if !above {
            searched.insert(key);
        }
        kept.push(l);
    }
    kept.reverse();
    kept
}

// TRLC-LINKS: REQ-TC-782
/// The schedule record `r` gives for `cx` (the description with the record's spill
/// rounds, [`crate::prep::Ctx::rewritten`]).
pub fn replay(cx: &Ctx, r: &Record) -> Option<Schedule> {
    search::replay(cx, r.ii, &r.knobs)
}

// TRLC-LINKS: REQ-TC-782
/// The knobs as `name=value` fields separated by `;` (vectors comma-separated; floats in
/// Rust's shortest round-trip form).
pub fn knobs_text(k: &Knobs) -> String {
    let fl = |v: &[f64]| {
        v.iter()
            .map(|x| format!("{x:?}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let bl = |v: &[bool]| {
        v.iter()
            .map(|x| if *x { "1" } else { "0" })
            .collect::<String>()
    };
    let b = |x: bool| u8::from(x);
    let mut pairs = if k.pairs < 0 {
        String::new()
    } else {
        format!(";pairs={}", k.pairs)
    };
    if k.robust {
        pairs.push_str(";robust=1");
    }
    if k.late >= 0 {
        pairs.push_str(&format!(";late={};reserve={}", k.late, k.reserve));
    }
    if k.pressure {
        pairs.push_str(";pressure=1");
    }
    if let Some(c) = &k.core {
        pairs.push_str(&format!(";core={}", c.text()));
    }
    format!(
        "window={};prog_w={:?};noise={};rotation={};pm_first={};reach={};share={};best_fit={};\
         stages={};press={};keep={};pull={};strict={};min_room={};pre={};chunk={};\
         chunk_noise={};slack={};single={};short={};lone={}{pairs}",
        k.window,
        k.prog_w,
        fl(&k.noise),
        k.rotation,
        b(k.pm_first),
        k.reach,
        bl(&k.share),
        b(k.best_fit),
        k.stages,
        k.press,
        k.keep,
        b(k.pull),
        b(k.strict),
        k.min_room,
        k.pre,
        k.chunk,
        fl(&k.chunk_noise),
        k.slack,
        b(k.single),
        b(k.short),
        b(k.lone)
    )
}

// TRLC-LINKS: REQ-TC-782
/// The knobs of [`knobs_text`].
pub fn parse_knobs(text: &str) -> Option<Knobs> {
    let f: BTreeMap<&str, &str> = text.split(';').filter_map(|x| x.split_once('=')).collect();
    let num = |n: &str| f.get(n)?.parse::<f64>().ok();
    let int = |n: &str| num(n).map(|x| x as i64);
    let flag = |n: &str| int(n).map(|x| x != 0);
    let fl = |n: &str| -> Option<Vec<f64>> {
        let v = f.get(n)?;
        if v.is_empty() {
            return Some(Vec::new());
        }
        v.split(',').map(|x| x.parse().ok()).collect()
    };
    Some(Knobs {
        window: int("window")? as usize,
        prog_w: num("prog_w")?,
        noise: fl("noise")?,
        rotation: int("rotation")? as i32,
        pm_first: flag("pm_first")?,
        reach: int("reach")? as i32,
        share: f.get("share")?.chars().map(|c| c == '1').collect(),
        best_fit: flag("best_fit")?,
        stages: int("stages")? as i32,
        press: int("press")? as u32,
        keep: int("keep")? as i32,
        pull: flag("pull")?,
        strict: flag("strict")?,
        min_room: int("min_room")? as i32,
        pre: int("pre")? as i32,
        chunk: int("chunk")? as usize,
        chunk_noise: fl("chunk_noise")?,
        trace: false,
        slack: int("slack")? as i32,
        single: flag("single")?,
        short: flag("short")?,
        lone: flag("lone").unwrap_or(false),
        pairs: int("pairs").map_or(-1, |p| p as i32),
        robust: flag("robust").unwrap_or(false),
        late: int("late").map_or(-1, |p| p as i32),
        // Records before the flag: the pressure rules were on whenever `late` was drawn.
        pressure: flag("pressure").unwrap_or(int("late").is_some()),
        reserve: int("reserve").map_or(crate::press::RESERVE, |p| p as i32),
        core: match f.get("core") {
            Some(c) => Some(crate::rows::Params::parse(c)?),
            None => None,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    // TRLC-LINKS: REQ-TC-1013
    /// The swing search's cache key carries [`search::SEARCH_POLICY`] (4), so records of the
    /// older swing search are searched again, while the key without swing keeps `policy 3`
    /// byte for byte (non-swing records stay valid).
    #[test]
    fn search_policy_raised_only_for_swing_keys() {
        let off = Budget::default();
        let on = Budget {
            swing: true,
            ..Budget::default()
        };
        assert!(key_policy(&off).ends_with(" policy 3"));
        assert_eq!(search::SEARCH_POLICY, 4);
        assert!(key_policy(&on).ends_with(" policy 4"));
    }

    // TRLC-LINKS: REQ-TC-1276
    /// The key names the engine by its hash, not by the crate's version: another engine (a
    /// changed source) gives another key, so its records miss the cache.
    #[test]
    fn key_carries_the_engine_hash() {
        assert_eq!(ENGINE.len(), 16, "{ENGINE}");
        assert!(ENGINE.bytes().all(|c| c.is_ascii_hexdigit()), "{ENGINE}");
        assert_ne!(ENGINE, env!("CARGO_PKG_VERSION"));
        let d = crate::ksd::parse(
            "kernel k\nlanes 1\nregion IO stream step=1 bus=dm\nu = load IO@0\nstore IO@0 u\n",
        )
        .expect("parses");
        let cx = Ctx::new(
            &d,
            crate::model::Model::new(sharc_isa::target::Cpu::Adsp2156x),
        );
        let b = Budget::default();
        assert_eq!(key(&cx, &b), key_of(&cx, &b, ENGINE));
        assert_ne!(key_of(&cx, &b, ENGINE), key_of(&cx, &b, "0000000000000000"));
    }

    /// A fresh cache file path of the test `name` (in the system's temporary directory).
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("ksyn-cache-unit-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("dir");
        let p = dir.join(name);
        let _ = std::fs::remove_file(&p);
        p
    }

    // TRLC-LINKS: REQ-TC-1400
    /// A line reads back only with its check: a changed value, a torn line or another line
    /// form is skipped, and a torn last line is ended before the next append.
    #[test]
    fn damaged_lines_are_misses() {
        let l = line(7, ENGINE, "above 5");
        assert_eq!(parse_line(l.trim_end()), Some((7, ENGINE, "above 5")));
        assert_eq!(
            parse_line(&l.trim_end().replace("above 5", "above 4")),
            None
        );
        assert_eq!(parse_line(&l[..l.len() - 3]), None);
        assert_eq!(parse_line("0000000000000007 above 5"), None);
        let p = scratch("damaged");
        let good = line(1, ENGINE, "above 9");
        std::fs::write(&p, format!("garbage\n{good}{}", &good[..20])).expect("write");
        assert_eq!(get_above(&p, 1), Some(9));
        assert_eq!(get_above(&p, 2), None);
        put_above(&p, 2, 3).expect("append");
        assert_eq!(get_above(&p, 2), Some(3));
        assert_eq!(get_above(&p, 1), Some(9));
        let text = std::fs::read_to_string(&p).expect("read");
        assert!(text.ends_with('\n') && text.lines().count() == 4, "{text}");
    }

    // TRLC-LINKS: REQ-TC-1272, REQ-TC-1400
    /// A search's record of a key is read over a beaten mark, whichever came first, and a
    /// beaten mark is not written over it; a line of another engine is never read.
    #[test]
    fn a_search_record_wins_over_a_beaten_mark() {
        let p = scratch("wins");
        let knobs = "window=1;prog_w=0.0;noise=;rotation=0;pm_first=0;reach=0;share=;best_fit=0;\
                     stages=1;press=0;keep=0;pull=0;strict=0;min_room=0;pre=0;chunk=0;\
                     chunk_noise=;slack=0;single=0;short=0";
        assert!(parse_knobs(knobs).is_some());
        let value = |ii: i32| format!("{ii} {knobs}");
        append(&p, &line(3, ENGINE, "above 6"), CAP).expect("append");
        append(&p, &line(3, ENGINE, &value(6)), CAP).expect("append");
        put_above(&p, 3, 7).expect("append");
        assert_eq!(get(&p, 3).map(|r| r.ii), Some(6));
        assert_eq!(get_above(&p, 3), None);
        append(&p, &line(4, "0000000000000000", &value(2)), CAP).expect("append");
        assert!(get(&p, 4).is_none());
    }

    // TRLC-LINKS: REQ-TC-1400
    /// A file the next line would take past the cap is rewritten: the lines of other engines
    /// and the damaged ones dropped, then the oldest, to at most half the cap, the newest kept.
    #[test]
    fn the_cap_compacts_oldest_first() {
        let p = scratch("cap");
        let cap = 4096;
        append(&p, &line(1000, "0000000000000000", "above 1"), cap).expect("append");
        OpenOptions::new()
            .append(true)
            .open(&p)
            .and_then(|mut f| f.write_all(b"torn"))
            .expect("tear");
        for k in 0..200u64 {
            append(&p, &line(k, ENGINE, &format!("above {k}")), cap).expect("append");
            let len = std::fs::metadata(&p).expect("meta").len();
            assert!(len <= cap, "{len}");
        }
        assert_eq!(get_above(&p, 199), Some(199));
        assert_eq!(get_above(&p, 0), None);
        let text = std::fs::read_to_string(&p).expect("read");
        assert!(text
            .lines()
            .all(|l| parse_line(l).is_some_and(|(_, e, _)| e == ENGINE)));
        let first = parse_line(text.lines().next().expect("a line"))
            .expect("parses")
            .0;
        let keys: Vec<u64> = text
            .lines()
            .filter_map(|l| Some(parse_line(l)?.0))
            .collect();
        assert_eq!(keys, (first..200).collect::<Vec<u64>>());
    }
}
