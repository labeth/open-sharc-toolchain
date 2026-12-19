// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The search cache (docs/design/ksyn.md section 5): the key is an FNV-1a 64 hash of the
//! canonical description text, the CPU, the engine's hash ([`ENGINE`]) and the budget; the record is the
//! II and the knobs of the attempt that made the schedule, so a hit replays one attempt
//! instead of the search. A cache file holds one record per line; a record that no longer
//! replays is ignored (the caller searches and stores again).

use std::collections::BTreeMap;
use std::path::Path;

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

// TRLC-LINKS: REQ-TC-782
/// The records of cache file `path` (none when it does not exist or does not parse).
fn records(path: &Path) -> BTreeMap<u64, String> {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    text.lines()
        .filter_map(|l| {
            let (k, rest) = l.split_once(' ')?;
            Some((u64::from_str_radix(k, 16).ok()?, rest.to_string()))
        })
        .collect()
}

// TRLC-LINKS: REQ-TC-782
/// The record of `key` in cache file `path`.
pub fn get(path: &Path, key: u64) -> Option<Record> {
    let line = records(path).remove(&key)?;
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

// TRLC-LINKS: REQ-TC-782
/// Store `r` under `key` in cache file `path` (replacing an older record of the key).
pub fn put(path: &Path, key: u64, r: &Record) -> std::io::Result<()> {
    let mut all = records(path);
    let spills = if r.spills.is_empty() {
        String::new()
    } else {
        format!(";spills={}", crate::spill::text(&r.spills))
    };
    all.insert(key, format!("{} {}{spills}", r.ii, knobs_text(&r.knobs)));
    let text: String = all.iter().map(|(k, v)| format!("{k:016x} {v}\n")).collect();
    std::fs::write(path, text)
}

// TRLC-LINKS: REQ-TC-1272
/// What cache file `path` records of a form a race beat under `key` (a line `KEY above II`):
/// its core's sweep has no schedule below the II.
pub fn get_above(path: &Path, key: u64) -> Option<i32> {
    records(path)
        .remove(&key)?
        .strip_prefix("above ")?
        .parse()
        .ok()
}

// TRLC-LINKS: REQ-TC-1272
/// Records in cache file `path` that the form with `key` has no schedule in its core's sweep
/// below `ii`; a search's record of the key is kept (it says more).
pub fn put_above(path: &Path, key: u64, ii: i32) -> std::io::Result<()> {
    let mut all = records(path);
    if all.get(&key).is_some_and(|v| !v.starts_with("above ")) {
        return Ok(());
    }
    all.insert(key, format!("above {ii}"));
    let text: String = all.iter().map(|(k, v)| format!("{k:016x} {v}\n")).collect();
    std::fs::write(path, text)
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
}
