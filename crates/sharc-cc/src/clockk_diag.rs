// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-CC
//! What the compiler hands the kernel engine, for diagnosis (REQ-TC-974):
//! `SIR_CLOCK_KSD_DIR=DIR` writes every description [`crate::clockk`] asks the engine for,
//! exactly as given (with the kept words of a call guard and the data-memory retry of a
//! kernel whose program-memory part does not fit), as `DIR/<kernel>-<cpu>-<n>.ksd`, and a
//! line per request and per outcome to `DIR/log.txt`: the search budget, the cache key, the
//! II or why there is none, the wall time, and whether the request took the kernel; the
//! engine logs the first miss of each II to standard error. Off
//! when the variable is not set; nothing in the output depends on it.

use sharc_isa::target::Cpu;
use sharc_ksyn::{prep::Ctx, search::Budget};
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The number of the next description written in this process.
static NEXT: AtomicUsize = AtomicUsize::new(0);

// TRLC-LINKS: REQ-TC-974
/// The directory of `SIR_CLOCK_KSD_DIR`, if set.
fn dir() -> Option<PathBuf> {
    std::env::var_os("SIR_CLOCK_KSD_DIR").map(PathBuf::from)
}

// TRLC-LINKS: REQ-TC-974
/// Whether the diagnosis is on: the engine then also logs the first miss of each II (and
/// each repair round) to standard error, which changes no result.
pub(crate) fn on() -> bool {
    dir().is_some()
}

// TRLC-LINKS: REQ-TC-974
/// Appends `line` to the log of the directory.
pub(crate) fn log(line: &str) {
    let Some(d) = dir() else { return };
    let _ = std::fs::create_dir_all(&d);
    let f = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(d.join("log.txt"));
    if let Ok(mut f) = f {
        let _ = writeln!(f, "{line}");
    }
}

// TRLC-LINKS: REQ-TC-974, REQ-TC-1063
/// Writes description `text` as the engine gets it for `cpu` with budget `b` (key of `cx`),
/// and logs the request; the file's name, to log the outcome under.
pub(crate) fn request(text: &str, (cpu, cx, b): (Cpu, &Ctx, &Budget)) -> Option<String> {
    let d = dir()?;
    let _ = std::fs::create_dir_all(&d);
    let name = text.lines().next().and_then(|l| l.strip_prefix("kernel "));
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let file = format!("{}-{cpu:?}-{n}.ksd", name.unwrap_or("kernel"));
    let _ = std::fs::write(d.join(&file), text);
    let key = sharc_ksyn::cache::key(cx, b);
    let serial = sharc_ksyn::core::serial_length(cx);
    log(&format!(
        "{file}: key {key:016x} serial {serial:?} attempts {} span {} stages {} min_ii {} core {} \
         exact {} warm {} chains {} choose {} levels {} swing {} spill {:?} robust {} pressure {} \
         jobs {} effort {}",
        b.attempts,
        b.ii_span,
        b.stages,
        b.min_ii,
        b.core,
        b.exact,
        b.warm,
        b.chains,
        b.choose,
        b.levels,
        b.swing,
        b.spill,
        b.robust,
        b.pressure,
        b.jobs,
        b.effort,
    ));
    Some(file)
}
