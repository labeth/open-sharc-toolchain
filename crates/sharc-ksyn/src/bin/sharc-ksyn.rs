// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! `sharc-ksyn [--cpu CPU] [--attempts N] [-o REPORT] [--emit PREFIX] [--cache FILE]
//! [--race FORM.ksd]... DESC.ksd`: run the engine on a description; with `--race`, on the
//! description and its other forms as one race (docs/design/ksyn.md 5.11), the kernel with the
//! shortest iteration kept (the description's on a tie, then the earlier form's).

use sharc_isa::target::Cpu;
use sharc_ksyn::sched::Schedule;
use sharc_ksyn::spill::{self, Spill};
use sharc_ksyn::{ksd, model::Model, prep::Ctx, search, timing};

/// The command line.
struct Args {
    cpu: Cpu,
    attempts: u32,
    file: String,
    out: Option<String>,
    emit: Option<String>,
    cache: Option<String>,
    /// The other forms raced with the description (`--race`, in order).
    race: Vec<String>,
}

impl Args {
    // TRLC-LINKS: REQ-TC-782
    /// The file option `flag` sets.
    fn path(&mut self, flag: &str) -> &mut Option<String> {
        match flag {
            "-o" => &mut self.out,
            "--emit" => &mut self.emit,
            _ => &mut self.cache,
        }
    }
}

// TRLC-LINKS: REQ-TC-782
fn parse_args() -> Args {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut a = Args {
        cpu: Cpu::Adsp2146x,
        attempts: 200,
        file: String::new(),
        out: None,
        emit: None,
        cache: None,
        race: Vec::new(),
    };
    let mut it = args.iter();
    while let Some(x) = it.next() {
        match x.as_str() {
            "--cpu" => a.cpu = cpu_arg(it.next()),
            "-o" | "--emit" | "--cache" => *a.path(x) = it.next().cloned(),
            "--race" => a.race.extend(it.next().cloned()),
            "--attempts" => {
                a.attempts = it.next().and_then(|n| n.parse().ok()).unwrap_or(a.attempts)
            }
            f if f.starts_with('-') => refuse(&format!("unknown option '{f}'")),
            f => a.file = f.to_string(),
        }
    }
    assert!(
        !a.file.is_empty(),
        "usage: sharc-ksyn [--cpu CPU] [--attempts N] [-o REPORT] [--emit PREFIX] [--cache FILE] DESC.ksd"
    );
    a
}

// TRLC-LINKS: REQ-TC-782
/// The `--cpu` value: an unknown processor is an error, not the default (`2156x` once ran
/// as the 2146x).
fn cpu_arg(c: Option<&String>) -> Cpu {
    let c = c.map_or("", String::as_str);
    Cpu::parse(c).unwrap_or_else(|| {
        refuse(&format!(
            "unknown processor '{c}' (adsp-2146x, adsp-2156x or a part number)"
        ))
    })
}

// TRLC-LINKS: REQ-TC-782
/// Stop with a command-line error (exit status 2).
fn refuse(why: &str) -> ! {
    eprintln!("sharc-ksyn: {why}");
    std::process::exit(2)
}

// TRLC-LINKS: REQ-TC-782
/// A numeric setting from the environment, else `d`.
fn env(k: &str, d: i64) -> i64 {
    std::env::var(k)
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(d)
}

// TRLC-LINKS: REQ-TC-782
/// The search budget: `attempts` and the KSYN_* environment settings.
fn budget(attempts: u32) -> search::Budget {
    let robust = env("KSYN_ROBUST", 1) != 0;
    search::Budget {
        attempts,
        ii_span: env("KSYN_SPAN", 40) as i32,
        seed: env("KSYN_SEED", 1) as u64,
        stages: env("KSYN_STAGES", if robust { 3 } else { 1 }) as i32,
        climb: env("KSYN_CLIMB", 0) as u32,
        min_ii: env("KSYN_MIN_II", 0) as i32,
        fix: search::parse_fix(&std::env::var("KSYN_FIX").unwrap_or_default()),
        log: std::env::var_os("KSYN_CLIMBLOG").is_some(),
        dump: std::env::var_os("KSYN_DUMP").is_some(),
        robust,
        pressure: env("KSYN_PRESSURE", search::PRESSURE_SHARE as i64) as u32,
        remat: env("KSYN_REMAT", 1) != 0,
        core: env("KSYN_CORE", 0) as u8,
        exact: env("KSYN_EXACT", 0).max(0) as u64,
        warm: env("KSYN_WARM", 0) != 0,
        chains: env("KSYN_CHAINS", 0) != 0,
        choose: env("KSYN_CHOOSE", 0) != 0,
        levels: env("KSYN_LEVELS", 0) != 0,
        swing: env("KSYN_SWING", 0) != 0,
        regp: env("KSYN_REGP", 0).clamp(0, 2) as u8,
        descent: env("KSYN_DESCENT", 0).max(0) as u32,
        jobs: env("KSYN_JOBS", 1).max(1) as u32,
        effort: env("KSYN_EFFORT", 0).max(0) as u64,
        cap_ms: None,
        spill: (
            env("KSYN_SPILL_ROUNDS", search::SPILL_ROUNDS as i64) as usize,
            env("KSYN_SPILL_PER", search::SPILLS_PER_ROUND as i64) as usize,
        ),
    }
}

// TRLC-LINKS: REQ-TC-782
fn main() {
    let a = parse_args();
    let text = std::fs::read_to_string(&a.file).expect("read description");
    let d = ksd::parse(&text).unwrap_or_else(|e| panic!("{}: {e}", a.file));
    let model = Model::new(a.cpu).with_tf(env("KSYN_TF", 0) != 0);
    let cx = Ctx::new(&d, model);
    let stages = budget(a.attempts).stages;
    eprintln!(
        "ii bound {}",
        sharc_ksyn::bound::Bounds::of(&cx, stages).text()
    );
    if !a.race.is_empty() {
        return raced(&a, model);
    }
    let Some((sched, spills)) = schedule(&cx, &a) else {
        eprintln!("no schedule");
        return;
    };
    show(&a, (&d, &cx), (sched, spills));
}

// TRLC-LINKS: REQ-TC-782
/// Print the schedule `sched` of description `d` (context `cx`, with the spill rounds
/// `spills`), and write the report and the kernel the options ask for.
fn show(
    a: &Args,
    (d, cx): (&sharc_ksyn::desc::Desc, &Ctx),
    (sched, spills): (Schedule, Vec<Vec<Spill>>),
) {
    let model = cx.m;
    let rd = spill::apply_rounds(d, &spills);
    let rcx;
    let cx = if spills.is_empty() {
        cx
    } else {
        eprintln!("spills {}", spill::text(&spills));
        rcx = Ctx::rewritten(&rd, d, model);
        &rcx
    };
    print_table(cx, &sched);
    if let Some(o) = &a.out {
        std::fs::write(o, sharc_ksyn::report::text(cx, &sched)).expect("write report");
    }
    if let Some(p) = &a.emit {
        write_kernel(cx, &sched, p);
    }
}

/// A schedule and the spill rounds of the description it schedules.
type Scheduled = (Schedule, Vec<Vec<Spill>>);

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272
/// The description and its `--race` forms as one race (`search::race_why`, `KSYN_JOBS`
/// threads): a line per form (its II, or that the race beat it, or that the cache had it),
/// the records and beaten forms written to the cache, and the kept kernel shown as without
/// `--race`.
fn raced(a: &Args, model: Model) {
    use sharc_ksyn::cache;
    let files: Vec<&String> = std::iter::once(&a.file).chain(&a.race).collect();
    let read = |f: &&String| {
        let text = std::fs::read_to_string(f).expect("read description");
        ksd::parse(&text).unwrap_or_else(|e| panic!("{f}: {e}"))
    };
    let descs: Vec<sharc_ksyn::desc::Desc> = files.iter().map(read).collect();
    let cxs: Vec<Ctx> = descs.iter().map(|d| Ctx::new(d, model)).collect();
    let b = budget(a.attempts);
    let file = a.cache.as_ref().map(std::path::Path::new);
    let keys: Vec<u64> = cxs.iter().map(|cx| cache::key(cx, &b)).collect();
    let known: Vec<Option<Scheduled>> = cxs
        .iter()
        .zip(&keys)
        .map(|(cx, &key)| {
            let r = cache::get(file?, key)?;
            Some((replay(cx, &r)?, r.spills))
        })
        .collect();
    let prior = |(k, &key): (&Option<Scheduled>, &u64)| match k {
        Some((s, _)) => search::Prior::Found(s.ii),
        None => file
            .and_then(|f| cache::get_above(f, key))
            .map_or(search::Prior::None, search::Prior::Above),
    };
    let forms: Vec<search::Form> = cxs
        .iter()
        .zip(known.iter().zip(&keys).map(prior))
        .map(|(cx, prior)| search::Form {
            cx,
            b: b.clone(),
            prior,
        })
        .collect();
    let out = search::race_why(&forms, b.jobs);
    let got = out.into_iter().zip(known).enumerate();
    let got = got.map(|(k, (o, kn))| taken((k, files[k]), (o, kn), (file, keys[k])));
    let mut best: Option<(usize, Scheduled)> = None;
    for (k, g) in got.enumerate() {
        let Some((s, sp)) = g else { continue };
        if best.as_ref().is_none_or(|b| s.ii < b.1 .0.ii) {
            best = Some((k, (s, sp)));
        }
    }
    let Some((k, (s, sp))) = best else {
        eprintln!("no schedule");
        return;
    };
    eprintln!("kept form {k} ({})", files[k]);
    show(a, (&descs[k], &cxs[k]), (s, sp));
}

// TRLC-LINKS: REQ-TC-1271, REQ-TC-1272
/// Form `k` (file `name`)'s schedule from its race outcome `o` (`known`: its cache record's),
/// a line printed for it and its record or beaten mark written to the cache `file` under
/// `key`; none when it has none.
fn taken(
    (k, name): (usize, &str),
    (o, known): (search::Raced, Option<Scheduled>),
    (file, key): (Option<&std::path::Path>, u64),
) -> Option<Scheduled> {
    use sharc_ksyn::cache;
    match (o, known) {
        (search::Raced::Known, Some((s, sp))) => {
            eprintln!("form {k} ({name}): ii {} replayed from the cache", s.ii);
            Some((s, sp))
        }
        (search::Raced::Known, None) => None,
        (search::Raced::Searched(f), _) => {
            let f = (*f)
                .map_err(|d| eprintln!("form {k} ({name}): declined: {d}"))
                .ok()?;
            eprintln!("form {k} ({name}): ii {} layer {}", f.sched.ii, f.layer);
            let r = cache::Record {
                ii: f.sched.ii,
                knobs: f.knobs.clone(),
                spills: f.spills.clone(),
            };
            file.into_iter()
                .for_each(|c| cache::put(c, key, &r).expect("write cache"));
            Some((f.sched, f.spills))
        }
        (search::Raced::Beaten(ii), _) => {
            eprintln!("form {k} ({name}): beaten (no schedule below II {ii})");
            file.into_iter()
                .for_each(|c| cache::put_above(c, key, ii).expect("write cache"));
            None
        }
    }
}

// TRLC-LINKS: REQ-TC-782, REQ-TC-843
/// The schedule cache record `r` replays for `cx` (with its spill rounds).
fn replay(cx: &Ctx, r: &sharc_ksyn::cache::Record) -> Option<Schedule> {
    let rd = spill::apply_rounds(cx.d, &r.spills);
    let rcx = Ctx::rewritten(&rd, cx.orig, cx.m);
    sharc_ksyn::cache::replay(if r.spills.is_empty() { cx } else { &rcx }, r)
}

// TRLC-LINKS: REQ-TC-782
/// The schedule: replayed from the cache when it holds the search's key, else searched (and
/// stored in the cache).
fn schedule(cx: &Ctx, a: &Args) -> Option<(Schedule, Vec<Vec<Spill>>)> {
    use sharc_ksyn::cache;
    let b = budget(a.attempts);
    let key = cache::key(cx, &b);
    let file = a.cache.as_ref().map(std::path::Path::new);
    if let Some(r) = file.and_then(|f| cache::get(f, key)) {
        if let Some(s) = replay(cx, &r) {
            eprintln!("ii {} replayed from the cache ({key:016x})", s.ii);
            return Some((s, r.spills));
        }
    }
    let f = match search::search_why(cx, b) {
        Ok(f) => f,
        Err(d) if d.capped.is_some() => {
            eprintln!("error: {d}");
            std::process::exit(2);
        }
        Err(d) => {
            eprintln!("declined: {d}");
            return None;
        }
    };
    let layer = match env("KSYN_CORE", 0) {
        0 => String::new(),
        _ => format!(" layer {}", f.layer),
    };
    eprintln!(
        "ii {} seed {} tried {} parts {}{layer}",
        f.sched.ii,
        f.seed,
        f.tried,
        f.sched.parts.len()
    );
    if let Some(file) = file {
        let r = cache::Record {
            ii: f.sched.ii,
            knobs: f.knobs.clone(),
            spills: f.spills.clone(),
        };
        cache::put(file, key, &r).expect("write cache");
    }
    Some((f.sched, f.spills))
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-784
/// Emit the kernel and, when it validates, write it to `PREFIX.s`, `PREFIX.setup.c` and
/// `PREFIX.contract`; a kernel that fails is declined (nothing written).
fn write_kernel(cx: &Ctx, s: &Schedule, prefix: &str) {
    let k = match sharc_ksyn::emit::emit(cx, s) {
        Ok(k) => k,
        Err(e) => return eprintln!("emit: {e}"),
    };
    if let Err(e) = sharc_ksyn::validate::validate(cx, s, &k) {
        if std::env::var_os("KSYN_KEEP_DECLINED").is_some() {
            std::fs::write(format!("{prefix}.declined.s"), &k.asm).expect("write kernel");
            std::fs::write(format!("{prefix}.declined.contract"), &k.contract)
                .expect("write kernel");
        }
        return eprintln!("declined: validation failed: {e}");
    }
    eprintln!("validated");
    for (ext, text) in [
        ("s", &k.asm),
        ("setup.c", &k.setup_c),
        ("contract", &k.contract),
    ] {
        std::fs::write(format!("{prefix}.{ext}"), text).expect("write kernel");
    }
    report_cycles(cx, &k);
    report_fire(cx, s, &k);
    write_routine(cx, &k, prefix);
}

// TRLC-LINKS: REQ-TC-785
/// Emit the guard's routine, when the description gives one, to `PREFIX.rt.s` and
/// `PREFIX.rt.s.setup.c`.
fn write_routine(cx: &Ctx, k: &sharc_ksyn::emit::Kernel, prefix: &str) {
    let r = sharc_ksyn::remit::compile(cx, k).and_then(|r| match r {
        Some(r) => sharc_ksyn::rvalidate::validate(cx, k, &r).map(|()| Some(r)),
        None => Ok(None),
    });
    let r = match r {
        Ok(Some(r)) => r,
        Ok(None) => return,
        Err(e) => {
            eprintln!("routine: {e}");
            std::process::exit(1);
        }
    };
    std::fs::write(format!("{prefix}.rt.s"), &r.asm).expect("write routine");
    std::fs::write(format!("{prefix}.rt.s.setup.c"), &r.setup_c).expect("write routine");
    let n = r.lines.iter().filter(|l| l.starts_with("    ")).count();
    eprintln!("routine: {n} instructions, validated");
}

// TRLC-LINKS: REQ-TC-783
/// The evaluator's cycles of a call of 32 and of 64 iterations (guard not taken), and per
/// iteration.
fn report_cycles(cx: &Ctx, k: &sharc_ksyn::emit::Kernel) {
    let run = |n| timing::call_cycles(cx, k, n);
    match (run(32), run(64)) {
        (Ok(a), Ok(b)) => eprintln!(
            "cycles: {a} for 32, {b} for 64, {:.2} per iteration",
            (b - a) as f64 / 32.0
        ),
        (Err(e), _) | (_, Err(e)) => eprintln!("timing: {e}"),
    }
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-820, REQ-TC-859
/// An exit kernel's or a residual call's always-fire cycles (every iteration leaves the loop,
/// calls the routine and enters again, or calls it in place; the routine's own cycles not
/// counted), apart from the steady state, with the live registers' save and restore.
fn report_fire(cx: &Ctx, s: &Schedule, k: &sharc_ksyn::emit::Kernel) {
    if !k.exit && cx.d.residual().is_none() {
        return;
    }
    let run = |n| timing::fire_cycles(cx, (s, k), n);
    match (run(32), run(64)) {
        (Ok(a), Ok(b)) => {
            let per = (b - a) as f64 / 32.0;
            let save = timing::save_cycles(k);
            eprintln!(
                "always fire: {a} for 32, {b} for 64, {per:.2} per iteration ({:.2} per event over the II), live save/restore {save} per event ({} registers)",
                per - f64::from(s.ii),
                k.live.count_ones()
            )
        }
        (Err(e), _) | (_, Err(e)) => eprintln!("always fire timing: {e}"),
    }
}

// TRLC-LINKS: REQ-TC-782
/// One line per instruction: its parts as `op:value-names`.
fn print_table(cx: &Ctx, s: &Schedule) {
    for t in 0..s.ii {
        let row: Vec<String> = s
            .parts
            .iter()
            .filter(|p| p.t == t)
            .map(|p| part_text(cx, p))
            .collect();
        println!("{t:3}: {}", row.join("  "));
    }
}

// TRLC-LINKS: REQ-TC-782
/// A part as `unit[value names]dst-registers<-src-registers`.
fn part_text(cx: &Ctx, p: &sharc_ksyn::sched::Part) -> String {
    let op = &cx.g.ops[p.op];
    let names: Vec<&str> = op
        .dsts
        .iter()
        .chain(&op.srcs)
        .map(|v| cx.d.vals[*v].as_str())
        .collect();
    format!(
        "{:?}[{}]{:?}<-{:?}",
        p.kind,
        names.join(","),
        p.dsts,
        p.srcs
    )
}
