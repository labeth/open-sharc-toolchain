// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! The constructive core (docs/design/ksyn.md 5.5): its schedules validate, and the
//! guarantee as a property over the shared and generated descriptions.

mod common;

use common::{crowded, descriptions, failures, random, scattered, scattered_in};
use repo_policy::needs::{have, SOLVERS};
use sharc_isa::target::Cpu;
use sharc_ksyn::{core, emit::emit, ksd, model::Model, prep::Ctx, search, spill, validate};

// TRLC-LINKS: REQ-TC-872, REQ-TC-878
/// The core alone (and the serial schedule as its last resort) on `text`: the layer, the II
/// and the serial length, the kernel validated against the description.
fn core_only(text: &str, cpu: Cpu) -> Result<(&'static str, i32, i32), String> {
    let d = ksd::parse(text).map_err(|e| format!("{e:?}"))?;
    let cx = Ctx::new(&d, Model::new(cpu));
    let b = search::Budget {
        ii_span: 24,
        stages: 3,
        core: 2,
        ..Default::default()
    };
    let len = core::serial_length(&cx).ok_or(format!("{} {cpu:?}: no serial length", d.name))?;
    let f = search::search_why(&cx, b).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    let rd = spill::apply_rounds(&d, &f.spills);
    let rcx = Ctx::rewritten(&rd, &d, Model::new(cpu));
    let k = emit(&rcx, &f.sched)?;
    validate::validate(&rcx, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
    Ok((f.layer, f.sched.ii, len))
}

// TRLC-LINKS: REQ-TC-872
/// The guarantee as a property: every shared description, forty generated ones and twenty
/// over a still record of many scattered words (REQ-TC-890) get a validated kernel from
/// the core on both CPUs, at an II no larger than the serial length of the description.
#[test]
fn serial_schedule_exists_for_every_description() {
    let mut texts = descriptions();
    texts.extend((7..=46).map(random));
    texts.extend((1..=20).map(scattered));
    let bad = failures(&texts, |t, cpu| {
        let (layer, ii, len) = core_only(t, cpu)?;
        if std::env::var_os("KSYN_CORE_TABLE").is_some() {
            let d = ksd::parse(t).map_err(|e| format!("{e:?}"))?;
            let cx = Ctx::new(&d, Model::new(cpu));
            let old = search::Budget {
                attempts: 40,
                ii_span: 24,
                stages: 3,
                climb: 100,
                seed: 1,
                ..Default::default()
            };
            let o = search::search(&cx, old).map_or(0, |f| f.sched.ii);
            eprintln!(
                "{:12} {cpu:?} bound {:3} core {ii:3} ({layer}) search {o:3} serial {len}",
                d.name,
                search::ii_bound(&cx)
            );
        }
        let fits = ii <= len;
        fits.then_some(())
            .ok_or(format!("{layer} ii {ii} above the serial length {len}"))
    });
    assert!(
        bad.is_empty(),
        "{} failures:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

// TRLC-LINKS: REQ-TC-872, REQ-TC-858
/// A residual call that keeps `k` record words as the iteration found them while the
/// iteration stores new values to all of them before the call: each word is read at the
/// start, and a chain over all of them runs before the stores.
fn kept_stored(k: usize) -> String {
    let mut t = String::from(
        "kernel keptst\nlanes 1\nregion S record bus=dm\nregion IN stream step=1 bus=dm\n\
         region OUT stream step=1 bus=dm\n",
    );
    (0..k).for_each(|i| t += &format!("obj S.s{i}\n"));
    t += "u = load IN@0\n";
    (0..k).for_each(|i| t += &format!("s{i} = load S.s{i}\na{i} = fmul u s{i}\n"));
    t += "c1 = fadd a0 a1\n";
    (2..k).for_each(|i| t += &format!("c{i} = fadd c{} a{i}\n", i - 1));
    let last = format!("c{}", k - 1);
    t += &format!("e0 = fmul {last} u\ne1 = fmul e0 u\ne2 = fmul e1 u\n");
    (0..k).for_each(|i| t += &format!("b{i} = fsub a{i} e2\nstore S.s{i} b{i}\n"));
    let objs: Vec<String> = (0..k).map(|i| format!("S.s{i}")).collect();
    let keep: Vec<String> = (0..k).map(|i| format!("s{i}")).collect();
    t += &format!(
        "store OUT@0 e2\ng = fsub e2 u\nguard call _rare if le on g keep {} reads {} writes {}\n",
        keep.join(","),
        objs.join(","),
        objs.join(",")
    );
    t
}

// TRLC-LINKS: REQ-TC-872
/// The guarantee where the call keeps words the iteration stores before it: fourteen
/// kept words cannot wait in registers from their first reads to the call, and no
/// computed value is left to spill; the serial schedule loads each again before its store
/// (and the waiting loaded values before their later readers), and its kernel emits,
/// the evaluator times it at its II and it validates, on both CPUs; the settings survive
/// the cache field.
#[test]
fn kept_words_stored_before_the_call_have_a_serial_schedule() {
    let d = ksd::parse(&kept_stored(14)).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let hit = core::serial(&cx, false)
            .expect("no cap")
            .unwrap_or_else(|| panic!("{cpu:?}: no serial schedule"));
        assert!(
            !hit.params.refresh.is_empty(),
            "{cpu:?}: no value loaded again"
        );
        let text = hit.params.text();
        let back = sharc_ksyn::rows::Params::parse(&text);
        assert_eq!(
            back.as_ref(),
            Some(&hit.params),
            "{cpu:?}: cache field {text}"
        );
        let rd = spill::apply_rounds(&d, &hit.spills);
        let rcx = Ctx::rewritten(&rd, &d, Model::new(cpu));
        let k = emit(&rcx, &hit.sched).expect("emits");
        let steady = sharc_ksyn::timing::steady(&rcx, &k);
        assert_eq!(steady, Ok(i64::from(hit.sched.ii)), "{cpu:?}");
        validate::validate(&rcx, &hit.sched, &k).unwrap_or_else(|e| panic!("{cpu:?}: {e}"));
    }
}

// TRLC-LINKS: REQ-TC-783
/// The cycles that lane stores add to an emitted body. One on the bit test flag takes its one
/// instruction. Another one is a DAG register's, in SISD: two mode changes with a slot each and
/// the store.
fn lane_store_cycles(cx: &Ctx, cpu: Cpu) -> i32 {
    let toggle = cpu
        .machine()
        .extra(sharc_isa::machine::Extra::SimdModeToggle);
    let in_sisd = |&o: &usize| {
        let lane = matches!(
            cx.g.ops[o].kind,
            sharc_ksyn::ir::Kind::Store { lane: Some(_), .. }
        );
        lane && !cx.tf_lane(o)
    };
    (0..cx.g.ops.len()).filter(in_sisd).count() as i32 * (5 + 2 * toggle as i32)
}

// TRLC-LINKS: REQ-TC-783, REQ-TC-876
/// The first feasible schedule for each shared and generated description must run
/// at its II plus the overhead of the lane stores that run in SISD.
/// A unary ALU operation counts its unused operand field (R0 as encoded) as read on
/// the 2156x, so a two-cycle result just written there stalls it: the select description
/// ran at 11 for its II 10 before the registers kept such results out of R0.
#[test]
fn core_schedules_run_at_their_ii() {
    let mut texts = descriptions();
    texts.extend((7..=86).map(random));
    let bad = failures(&texts, |t, cpu| {
        let d = ksd::parse(t).map_err(|e| format!("{e:?}"))?;
        let cx = Ctx::new(&d, Model::new(cpu));
        let lb = search::ii_bound(&cx);
        let p = core::params(3, 0);
        let Some((ii, s)) = (lb..lb + 12).find_map(|ii| Some((ii, core::build(&cx, ii, &p).ok()?)))
        else {
            return Ok(());
        };
        // an addressing miss is the core's repair, not a stall
        let Ok(k) = emit(&cx, &s) else {
            return Ok(());
        };
        let expected = ii + lane_store_cycles(&cx, cpu);
        let steady = sharc_ksyn::timing::steady(&cx, &k);
        if k.body_cycles == expected && steady == Ok(i64::from(expected)) {
            Ok(())
        } else {
            Err(format!(
                "{} {cpu:?}: expected {expected}, emitted {}, evaluator {steady:?}",
                d.name, k.body_cycles
            ))
        }
    });
    assert!(
        bad.is_empty(),
        "{} failures:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

// TRLC-LINKS: REQ-TC-892
/// Each plain loaded value of `d` read by two statements or more, loaded again for all its
/// readers after the first (one round), where a reader comes before a write of its object.
fn second_loads(d: &sharc_ksyn::desc::Desc) -> Vec<spill::Spill> {
    use sharc_ksyn::desc::Stmt;
    let loaded = d.stmts.iter().filter_map(|s| match *s {
        Stmt::Load { dst, obj, .. } if !d.scratch(obj) => Some(dst),
        _ => None,
    });
    let readers = |v: usize| {
        let reads = |s: &Stmt| match s {
            Stmt::Op { srcs, .. } => srcs.contains(&v),
            Stmt::Store { src, .. } => *src == v,
            _ => false,
        };
        let r: Vec<usize> = (0..d.stmts.len()).filter(|&j| reads(&d.stmts[j])).collect();
        r
    };
    let plan = loaded.filter_map(|val| {
        let r = readers(val);
        (r.len() >= 2).then(|| spill::Spill {
            val,
            direct: vec![r[0]],
            remat: false,
            again: true,
            skip: false,
        })
    });
    plan.filter(|s| sharc_ksyn::reload::moved(d, s).is_some())
        .collect()
}

// TRLC-LINKS: REQ-TC-892
/// A second load reads the word the first read: every shared description and twenty
/// generated ones, each loaded value read twice or more loaded again for its later
/// readers, get a core schedule on both CPUs whose kernel validates against the
/// description before the rewrite; the rewrite adds a load and leaves the uses after a
/// write of the object on the first.
#[test]
fn second_loads_read_the_same_words() {
    let mut texts = descriptions();
    texts.extend((7..=26).map(random));
    let bad = failures(&texts, |t, cpu| {
        let d = ksd::parse(t).map_err(|e| format!("{e:?}"))?;
        let plan = second_loads(&d);
        if plan.is_empty() {
            return Ok(());
        }
        let rd = spill::apply_rounds(&d, std::slice::from_ref(&plan));
        if rd.stmts.len() <= d.stmts.len() {
            return Err(format!("{} {cpu:?}: no second load added", d.name));
        }
        let rcx = Ctx::rewritten(&rd, &d, Model::new(cpu));
        let b = search::Budget {
            ii_span: 24,
            stages: 3,
            core: 2,
            ..Default::default()
        };
        let f = search::search_why(&rcx, b).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
        let rd2 = spill::apply_rounds(&rd, &f.spills);
        let rcx2 = Ctx::rewritten(&rd2, &d, Model::new(cpu));
        let k = emit(&rcx2, &f.sched)?;
        validate::validate(&rcx2, &f.sched, &k).map_err(|e| format!("{} {cpu:?}: {e}", d.name))?;
        Ok(())
    });
    assert!(
        bad.is_empty(),
        "{} failures:\n{}",
        bad.len(),
        bad.join("\n")
    );
}

// TRLC-LINKS: REQ-TC-895
/// The exact times (the SAT model of the times phase) on two shared descriptions at the
/// II their dependences and rows allow, where iterative scheduling thrashed (the select's
/// core II was 18 at the time): the kernel emits, the evaluator times it at the II and it
/// validates. Skipped when the SAT solver cannot be started.
#[test]
fn exact_times_validate() {
    if !have(sir_smt::solver::available(), SOLVERS) {
        return;
    }
    let cases = [
        (common::SELECT, Cpu::Adsp2146x, 9),
        (common::PASS, Cpu::Adsp2146x, 9),
    ];
    for (text, cpu, ii) in cases {
        let d = ksd::parse(text).expect("parses");
        let cx = Ctx::new(&d, Model::new(cpu));
        let s = core::build_exact(&cx, ii, &core::params(3, 200_000))
            .unwrap_or_else(|m| panic!("{} {cpu:?} II {ii}: {m:?}", d.name));
        let k = emit(&cx, &s).expect("emits");
        let steady = sharc_ksyn::timing::steady(&cx, &k);
        assert_eq!(steady, Ok(i64::from(ii)), "{} {cpu:?}", d.name);
        validate::validate(&cx, &s, &k).unwrap_or_else(|e| panic!("{} {cpu:?}: {e}", d.name));
    }
}

// TRLC-LINKS: REQ-TC-903
/// When the exact times phase spends its effort on the register bounds, the best times it
/// solved (every edge kept, the fewest bounds broken) go on to the registers: on a random
/// description at an effort too small for the bounds, the run gives a schedule that emits,
/// runs at the II and validates. Mutation: without the fallback the run ends with no
/// times.
#[test]
fn spent_exact_effort_keeps_the_best_times() {
    let d = ksd::parse(&random(12)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let ii = 14;
    let s = core::build_exact(&cx, ii, &core::params(3, 500))
        .unwrap_or_else(|m| panic!("II {ii}: {m:?}"));
    let k = emit(&cx, &s).expect("emits");
    assert_eq!(sharc_ksyn::timing::steady(&cx, &k), Ok(i64::from(ii)));
    validate::validate(&cx, &s, &k).expect("validates");
}

// TRLC-LINKS: REQ-TC-905
/// When a whole solve of the exact model with its register bounds spends its share of the
/// effort, the best times are mended in neighbourhoods until the bounds hold: on a record
/// of scattered words (SHARC+, II 60, effort 2000) the run's times colour (every value
/// has a register; the addressing is the core's next judge). Mutation: without the mending the best
/// times go to the registers as they are and the run ends with a register miss.
#[test]
fn exact_times_mended_in_neighbourhoods() {
    let d = ksd::parse(&scattered(6)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2156x));
    let ii = 60;
    if let Err(m) = core::build_exact(&cx, ii, &core::params(3, 2000)) {
        panic!("II {ii}: {m:?}");
    }
}

// TRLC-LINKS: REQ-TC-907
/// When the register bounds refute the exact times, the run goes on with its best times:
/// a random description on SHARC+ at II 20 (effort 2000) gets a kernel that emits, runs at
/// its II and validates. Mutation: answering "no schedule at this II" there ends the run
/// with a times miss.
#[test]
fn register_bounds_do_not_refute_the_times() {
    let d = ksd::parse(&random(29)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2156x));
    let ii = 20;
    let s = core::build_exact(&cx, ii, &core::params(3, 2000))
        .unwrap_or_else(|m| panic!("II {ii}: {m:?}"));
    let k = emit(&cx, &s).expect("emits");
    assert_eq!(sharc_ksyn::timing::steady(&cx, &k), Ok(i64::from(ii)));
    validate::validate(&cx, &s, &k).expect("validates");
}

// TRLC-LINKS: REQ-TC-906
/// A run after a repair starts from the exact times of the run before it: on a record of
/// scattered words (SHARC+, II 25, effort 2000 per run) the core's repairs reach a kernel
/// that validates, and its cache record replays from the times it holds to the same
/// schedule. Mutation: without the carried times every run starts cold and the core gives
/// up at this II.
#[test]
fn repairs_carry_the_exact_times() {
    let d = ksd::parse(&scattered(3)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2156x));
    let ii = 25;
    let start = core::Start {
        params: sharc_ksyn::rows::Params {
            warm: true,
            ..core::params(3, 2000)
        },
        log: false,
    };
    let hit = core::at_ii(&cx, ii, &start)
        .expect("no cap")
        .unwrap_or_else(|| panic!("no schedule at II {ii}"));
    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, Model::new(Cpu::Adsp2156x));
    let k = emit(&rcx, &hit.sched).expect("emits");
    assert_eq!(sharc_ksyn::timing::steady(&rcx, &k), Ok(i64::from(ii)));
    validate::validate(&rcx, &hit.sched, &k).expect("validates");
    // a cache record replays from the times it holds, to the same schedule
    let text = hit.params.text();
    let p = sharc_ksyn::rows::Params::parse(&text).expect("the record parses");
    let again = core::replay(&rcx, ii, &p).expect("the record replays");
    assert_eq!(format!("{again:?}"), format!("{:?}", hit.sched));
}

// TRLC-LINKS: REQ-TC-897
/// The exact colouring: a ring of four lives each meeting its two neighbours colours with
/// two registers (alternating); three lives meeting each other do not.
#[test]
fn exact_colouring() {
    use sharc_ksyn::colorsat::{assign, Lives};
    let row = |bits: u64| vec![bits];
    let ring = [row(0b0011), row(0b0110), row(0b1100), row(0b1001)];
    let two = [0b11u16; 4];
    let got = assign(
        &[0, 1, 2, 3],
        Lives {
            cells: &ring,
            mask: &two,
        },
        600_000,
    )
    .expect("no cap")
    .expect("a ring of four takes two registers");
    for (k, &(_, r)) in got.iter().enumerate() {
        let next = got[(k + 1) % 4].1;
        assert_ne!(r, next, "neighbours share a register");
        assert!(two[k] >> r & 1 != 0);
    }
    let clique = [row(0b111), row(0b111), row(0b111)];
    assert_eq!(
        assign(
            &[0, 1, 2],
            Lives {
                cells: &clique,
                mask: &[0b11; 3],
            },
            600_000,
        ),
        Ok(None)
    );
}

/// The kernel text of the core's schedule at `ii` with the exact times phase at effort
/// `exact` and the wall-clock safety cap `cap_ms` (`Ok(None)`: no schedule at `ii`).
fn exact_kernel(
    d: &sharc_ksyn::desc::Desc,
    cpu: Cpu,
    (ii, exact, cap_ms): (i32, u64, Option<u64>),
) -> Result<Option<String>, core::Capped> {
    let cx = Ctx::new(d, Model::new(cpu));
    let params = sharc_ksyn::rows::Params {
        cap_ms,
        ..core::params(3, exact)
    };
    let start = core::Start { params, log: false };
    let Some(hit) = core::at_ii(&cx, ii, &start)? else {
        return Ok(None);
    };
    let rd = spill::apply_rounds(d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, d, Model::new(cpu));
    let k = emit(&rcx, &hit.sched).expect("emits");
    Ok(Some(format!("{}\n{}", hit.params.text(), k.asm)))
}

// TRLC-LINKS: REQ-TC-898
/// The exact phases decide by effort (SAT conflicts), never by time: the same description
/// and effort give the same kernel with the machine idle or loaded and whatever the safety
/// cap, and so does an effort too small to finish; a cap that stops a solve fails the
/// search (an error naming the cap), with no kernel and no fallback to the serial schedule.
#[test]
fn exact_kernels_do_not_depend_on_load_or_time() {
    let cases = [
        (common::SELECT, Cpu::Adsp2146x, 9),
        (common::PASS, Cpu::Adsp2156x, 9),
    ];
    for (text, cpu, ii) in cases {
        let d = ksd::parse(text).expect("parses");
        for exact in [200_000, 3] {
            same_kernel_loaded_and_capped(&d, cpu, (ii, exact));
        }
        a_capped_search_fails(&d, cpu);
    }
}

/// `f`'s answer with four threads spinning beside it (a loaded machine).
fn under_load<T>(f: impl FnOnce() -> T) -> T {
    use std::sync::atomic::{AtomicBool, Ordering};
    let stop = AtomicBool::new(false);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                let mut x = 1u64;
                while !stop.load(Ordering::Relaxed) {
                    x = std::hint::black_box(x.wrapping_mul(6364136223846793005) + 1);
                }
            });
        }
        let got = f();
        stop.store(true, Ordering::Relaxed);
        got
    })
}

/// The kernel of `d` at `ii` with the exact phases at effort `exact` is the same on an idle
/// machine, on a loaded one with a generous cap, and with a cap of 1 ms whenever that cap
/// does not stop a solve; at a large effort there is a kernel.
fn same_kernel_loaded_and_capped(d: &sharc_ksyn::desc::Desc, cpu: Cpu, (ii, exact): (i32, u64)) {
    let idle = exact_kernel(d, cpu, (ii, exact, None)).expect("no cap");
    if exact > 3 {
        assert!(idle.is_some(), "{} {cpu:?}: no kernel at II {ii}", d.name);
    }
    let loaded = under_load(|| exact_kernel(d, cpu, (ii, exact, Some(3_600_000))));
    assert_eq!(
        loaded.expect("no cap"),
        idle,
        "{} {cpu:?} effort {exact}",
        d.name
    );
    if let Ok(tight) = exact_kernel(d, cpu, (ii, exact, Some(1))) {
        assert_eq!(tight, idle, "{} {cpu:?}: a cap changed the kernel", d.name);
    }
}

/// A search of `d` whose safety cap stops a solve fails, naming the cap.
fn a_capped_search_fails(d: &sharc_ksyn::desc::Desc, cpu: Cpu) {
    let cx = Ctx::new(d, Model::new(cpu));
    let capped = search::Budget {
        ii_span: 4,
        stages: 3,
        core: 2,
        exact: 200_000,
        cap_ms: Some(0),
        ..Default::default()
    };
    match search::search_why(&cx, capped) {
        Ok(f) => panic!("{} {cpu:?}: a capped search gave II {}", d.name, f.sched.ii),
        Err(why) => assert!(why.capped.is_some(), "{} {cpu:?}: {why}", d.name),
    }
}

// TRLC-LINKS: REQ-TC-899
/// The exact times keep the accesses of a still record that need an index register of their
/// own within the pairs limit (the others go bare and ride any chain of the record): over
/// records of many scattered words, with limits 0 and 2, no more accesses than the limit
/// share an instruction, and with limit 0 (every record access bare) the kernel emits and
/// validates however scattered the words are.
#[test]
fn exact_times_keep_the_pairs_limit() {
    for seed in [1] {
        let d = ksd::parse(&scattered(seed)).expect("parses");
        for limit in [0, 2] {
            exact_times_within(&d, limit);
        }
    }
}

/// The exact times of `d` with the pairs limit `limit`: no more record accesses than the
/// limit share an instruction, and with limit 0 the kernel emits and validates.
fn exact_times_within(d: &sharc_ksyn::desc::Desc, limit: u32) {
    use sharc_ksyn::ir::Kind;
    use sharc_ksyn::sched::PartKind;
    let cx = Ctx::new(d, Model::new(Cpu::Adsp2146x));
    let record = |op: usize| match cx.g.ops[op].kind {
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => cx.d.objs[obj].region == 0,
        _ => false,
    };
    let p = sharc_ksyn::rows::Params {
        pairs: Some(limit),
        ..core::params(3, 50_000)
    };
    let lb = search::ii_bound(&cx);
    let Some((ii, s)) =
        (lb..lb + 24).find_map(|ii| Some((ii, core::build_exact(&cx, ii, &p).ok()?)))
    else {
        panic!("{} limit {limit}: no exact times", d.name);
    };
    let row = |t: i32| t.rem_euclid(ii);
    let busy = |q: &sharc_ksyn::sched::Part| {
        matches!(q.kind, PartKind::Mem(_) | PartKind::Move | PartKind::Call)
    };
    let shared = s
        .parts
        .iter()
        .filter(|q| matches!(q.kind, PartKind::Mem(_)) && record(q.op))
        .filter(|q| {
            s.parts
                .iter()
                .any(|r| busy(r) && row(r.t) == row(q.t) && (r.op, r.t) != (q.op, q.t))
        })
        .count();
    assert!(
        shared <= limit as usize,
        "{} limit {limit} II {ii}: {shared} shared",
        d.name
    );
    if limit > 0 {
        // the other places' chains and scratch registers may leave fewer free
        return;
    }
    let k = emit(&cx, &s).unwrap_or_else(|e| panic!("{} limit {limit}: {e}", d.name));
    validate::validate(&cx, &s, &k).unwrap_or_else(|e| panic!("{}: {e}", d.name));
}

// TRLC-LINKS: REQ-TC-901
/// The exact times count the accesses of a still record that are alone among the accesses
/// beside compute (`-32..=31` from an index register) per window of 64 words, not per
/// access: over records of 32 words with the limit 1, the shared accesses and the fewest
/// windows that hold the near ones stay within the limit, some kernel has more near
/// accesses than the limit (one per access would refuse it), and every kernel emits (the
/// addressing covers the near words with as many still index registers) and validates.
#[test]
fn near_accesses_count_per_window() {
    let mut most = 0;
    for seed in 1..=4 {
        let text = scattered_in(seed, 16);
        let d = ksd::parse(&text).expect("parses");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let limit = 1;
        let p = sharc_ksyn::rows::Params {
            pairs: Some(limit),
            ..core::params(3, 50_000)
        };
        let lb = search::ii_bound(&cx);
        let Some((ii, s)) =
            (lb..lb + 32).find_map(|ii| Some((ii, core::build_exact(&cx, ii, &p).ok()?)))
        else {
            panic!("{}: no exact times", d.name);
        };
        let (shared, mut near) = record_forms(&cx, &s, ii);
        near.sort_unstable();
        let windows = windows_of(&near);
        assert!(
            shared + windows <= limit,
            "{} II {ii}: {shared} shared, {windows} windows of {} near",
            d.name,
            near.len()
        );
        most = most.max(near.len());
        let k = emit(&cx, &s).unwrap_or_else(|e| panic!("{}: {e}", d.name));
        validate::validate(&cx, &s, &k).unwrap_or_else(|e| panic!("{}: {e}", d.name));
    }
    assert!(most > 1, "no kernel with more near accesses than the limit");
}

// TRLC-LINKS: REQ-TC-901
/// The word in the record (region 0) op `op` accesses, for a load or a store of both lanes.
fn record_word(cx: &Ctx, op: usize) -> Option<i64> {
    use sharc_ksyn::ir::Kind;
    match cx.g.ops[op].kind {
        Kind::Load { obj, .. }
        | Kind::Store {
            obj, lane: None, ..
        } if cx.d.objs[obj].region == 0 => Some(i64::from(cx.d.objs[obj].at.unwrap_or(0))),
        _ => None,
    }
}

// TRLC-LINKS: REQ-TC-901
/// The record's accesses whose form the limit counts (no lane store), placed once (a load
/// placed again for far readers has no form of its own) in schedule `s` at `ii`: how many
/// share their row with another access, and the words of those beside compute alone.
fn record_forms(cx: &Ctx, s: &sharc_ksyn::sched::Schedule, ii: i32) -> (u32, Vec<i64>) {
    use sharc_ksyn::sched::{Part, PartKind};
    let row = |t: i32| t.rem_euclid(ii);
    let mem = |q: &Part| matches!(q.kind, PartKind::Mem(_));
    let once = |op: usize| s.parts.iter().filter(|q| q.op == op && mem(q)).count() == 1;
    let busy = |q: &Part| matches!(q.kind, PartKind::Mem(_) | PartKind::Move | PartKind::Call);
    let comp = |q: &Part| matches!(q.kind, PartKind::Mul | PartKind::Alu | PartKind::Cond);
    let (mut shared, mut near) = (0, Vec::new());
    for q in s.parts.iter().filter(|q| mem(q)) {
        let Some(w) = record_word(cx, q.op).filter(|_| once(q.op)) else {
            continue;
        };
        let beside = |f: &dyn Fn(&Part) -> bool| {
            (s.parts.iter()).any(|r| f(r) && row(r.t) == row(q.t) && (r.op, r.t) != (q.op, q.t))
        };
        if beside(&busy) {
            shared += 1;
        } else if beside(&comp) {
            near.push(w);
        }
    }
    (shared, near)
}

// TRLC-LINKS: REQ-TC-901
/// The fewest windows of 64 words that hold the sorted words `near`.
fn windows_of(near: &[i64]) -> u32 {
    let (mut windows, mut end) = (0, i64::MIN);
    for &w in near {
        if w > end {
            windows += 1;
            end = w + 63;
        }
    }
    windows
}

// TRLC-LINKS: REQ-TC-908
/// Chain-step counting: over descriptions of a record of state words (each loaded and
/// stored) and a table of constants, the exact times with the index registers counted by
/// the chains' steps leave the addressing enough registers (the kernel emits and validates
/// at the II the times were found on), where the exact times without the count leave the
/// addressing short on some of them.
#[test]
fn chain_steps_count_the_index_registers() {
    let mut short = 0;
    for seed in 2..=3 {
        let d = ksd::parse(&state_and_table(seed)).expect("parses");
        let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
        let lb = search::ii_bound(&cx);
        let first = |chains: bool| {
            let p = sharc_ksyn::rows::Params {
                chains,
                ..core::params(3, 50_000)
            };
            (lb..lb + 24).find_map(|ii| Some((ii, core::build_exact(&cx, ii, &p).ok()?)))
        };
        let (ii, s) = first(true).unwrap_or_else(|| panic!("{}: no exact times", d.name));
        let k = emit(&cx, &s).unwrap_or_else(|e| panic!("{} II {ii}: {e}", d.name));
        validate::validate(&cx, &s, &k).unwrap_or_else(|e| panic!("{}: {e}", d.name));
        if let Some((_, s)) = first(false) {
            short += usize::from(emit(&cx, &s).is_err_and(|e| e.starts_with("out of")));
        }
    }
    assert!(
        short > 0,
        "no description leaves the addressing short without the count"
    );
}

// TRLC-LINKS: REQ-TC-908
/// A description over a record of 8 to 13 state words (each loaded, then stored with a new
/// value) and a table of 20 to 39 constants read once each, with an input and an output
/// stream: the record's words are hot (two accesses), the table's main.
fn state_and_table(seed: u64) -> String {
    let mut r = sharc_ksyn::rng::Rng::new(seed);
    let n = 8 + r.next_u64() % 6;
    let m = 2 * n + 4 + r.next_u64() % 10;
    let mut d = format!(
        "kernel st{seed}\nlanes 2\nregion R record bus=dm\nregion C table bus=any\n\
         region IN stream step=1 bus=dm\nregion OUT stream step=1 bus=dm\n"
    );
    (0..n).for_each(|k| d += &format!("obj R.r{k}\n"));
    (0..m).for_each(|k| d += &format!("obj C.c{k} x=0.5f y=0.5f\n"));
    d += "u = load IN@0\n";
    let mut last = "u".to_string();
    for k in 0..n {
        d += &format!("s{k} = load R.r{k}\n");
        d += &format!("a{k} = load C.c{}\nb{k} = load C.c{}\n", 2 * k, 2 * k + 1);
        let op = ["fadd", "fsub", "fmax"][(r.next_u64() % 3) as usize];
        d += &format!("p{k} = fmul a{k} s{k}\nq{k} = fmul b{k} {last}\nv{k} = {op} p{k} q{k}\n");
        last = format!("v{k}");
    }
    for k in (2 * n)..m {
        d += &format!("e{k} = load C.c{k}\nf{k} = fadd e{k} {last}\n");
        last = format!("f{k}");
    }
    for k in 0..n {
        d += &format!("store R.r{k} v{k}\n");
    }
    d += &format!("store OUT@0 {last}\n");
    d
}

// TRLC-LINKS: REQ-TC-909
/// The register repairs as choices of the exact times: on a description whose record words
/// are each read early and again late (2146x, II 24, effort 2000 per run, carried times) the
/// core that offers second loads to the times reaches a kernel that emits,
/// runs at the II and validates, its cache record (the offers the times left out marked)
/// replays to the same schedule, and the core whose repairs rewrite the description gives up
/// at that II. Mutation: without the choices the core gives up.
#[test]
fn register_repairs_are_choices_of_the_times() {
    let d = ksd::parse(&crowded(3)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let ii = 24;
    let core_at = |choose: bool| {
        let start = core::Start {
            params: sharc_ksyn::rows::Params {
                warm: true,
                choose,
                ..core::params(3, 2000)
            },
            log: false,
        };
        core::at_ii(&cx, ii, &start).expect("no cap")
    };
    assert!(core_at(false).is_none(), "the rewriting core finds II {ii}");
    let hit = core_at(true).unwrap_or_else(|| panic!("no schedule at II {ii}"));
    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, Model::new(Cpu::Adsp2146x));
    let k = emit(&rcx, &hit.sched).expect("emits");
    assert_eq!(sharc_ksyn::timing::steady(&rcx, &k), Ok(i64::from(ii)));
    validate::validate(&rcx, &hit.sched, &k).expect("validates");
    let text = spill::text(&hit.spills);
    let rounds = spill::parse(&text).expect("the rounds parse");
    assert_eq!(spill::apply_rounds(&d, &rounds).stmts, rd.stmts);
    let p = sharc_ksyn::rows::Params::parse(&hit.params.text()).expect("the record parses");
    let again = core::replay(&rcx, ii, &p).expect("the record replays");
    assert_eq!(format!("{again:?}"), format!("{:?}", hit.sched));
}

// TRLC-LINKS: REQ-TC-910
/// Level chains: on a record of state words (each loaded, read in two passes and stored),
/// with chain-step counting and second loads as choices, the core finds a schedule at II 25
/// on the 2146x whose kernel emits, runs at the II and validates, its cache record replays to
/// the same schedule, and the record's words have level runs; without the level chains every
/// state word is hot and the core gives up at that II. Mutation: without the level chains the
/// core gives up.
#[test]
fn level_chains_walk_state_words() {
    let d = ksd::parse(&crowded(3)).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let ii = 25;
    let core_at = |levels: bool| {
        let start = core::Start {
            params: sharc_ksyn::rows::Params {
                warm: true,
                choose: true,
                chains: true,
                levels,
                ..core::params(3, 2000)
            },
            log: false,
        };
        core::at_ii(&cx, ii, &start).expect("no cap")
    };
    assert!(
        core_at(false).is_none(),
        "the core without levels finds II {ii}"
    );
    let hit = core_at(true).unwrap_or_else(|| panic!("no schedule at II {ii}"));
    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, Model::new(Cpu::Adsp2146x));
    let k = emit(&rcx, &hit.sched).expect("emits");
    assert_eq!(sharc_ksyn::timing::steady(&rcx, &k), Ok(i64::from(ii)));
    validate::validate(&rcx, &hit.sched, &k).expect("validates");
    let laid = sharc_ksyn::laid::Laid::with_levels(&rcx, (&hit.sched.hot, true));
    assert!(!laid.runs.is_empty(), "no level runs");
    let p = sharc_ksyn::rows::Params::parse(&hit.params.text()).expect("the record parses");
    assert!(p.levels, "the record keeps the level chains");
    let again = core::replay(&rcx, ii, &p).expect("the record replays");
    assert_eq!(format!("{again:?}"), format!("{:?}", hit.sched));
}
