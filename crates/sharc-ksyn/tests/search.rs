// SPDX-License-Identifier: GPL-3.0-or-later
//! The search on a small description: a schedule at or above the bound, the same one for the same seed.

use sharc_isa::target::Cpu;
use sharc_ksyn::{ksd, model::Model, prep::Ctx, report, search};

const SMALL: &str = "
kernel small
lanes 2
region C table bus=any
region S record bus=pm
region IO stream step=1 circ bus=dm
obj C.k x=d->a y=0.5f
obj S.s
pin two r7 2.0
u = load IO@0
k = load C.k
s = load S.s
t = fmul u k
n = fadd t s
store S.s n
d = fsub n s
g = fmin d d
guard call _rare if le on g keep d
";

// TRLC-LINKS: REQ-TC-782
fn budget(seed: u64) -> search::Budget {
    search::Budget {
        attempts: 50,
        ii_span: 8,
        seed,
        stages: 1,
        climb: 50,
        ..Default::default()
    }
}

// TRLC-LINKS: REQ-TC-781, REQ-TC-782
#[test]
fn small_kernel_schedules_deterministically() {
    let d = ksd::parse(SMALL).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let a = search::search(&cx, budget(7)).expect("schedules");
        let b = search::search(&cx, budget(7)).expect("schedules");
        assert!(a.sched.ii >= search::ii_bound(&cx));
        assert_eq!(a.sched.parts.len(), cx.g.ops.len());
        let text = report::text(&cx, &a.sched);
        assert!(text.starts_with(&format!("ii {} ", a.sched.ii)));
        assert_eq!(text, report::text(&cx, &b.sched));
    }
}

// TRLC-LINKS: REQ-TC-782
/// A cached record replays the search's schedule; its knobs survive the text form.
#[test]
fn cache_replays_the_search() {
    use sharc_ksyn::cache;
    let d = ksd::parse(SMALL).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2156x));
    let f = search::search(&cx, budget(5)).expect("schedules");
    let text = cache::knobs_text(&f.knobs);
    let back = cache::parse_knobs(&text).expect("parses back");
    assert_eq!(cache::knobs_text(&back), text);
    let dir = std::env::temp_dir().join(format!("ksyn-cache-{}", std::process::id()));
    let key = cache::key(&cx, &budget(5));
    cache::put(
        &dir,
        key,
        &cache::Record {
            ii: f.sched.ii,
            knobs: back,
            spills: f.spills.clone(),
        },
    )
    .expect("writes");
    let r = cache::get(&dir, key).expect("hit");
    let _ = std::fs::remove_file(&dir);
    let s = cache::replay(&cx, &r).expect("replays");
    assert_eq!(report::text(&cx, &s), report::text(&cx, &f.sched));
    assert_ne!(key, cache::key(&cx, &budget(6)));
}

// TRLC-LINKS: REQ-TC-975
/// The cache key tells the core's mode and the spill rounds apart: a record of the serial
/// schedule (core 2) or of a search without spills is never replayed for another mode.
#[test]
fn cache_key_has_the_core_mode_and_spills() {
    use sharc_ksyn::cache;
    let d = ksd::parse(SMALL).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2156x));
    let b = budget(5);
    let key = cache::key(&cx, &b);
    for other in [
        search::Budget {
            core: 2,
            ..b.clone()
        },
        search::Budget {
            core: 1,
            ..b.clone()
        },
        search::Budget {
            spill: (3, b.spill.1),
            ..b.clone()
        },
        search::Budget {
            spill: (b.spill.0, b.spill.1 + 1),
            ..b.clone()
        },
        search::Budget {
            robust: !b.robust,
            ..b.clone()
        },
        search::Budget {
            remat: !b.remat,
            ..b.clone()
        },
    ] {
        assert_ne!(key, cache::key(&cx, &other), "{other:?}");
    }
    assert_eq!(key, cache::key(&cx, &b.clone()));
}

/// Six loads and six stores of a stream the description puts on the DM bus, two of a table.
const DM_BOUND: &str = "
kernel dmb
lanes 1
region R stream step=8 bus=dm
region C table bus=any
obj C.k x=1.0f
obj C.j x=2.0f
a = load R@0
b = load R@1
c = load R@2
d = load R@3
e = load R@4
f = load R@5
k = load C.k
j = load C.j
p = fmul a k
q = fmul b j
store R@6 p
store R@7 q
store R@0 c
store R@1 d
store R@2 e
store R@3 f
";

// TRLC-LINKS: REQ-TC-840
/// The bus bound counts the accesses a region's bus fixes on that bus (twelve on DM, the
/// table's two on PM), and a search that cannot reach a schedule names its bounds and the
/// limits that stopped its attempts.
#[test]
fn bounds_name_the_binding_limit() {
    use sharc_ksyn::bound::Bounds;
    let d = ksd::parse(DM_BOUND).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let b = Bounds::of(&cx, 1);
    assert_eq!(b.top().ii, 12, "{}", b.text());
    assert!(b
        .top()
        .why
        .starts_with("data buses: 12 accesses on DM only [R]"));
    assert_eq!(search::ii_bound(&cx), 12);
    let none = search::Budget {
        attempts: 2,
        ii_span: 0,
        stages: 1,
        min_ii: 1,
        ..Default::default()
    };
    let found = search::search_why(&cx, none.clone());
    if let Err(why) = found {
        let text = why.to_string();
        assert!(
            text.starts_with("no schedule at II 12..=12; bound 12 (data buses"),
            "{text}"
        );
        assert!(why.misses.iter().all(|m| m.0 == 12 && m.2 > 0));
    }
}

/// A rotary pass of streampass (computerotary bb8 p2): 38 accesses on DM at scattered
/// offsets of the records stream R and the instance S0.
const SCATTERED: &str = "
kernel scattered
lanes 1
region R stream step=92 bus=dm
region S0 stream step=0 bus=dm
region C table bus=any
obj C.t701 x=%701 y=%701
obj C.t4620 x=%4620 y=%4620
obj C.t4622 x=%4622 y=%4622
obj C.t4626 x=%4626 y=%4626
v1 = load R@2
v2 = load S0@41
store S0@41 v1
v3 = load C.t701
v4 = fmul v3 v1
store R@8 v4
v5 = load S0@42
store S0@42 v2
v6 = fmul v3 v5
store R@10 v6
v7 = load S0@48
v8 = load S0@51
v9 = fmul v7 v8
v10 = load S0@47
v11 = load S0@52
store S0@52 v8
v12 = fmul v10 v11
v13 = fsub v9 v12
v14 = load S0@45
v15 = fadd v6 v2
v16 = fadd v15 v4
v17 = fmul v14 v16
v18 = fadd v13 v17
v19 = load S0@49
v20 = fmul v19 v18
store S0@51 v20
v21 = load S0@54
v22 = fmul v7 v21
v23 = load S0@55
store S0@55 v21
v24 = fmul v10 v23
v25 = fsub v22 v24
v26 = fmul v3 v20
v27 = fadd v8 v26
v28 = fmul v3 v11
v29 = fadd v27 v28
v30 = fmul v14 v29
v31 = fadd v25 v30
v32 = fmul v19 v31
store S0@54 v32
v33 = load S0@60
store R@66 v33
v34 = load S0@62
store R@3 v34
v35 = load C.t4620
v36 = iadd v34 v35
v37 = load C.t4622
v38 = iand v36 v37
store R@65 v38
v39 = load S0@64
store R@67 v39
v40 = load S0@61
v41 = fmul v40 v32
store R@68 v41
v42 = fmul v33 v21
store R@69 v42
v43 = load S0@59
v44 = fmul v43 v23
store R@70 v44
store R@9 v2
store R@11 v34
store R@15 v34
store R@18 v34
store R@21 v34
store R@60 v34
v45 = load C.t4626
v46 = iadd v34 v45
store S0@62 v46
";

// TRLC-LINKS: REQ-TC-781, REQ-TC-840
/// With the robust rules (no reload that takes a slot the accesses still need, solo
/// accesses starting their own chains, alone-placement retries when the index or modify
/// registers run out) the scattered pass schedules within 15 % of its bus bound on both
/// CPUs and validates; without them the same budget finds nothing.
#[test]
fn scattered_offsets_schedule_near_the_bound() {
    use sharc_ksyn::{emit, validate};
    let d = ksd::parse(SCATTERED).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let bound = search::ii_bound(&cx);
        let b = search::Budget {
            attempts: 100,
            ii_span: 5,
            seed: 1,
            stages: 1,
            climb: 1000,
            ..Default::default()
        };
        let f = search::search_why(&cx, b.clone()).expect("schedules");
        assert!(
            f.sched.ii * 100 <= bound * 115,
            "II {} bound {bound}",
            f.sched.ii
        );
        let k = emit::emit(&cx, &f.sched).expect("emits");
        validate::validate(&cx, &f.sched, &k).expect("validates");
        let old = search::Budget { robust: false, ..b };
        assert!(search::search_why(&cx, old).is_err());
    }
}

/// A press of `n` squares `(x + c_i)^2` whose sums chain: every `x + c_i` is read twice
/// by its square and once by the chain.
fn press(n: usize) -> String {
    let mut t = format!(
        "kernel press\nlanes 1\nregion IN stream step=1 bus=dm\n\
         region OUT stream step={} bus=dm\nregion C table bus=any\n",
        n + 1
    );
    for i in 0..n {
        t.push_str(&format!("obj C.c{i} x={}.0f\n", i + 1));
    }
    t.push_str("x = load IN@0\n");
    for i in 0..n {
        t.push_str(&format!(
            "c{i} = load C.c{i}\na{i} = fadd x c{i}\np{i} = fmul a{i} a{i}\nstore OUT@{i} p{i}\n"
        ));
    }
    t.push_str("s0 = fadd a0 a1\n");
    for i in 2..n {
        t.push_str(&format!("s{} = fadd s{} a{i}\n", i - 1, i - 2));
    }
    t.push_str(&format!("store OUT@{n} s{}\n", n - 2));
    t
}

// TRLC-LINKS: REQ-TC-844, REQ-TC-845
/// Squares close their operand's register (both reads count) and lifetime-sensitive
/// placement keeps the press within the registers: it schedules and validates.
#[test]
fn squares_and_late_placement_keep_the_press_in_registers() {
    use sharc_ksyn::{emit, validate};
    let d = ksd::parse(&press(12)).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let cx = Ctx::new(&d, Model::new(cpu));
        let b = search::Budget {
            attempts: 40,
            ii_span: 60,
            seed: 1,
            stages: 3,
            spill: (3, 4),
            fix: search::parse_fix("late=1"),
            ..Default::default()
        };
        let f = search::search_why(&cx, b).expect("schedules");
        let k = emit::emit(&cx, &f.sched).expect("emits");
        validate::validate(&cx, &f.sched, &k).expect("validates");
    }
}

// TRLC-LINKS: REQ-TC-845
/// The values that cross an exit guard: made before it, read after it.
#[test]
fn guard_live_names_values_read_after_the_guard() {
    let d = ksd::parse(SMALL).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    assert_eq!(
        sharc_ksyn::bound::guard_live(&cx),
        None,
        "a call guard is no exit"
    );
    let exit = "kernel gx\nlanes 1\nregion IO stream step=1 bus=dm\nregion S record bus=pm\n\
                obj S.s\nu = load IO@0\ns = load S.s\nt = fmul u s\nm = fadd t s\n\
                guard exit _cold if le on m\nn = fadd t u\nstore S.s n\n";
    let d = ksd::parse(exit).expect("parses");
    let cx = Ctx::new(&d, Model::new(Cpu::Adsp2146x));
    let held = sharc_ksyn::bound::guard_live(&cx).expect("exit guard");
    let names: Vec<&str> = held.iter().map(|&v| d.vals[v].as_str()).collect();
    assert_eq!(names, ["t"], "t is made before the guard and read after it");
}

// TRLC-LINKS: REQ-TC-894
/// The PM conflict cache (16 sets x 2 ways on both CPUs) holds 32 conflicting fetches; each
/// PM access past them stalls at least a cycle per iteration: 40 loads of a PM record take
/// 40 rows and 8 stalls.
#[test]
fn pm_conflict_cache_counts_in_the_bus_bound() {
    use sharc_ksyn::bound::Bounds;
    let mut text = String::from("kernel pmcap\nlanes 1\nregion S record bus=pm\n");
    text += "region OUT stream step=1 bus=dm\n";
    text += &(0..40).map(|k| format!("obj S.s{k}\n")).collect::<String>();
    text += &(0..40)
        .map(|k| format!("v{k} = load S.s{k}\n"))
        .collect::<String>();
    text += "a0 = fadd v0 v1\n";
    text += &(2..40)
        .map(|k| format!("a{} = fadd a{} v{k}\n", k - 1, k - 2))
        .collect::<String>();
    text += "store OUT@0 a38\n";
    let d = ksd::parse(&text).expect("parses");
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let b = Bounds::of(&Ctx::new(&d, Model::new(cpu)), 4);
        let why = &b.top().why;
        assert_eq!(
            (
                b.top().ii,
                why.ends_with("32 PM accesses without conflict stalls")
            ),
            (48, true),
            "{cpu:?}: {}",
            b.text()
        );
    }
}
