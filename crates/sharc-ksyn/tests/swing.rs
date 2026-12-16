// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! Mutation-verified tests for the cone-wave swing scheduler (`KSYN_SWING`, REQ-TC-911,
//! REQ-TC-912, REQ-TC-914, REQ-TC-916): plumbing, cache replay, cone-wave placement,
//! balanced MF orientation, dynamic `pair_ok`, PM-off-REC placement, bus-budgeted second
//! loads, chain-step addressing, and determinism.

use sharc_isa::target::Cpu;
use sharc_ksyn::{
    bound::Bounds,
    cache,
    color::Why,
    core::{self, Miss, Start},
    desc::RegionKind,
    emit::emit,
    ir::Kind,
    ksd,
    model::Model,
    mrt::Bus,
    prep::Ctx,
    rows::Params,
    sched::PartKind,
    search::{self, Budget},
    spill, timing, validate,
};

// TRLC-LINKS: REQ-TC-911
/// Parse description `text` for `cpu` and build its `Ctx`.
fn ctx_of(text: &str, cpu: Cpu) -> (sharc_ksyn::desc::Desc, Model) {
    let d = ksd::parse(text).expect("parse ksd");
    (d, Model::new(cpu))
}

// TRLC-LINKS: REQ-TC-911
/// Emit, time at `ii`, and validate `sched` on `cx`; returns assembly text on success.
fn judge(cx: &Ctx, sched: &sharc_ksyn::sched::Schedule, ii: i32) -> String {
    let k = emit(cx, sched).expect("emit kernel");
    assert_eq!(timing::steady(cx, &k).expect("steady"), i64::from(ii));
    validate::validate(cx, sched, &k).expect("validate kernel");
    k.asm
}

// TRLC-LINKS: REQ-TC-911
/// Small 10-channel guarded kernel: intrinsic serial `MaxLive` is ~5, while breadth-first
/// ALAP opens all channels at once and overflows the 16-register file without spills.
fn multichannel_ksd() -> String {
    let mut t = String::from(
        "kernel mchan\nlanes 1\nregion A stream step=1 bus=any\n\
         region B stream step=1 bus=any\nregion OUT stream step=1 bus=dm\n\
         k = load A@10\n",
    );
    for c in 0..10 {
        t += &format!("a{c} = load A@{c}\nb{c} = load B@{c}\n");
        t += &format!("p{c} = fmul a{c} b{c}\n");
        t += &format!("d{c} = fmul a{c} p{c}\n");
        t += &format!("q{c} = fadd d{c} k\n");
        t += &format!("s{c} = fsub q{c} d{c}\n");
        t += &format!("store OUT@{c} s{c}\n");
    }
    t += "g = fsub s9 q9\nguard call _rare if le on g writes OUT@9\n";
    t
}

// TRLC-LINKS: REQ-TC-912
/// Synthetic kernel where 6 long-lived values `c0..c5` are each read as operand 1 (`MulY`,
/// `R4-7`) of a commutative `fmul(y_k, c_k)` and held live across the entire chain via non-MF
/// `iadd`s: static `Rows::orient` overflows `R4-7` (6 > 4), while balanced orientation splits
/// them 3/3 across `R0-3` and `R4-7`.
fn muly_skew_ksd() -> String {
    let mut t = String::from(
        "kernel muly_skew\nlanes 1\nregion A stream step=1 bus=any\n\
         region B stream step=1 bus=any\nregion OUT stream step=1 bus=dm\n",
    );
    t += "u = load A@0\nv = load B@0\n";
    for k in 0..6 {
        t += &format!("x{k} = load A@{}\nc{k} = fadd u x{k}\n", k + 1);
    }
    for k in 0..6 {
        t += &format!("y{k} = load B@{}\nm{k} = fmul y{k} c{k}\n", k + 1);
        if k == 0 {
            t += "w0 = fadd m0 v\n";
        } else {
            t += &format!("w{k} = fadd w{} m{k}\n", k - 1);
        }
    }
    // Non-MF iadd chain depends on w5 and reads c0..c5, holding all 6 live across all fmuls.
    t += "h0 = iadd w5 c0\n";
    for k in 1..6 {
        t += &format!("h{k} = iadd h{} c{k}\n", k - 1);
    }
    t += "store OUT@0 h5\n";
    t
}

// TRLC-LINKS: REQ-TC-912
/// Synthetic kernel where 4 values `s0..s3` are read by 1 `fmul` and 2 `fadd`/`fsub`s each:
/// static `Ctx::pref` votes `s0..s3` into `Alu` (`R8-15`), making `m0..m3` unorientable at
/// `II = 16`, while dynamic `pair_ok` / `optMF` packs all 8 `fmul`s onto the 8 clean Alus.
fn shared_val_floor_ksd() -> String {
    let mut t = String::from(
        "kernel shval\nlanes 1\nregion A stream step=1 bus=any\n\
         region B stream step=1 bus=any\nregion OUT stream step=1 bus=dm\n\
         u = load B@8\n",
    );
    for k in 0..4 {
        t += &format!("s{k} = load A@{k}\nt{k} = load B@{k}\n");
        t += &format!("m{k} = fmul s{k} t{k}\n");
        t += &format!("a{k} = fadd s{k} m{k}\n");
        t += &format!("b{k} = fsub s{k} t{k}\n");
        t += &format!("c{k} = fadd a{k} b{k}\n");
        t += &format!("store OUT@{k} c{k}\n");
    }
    for k in 4..8 {
        t += &format!("p{k} = load A@{k}\nq{k} = load B@{k}\n");
        t += &format!("m{k} = fmul p{k} q{k}\n");
        t += &format!("a{k} = fadd m{k} u\n");
        t += &format!("store OUT@{k} a{k}\n");
    }
    t
}

// TRLC-LINKS: REQ-TC-914
/// Synthetic kernel with a DM `REC` block (`16 <= 64` words) and 6 flexible `TAB` loads
/// (`11 REC + 6 TAB = 17` mem ops with ample bus slack): keeping `TAB` PM accesses off `REC`
/// rows leaves every `REC` access solo so `REC` rides 1 window index register.
fn rec_tab_window_ksd() -> String {
    let mut t = String::from(
        "kernel rectab\nlanes 2\nregion REC record bus=dm\nregion TAB table bus=any\n",
    );
    for i in 0..8 {
        t += &format!("obj REC.r{i}\n");
    }
    for i in 0..6 {
        t += &format!("obj TAB.c{i} x=1.0 y=1.0\n");
    }
    for i in 0..4 {
        let j = (i * 3) % 8;
        t += &format!("v{i} = load REC.r{j}\nk{i} = load TAB.c{i}\n");
        t += &format!("m{i} = fmul v{i} k{i}\na{i} = fadd m{i} v{i}\n");
        t += &format!("b{i} = fsub a{i} k{i}\nc{i} = fadd b{i} m{i}\n");
        t += &format!("store REC.r{j} c{i}\n");
    }
    t += "u6 = load REC.r6\nu7 = load REC.r7\nk4 = load TAB.c4\nk5 = load TAB.c5\n";
    t += "p4 = fmul u6 k4\np5 = fmul u7 k5\ns = fadd p4 p5\nstore REC.r6 s\n";
    t
}

// TRLC-LINKS: REQ-TC-911
/// Unguarded pipelined chain suitable for checking stage shifts and deterministic output.
fn unguarded_pipe_ksd() -> String {
    String::from(
        "kernel upipe\nlanes 1\nregion IN stream step=1 bus=any\n\
         region OUT stream step=1 bus=dm\n\
         a = load IN@0\nb = load IN@1\nc = load IN@2\nd = load IN@3\n\
         m0 = fmul a b\nm1 = fmul c d\n\
         s0 = fadd m0 c\ns1 = fsub m1 a\n\
         m2 = fmul s0 s1\ns2 = fadd m2 b\n\
         store OUT@0 s2\n",
    )
}

// TRLC-LINKS: REQ-TC-911
/// `Params::swing` serializes `,s` only when on, round-trips via `Params::parse`, and changes
/// `cache::key` only when `Budget::swing` is enabled.
#[test]
fn params_and_cache_key_swing_flag() {
    let off = Params {
        gap: 6,
        stages: 3,
        ..Params::default()
    };
    assert!(!off.text().contains(",s"));
    assert_eq!(Params::parse(&off.text()), Some(off.clone()));

    let mut on = off.clone();
    on.swing = true;
    on.apart.insert(4);
    on.refresh.insert(2);
    let txt = on.text();
    assert!(txt.contains(",s"), "expected ',s' in {txt}");
    assert_eq!(Params::parse(&txt), Some(on));

    let (d, m) = ctx_of(&unguarded_pipe_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let b_off = Budget {
        stages: 3,
        core: 2,
        ..Budget::default()
    };
    let b_on = Budget {
        swing: true,
        ..b_off.clone()
    };
    assert_ne!(cache::key(&cx, &b_off), cache::key(&cx, &b_on));
}

// TRLC-LINKS: REQ-TC-911
/// With `swing: false`, the core path stays completely untouched (no `,s`, no `swing` flag).
#[test]
fn default_path_unchanged_without_swing() {
    let (d, m) = ctx_of(&unguarded_pipe_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let b = Budget {
        ii_span: 12,
        stages: 3,
        core: 2,
        swing: false,
        ..Budget::default()
    };
    let found = search::search_why(&cx, b).expect("default core search");
    let p = found.knobs.core.as_ref().expect("core params");
    assert!(!p.swing);
    assert!(!p.text().contains(",s"));
    assert!(p.times.is_empty());
    judge(&cx, &found.sched, found.sched.ii);
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// A swing core hit stores its placements in `Params::times` and replays identically through
/// `core::replay` -> `core::placed` (including balanced MF orientation hints).
#[test]
fn swing_cache_replay_via_params_times() {
    let (d, m) = ctx_of(&muly_skew_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 2;
    let start = Start {
        params: Params {
            gap: 6,
            stages: 3,
            swing: true,
            ..Params::default()
        },
        log: false,
    };
    let hit = core::at_ii(&cx, ii, &start)
        .expect("no cap")
        .expect("swing hit");
    assert!(hit.params.swing);
    assert!(
        !hit.params.times.is_empty(),
        "swing must populate Params::times"
    );
    let encoded = hit.params.text();
    let parsed = Params::parse(&encoded).expect("parse swing params");
    assert_eq!(parsed, hit.params);

    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, m);
    let at = if hit.spills.is_empty() { &cx } else { &rcx };
    let asm1 = judge(at, &hit.sched, ii);
    let replayed = core::replay(at, ii, &parsed).expect("cache replay via core::placed");
    let asm2 = judge(at, &replayed, ii);
    assert_eq!(asm1, asm2, "replayed swing assembly must be byte-identical");
}

// TRLC-LINKS: REQ-TC-911
/// Cone-wave ordering keeps a 10-channel guarded kernel inside 16 registers without spills;
/// disabling swing (`swing: false`) falls back to breadth-first ALAP and misses registers.
#[test]
fn cone_order_keeps_multichannel_under_16_regs() {
    let (d, m) = ctx_of(&multichannel_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let floor = Bounds::of(&cx, 3).top().ii;
    let ii = floor + 2;
    let p_swing = Params {
        gap: 6,
        stages: 3,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p_swing).expect("swing schedules 10 channels in <= 16 regs");
    judge(&cx, &sched, ii);

    let p_off = Params {
        swing: false,
        ..p_swing
    };
    let off_res = core::build(&cx, ii, &p_off);
    assert!(
        matches!(off_res, Err(Miss::Registers(_))),
        "expected default breadth-first IMS to fail registers, got {off_res:?}"
    );
}

// TRLC-LINKS: REQ-TC-912
/// Balanced commutative MF orientation resolves `MulY` (`R4-7`) skew without `apart` or spills;
/// without swing, static `Rows::orient` fails with `Why::Apart` at the same II.
#[test]
fn balanced_orient_resolves_muly_skew() {
    let (d, m) = ctx_of(&muly_skew_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii;
    let p_swing = Params {
        gap: 6,
        stages: 3,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p_swing).expect("balanced orient colors without apart");
    judge(&cx, &sched, ii);

    let p_off = Params {
        swing: false,
        ..p_swing
    };
    let off_res = core::build(&cx, ii, &p_off);
    assert!(
        matches!(off_res, Err(Miss::Registers(Why::Apart(_)))),
        "expected static Rows::orient to hit Why::Apart, got {off_res:?}"
    );
}

// TRLC-LINKS: REQ-TC-912
/// Dynamic `pair_ok` / `optMF` recovers the true compute floor when shared `Mul`/`Alu` values
/// make static `Rows::orient` infeasible at `II = bound`.
#[test]
fn dynamic_pair_ok_recovers_shared_value_floor() {
    let (d, m) = ctx_of(&shared_val_floor_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let floor = Bounds::of(&cx, 3).top().ii;
    let p_swing = Params {
        gap: 6,
        stages: 3,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, floor, &p_swing).expect("swing hits true compute floor");
    judge(&cx, &sched, floor);

    let p_off = Params {
        swing: false,
        ..p_swing
    };
    let off_res = core::build(&cx, floor, &p_off);
    assert!(
        matches!(off_res, Err(Miss::Times(_))),
        "expected static Rows::orient to fail times at floor {floor}, got {off_res:?}"
    );
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-914
/// PM-first `TAB` placement off `REC` rows keeps every `TAB` load on PM and off `REC` rows
/// when bus slack exists, so the scrambled `REC` block emits and validates cleanly.
#[test]
fn pm_off_rec_keeps_record_on_one_window_reg() {
    let (d, m) = ctx_of(&rec_tab_window_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 6;
    let p = Params {
        gap: 6,
        stages: 3,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p).expect("swing schedules REC+TAB");
    let kind_of = |op: usize| match cx.g.ops[op].kind {
        Kind::Load { obj, .. } | Kind::Store { obj, .. } => {
            Some(d.regions[d.objs[obj].region].kind)
        }
        _ => None,
    };
    let mut tab_count = 0;
    for pt in sched
        .parts
        .iter()
        .filter(|pt| kind_of(pt.op) == Some(RegionKind::Table))
    {
        tab_count += 1;
        assert_eq!(
            pt.kind,
            PartKind::Mem(Bus::Pm),
            "TAB op {} should take PM",
            pt.op
        );
        let row = pt.t.rem_euclid(ii);
        let peers: Vec<(usize, i32, PartKind)> = sched
            .parts
            .iter()
            .filter(|q| q.t.rem_euclid(ii) == row && kind_of(q.op) == Some(RegionKind::Record))
            .map(|q| (q.op, q.t, q.kind))
            .collect();
        assert!(
            peers.is_empty(),
            "TAB op {} at t={} (row {row}, ii={ii}) shared with REC {peers:?}",
            pt.op,
            pt.t,
        );
    }
    assert!(tab_count >= 6);
    judge(&cx, &sched, ii);
}

// TRLC-LINKS: REQ-TC-911, REQ-TC-912
/// Swing scheduling is deterministic and validates on both `Adsp2146x` and `Adsp2156x`
/// (including unguarded loops exercising stage shifts).
#[test]
fn swing_deterministic_both_cpus() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (d, m) = ctx_of(&unguarded_pipe_ksd(), cpu);
        let cx = Ctx::new(&d, m);
        let b = Budget {
            ii_span: 10,
            stages: 3,
            core: 2,
            swing: true,
            ..Budget::default()
        };
        let f1 = search::search_why(&cx, b.clone()).expect("run 1");
        let f2 = search::search_why(&cx, b).expect("run 2");
        assert!(f1.knobs.core.as_ref().is_some_and(|p| p.swing));
        assert_eq!(f1.sched.ii, f2.sched.ii);
        let a1 = judge(&cx, &f1.sched, f1.sched.ii);
        let a2 = judge(&cx, &f2.sched, f2.sched.ii);
        assert_eq!(a1, a2, "non-deterministic assembly on {cpu:?}");
    }
}

// TRLC-LINKS: REQ-TC-916
/// DM-bus-bound `REC` + `OUT` + `TAB` kernel (`22` DM ops vs `9` Alus / `8` Muls) with `8`
/// pinned registers (2 per MF group), `5` DM `REC` loads (`a0..a4`), and `4` `TAB` loads
/// (`k0..k3`) under `chains: true` (so `split_loads` hides neither): at `ii = floor + 2`,
/// `free_dm == 0` past `SWING_BUS_MARGIN` while `free_pm` has room, so bus-budgeted second
/// loads (`REQ-TC-916`) skip DM reloads (`a0..a4`) and reload `TAB` (`k0..k3`) on PM.
fn tight_bus_again_ksd() -> String {
    let mut t = String::from(
        "kernel tight_again\nlanes 1\nregion REC record bus=dm\n\
         region TAB table bus=any\nregion OUT stream step=13 bus=dm\n\
         obj REC.r0\nobj REC.r1\nobj REC.r2\nobj REC.r3\nobj REC.r4\n\
         obj REC.r5\nobj REC.r6\nobj REC.r7\nobj REC.r8\n\
         obj TAB.t0 x=1.0 y=1.0\nobj TAB.t1 x=1.0 y=1.0\n\
         obj TAB.t2 x=1.0 y=1.0\nobj TAB.t3 x=1.0 y=1.0\n",
    );
    for (i, r) in [0, 1, 4, 5, 8, 9, 12, 13].into_iter().enumerate() {
        t += &format!("pin p{i} r{r} 1.0\n");
    }
    t += "a0 = load REC.r0\na1 = load REC.r1\na2 = load REC.r2\na3 = load REC.r3\na4 = load REC.r4\n";
    t += "k0 = load TAB.t0\nk1 = load TAB.t1\nk2 = load TAB.t2\nk3 = load TAB.t3\n";
    t += "m0 = fmul a0 k0\nm1 = fmul m0 k1\nm2 = fmul m1 k2\nm3 = fmul m2 k3\n";
    t += "e0 = fadd m3 a1\ne1 = fadd e0 a2\ne2 = fadd e1 a3\ne3 = fadd e2 a4\n";
    t += "u0 = fadd e3 a1\nu1 = fadd u0 a2\nu2 = fadd u1 a3\nu3 = fadd u2 a4\n";
    t += "w0 = fmul u3 k0\nw1 = fmul w0 k1\nw2 = fmul w1 k2\nw3 = fmul w2 k3\n";
    t += "u4 = fadd w3 a0\nstore OUT@0 u4\n";
    for i in 0..8 {
        t += &format!("store OUT@{} p{i}\n", i + 1);
    }
    for i in 0..4 {
        t += &format!("d{i} = load REC.r{}\nstore OUT@{} d{i}\n", 5 + i, 9 + i);
    }
    t
}

// TRLC-LINKS: REQ-TC-916
/// Under `Params::swing`, core repair respects DM/PM bus budgets when handling `Why::Again`
/// and uses PM for `TAB` reloads so tight-DM kernels schedule, emit, and validate cleanly.
#[test]
fn bus_budgeted_second_loads_keep_tight_bus_schedulable() {
    let (d, m) = ctx_of(&tight_bus_again_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 2;
    let start = Start {
        params: Params {
            gap: 6,
            stages: 3,
            swing: true,
            chains: true,
            ..Params::default()
        },
        log: false,
    };
    let hit = core::at_ii(&cx, ii, &start)
        .expect("no cap")
        .expect("bus-budgeted swing core hit");
    assert!(
        !hit.spills.is_empty(),
        "witness must exercise Why::Again reload rounds"
    );
    for sp in hit.spills.iter().flatten() {
        let is_tab = d.stmts.iter().any(|st| {
            matches!(*st, sharc_ksyn::desc::Stmt::Load { dst, obj, .. }
                if dst == sp.val && d.regions[d.objs[obj].region].kind == RegionKind::Table)
        });
        assert!(
            is_tab,
            "with free_dm == 0, swing_again must skip DM reloads (got val {})",
            sp.val
        );
    }
    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, m);
    let at = if hit.spills.is_empty() { &cx } else { &rcx };
    judge(at, &hit.sched, ii);
}

// TRLC-LINKS: REQ-TC-914
/// Synthetic kernel using all 5 non-bcast DM index registers on 2146x (`S0..S2` streams +
/// `REC` window + `TAB_dm` main chain from 36 `TAB` objects > 32 PM cache cap): needs
/// `Params::chains` and pre-colouring `addr_fix::ensure` to fit in one `core::build`.
fn tight_dm_chains_ksd() -> String {
    let mut t = String::from(
        "kernel dm_chains\nlanes 2\nregion REC record bus=dm\nregion TAB table bus=any\n\
         region S0 stream step=1 bus=dm\nregion S1 stream step=1 bus=dm\n\
         region S2 stream step=1 bus=dm\n",
    );
    for i in 0..6 {
        t += &format!("obj REC.r{i}\n");
    }
    for i in 0..36 {
        t += &format!("obj TAB.c{i} x=1.0 y=1.0\n");
    }
    t += "s0 = load S0@0\ns1 = load S1@0\n";
    for i in 0..6 {
        t += &format!("v{i} = load REC.r{i}\nk{i} = load TAB.c{i}\n");
        t += &format!("m{i} = fmul v{i} k{i}\na{i} = fadd m{i} s0\n");
        t += &format!("store REC.r{i} a{i}\n");
    }
    t += "w0 = fadd s1 a5\nz0 = fadd s0 a4\n";
    for i in 6..21 {
        let j = i - 5;
        t += &format!("k{i} = load TAB.c{i}\nw{j} = fadd w{} k{i}\n", j - 1);
    }
    for i in 21..36 {
        let j = i - 20;
        t += &format!("k{i} = load TAB.c{i}\nz{j} = fadd z{} k{i}\n", j - 1);
    }
    t += "fin = fadd w15 z15\nstore S2@0 fin\n";
    t
}

// TRLC-LINKS: REQ-TC-914
/// Under `Budget::swing`, `chains` and `levels` change `cache::key` and flow into
/// `Params::chains`/`Params::levels`, while the default path (`swing: false, exact: 0`) stays
/// byte-identical.
#[test]
fn swing_chains_and_levels_cache_key_and_params() {
    let (d, m) = ctx_of(&rec_tab_window_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let base = Budget {
        stages: 3,
        core: 2,
        ..Budget::default()
    };
    let off_chains = Budget {
        chains: true,
        levels: true,
        ..base.clone()
    };
    assert_eq!(
        cache::key(&cx, &base),
        cache::key(&cx, &off_chains),
        "default path cache key must stay unchanged when swing=false and exact=0"
    );
    let sw = Budget {
        swing: true,
        ..base
    };
    let sw_c = Budget {
        chains: true,
        ..sw.clone()
    };
    let sw_cl = Budget {
        levels: true,
        ..sw_c.clone()
    };
    assert_ne!(cache::key(&cx, &sw), cache::key(&cx, &sw_c));
    assert_ne!(cache::key(&cx, &sw_c), cache::key(&cx, &sw_cl));
}

// TRLC-LINKS: REQ-TC-914
/// With `swing: true` and `chains: true`, pre-colouring exact addressing check + repair
/// (`addr_fix::ensure`) keeps the 6-register DM budget feasible on the first `core::build`
/// without `Miss::Address`, and `search_why` + `core::replay` preserve `chains`/`levels`.
#[test]
fn swing_chains_addressing_emits_validates_and_replays() {
    let (d, m) = ctx_of(&tight_dm_chains_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 4;
    let p_direct = Params {
        gap: 6,
        stages: 3,
        swing: true,
        chains: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p_direct).expect("swing + chains builds within 6 DM regs");
    judge(&cx, &sched, ii);

    let (d3, m3) = ctx_of(&rec_tab_window_ksd(), Cpu::Adsp2146x);
    let cx3 = Ctx::new(&d3, m3);
    for levels in [false, true] {
        let b = Budget {
            ii_span: 16,
            stages: 3,
            core: 2,
            swing: true,
            chains: true,
            levels,
            ..Budget::default()
        };
        let found = search::search_why(&cx3, b).expect("swing chains search");
        let p = found.knobs.core.as_ref().expect("core params");
        assert!(p.swing && p.chains && p.levels == levels);
        let rd = spill::apply_rounds(&d3, &found.spills);
        let rcx = Ctx::rewritten(&rd, &d3, m3);
        let at = if found.spills.is_empty() { &cx3 } else { &rcx };
        let asm1 = judge(at, &found.sched, found.sched.ii);
        let parsed = Params::parse(&p.text()).expect("round-trip params");
        let rep = core::replay(at, found.sched.ii, &parsed).expect("replay chains hit");
        assert_eq!(asm1, judge(at, &rep, found.sched.ii));
    }
}

// TRLC-LINKS: REQ-TC-913
/// Synthetic kernel where 3 live values `v0..v2` are read in the non-commutative `AluY`
/// (`R12-15`) role of `fsub(z0, v_k)` paired beneath `c_k` with `fmul(x0, y_k)`, while `r12`
/// and `r13` are pinned (`AluY` cap = 2): every raw wave (forward or backward) packs all 3
/// `(fmul, fsub)` pairs (`grp[AluY] = 3 > 2`), while the `copy` spine guarantees compute-free
/// rows inside each `(m_k, s_k)` window so `repair::repair` unpacks one pair.
fn repair_aluy_overflow_ksd() -> String {
    let mut t = String::from(
        "kernel rep_aluy\nlanes 1\nregion A stream step=1 bus=any\n\
         region B stream step=1 bus=any\nregion OUT stream step=1 bus=dm\n\
         pin p0 r12 1.0\npin p1 r13 2.0\n\
         x0 = load A@3\nz0 = load B@3\n",
    );
    for k in 0..3 {
        t += &format!("y{k} = load A@{k}\nv{k} = load B@{k}\n");
    }
    t += "d0 = iadd v0 v1\nd1 = iadd d0 v2\nd2 = iadd d1 x0\nd = iadd d2 z0\n\
          e0 = copy d\ne1 = copy e0\ne2 = copy e1\ne3 = copy e2\ne4 = copy e3\n";
    for k in 0..3 {
        t += &format!("m{k} = fmul x0 y{k}\ns{k} = fsub z0 v{k}\nc{k} = fadd m{k} s{k}\n");
    }
    t += "u0 = fadd e4 c0\nu1 = fadd u0 c1\nu2 = fadd u1 c2\n\
          h0 = iadd u2 v0\nh1 = iadd h0 v1\nh2 = iadd h1 v2\n\
          store OUT@0 h2\n";
    t
}

// TRLC-LINKS: REQ-TC-913
/// Local register repair (`repair::repair`) resolves non-commutative `AluY` role-group
/// overflow by unpacking a packed `(fmul, fsub)` pair in one `core::build` call.
#[test]
fn register_repair_unpacks_aluy_group_overflow() {
    let (d, m) = ctx_of(&repair_aluy_overflow_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 2;
    let p = Params {
        gap: 6,
        stages: 3,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p).expect("repair::repair unpacks AluY overflow");
    judge(&cx, &sched, ii);
}

// TRLC-LINKS: REQ-TC-1013
/// Deterministic pseudo-random colouring instance: `n` units with circular lives on `ii` rows
/// and masks drawn from MF groups / file halves / the full 8-register file.
fn rand_instance(seed: u64, n: usize, ii: usize) -> (Vec<Vec<u64>>, Vec<u16>) {
    let mut x = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut next = move || {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (x >> 33) as usize
    };
    let masks = [0x00ffu16, 0x000f, 0x00f0, 0x0033, 0x00cc, 0x00ff, 0x003c];
    let mut cells = Vec::new();
    let mut mask = Vec::new();
    for _ in 0..n {
        let (start, len) = (next() % ii, 1 + next() % (ii / 2));
        let mut c = 0u64;
        for t in start..start + len {
            c |= 1 << (t % ii);
        }
        cells.push(vec![c]);
        mask.push(masks[next() % masks.len()]);
    }
    (cells, mask)
}

// TRLC-LINKS: REQ-TC-1013
/// Whether `regs` is a proper list colouring of `units` under `cells` / `mask`.
fn proper(regs: &[(usize, u8)], cells: &[Vec<u64>], mask: &[u16]) -> bool {
    let in_mask = regs.iter().all(|&(u, r)| mask[u] >> r & 1 != 0);
    let clash = regs.iter().enumerate().any(|(i, &(a, ra))| {
        regs[i + 1..]
            .iter()
            .any(|&(b, rb)| ra == rb && cells[a][0] & cells[b][0] != 0)
    });
    in_mask && !clash
}

// TRLC-LINKS: REQ-TC-1013
/// The swing colouring (`assign_swing`: per-row Hall pre-check plus register-class symmetry
/// breaking) answers exactly like the plain SAT colouring (`assign`) on 300 instances (same
/// SAT/UNSAT verdict, every colouring proper), and proves a 3-in-2 group overload unsat
/// without the solver.
#[test]
fn swing_colouring_matches_plain_sat_verdicts() {
    use sharc_ksyn::colorsat::{assign, assign_swing, Lives};
    let mut sat = 0;
    for seed in 0..300u64 {
        let (cells, mask) = rand_instance(seed, 16, 12);
        let units: Vec<usize> = (0..cells.len()).collect();
        let lives = Lives {
            cells: &cells,
            mask: &mask,
        };
        let plain = assign(&units, lives, 60_000).expect("no cap");
        let swing = assign_swing(&units, lives, (12, 60_000)).expect("no cap");
        assert_eq!(
            plain.is_some(),
            swing.is_some(),
            "verdicts differ on seed {seed}"
        );
        if let Some(regs) = &swing {
            assert!(
                proper(regs, &cells, &mask),
                "improper colouring on seed {seed}"
            );
            sat += 1;
        }
    }
    assert!(
        sat > 30 && sat < 270,
        "instance family must mix sat and unsat ({sat})"
    );
    let cells = vec![vec![0b1u64]; 3];
    let mask = vec![0b0011u16; 3];
    let lives = Lives {
        cells: &cells,
        mask: &mask,
    };
    assert!(assign_swing(&[0, 1, 2], lives, (4, 60_000))
        .expect("no cap")
        .is_none());
}

// TRLC-LINKS: REQ-TC-918
/// [`sharc_ksyn::colorsat::diagnose`] marks a 5-arc circular wrap on 2 registers as `pure_wrap`.
#[test]
fn colorsat_diagnose_identifies_pure_wrap() {
    use sharc_ksyn::colorsat::{diagnose, Diag, Lives, CORE_EFFORT};
    let cells: Vec<Vec<u64>> = (0..5usize)
        .map(|i| vec![(1u64 << i) | (1u64 << ((i + 1) % 5))])
        .collect();
    let mask = vec![0b0011u16; 5];
    let units: Vec<usize> = (0..5).collect();
    let got = diagnose(
        &units,
        Lives {
            cells: &cells,
            mask: &mask,
        },
        (0b0011, CORE_EFFORT, 5_000),
    )
    .expect("wrap diagnose");
    match got {
        Diag::Unsat(core) => {
            assert!(core.pure_wrap, "5-cycle on 2 regs must be pure_wrap");
            assert!(core.narrowed.is_empty());
            assert_eq!(core.units.len(), 5);
        }
        other => panic!("expected Unsat wrap core, got {other:?}"),
    }
}

// TRLC-LINKS: REQ-TC-918
/// [`sharc_ksyn::colorsat::diagnose`] marks a Hall list-colouring blockage below file cap
/// as non-wrap (`pure_wrap = false`) and names the exact narrowed core units.
#[test]
fn colorsat_diagnose_identifies_hall_blockage() {
    use sharc_ksyn::colorsat::{diagnose, Diag, Lives, CORE_EFFORT};
    let cells = vec![vec![0b11], vec![0b01], vec![0b01], vec![0b10], vec![0b10]];
    let mask = vec![0b1111u16, 0b0011, 0b0011, 0b1100, 0b1100];
    let units: Vec<usize> = (0..5).collect();
    let got = diagnose(
        &units,
        Lives {
            cells: &cells,
            mask: &mask,
        },
        (0b1111, CORE_EFFORT, 5_000),
    )
    .expect("hall diagnose");
    match got {
        Diag::Unsat(core) => {
            assert!(!core.pure_wrap, "Hall blockage must not be pure_wrap");
            assert!(!core.narrowed.is_empty());
            assert!(core.units.contains(&0));
        }
        other => panic!("expected Unsat Hall core, got {other:?}"),
    }
}

// TRLC-LINKS: REQ-TC-918
/// Synthetic kernel with 8 pinned registers (`file_cap = 8`, `grp_caps = [2, 2, 2, 2]`) where
/// unbound computed value `u` spans a disjoint early `(MulX, MulY)` stage (`2/2 + 2/2`) and a
/// late `(AluX, AluY)` stage (`2/2 + 2/2`): max live `< 8` (`has_headroom = true`, zero file
/// or group overflow), yet `u` has no legal register until `color_fix` breaks the UNSAT core.
fn hall_blockage_ksd() -> String {
    String::from(
        "kernel hall_blk\nlanes 1\n\
         region A stream step=1 bus=any\n\
         region B stream step=1 bus=any\n\
         region OUT stream step=1 bus=dm\n\
         pin p0 r0 1.0\npin p1 r1 2.0\npin p2 r4 3.0\npin p3 r5 4.0\n\
         pin p4 r8 5.0\npin p5 r9 6.0\npin p6 r12 7.0\npin p7 r13 8.0\n\
         lu = load A@4\nu = iadd lu p0\nu0 = copy u\n\
         la0 = load A@0\nla1 = load A@1\nlb0 = load B@0\nlb1 = load B@1\n\
         a0 = iadd la0 u0\na1 = iadd la1 u0\nb0 = iadd lb0 u0\nb1 = iadd lb1 u0\n\
         ea0 = fadd p4 p6\nm0 = fmul a0 b0\nk0 = fadd m0 ea0\n\
         ea1 = fadd p5 p7\nm1 = fmul a1 b1\nk1 = fadd m1 ea1\n\
         f0 = iadd k0 k1\nf1 = iadd f0 a0\nf2 = iadd f1 a1\nf3 = iadd f2 b0\nf4 = iadd f3 b1\n\
         sp0 = copy f4\nsp1 = copy sp0\nsp2 = copy sp1\nsp3 = copy sp2\nsp4 = copy sp3\n\
         lc0 = load A@2\nlc1 = load A@3\nld0 = load B@2\nld1 = load B@3\n\
         c0 = iadd lc0 sp4\nc1 = iadd lc1 sp4\nd0 = iadd ld0 sp4\nd1 = iadd ld1 sp4\n\
         ma0 = fmul p0 p2\ns0 = fadd c0 d0\nj0 = fadd s0 ma0\n\
         ma1 = fmul p1 p3\ns1 = fadd c1 d1\nj1 = fadd s1 ma1\n\
         h0 = iadd j0 j1\nh1 = iadd h0 c0\nh2 = iadd h1 c1\nh3 = iadd h2 d0\nh4 = iadd h3 d1\n\
         out = iadd h4 u\n\
         store OUT@0 out\n",
    )
}

// TRLC-LINKS: REQ-TC-918
/// UNSAT-core colouring repair (`color_fix::resolve`) resolves a Hall list-colouring blockage
/// even when peak register pressure is strictly below `file_cap` (`has_headroom = true`).
#[test]
fn color_fix_breaks_hall_blockage_below_file_cap() {
    let (d, m) = ctx_of(&hall_blockage_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 2).top().ii + 12;
    let p = Params {
        gap: 60,
        stages: 2,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p).expect("color_fix breaks Hall blockage");
    judge(&cx, &sched, ii);
}

// TRLC-LINKS: REQ-TC-911
/// Synthetic guarded tight-compute kernel with 10 alternating `fmul`/`fadd` chains (5 starting
/// with `fmul`, 5 with `fadd`: 30 Muls + 30 ALUs = 30 optimal MF pairs), 5 unpackable `iadd`s,
/// and a `REC`-writing `guard` (`II bound = 38`). Single-op cone-wave + fallback fail `Times`
/// at `II = 41` (`pk <= 19`); pre-matched composite pair units pack and validate at `II = 41`.
fn tight_pair_pack_ksd() -> String {
    let mut t = String::from(
        "kernel tight_pair_pack\nlanes 1\n\
         region A stream step=1 bus=any\nregion B stream step=1 bus=any\n\
         region REC record bus=dm\n",
    );
    for c in 0..10 {
        t += &format!("obj REC.w{c}\n");
    }
    t += "km = load A@0\nka = load B@0\n";
    for c in 0..5 {
        t += &format!(
            "x{c} = load REC.w{c}\nm{c}_0 = fmul x{c} km\na{c}_0 = fadd m{c}_0 ka\n\
             m{c}_1 = fmul a{c}_0 km\na{c}_1 = fadd m{c}_1 ka\n\
             m{c}_2 = fmul a{c}_1 km\ne{c} = fadd m{c}_2 ka\n"
        );
    }
    for c in 5..10 {
        t += &format!(
            "x{c} = load REC.w{c}\na{c}_0 = fadd x{c} ka\nm{c}_0 = fmul a{c}_0 km\n\
             a{c}_1 = fadd m{c}_0 ka\nm{c}_1 = fmul a{c}_1 km\n\
             a{c}_2 = fadd m{c}_1 ka\ne{c} = fmul a{c}_2 km\n"
        );
    }
    for k in 0..5 {
        let j = k + 5;
        t += &format!("u{k} = iadd e{k} e{j}\nstore REC.w{k} u{k}\nstore REC.w{j} e{j}\n");
    }
    t += "g = fsub u0 u1\nguard call _rare if le on g writes \
          REC.w0,REC.w1,REC.w2,REC.w3,REC.w4,REC.w5,REC.w6,REC.w7,REC.w8,REC.w9\n";
    t
}

// TRLC-LINKS: REQ-TC-911
/// Pre-matched composite `(Mul, Alu)` pair units pack the 10-chain guarded kernel at
/// `II = bound + 3` (`41`), colouring, emitting, and validating where single-op cone-wave +
/// fallback fail `Times`.
#[test]
fn pair_units_pack_tight_compute_floor() {
    let (d, m) = ctx_of(&tight_pair_pack_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 3;
    assert_eq!(ii, 41);
    let p = Params {
        gap: 60,
        stages: 3,
        chains: true,
        swing: true,
        ..Params::default()
    };
    let sched = core::build(&cx, ii, &p).expect("pair units pack guarded II=41 kernel");
    judge(&cx, &sched, ii);
}

// TRLC-LINKS: REQ-TC-973
/// Shared-value kernel (`Bounds::of == 12`, consistent-pair floor `14` on 2146x / `13` on 2156x):
/// 4 values read by both `fmul` and `fadd` cap half-consistent MF pairs at 8 (out of 10).
fn shared_pair_floor_ksd() -> String {
    String::from(
        "kernel shared_pair_floor\nlanes 1\n\
         region A stream step=1 bus=pm\nregion B stream step=1 bus=dm\n\
         pin c0 r0 1.0\npin c1 r1 1.0\npin c2 r2 1.0\npin c3 r3 1.0\n\
         x0 = load A@0\nx1 = load A@1\nx2 = load A@2\nx3 = load A@3\n\
         y0 = load B@0\ny1 = load B@1\ny2 = load B@2\ny3 = load B@3\n\
         m0 = fmul x0 c0\na0 = fadd x0 c1\n\
         m1 = fmul x1 c0\na1 = fadd x1 c1\n\
         m2 = fmul x2 c0\na2 = fadd x2 c1\n\
         m3 = fmul x3 c0\na3 = fadd x3 c1\n\
         m4 = fmul y0 c2\na4 = fadd y0 c3\n\
         m5 = fmul y1 c2\na5 = fadd y1 c3\n\
         m6 = fmul y2 c2\na6 = fadd y2 c3\n\
         m7 = fmul y3 c2\na7 = fadd y3 c3\n\
         m8 = fmul m0 m1\na8 = fadd a0 a1\n\
         m9 = fmul m2 m3\na9 = fadd a2 a3\n\
         s0 = fadd m4 a4\ns1 = fadd m5 a5\n\
         g = fsub s0 s1\n\
         guard call _rare if le on g keep m6,a6,m7,a7,m8,a8,m9,a9\n",
    )
}

// TRLC-LINKS: REQ-TC-973
/// Sweeping from the bound under `KSYN_SWING` finds and validates the exact same first II as
/// starting directly at that II on both CPUs (never skipping a validatable II).
#[test]
fn swing_prune_from_bound_matches_direct_start_both_cpus() {
    for cpu in [Cpu::Adsp2146x, Cpu::Adsp2156x] {
        let (d, m) = ctx_of(&shared_pair_floor_ksd(), cpu);
        let cx = Ctx::new(&d, m);
        let b_bound = Budget {
            core: 2,
            stages: 3,
            ii_span: 6,
            swing: true,
            ..Budget::default()
        };
        let from_bound = search::search(&cx, b_bound.clone()).expect("from-bound validates");
        let b_direct = Budget {
            min_ii: from_bound.sched.ii,
            ii_span: 0,
            ..b_bound
        };
        let direct = search::search(&cx, b_direct).expect("direct start validates");
        assert_eq!(from_bound.sched.ii, direct.sched.ii);
        judge(&cx, &from_bound.sched, from_bound.sched.ii);
    }
}

// TRLC-LINKS: REQ-TC-977
/// DM-only kernel (`lanes 2`, zero PM regions) with 3 DM streams (`S0, S1, S2`), an 8-object
/// scrambled DM `REC` block (`16 words`), and a wide DM `TAB` block (`36 objects = 72 words > 64`
/// window) whose `TAB.t0` is loaded twice (hot, placed at word `70`) while `TAB.t1..t35` are
/// `main`: at `ii = bound` every row carries compute (`Reach::Imm6`, no bare `Reach::Any`), so
/// standard chain-step, wide, and unchained addressing all fail DM index/modify registers, while
/// swing shared-chain addressing absorbs `TAB.t0` onto `TAB`'s circular `main_chain` (`5/5` DM
/// index registers).
fn dm_only_shared_chains_ksd() -> String {
    let mut t = String::from(
        "kernel dm_shared\nlanes 2\n\
         region REC record bus=dm\nregion TAB table bus=dm\n\
         region S0 stream step=1 bus=dm\nregion S1 stream step=1 bus=dm\n\
         region S2 stream step=1 bus=dm\n",
    );
    for i in 0..8 {
        t += &format!("obj REC.r{i}\n");
    }
    for i in 0..36 {
        t += &format!("obj TAB.t{i} x=1.0 y=1.0\n");
    }
    t += "s0 = load S0@0\ns1 = load S1@0\n";
    t += "h0 = load TAB.t0\n";
    let ord = [0, 5, 2, 7, 1, 6, 3, 4];
    for (k, &r) in ord.iter().enumerate() {
        t += &format!("v{k} = load REC.r{r}\nk{k} = load TAB.t{}\n", k + 1);
        t += &format!("m{k} = fmul v{k} k{k}\na{k} = fadd m{k} s0\nstore REC.r{r} a{k}\n");
    }
    t += "w0 = fadd s1 h0\n";
    for i in 9..36 {
        let j = i - 8;
        t += &format!("c{i} = load TAB.t{i}\nw{j} = fadd w{} c{i}\n", j - 1);
    }
    t += "h1 = load TAB.t0\np0 = fmul w27 h1\n";
    let mut prev = String::from("p0");
    for k in 0..8 {
        t += &format!("q{k} = fadd {prev} a{k}\n");
        prev = format!("q{k}");
    }
    // Match exact ALU count to DM access count (56 == 56) so 0 bare Reach::Any rows exist at II=bound.
    for k in 0..12 {
        t += &format!("pad{k} = fadd {prev} s0\n");
        prev = format!("pad{k}");
    }
    t += &format!("store S2@0 {prev}\n");
    t
}

// TRLC-LINKS: REQ-TC-977
/// Shared-chain addressing (`Schedule::swing` + `chains`) fits the DM-only `3 streams + REC +
/// wide TAB (with hot t0/t1)` kernel in 5 general DM index registers at `II = bound` (zero bare
/// rows), validates, and replays byte-identically, whereas `swing: false` fails DM addressing.
#[test]
fn dm_only_shared_chains_schedule_and_replay() {
    let (d, m) = ctx_of(&dm_only_shared_chains_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii;
    let p_off = Params {
        gap: 6,
        stages: 3,
        chains: true,
        swing: false,
        ..Params::default()
    };
    let start_off = Start {
        params: p_off.clone(),
        log: false,
    };
    let off_hit = core::at_ii(&cx, ii, &start_off).expect("no cap");
    assert!(
        off_hit.is_none(),
        "expected swing=false to fail DM addressing at II {ii}"
    );

    let start = Start {
        params: Params {
            swing: true,
            ..p_off
        },
        log: false,
    };
    let hit = core::at_ii(&cx, ii, &start)
        .expect("no cap")
        .expect("swing shared-chain DM-only hit");
    assert!(hit.sched.swing);
    let rd = spill::apply_rounds(&d, &hit.spills);
    let rcx = Ctx::rewritten(&rd, &d, m);
    let at = if hit.spills.is_empty() { &cx } else { &rcx };
    let no_share = sharc_ksyn::sched::Schedule {
        swing: false,
        ..hit.sched.clone()
    };
    let err = emit(at, &no_share).expect_err("without shared chains, DM index registers must fail");
    assert!(
        err.contains("out of index registers") || err.contains("out of modify registers"),
        "unexpected addressing error: {err}"
    );
    let asm1 = judge(at, &hit.sched, ii);
    let parsed = Params::parse(&hit.params.text()).expect("parse params");
    let replayed = core::replay(at, ii, &parsed).expect("replay hit");
    assert_eq!(asm1, judge(at, &replayed, ii));
}

// TRLC-LINKS: REQ-TC-919
/// Synthetic exit-guard kernel with 18 computed values (`y0..y17`, `18 > 16`) defined before
/// `guard exit` and stored after it (`y0, y1` feed the guard; `y2..y17` are pure non-guard
/// ancestors): impossible to colour in 16 registers without sinking/remat, while swing
/// `exit_fix` sinks `y2..y17` after `guard exit` and validates both fire and no-fire courses.
fn exit_guard_over16_ksd() -> String {
    let mut t = String::from(
        "kernel exit_over16\nlanes 2\n\
         region REC record bus=dm\nregion TAB table bus=any\n\
         region IN stream step=1 bus=dm\n",
    );
    for i in 0..18 {
        t += &format!("obj REC.r{i}\n");
    }
    for i in 0..18 {
        t += &format!("obj TAB.t{i} x=1.0 y=1.0\n");
    }
    t += "x = load IN@0\n";
    for i in 0..18 {
        t += &format!("v{i} = load REC.r{i}\nk{i} = load TAB.t{i}\n");
        t += &format!("p{i} = fmul v{i} k{i}\ny{i} = fadd p{i} x\n");
    }
    t += "g = fsub y0 y1\n";
    let writes: Vec<String> = (0..18).map(|i| format!("TAB.t{i}")).collect();
    t += &format!("guard exit _cold if le on g writes {}\n", writes.join(","));
    for i in 0..18 {
        t += &format!("store REC.r{i} y{i}\n");
    }
    t
}

// TRLC-LINKS: REQ-TC-919
/// Synthetic `guard exit` witness (> 16 values crossing the guard): fails register colouring
/// without `swing` (`exit_fix`), and validates on both fire and no-fire courses with `swing`
/// (deterministic `spill::text`/`parse` round-trip and byte-identical `core::replay`).
#[test]
fn exit_guard_sink_and_remat_validates_over_16_crossing() {
    let (d, m) = ctx_of(&exit_guard_over16_ksd(), Cpu::Adsp2146x);
    let cx = Ctx::new(&d, m);
    let ii = Bounds::of(&cx, 3).top().ii + 6;
    let p_off = Params {
        gap: 6,
        stages: 3,
        chains: true,
        swing: false,
        ..Params::default()
    };
    let off_res = core::build(&cx, ii, &p_off);
    assert!(
        matches!(off_res, Err(Miss::Registers(_))),
        "expected >16 crossing values to fail registers without exit_fix, got {off_res:?}"
    );

    let start = Start {
        params: Params {
            swing: true,
            ..p_off
        },
        log: false,
    };
    let hit = core::at_ii(&cx, ii, &start)
        .expect("no cap")
        .expect("swing exit_fix hit");
    let spill_txt = spill::text(&hit.spills);
    assert!(
        spill_txt.contains("s0"),
        "expected Stage 1 exit sink 's0' in spills, got {spill_txt}"
    );
    let parsed_spills = spill::parse(&spill_txt).expect("parse exit_fix spills");
    assert_eq!(parsed_spills, hit.spills);
    let has_scratch = hit
        .spills
        .iter()
        .flatten()
        .any(|s| !s.again && !s.remat && !s.skip);
    assert!(!has_scratch, "witness must validate with 0 scratch spills");

    let rd = spill::apply_rounds(&d, &parsed_spills);
    let rcx = Ctx::rewritten(&rd, &d, m);
    let asm1 = judge(&rcx, &hit.sched, ii);
    let parsed_p = Params::parse(&hit.params.text()).expect("parse swing params");
    let replayed = core::replay(&rcx, ii, &parsed_p).expect("replay exit_fix hit");
    assert_eq!(asm1, judge(&rcx, &replayed, ii));
}
