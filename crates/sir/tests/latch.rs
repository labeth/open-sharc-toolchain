// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Latch-copy coalescing (`sir::latch`): Faust's two-slot recursions `x[1] = x[0]` in
//! memory, against the original through the interpreter (return value and every word of the
//! global), with trip counts 0, 1, 2 and 5 and `x[0] != x[1]` on entry, so a wrong exit
//! store or a lost old value shows.

use sir::{Opcode, Space, Val};

/// Initial words of `@a`: x[0] = 3.0, x[1] = 0.5, in = 1.0, a fourth word 2.0.
const MEM: [u32; 4] = [0x4040_0000, 0x3F00_0000, 0x3F80_0000, 0x4000_0000];

/// Runs `coalesce_latches` on `@f` of `src`, verifies the result and compares both with the
/// interpreter; returns the module after the pass and whether the pass changed anything.
fn check(src: &str) -> (sir::Module, bool) {
    let m0 = sir::parse_module(src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    sir::verify_module(&m0).unwrap();
    let mut m1 = m0.clone();
    let i = m1.funcs.iter().position(|f| f.name == "f").unwrap();
    let changed = sir::latch::coalesce_latches(&mut m1.funcs[i]);
    sir::verify_module(&m1).unwrap_or_else(|e| panic!("{}\n{}", e, m1));
    for n in [0, 1, 2, 5] {
        assert_eq!(run(&m0, n), run(&m1, n), "n = {}\n{}", n, m1);
    }
    (m1, changed)
}

/// The return value of `@f(n)` and the words of `@a` after it.
fn run(m: &sir::Module, n: i32) -> (Option<Val>, Option<Vec<u32>>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("a").unwrap();
    for (k, w) in MEM.iter().enumerate() {
        it.mem(Space::Dm).write(base + k as u32, *w);
    }
    let r = it.call("f", &[Val::i32(n)]).unwrap();
    (r, it.read_global("a", MEM.len() as u32))
}

/// Stores in the blocks `blocks` of `@f`.
fn stores(m: &sir::Module, blocks: &[usize]) -> usize {
    let f = m.func("f").unwrap();
    blocks
        .iter()
        .flat_map(|b| &f.blocks[*b].insts)
        .filter(|i| i.op == Opcode::Store)
        .count()
}

/// A loop over `n` with `body` (from `bb3`) between the header `bb1` and the latch, `bb2`
/// the exit; `%1` is `&a[0]`
/// (x[0]), `%4` `&a[1]` (x[1]), `%6` `&a[2]` (the input), `%8` `&a[3]`, `%3` the constant 1,
/// `%10` the counter and `%11` the sum; the body ends in a block that branches to
/// `bb1(%21, %19)`.
fn looped(params: &str, body: &str) -> String {
    format!(
        "global @a: dm 4
func @f(i32{params}) -> f32 export {{
bb0(%0: i32{pnames}):
  %1: ptr.dm = addr @a
  %2: i32 = const 0
  %3: i32 = const 1
  %4: ptr.dm = ptradd %1, %3
  %5: i32 = const 2
  %6: ptr.dm = ptradd %1, %5
  %7: f32 = const 0
  %9: i32 = const 3
  %8: ptr.dm = ptradd %1, %9
  br bb1(%2, %7)
bb1(%10: i32, %11: f32):
  %12: i1 = cmp.lt %10, %0
  cbr %12, bb3(), bb2()
bb2():
  ret %11
{body}}}
",
        params = if params.is_empty() {
            String::new()
        } else {
            ", ptr.dm".into()
        },
        pnames = if params.is_empty() {
            String::new()
        } else {
            ", %99: ptr.dm".into()
        },
    )
}

/// A one-pole filter: x[0] = in + x[1]; reads of x[0] after the store, a read of x[1] after
/// it in a branch (the old value), the latch copy at the end.
const POLE: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  %16: f32 = load %1
  %30: i1 = cmp.lt %16, %14
  cbr %30, bb4(), bb5()
bb4():
  %17: f32 = load %4
  %18: f32 = mul %16, %17
  br bb6(%18)
bb5():
  br bb6(%16)
bb6(%31: f32):
  %19: f32 = add %11, %31
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

/// [`POLE`] without a read of x[1] before the store: the old value needs a load of its own.
const POLE_LATE: &str = "bb3():
  %14: f32 = load %6
  %15: f32 = add %14, %14
  store %1, %15
  %16: f32 = load %1
  %30: i1 = cmp.lt %16, %14
  cbr %30, bb4(), bb5()
bb4():
  %17: f32 = load %4
  %18: f32 = mul %16, %17
  br bb6(%18)
bb5():
  br bb6(%16)
bb6(%31: f32):
  %19: f32 = add %11, %31
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

// TRLC-LINKS: REQ-TC-320
#[test]
fn old_value_loaded_before_the_first_store() {
    let (m, changed) = check(&looped("", POLE_LATE));
    assert!(changed);
    let f = m.func("f").unwrap();
    let first = |op: Opcode| f.blocks[3].insts.iter().position(|i| i.op == op);
    assert!(first(Opcode::Load) < first(Opcode::Store), "{}", m);
    assert_eq!(stores(&m, &[3, 4, 5, 6]), 1, "{}", m);
}

// TRLC-LINKS: REQ-TC-320, REQ-TC-321
#[test]
fn one_home_per_recursion_with_the_old_value_kept() {
    let (m, changed) = check(&looped("", POLE));
    assert!(changed);
    // One store per iteration (x[0]'s, now into x[1]'s word); the copy is gone.
    assert_eq!(stores(&m, &[3, 4, 5, 6]), 1, "{}", m);
    // The exit block stores x[1] into x[0] once.
    let f = m.func("f").unwrap();
    assert_eq!(
        stores(&m, &(7..f.blocks.len()).collect::<Vec<_>>()),
        1,
        "{}",
        m
    );
}

/// The event form: x[0] = c ? in + x[1] : x[1] through a join parameter, then the copy.
const EVENT: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: i1 = cmp.lt %14, %13
  cbr %15, bb4(), bb5()
bb4():
  %16: f32 = add %14, %13
  br bb6(%16)
bb5():
  %17: f32 = load %4
  br bb6(%17)
bb6(%18: f32):
  store %1, %18
  %22: f32 = load %1
  %19: f32 = add %11, %22
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

// TRLC-LINKS: REQ-TC-320
#[test]
fn held_arm_stores_nothing() {
    let (m, changed) = check(&looped("", EVENT));
    assert!(changed);
    // Only the arm that computes a new value stores it.
    assert_eq!(stores(&m, &[4]), 1, "{}", m);
    assert_eq!(stores(&m, &[3, 5, 6]), 0, "{}", m);
}

/// x[0] = x[1] on both arms of a branch: both arms end up empty and the branch goes.
const KEEP_BOTH: &str = "bb3():
  %13: f32 = load %6
  %14: f32 = load %8
  %15: i1 = cmp.lt %13, %14
  cbr %15, bb4(), bb5()
bb4():
  %16: f32 = load %4
  store %1, %16
  br bb6()
bb5():
  %17: f32 = load %4
  store %1, %17
  br bb6()
bb6():
  %22: f32 = load %1
  %19: f32 = add %11, %22
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

// TRLC-LINKS: REQ-TC-320, REQ-TC-322
#[test]
fn empty_arms_fold() {
    let (m, changed) = check(&looped("", KEEP_BOTH));
    assert!(changed);
    let f = m.func("f").unwrap();
    assert!(!matches!(f.blocks[3].term, sir::Term::CondBr(..)), "{}", m);
}

/// x[0] read before it is stored (the previous iteration's value): left alone.
const READS_OLD_X0: &str = "bb3():
  %13: f32 = load %1
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  %19: f32 = add %11, %15
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

/// The copy on one path only.
const COPY_IN_BRANCH: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  %16: i1 = cmp.lt %14, %13
  cbr %16, bb4(), bb5()
bb4():
  %20: f32 = load %1
  store %4, %20
  br bb5()
bb5():
  %19: f32 = add %11, %15
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

/// A store through a pointer argument that may hit x[0] or x[1].
const MAY_ALIAS: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  store %99, %13
  %19: f32 = add %11, %15
  %20: f32 = load %1
  store %4, %20
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

/// A store to x[0] after the copy.
const STORE_AFTER_COPY: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  %20: f32 = load %1
  store %4, %20
  store %1, %14
  %19: f32 = add %11, %15
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

// TRLC-LINKS: REQ-TC-320
#[test]
fn unsafe_shapes_are_left_alone() {
    for body in [READS_OLD_X0, COPY_IN_BRANCH, STORE_AFTER_COPY] {
        let (m, changed) = check(&looped("", body));
        assert!(!changed, "{}", m);
    }
    let src = looped("p", MAY_ALIAS);
    let m0 = sir::parse_module(&src).unwrap();
    let mut m1 = m0.clone();
    assert!(!sir::latch::coalesce_latches(&mut m1.funcs[0]));
    assert_eq!(m0, m1);
}

/// A three-slot recursion (`x[2]` in `a[3]`): x[2] = x[1] before x[1] = x[0], as Faust orders
/// them.
const THREE_SLOT: &str = "bb3():
  %13: f32 = load %4
  %14: f32 = load %6
  %15: f32 = add %14, %13
  store %1, %15
  %16: f32 = load %8
  %17: f32 = mul %16, %13
  %18: f32 = add %17, %15
  %19: f32 = add %11, %18
  %20: f32 = load %4
  store %8, %20
  %22: f32 = load %1
  store %4, %22
  %21: i32 = add %10, %3
  br bb1(%21, %19)
";

// TRLC-LINKS: REQ-TC-323
#[test]
fn three_slot_copy_moves_up() {
    let (m, changed) = check(&looped("", THREE_SLOT));
    assert!(changed);
    let f = m.func("f").unwrap();
    let insts = &f.blocks[3].insts;
    let x2 = |i: &sir::Inst| i.args.first() == Some(&sir::Value(8));
    let load = insts.iter().position(|i| i.op == Opcode::Load && x2(i));
    let store = insts.iter().position(|i| i.op == Opcode::Store && x2(i));
    assert_eq!(store, load.map(|n| n + 1), "{}", m);
    assert_eq!(stores(&m, &[3]), 2, "{}", m);
}

/// Two recursions inside a struct pointer `%0` (no `noalias`) alongside stepped input/output
/// induction pointers `%2`, `%3`.
const VERSIONED_SRC: &str = "global @buf: dm 24
func @f(ptr.dm, i32, ptr.dm, ptr.dm) export {
bb0(%0: ptr.dm, %1: i32, %2: ptr.dm, %3: ptr.dm):
  %4: i32 = const 0
  %5: i32 = const 1
  %6: i32 = const 2
  %7: i32 = const 3
  %8: ptr.dm = ptradd %0, %5
  %9: ptr.dm = ptradd %0, %6
  %10: ptr.dm = ptradd %0, %7
  br bb1(%4, %2, %3)
bb1(%11: i32, %12: ptr.dm, %13: ptr.dm):
  %14: i1 = cmp.lt %11, %1
  cbr %14, bb3(), bb2()
bb2():
  ret
bb3():
  %15: f32 = load %12
  %16: f32 = load %8
  %17: f32 = add %15, %16
  store %0, %17
  %18: f32 = load %10
  %19: f32 = add %17, %18
  store %9, %19
  store %13, %19
  %20: f32 = load %0
  store %8, %20
  %21: f32 = load %9
  store %10, %21
  %22: i32 = add %11, %5
  %23: ptr.dm = ptradd %12, %5
  %24: ptr.dm = ptradd %13, %5
  br bb1(%22, %23, %24)
}
";

fn run_ver(m: &sir::Module, (dsp, inp, out): (u32, u32, u32), n: i32) -> Vec<u32> {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("buf").unwrap();
    for k in 0..24u32 {
        let f = (k as f32 + 1.0) * 0.25;
        it.mem(Space::Dm).write(base + k, f.to_bits());
    }
    let args = [
        Val::W(base + dsp),
        Val::i32(n),
        Val::W(base + inp),
        Val::W(base + out),
    ];
    it.call("f", &args).unwrap();
    it.read_global("buf", 24).unwrap()
}

// TRLC-LINKS: REQ-TC-580
#[test]
fn alias_versioned_latch_coalescing() {
    let m0 = sir::parse_module(VERSIONED_SRC).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::latch::coalesce_latches(&mut m1.funcs[0]));
    sir::verify_module(&m1).unwrap();
    // Both disjoint and overlapping layouts must match identically across all trip counts.
    for layout in [(0, 8, 16), (0, 2, 16), (0, 8, 1), (4, 0, 2)] {
        for n in [0, 1, 2, 5] {
            assert_eq!(run_ver(&m0, layout, n), run_ver(&m1, layout, n));
        }
    }
    // opt_size skips versioning.
    let mut m_os = m0.clone();
    m_os.funcs[0].attrs.opt_size = true;
    assert!(!sir::latch::coalesce_latches(&mut m_os.funcs[0]));
}

/// Builds a high-pressure loop (> 16 live R values) with a carried home `(%p, %x)` whose old
/// value `%p` is read in a subsequent body block after `%x` is defined.
fn interfering_src() -> String {
    let mut s = interfering_preheader();
    let hargs: Vec<String> = (0..18).map(|k| format!("%{}", 60 + k)).collect();
    let hparams: Vec<String> = (0..18).map(|k| format!("%{}: f32", 100 + k)).collect();
    let largs: Vec<String> = (0..18).map(|k| format!("%{}", 100 + k)).collect();
    s.push_str(&format!(
        "  br bb1(%2, %5, {})\nbb1(%80: i32, %81: f32, {}):\n  %82: i1 = cmp.lt %80, %0\n  cbr %82, bb3(), bb2()\n",
        hargs.join(", "),
        hparams.join(", ")
    ));
    s.push_str(&interfering_body(&largs));
    s
}

fn interfering_preheader() -> String {
    let mut s = String::from(
        "global @st: dm 24
func @f(i32) -> f32 export {
bb0(%0: i32):
  %1: ptr.dm = addr @st
  %2: i32 = const 0
  %3: i32 = const 1
  %4: f32 = const 0
  %5: f32 = load %1
",
    );
    for k in 0..18u32 {
        let (ci, pi, li) = (10 + k * 2, 11 + k * 2, 60 + k);
        s.push_str(&format!(
            "  %{ci}: i32 = const {}\n  %{pi}: ptr.dm = ptradd %1, %{ci}\n  %{li}: f32 = load %{pi}\n",
            k + 1
        ));
    }
    s
}

fn interfering_body(largs: &[String]) -> String {
    let mut s =
        String::from("bb2():\n  store %1, %81\n  ret %81\nbb3():\n  %200: f32 = add %81, %4\n");
    for k in 0..18u32 {
        let dst = 150 + k;
        let prev = if k == 0 {
            "%200".into()
        } else {
            format!("%{}", 149 + k)
        };
        s.push_str(&format!("  %{dst}: f32 = add {prev}, %{}\n", 100 + k));
    }
    s.push_str("  %210: i1 = cmp.gt %167, %4\n  cbr %210, bb4(), bb5()\n");
    s.push_str("bb4():\n  %211: f32 = sub %167, %81\n  br bb5()\n");
    s.push_str(&format!(
        "bb5():\n  %212: i32 = add %80, %3\n  br bb1(%212, %167, {})\n}}\n",
        largs.join(", ")
    ));
    s
}

fn run_interf(m: &sir::Module, n: i32) -> (Option<Val>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of("st").unwrap();
    for k in 0..24u32 {
        it.mem(Space::Dm)
            .write(base + k, ((k + 1) as f32 * 0.5).to_bits());
    }
    let r = it.call("f", &[Val::i32(n)]).unwrap();
    (r, it.read_global("st", 24).unwrap())
}

// TRLC-LINKS: REQ-TC-581
#[test]
fn interfering_carried_home_is_demoted() {
    let m0 = sir::parse_module(&interfering_src()).unwrap();
    sir::verify_module(&m0).unwrap();
    let mut m1 = m0.clone();
    let before_params = m1.funcs[0].blocks[1].params.len();
    assert!(sir::latch::coalesce_latches(&mut m1.funcs[0]));
    sir::verify_module(&m1).unwrap();
    assert_eq!(m1.funcs[0].blocks[1].params.len(), before_params - 1);
    for n in [0, 1, 2, 5] {
        assert_eq!(run_interf(&m0, n), run_interf(&m1, n));
    }
}
