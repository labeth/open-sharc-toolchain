// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-SIR
//! Tests for intra-block register-pressure reduction (`sir::cmpremat` / `REQ-TC-582`):
//! short-distance local CSE, tree-cone sinking with masked-span disjointness, and
//! high-pressure home-reload splitting.

use sir::{Opcode, Space, Val};

fn run_global(m: &sir::Module, (name, len): (&str, u32), args: &[Val]) -> (Option<Val>, Vec<u32>) {
    let mut it = sir::Interp::new(m);
    let base = it.addr_of(name).unwrap();
    for k in 0..len {
        let bits = ((k as f32 + 1.0) * 0.125).to_bits();
        it.mem(Space::Dm).write(base + k, bits);
    }
    let r = it.call("f", args).unwrap();
    (r, it.read_global(name, len).unwrap())
}

// TRLC-LINKS: REQ-TC-582
#[test]
fn short_distance_local_cse_preserves_semantics() {
    let src = "func @f(f32, f32) -> f32 export {
bb0(%0: f32, %1: f32):
  %2: f32 = mul %0, %1
  %3: f32 = add %2, %0
  %4: f32 = mul %0, %1
  %5: f32 = add %3, %4
  ret %5
}
";
    let m0 = sir::parse_module(src).unwrap();
    let mut m1 = m0.clone();
    assert!(sir::cmpremat::remat_compares(&mut m1.funcs[0]));
    sir::verify_module(&m1).unwrap();
    let muls = m1.funcs[0].blocks[0]
        .insts
        .iter()
        .filter(|i| i.op == Opcode::Mul)
        .count();
    assert_eq!(muls, 1, "{}", m1);
    for (a, b) in [
        (1.5f32, -2.0f32),
        (-0.0, 0.0),
        (f32::NAN, 1.0),
        (f32::INFINITY, 2.0),
    ] {
        let mut i0 = sir::Interp::new(&m0);
        let mut i1 = sir::Interp::new(&m1);
        let r0 = i0.call("f", &[Val::f32(a), Val::f32(b)]).unwrap();
        let r1 = i1.call("f", &[Val::f32(a), Val::f32(b)]).unwrap();
        assert_eq!(r0, r1);
    }
}

/// Builds a large high-pressure block (> 48 insts, > 14 live R values) with a masked-span
/// ring load at the start, an intervening store (either disjoint or aliasing `ring1`), and a
/// late use of the loaded value.
fn cone_sink_src(aliasing: bool) -> String {
    let store_base = if aliasing { "%3" } else { "%4" };
    let mut s = String::from(
        "global @g: dm 64
func @f(i32) -> f32 export {
bb0(%0: i32):
  %1: ptr.dm = addr @g
  %2: i32 = const 15
  %3: ptr.dm = ptradd %1, %2
  %5: i32 = const 32
  %4: ptr.dm = ptradd %1, %5
  %6: i32 = const 0
  %7: i32 = and %0, %2
  %8: ptr.dm = ptradd %3, %7
  %9: f32 = load %8
  %10: f32 = const 0x3f800000
",
    );
    // 18 live values to exceed SPLIT_BUDGET (14) and MIN_BLOCK (48).
    for k in 0..18u32 {
        let c = 20 + k * 2;
        let p = c + 1;
        let v = 100 + k;
        s.push_str(&format!(
            "  %{c}: i32 = const {}\n  %{p}: ptr.dm = ptradd %1, %{c}\n  %{v}: f32 = load %{p}\n",
            k % 8
        ));
    }
    s.push_str(&format!(
        "  %150: ptr.dm = ptradd {store_base}, %7\n  store %150, %10\n"
    ));
    let mut acc = "%100".to_string();
    for k in 1..18u32 {
        let dst = 200 + k;
        s.push_str(&format!("  %{dst}: f32 = add {acc}, %{}\n", 100 + k));
        acc = format!("%{dst}");
    }
    s.push_str(&format!("  %250: f32 = add {acc}, %9\n  ret %250\n}}\n"));
    s
}

// TRLC-LINKS: REQ-TC-582
#[test]
fn cone_sink_respects_alias_and_sinks_disjoint_load() {
    for aliasing in [false, true] {
        let m0 = sir::parse_module(&cone_sink_src(aliasing)).unwrap();
        sir::verify_module(&m0).unwrap();
        let mut m1 = m0.clone();
        sir::cmpremat::remat_compares(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap();
        for idx in [0, 3, 15, 19] {
            assert_eq!(
                run_global(&m0, ("g", 64), &[Val::i32(idx)]),
                run_global(&m1, ("g", 64), &[Val::i32(idx)])
            );
        }
        let insts = &m1.funcs[0].blocks[0].insts;
        let ld = insts
            .iter()
            .position(|i| i.result == Some(sir::Value(9)))
            .unwrap();
        let st = insts.iter().position(|i| i.op == Opcode::Store).unwrap();
        if aliasing {
            assert!(ld < st, "aliasing load must stay before store:\n{}", m1);
        } else {
            assert!(ld > st, "disjoint load should sink past store:\n{}", m1);
        }
    }
}

/// Builds a high-pressure block where `%8` is stored to invariant home `%1` early, followed by
/// more than 24 instructions with more than 14 live R values, and reused at the end; `clobber`
/// inserts a store to `%1` in the middle.
fn home_split_src(clobber: bool) -> String {
    let mut s = String::from(
        "global @g: dm 40
func @f(f32) -> f32 export {
bb0(%0: f32):
  %1: ptr.dm = addr @g
  %2: f32 = const 0x40000000
  %3: f32 = const 0x40400000
  br bb1()
bb1():
  %8: f32 = add %0, %2
  store %1, %8
",
    );
    // 18 values each used early (stored to g[19..37]) and late (summed), keeping peak
    // pressure > 14 even after cone sinking.
    for k in 0..18u32 {
        let (c, p, v, w) = (20 + k * 2, 21 + k * 2, 100 + k, 140 + k);
        let (sc, sp) = (300 + k, 340 + k);
        s.push_str(&format!(
            "  %{c}: i32 = const {}\n  %{p}: ptr.dm = ptradd %1, %{c}\n  %{v}: f32 = load %{p}\n  %{w}: f32 = add %{v}, %2\n  %{sc}: i32 = const {}\n  %{sp}: ptr.dm = ptradd %1, %{sc}\n  store %{sp}, %{w}\n",
            k + 1,
            k + 19
        ));
    }
    if clobber {
        s.push_str("  store %1, %3\n");
    }
    let mut acc = "%100".to_string();
    for k in 1..18u32 {
        let dst = 200 + k;
        s.push_str(&format!("  %{dst}: f32 = add {acc}, %{}\n", 100 + k));
        acc = format!("%{dst}");
    }
    s.push_str(&format!("  %250: f32 = add {acc}, %8\n  ret %250\n}}\n"));
    s
}

// TRLC-LINKS: REQ-TC-582
#[test]
fn home_reload_split_shortens_span_and_respects_clobber() {
    for clobber in [false, true] {
        let m0 = sir::parse_module(&home_split_src(clobber)).unwrap();
        sir::verify_module(&m0).unwrap();
        let mut m1 = m0.clone();
        sir::cmpremat::remat_compares(&mut m1.funcs[0]);
        sir::verify_module(&m1).unwrap();
        for x in [0.0f32, 1.5, -4.25] {
            assert_eq!(
                run_global(&m0, ("g", 40), &[Val::f32(x)]),
                run_global(&m1, ("g", 40), &[Val::f32(x)])
            );
        }
        let reloads = m1.funcs[0].blocks[1]
            .insts
            .iter()
            .filter(|i| i.op == Opcode::Load && i.args[0] == sir::Value(1))
            .count();
        assert_eq!(reloads, usize::from(!clobber), "clobber={clobber}\n{}", m1);
    }
}
