// SPDX-License-Identifier: GPL-3.0-or-later
//! The `.ksd` text form: parse, print, parse again gives the same description.

use sharc_ksyn::ksd;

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

// TRLC-LINKS: REQ-TC-780
#[test]
fn print_parse_roundtrip() {
    let d = ksd::parse(SMALL).expect("parses");
    assert_eq!(d.stmts.len(), 9);
    let again = ksd::parse(&ksd::print(&d)).expect("printed text parses");
    assert_eq!(d, again);
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-820
/// An exit guard (before every store) prints as `guard exit` and parses back.
#[test]
fn exit_guard_roundtrip() {
    let text = SMALL.replace("store S.s n\n", "").replace(
        "guard call _rare if le on g keep d\n",
        "guard exit _rare if le on g keep d writes S.s\nstore S.s n\n",
    );
    let d = ksd::parse(&text).expect("parses");
    assert!(d.exit_guard());
    let printed = ksd::print(&d);
    assert!(
        printed.contains("guard exit _rare if le on g keep d writes S.s"),
        "{printed}"
    );
    assert_eq!(d, ksd::parse(&printed).expect("printed text parses"));
}

// TRLC-LINKS: REQ-TC-780
#[test]
fn refusals_name_the_line() {
    let e = ksd::parse("kernel k\nlanes 2\nv = fmul a b\n").unwrap_err();
    assert_eq!(e.line, 3);
    let e = ksd::parse("kernel k\nlanes 1\nregion C table\nobj C.k x=1\nv = load C.k bcast\n")
        .unwrap_err();
    assert!(e.msg.contains("bcast"), "{e}");
}

/// A division, a select and the integer ops.
const DIV: &str = "
kernel div
lanes 1
region C table bus=any
region IO stream step=1 bus=dm
obj C.two x=2.0f
obj C.k x=3 int
a = load IO@0
b = load IO@1
two = load C.two
q = fdiv a b two
k = load C.k
i = trunc q
m = imul i k
n = imin m k
z = copy k
s = isel.gt n z n k
store IO@0 s
";

// TRLC-LINKS: REQ-TC-789
/// `fdiv` is the compiler's fast division (sharc-cc isel arith_div_fast, sir::arith::fdiv_fast):
/// RECIPS b, then two Newton-Raphson steps in that order and operand roles.
#[test]
fn fdiv_is_the_compilers_sequence() {
    use sharc_ksyn::desc::{Opc, Stmt};
    let d = ksd::parse(DIV).expect("parses");
    let v = |n: &str| d.val(n).expect(n);
    let ops: Vec<(Opc, Vec<usize>)> = d
        .stmts
        .iter()
        .filter_map(|s| match s {
            Stmt::Op { opc, srcs, .. } => Some((*opc, srcs.clone())),
            _ => None,
        })
        .take(8)
        .collect();
    let want = [
        (Opc::Recips, vec![v("b")]),
        (Opc::FMul, vec![v("q~s"), v("b")]),
        (Opc::FMul, vec![v("q~s"), v("a")]),
        (Opc::FSub, vec![v("two"), v("q~d1")]),
        (Opc::FMul, vec![v("q~r1"), v("q~d1")]),
        (Opc::FMul, vec![v("q~r1"), v("q~n1")]),
        (Opc::FSub, vec![v("two"), v("q~d2")]),
        (Opc::FMul, vec![v("q~r2"), v("q~n2")]),
    ];
    assert_eq!(ops, want);
    let again = ksd::parse(&ksd::print(&d)).expect("printed text parses");
    assert_eq!(d, again);
}

// TRLC-LINKS: REQ-TC-788
/// A select whose else value is read later, or whose two choices are one value, is refused.
#[test]
fn select_else_read_later_is_refused() {
    let bad = DIV.replace("s = isel.gt n z n k", "s = isel.gt n z k k");
    let e = ksd::parse(&bad).unwrap_err();
    assert!(e.msg.contains("select"), "{e}");
    let later = DIV.replace("store IO@0 s", "store IO@0 s\nstore IO@1 k");
    assert!(ksd::parse(&later).is_err());
}

/// Gathers from an instance region.
const GATHER: &str = "
kernel gat
lanes 1
region S stream step=0 bus=dm
region IO stream step=1 bus=dm
j = load IO@0
u = load S@8 idx j span 8
store IO@0 u
";

// TRLC-LINKS: REQ-TC-819
/// A gather prints and parses again; one from a moving stream, or in two lanes, is refused.
#[test]
fn gathers_parse_and_are_refused_where_unsupported() {
    let d = ksd::parse(GATHER).expect("parses");
    assert_eq!(d, ksd::parse(&ksd::print(&d)).expect("printed text parses"));
    for bad in [
        GATHER.replace("S@8 idx", "IO@8 idx"),
        GATHER.replace("lanes 1", "lanes 2"),
        GATHER.replace("span 8", "span 0"),
    ] {
        assert!(ksd::parse(&bad).is_err(), "{bad}");
    }
}

/// A scatter to an instance region and to a ring.
const SCATTER: &str = "
kernel sca
lanes 1
region S stream step=0 bus=dm
region H ring len=8 step=1 bus=dm
region IO stream step=1 bus=dm
j = load IO@0
store S@8 idx j span 8 j
store H@0 idx j span 8 j
";

// TRLC-LINKS: REQ-TC-850
/// A scatter prints and parses again; one to a moving stream, in two lanes, past a ring's
/// end, of an empty span or without its value is refused.
#[test]
fn scatters_parse_and_are_refused_where_unsupported() {
    let d = ksd::parse(SCATTER).expect("parses");
    assert_eq!(d, ksd::parse(&ksd::print(&d)).expect("printed text parses"));
    for bad in [
        SCATTER.replace("S@8 idx", "IO@8 idx"),
        SCATTER.replace("lanes 1", "lanes 2"),
        SCATTER.replace("H@0 idx j span 8", "H@1 idx j span 8"),
        SCATTER.replace("S@8 idx j span 8", "S@8 idx j span 0"),
        SCATTER.replace("span 8 j\nstore H", "span 8\nstore H"),
    ] {
        assert_ne!(bad, SCATTER);
        assert!(ksd::parse(&bad).is_err(), "{bad}");
    }
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-821
/// Lane stores print and parse back; they need lanes 2 and take no other store flag.
#[test]
fn lane_stores_parse_and_are_refused_where_unsupported() {
    let text = SMALL.replace("store S.s n\n", "store S.s n lane=y\n");
    let d = ksd::parse(&text).expect("parses");
    let printed = ksd::print(&d);
    assert!(printed.contains("store S.s n lane=y"), "{printed}");
    assert_eq!(d, ksd::parse(&printed).expect("printed text parses"));
    let refused = [
        text.replace("lanes 2", "lanes 1")
            .replace(" bcast", "")
            .replace("guard call _rare if le on g keep d\n", ""),
        SMALL.replace("store S.s n\n", "store S.s n lane=x swap\n"),
        SMALL.replace("store S.s n\n", "store S.s n lane=z\n"),
    ];
    for t in refused {
        let e = ksd::parse(&t).map(|_| ()).expect_err("refused");
        let e = e.to_string();
        assert!(e.contains("lane") || e.contains("store flag"), "{e}");
    }
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-822
/// A guard on a fixed-point ALU result (eq / ne too) parses and prints back; a guard on a
/// multiply's result (no ALU flags) is refused.
#[test]
fn integer_guards_parse() {
    let text = SMALL
        .replace("g = fmin d d", "h = imin d d")
        .replace("guard call _rare if le on g", "guard call _rare if ne on h");
    let d = ksd::parse(&text).expect("parses");
    assert_eq!(d, ksd::parse(&ksd::print(&d)).expect("printed text parses"));
    for op in ["iadd", "isub", "iand", "imax"] {
        let t = text.replace("h = imin d d", &format!("h = {op} d d"));
        ksd::parse(&t).expect(op);
    }
    let t = text.replace("h = imin d d", "h = imul d d");
    let e = ksd::parse(&t).map(|_| ()).expect_err("refused").to_string();
    assert!(e.contains("not an ALU result"), "{e}");
}

// TRLC-LINKS: REQ-TC-780, REQ-TC-843
/// A scratch region (spill words) prints and parses back; a load before the iteration's
/// store, a swapped store, a table value and a routine that writes the word are refused.
#[test]
fn scratch_regions_parse_and_are_refused_where_unsupported() {
    let text = SMALL
        .replace(
            "region S record bus=pm\n",
            "region S record bus=pm\nregion K scratch bus=any\n",
        )
        .replace("obj S.s\n", "obj S.s\nobj K.s0\n")
        .replace(
            "d = fsub n s\n",
            "store K.s0 n\nn2 = load K.s0\nd = fsub n2 s\n",
        );
    let d = ksd::parse(&text).expect("parses");
    let printed = ksd::print(&d);
    assert!(printed.contains("region K scratch bus=any"), "{printed}");
    assert_eq!(d, ksd::parse(&printed).expect("printed text parses"));
    let refused = [
        text.replace(
            "store K.s0 n\nn2 = load K.s0\n",
            "n2 = load K.s0\nstore K.s0 n\n",
        ),
        text.replace("store K.s0 n\n", "store K.s0 n swap\n"),
        text.replace("obj K.s0\n", "obj K.s0 x=1.0f y=1.0f\n"),
        text.replace("keep d\n", "keep d writes K.s0\n"),
    ];
    for t in refused {
        let e = ksd::parse(&t).map(|_| ()).expect_err("refused");
        let e = e.to_string();
        assert!(e.contains("K.s0") || e.contains("scratch"), "{e}");
    }
}
