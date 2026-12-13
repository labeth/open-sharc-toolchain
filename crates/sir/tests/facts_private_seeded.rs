// SPDX-License-Identifier: GPL-3.0-or-later
//! Seeded escapes of a `private` global's address through the module's own functions
//! (crate::facts, bughunt3): the verifier must refuse them, and keep accepting calls that
//! only use the address.

use sir::{parse_module, verify_module};

/// `@g` is private; `@f` passes its address to `@h`, whose body is `HBODY`, and stores
/// `@h`'s result through `%0` when `KEEP` is `store %0, %4`.
const SRC: &str = "\
global @g: dm 4 private
global @pub: dm 1 export
func @h(ptr.dm) -> ptr.dm {
bb0(%0: ptr.dm):
  HBODY
}
func @f(ptr.dm) export {
bb0(%0: ptr.dm):
  %1: ptr.dm = addr @g
  %2: i32 = const 1
  %3: ptr.dm = ptradd %1, %2
  %4: ptr.dm = call @h(%3)
  KEEP
  ret
}
";

// TRLC-LINKS: REQ-TC-384
fn verdict(hbody: &str, keep: &str) -> Result<(), String> {
    let src = SRC.replace("HBODY", hbody).replace("KEEP", keep);
    let m = parse_module(&src).unwrap_or_else(|e| panic!("{}\n{}", e, src));
    verify_module(&m).map_err(|e| e.to_string())
}

// TRLC-LINKS: REQ-TC-384
#[test]
fn a_callee_that_only_loads_through_the_address_is_accepted() {
    let r = verdict(
        "%1: i32 = load %0\n  %2: ptr.dm = addr @pub\n  store %2, %1\n  ret %2",
        "store %0, %2",
    );
    assert!(r.is_ok(), "{:?}", r);
}

// TRLC-LINKS: REQ-TC-384
#[test]
fn a_callee_that_stores_the_address_is_refused() {
    let e = verdict(
        "%1: ptr.dm = addr @pub\n  store %1, %0\n  ret %1",
        "store %0, %2",
    )
    .unwrap_err();
    assert!(e.contains("escapes"), "{}", e);
}

// TRLC-LINKS: REQ-TC-384
#[test]
fn a_callee_that_returns_the_address_to_a_caller_that_stores_it_is_refused() {
    let e = verdict("ret %0", "store %0, %4").unwrap_err();
    assert!(e.contains("escapes"), "{}", e);
}

// TRLC-LINKS: REQ-TC-384
/// Faust's unoptimised callees keep their parameters in `stack` slots (quantizedChords'
/// `@_fillfdSIG0`): a slot used only as a load/store address keeps the address inside the
/// callee, and what is loaded back is followed like the parameter itself.
#[test]
fn a_callee_that_keeps_the_address_in_a_local_slot_is_accepted() {
    let r = verdict(
        "%1: ptr.dm = stack 1\n  store %1, %0\n  %2: ptr.dm = load %1\n  %3: i32 = load %2\n  \
         %4: ptr.dm = addr @pub\n  store %4, %3\n  ret %4",
        "store %0, %2",
    );
    assert!(r.is_ok(), "{:?}", r);
}

// TRLC-LINKS: REQ-TC-384
/// Seeded: the address read back from a local slot and stored to memory still escapes, and so
/// does one stored into a slot whose own address is passed on.
#[test]
fn an_address_read_back_from_a_slot_or_in_a_passed_slot_is_refused() {
    let back = verdict(
        "%1: ptr.dm = stack 1\n  store %1, %0\n  %2: ptr.dm = load %1\n  \
         %3: ptr.dm = addr @pub\n  store %3, %2\n  ret %3",
        "store %0, %2",
    )
    .unwrap_err();
    assert!(back.contains("escapes"), "{}", back);
    let passed = verdict(
        "%1: ptr.dm = stack 1\n  store %1, %0\n  ret %1",
        "store %0, %4",
    )
    .unwrap_err();
    assert!(passed.contains("escapes"), "{}", passed);
}
