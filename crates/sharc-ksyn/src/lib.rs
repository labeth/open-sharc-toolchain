// SPDX-License-Identifier: GPL-3.0-or-later
// ENGMODEL-OWNER-UNIT: FU-TC-KSYN
//! `sharc-ksyn`: the kernel synthesis engine (design: docs/design/ksyn.md, ADR-TC-KSYN).
//!
//! It takes a kernel description ([`desc`], text form [`ksd`]) and returns a validated
//! SHARC kernel: integrated modulo scheduling, register allocation and multifunction packing
//! under the shared machine model (`sharc_isa::machine`), found by a deterministic seeded
//! search.

pub mod addr;
pub mod asm;
pub mod bound;
pub mod cache;
pub mod check;
pub mod color;
pub mod colorsat;
pub mod core;
pub mod desc;
mod descent;
pub mod effort;
pub mod emit;
mod emit_data;
mod emit_exit;
mod emit_frame;
mod emit_loop;
mod emit_once;
mod emit_ptr;
pub mod idle;
pub mod ims;
pub mod ir;
pub mod ksd;
pub mod laid;
pub mod layout;
pub mod model;
pub mod mrt;
mod phase;
mod place;
mod place_gather;
mod place_mem;
mod place_room;
mod place_sel;
mod place_why;
pub mod prep;
pub mod press;
pub mod ralloc;
pub mod regs;
pub mod reload;
pub mod remat;
pub mod remit;
pub mod report;
pub mod rexec;
pub mod rgen;
pub mod rksd;
pub mod rng;
pub mod routine;
pub mod rows;
pub mod rsem;
pub mod rvalidate;
pub mod sched;
pub mod search;
pub mod spill;
mod sweep;
pub mod sym;
pub mod symref;
pub mod symx;
mod symx_flow;
pub mod text;
pub mod timing;
mod timing_plus;
pub mod validate;
pub mod wall;
