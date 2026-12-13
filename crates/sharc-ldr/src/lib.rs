// ENGMODEL-OWNER-UNIT: FU-TC-LDR
//! `sharc-ldr`: boot-stream builder and verifier for ADSP-2146x SPI-slave boot.
//!
//! - [`stream`]: the block format (tags, counts, packing) and a walker/verifier that lists
//!   the blocks of any stream.
//! - [`rom`]: the ADSP-2156x (SHARC+) boot ROM stream with 16-byte block headers, built from
//!   an executable linked with `-mcpu=adsp-2156x` and walked back.
//! - [`build`]: turns a linked executable (`sharc-ld` output) into a stream: kernel, INIT /
//!   ZERO blocks, FINAL_INIT with the IVT.
//!
//! Sources: Loader and Utilities Manual ch. 5 (block tags 5-23, packing 5-26..5-28,
//! FINAL_INIT 5-29..5-32), ADSP-214xx HWR ch. 24 (SPI slave boot, packing, IVT address).

pub mod build;
pub mod ext;
#[cfg(kani)]
mod kani_proofs;
pub mod kernel;
pub mod rom;
pub mod stream;
