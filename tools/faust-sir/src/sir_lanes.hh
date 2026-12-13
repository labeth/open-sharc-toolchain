// ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
/************************************************************************
    FAUST compiler: SIR backend (sharc-cc's typed SSA IR, open-sharc-toolchain)
    Copyright (C) 2026 the open-sharc-toolchain authors
    ---------------------------------------------------------------------
    This program is free software; you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation; either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.
 ************************************************************************/
// SPDX-License-Identifier: GPL-3.0-or-later

#ifndef _SIR_LANES_H
#define _SIR_LANES_H

// Lane groups (`lanes` facts, crates/sir/src/ir.rs `Lanes`): the independent, identical
// channels of a `par(i, N, f(i))` (stereo L/R processed alike, filter banks), found in the
// sample loop's FIR (tools/faust-sir/README.md "Lanes").
//
// - A unit is what one or more statements of the loop body write: a struct field, a local, an
//   output buffer. Its inputs are the units its statements read (values, indices, conditions).
// - The roots are the output buffers (level 0) or, when that finds less, the struct fields
//   the outputs read through locals (level 1: the bands summed into one output), or the
//   fields those roots read (level 2: bands that reach the output only through a selection
//   that combines them, the pitch tracker). At levels 1 and 2 the roots of one channel are
//   joined first: a unit that two or three groups of roots read joins them (a band's filter
//   state read by its period, its flag and its level), smallest reader sets first; a unit
//   that more groups read is a common input. The level whose lanes hold the most words wins.
// - A unit read (transitively) by exactly one root is private to it; a unit read by several
//   roots is shared (IOTA, a common LFO, the input of a filter bank) and in no lane. A private
//   unit never reads another root's private unit (else that one would be read by two roots),
//   so the private units of different roots are independent by construction.
// - Two roots are lanes of one group when their private statements, in program order, are the
//   same text after renaming their own names (units, inputs, outputs, the constants only they
//   read, loop counters) by first occurrence, and their renamed fields have the same types.
//
// A lane's block is its private struct fields (state and its own constants) in that order; the
// container lays every lane of a group out as such a block, so the k-th word of each block is
// the same quantity of another channel.
#include <string>
#include <vector>

#include "instructions.hh"
#include "sir_instructions.hh"

struct SirLane {
    std::vector<std::string> fFields;  // struct fields of the lane's block, in order
    int                      fIn  = -1;  // the one input channel only this lane reads, or -1
    int                      fOut = -1;  // the one output channel only this lane writes, or -1
    std::vector<StatementInst*> fStmts;  // the lane's own statements of the loop body, in order
};

struct SirLaneGroup {
    std::vector<SirLane> fLanes;
};

class SirLanes {
   public:
    // The lane groups of the sample loop body `body` over the struct `layout`.
    static std::vector<SirLaneGroup> find(BlockInst* body, SirLayout* layout);
    // Lays out every lane of `groups` as a block of consecutive words (the other fields keep
    // their order before them) and returns the `lanes` facts on parameter 0.
    static std::string place(const std::vector<SirLaneGroup>& groups, SirLayout* layout);
    // Moves each statement of the second lane of an interleaved pair right after the same
    // statement of the first (lanes are independent, so the order between them is free), for
    // lanes with branches inside (their code is cut into many basic blocks), when
    // no other statement in between reads what the second lane writes or writes what it
    // reads: the pair's straight-line code then shares basic blocks, where sharc-cc runs it in
    // PEx and PEy (slpblock.rs). FAUST_SIR_INTERLEAVE=0 keeps the order. Returns the pairs.
    static int interleave(BlockInst* body, const std::vector<SirLaneGroup>& groups,
                          SirLayout* layout);
};

#endif
