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

#ifndef _SIR_RANGES_H
#define _SIR_RANGES_H

// Value ranges of the DSP struct's integer fields (REQ-TC-410), stated as `range` facts on
// compute (crates/sir `RegionKind::Range`).
//
// Faust keeps flags and counters in `int` state words (`iRec11[0] = c ? 1 : iRec11[1] * b`,
// the armed flag of a crossing detector): a 0/1 value the C code combines with `*`, `1 - x`
// and `|`. The program alone bounds such a word: every store into it, in every method, stores
// a value in its range when every integer field holds a value in its own range. The analysis
// is an abstract interpretation over intervals of the methods' FIR, flow-insensitive (a local's
// range is the union of everything assigned to it, a field's the union of everything stored
// into it), iterated to a fixed point from "nothing stored yet", with widening: a range still
// growing after kWiden rounds becomes the full 32-bit range. Arithmetic is SIR's (32-bit,
// wrapping): a result that could leave the 32-bit range is the full range. Fields whose address
// leaves the struct (user interface zones) or that the user interface writes are not bounded.
//
// The fixed point is an invariant of the struct between method calls: init writes values in
// range, and compute keeps them there, so compute may assume it at every load. The interpreter
// confirms it at run time (crates/sir facts.rs, `--check-facts`).
#include <map>
#include <set>
#include <string>
#include <vector>

#include "instructions.hh"
#include "sir_instructions.hh"

struct SirRange {
    int64_t lo = 0, hi = -1;  // empty when lo > hi
    bool    isInt = true;     // false: a floating-point value (no range)
    // TRLC-LINKS: REQ-TC-410
    bool    empty() const { return lo > hi; }
};

class SirRanges {
   public:
    // The ranges of `lay`'s integer fields over the statements of every method in `code`;
    // `ui`: the fields the user interface writes. Only fields narrower than 32 bits are kept.
    static std::map<std::string, SirRange> find(const std::vector<StatementInst*>& code,
                                                SirLayout* lay, const std::set<std::string>& ui);
    // The facts text (` range %0 OFF WORDS LO HI` per run of words with equal ranges) for
    // the fields of `ranges` in `lay`, without ring fields with guard words.
    static std::string facts(const std::map<std::string, SirRange>& ranges, SirLayout* lay);
};

#endif
