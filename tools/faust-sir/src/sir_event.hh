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

#ifndef _SIR_EVENT_H
#define _SIR_EVENT_H

// Event (sample-and-hold) rewrite of the sample loop, FIR to FIR (faust-backend/DESIGN.md §4.2).
//
// A hold word is a two-word state array X (`X[1] = X[0]` at the end of each sample) whose only
// other store is `X[0] = c ? e : X[1]` (or `c ? X[1] : e`): it changes only on the samples where
// its clock c is set (or clear). Faust evaluates e on every sample; C's `?:` already skips it, but
// the work e needs (divisions, comparisons, other temporaries used nowhere else) stays eager.
// The rewrite gathers, per clock, the hold stores, the temporaries only they use, and the
// hold words' copy-downs into `if (c) { ... }` regions, which the backend marks rare:
//
// - On a sample with c set, the region runs the same statements in the same order as before,
//   so the results are the same bits.
// - On a sample with c clear, X[0] == X[1] already holds at the start of the sample (both are
//   cleared together, and every sample ends with X[1] = X[0]), so skipping `X[0] = X[1]` and
//   `X[1] = X[0]` changes nothing, and the skipped temporaries had no other use.
// - Statements move only across statements they do not depend on (no read of what a moved
//   statement writes, no write of what it reads); anything else stays where it was.
#include <set>

#include "instructions.hh"
#include "sir_instructions.hh"

// Held values (DESIGN §4.2 step 4): a temporary that depends only on one clock's hold words,
// constants and other such temporaries has the same value on every sample until the clock's next
// event. It gets a cache word in the struct, written at the end of each event sample (with each
// X[1] read as X[0], the value both have from then on); the temporary becomes
// `c ? e : cache`, so e runs only on events. The cache is computed again at the end of
// instanceClear and instanceConstants (where X[0] == X[1] holds too). A part of a statement's
// expression that is such a function (a select or at least three operations, never inside a
// select's arms) becomes a local of its own first, so the same cache takes it (REQ-TC-311).
struct SirEventCache {
    std::string fField;  // the new struct field
    Typed*      fType;
    ValueInst*  fInit;   // its value outside the sample loop
};

class SirEventRewrite {
   public:
    // `layout`: the DSP struct (array sizes); `ui`: the fields the user interface writes;
    // `caches`: where held-value caches go (nullptr: none); `split`: whether held subexpressions
    // may still be split out, which is done once. Returns the number of regions made.
    static int rewrite(BlockInst* loop_body, SirLayout* layout, std::set<IfInst*>& rare,
                       const std::set<std::string>& ui, std::vector<SirEventCache>* caches,
                       bool split = true);
};

#endif
