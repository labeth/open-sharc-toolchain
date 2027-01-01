#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-LD
"""Generate an X32 DSP2 memory description from a matched linker map and board profile.

    python3 scripts/place-stack-hot.py dsp2.mem profiled.map board.log --disassembly all.dis > candidate.mem

Supply gdbg `disas` output covering all code regions of the profiled image.
Replay PM fetch conflicts from T records, placing frequently accessed CODE2
functions first. A less active section can shift the next function to a better
cache set without padding. Without a listing only stack conflicts are optimized.
After linking candidate.mem, repeat the original command with --placed-map
candidate.map to tune promoted functions using their linked addresses.

Use the original map for the profiled PCs, even when relinking newer objects.
The section names, not the PCs, carry over to that link. Remeasure the image:
displacing cold code and changing instruction-cache sets can affect other scenes.
"""

import argparse
import re
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

CATCHALL = ["place", ".text", ".text.*", "CODE"]
MISSING_MAP = "expected the X32 DSP2 map with CODE3 in the stack block and CODE2 outside it"


# TRLC-LINKS: REQ-TC-1643
class InputError(Exception):
    """An input file that does not fit the board or the other inputs."""


# TRLC-LINKS: REQ-TC-1643
def functions(path):
    for line in path.read_text().splitlines():
        fields = line.split()
        if len(fields) < 8 or fields[1] != "pm48" or fields[-2] != "region":
            continue
        region = fields[-1]
        name = fields[0].removesuffix("." + region)
        if re.fullmatch(r"\.text\.[\w.$-]+", name):
            yield name, range(int(fields[2], 16), int(fields[4], 16) + 1), region, name != fields[0]


# TRLC-LINKS: REQ-TC-1643
class FetchCache:
    """The ADSP-21371 instruction cache: each PM transfer competes with the fetch at PC+2. The
    low four bits select one of 16 two-way LRU sets."""

    # TRLC-LINKS: REQ-TC-1643
    def __init__(self):
        self.recent = [-1] * 16
        self.older = [-1] * 16

    # TRLC-LINKS: REQ-TC-1643
    def misses(self, index, tag):
        if self.recent[index] == tag:
            return False
        missed = self.older[index] != tag
        self.older[index], self.recent[index] = self.recent[index], tag
        return missed


# TRLC-LINKS: REQ-TC-1643
def window_misses(window, shifts):
    cache = FetchCache()
    return sum(cache.misses((tag + shifts.get(name, 0)) & 15, tag) for name, tag in window)


# TRLC-LINKS: REQ-TC-1643
def cache_misses(windows, shifts):
    return [window_misses(window, shifts) for window in windows]


# TRLC-LINKS: REQ-TC-1643
def cache_windows(sections, traces):
    # Keep original addresses as unique tags and shift only the set index for
    # each candidate placement.
    owner = {pc: name for name, span in sections.items() for pc in span}
    return [[(owner.get(pc), pc + 2) for pc in trace] for trace in traces]


# TRLC-LINKS: REQ-TC-1643
def active_names(windows):
    return Counter(name for window in windows for name, _ in window if name)


# TRLC-LINKS: REQ-TC-1643
def padding(sections, used):
    """One unused section per cache set it can shift a successor by, as (size, name). Ties break
    by size, then map order; (0, None) is no padding."""
    by_size = {0: None}
    for name, span in sections.items():
        if name not in used:
            by_size.setdefault(len(span), name)
    by_set = {}
    for size in sorted(by_size):
        by_set.setdefault(size % 16, (size, by_size[size]))
    return list(by_set.values())


# TRLC-LINKS: REQ-TC-1643
def cache_order(sections, traces, start):
    windows = cache_windows(sections, traces)
    hits = active_names(windows)
    shifts = {}
    order = []

    for name, _ in hits.most_common():
        base = sections[name].start
        cold = dict(padding(sections, hits.keys() | set(order)))
        _, size = min((sum(cache_misses(windows, shifts | {name: start + size - base})), size) for size in cold)
        if size:
            order.append(cold[size])
            start += size
        shifts[name] = start - base
        order.append(name)
        start += len(sections[name])
    return order


# TRLC-LINKS: REQ-TC-1643
@dataclass
class Profile:
    """A board log: the peak cycles per stack section, and the PCs of each window."""

    sections: dict
    pm: set
    peak: Counter = field(default_factory=Counter)
    executed: set = field(default_factory=set)
    traces: list = field(default_factory=list)
    block: Counter | None = None
    complete: bool = False

    # TRLC-LINKS: REQ-TC-1643
    def read(self, log):
        for line in log:
            if line.startswith("START "):
                self.block = Counter()
                self.traces.append([])
            elif self.block is not None:
                self.record(line)
        if not self.complete or self.block is not None:
            raise InputError("expected complete START/STOP windows in board profile")

    # TRLC-LINKS: REQ-TC-1643
    def record(self, line):
        if line.startswith("T "):
            self.trace(int(line.split()[1], 16))
        elif line.startswith("FB "):
            _, pc, cycles = line.split()
            self.charge(int(pc, 16), int(cycles))
        elif line.strip() == "STOP":
            # Take a peak, not a sum: repeating a scene must not raise its priority.
            self.peak |= self.block
            self.complete = True
            self.block = None

    # TRLC-LINKS: REQ-TC-1643
    def trace(self, pc):
        self.executed.add(pc)
        if pc in self.pm:
            self.traces[-1].append(pc)

    # TRLC-LINKS: REQ-TC-1643
    def charge(self, pc, cycles):
        name = next((name for name, span in self.sections.items() if pc in span), None)
        if name:
            self.block[name] += cycles


# TRLC-LINKS: REQ-TC-1643
class Refinement:
    """Tune the promoted functions of a first placement at their linked addresses."""

    # TRLC-LINKS: REQ-TC-1643
    def __init__(self, original, placed, profile):
        self.windows = cache_windows(original, profile.traces)
        self.shifts = {name: span.start - original[name].start for name, span, _, _ in placed if name in original}
        self.code = {name: span for name, span, region, _ in placed if region == "CODE2"}
        self.cold = [name for name in overflowing(placed, "CODE2")
                     if name in original and profile.executed.isdisjoint(original[name])]
        self.active = set(active_names(self.windows))
        self.misses = cache_misses(self.windows, self.shifts)

    # TRLC-LINKS: REQ-TC-1643
    def moves(self, hot):
        """Cold sections to put before `hot`, smallest first, with the sections each one shifts."""
        target = self.code[hot].start
        seen = set()
        for name in sorted(self.cold, key=lambda n: len(self.code[n])):
            start, size = self.code[name].start, len(self.code[name])
            if start <= target or size % 16 == 0:
                continue
            # Moving a section forward also shifts every intervening fetch.
            moved = frozenset(n for n in self.active & self.code.keys() if target <= self.code[n].start < start)
            if (size % 16, moved) not in seen:
                seen.add((size % 16, moved))
                yield name, {n: self.shifts[n] + size for n in moved}

    # TRLC-LINKS: REQ-TC-1643
    def best_move(self, hot):
        """The move that saves most without a loss in any window, or None."""
        best = None
        fewest = sum(self.misses)
        for name, moved in self.moves(hot):
            shifts = self.shifts | moved
            misses = cache_misses(self.windows, shifts)
            no_loss = all(a <= b for a, b in zip(misses, self.misses, strict=True))
            if no_loss and sum(misses) < fewest:
                fewest = sum(misses)
                best = name, shifts, misses
        return best

    # TRLC-LINKS: REQ-TC-1643
    def refine(self, order, promoted):
        self.cold = [name for name in self.cold if name not in order]
        for hot in promoted:
            move = self.best_move(hot) if hot in self.active else None
            if move:
                name, self.shifts, self.misses = move
                order.insert(order.index(hot), name)
                self.cold.remove(name)


# TRLC-LINKS: REQ-TC-1643
def same_placement(order, inputs, placed):
    """Whether `placed` is the link of `order` with the functions and sizes of `inputs`."""
    explicit = [n for n, _, region, overflow in placed if region == "CODE2" and not overflow and n in order]
    sizes = [{n: len(span) for n, span, _, _ in rows} for rows in (inputs, placed)]
    return explicit == order and sizes[0] == sizes[1]


# TRLC-LINKS: REQ-TC-1643
class Memory:
    """The memory description, and its lines as fields without comments."""

    # TRLC-LINKS: REQ-TC-1643
    def __init__(self, path):
        self.lines = path.read_text().splitlines()
        self.rules = [line.partition("#")[0].split() for line in self.lines]
        regions = {r[1]: r[2] for r in self.rules if r[:1] == ["region"]}
        stack, code2 = regions.get("STACK"), regions.get("CODE2")
        if not (stack and code2) or self.rules.count(CATCHALL) != 1:
            raise InputError(MISSING_MAP)
        if regions.get("CODE3") != stack or code2 == stack:
            raise InputError(MISSING_MAP)

    # TRLC-LINKS: REQ-TC-1643
    def code2_start(self):
        return next(int(r[4], 0) for r in self.rules if r[:2] == ["region", "CODE2"])

    # TRLC-LINKS: REQ-TC-1643
    def show(self, order):
        placed = [f"place {name} CODE2" for name in order]
        for line, rule in zip(self.lines, self.rules, strict=True):
            print(*(placed if rule == CATCHALL else []), line, sep="\n")


# TRLC-LINKS: REQ-TC-1643
def pm_accesses(path):
    lines = path.read_text().splitlines()
    found = (re.match(r"(?:\(sharc\))?\s*0x([\da-fA-F]+)\s+.*\bPM\(", line) for line in lines)
    pm = {int(match[1], 16) for match in found if match}
    if not pm:
        raise InputError("expected a gdbg listing with PM accesses")
    return pm


# TRLC-LINKS: REQ-TC-1643
def overflowing(inputs, wanted):
    # Only overflowing .text sections get the .CODE3 suffix. Use the region
    # summary's input ranges, not the symbol table (which also lists aliases).
    return {name: span for name, span, region, overflow in inputs if region == wanted and overflow}


# TRLC-LINKS: REQ-TC-1643
def read_profile(args, sections):
    profile = Profile(sections, pm_accesses(args.disassembly) if args.disassembly else set())
    with args.profile.open() as log:
        profile.read(log)
    if args.disassembly and not any(profile.traces):
        raise InputError("no profiled T records match the PM listing")
    return profile


# TRLC-LINKS: REQ-TC-1643
def read_placed(path, order, inputs):
    placed = list(functions(path))
    if not same_placement(order, inputs, placed):
        raise InputError("expected the first placement map for the same functions and sizes")
    return placed


# TRLC-LINKS: REQ-TC-1643
def placement(args, memory):
    """The functions to name in CODE2, in order."""
    inputs = list(functions(args.link_map))
    sections = {name: span for name, span, region, _ in inputs if region == "CODE3"}
    if not sections:
        raise InputError("no CODE3 function sections in linker map")
    profile = read_profile(args, sections)

    # Once PM-heavy functions have first claim on CODE2, promoting a stack
    # user mainly displaces cold code. Accept one stall per two words then.
    # Preserve the conservative one-for-one threshold for stack-only profiles.
    words_per_stall = 2 if args.disassembly else 1
    promoted = [name for name, span in sections.items() if profile.peak[name] * words_per_stall >= len(span)]
    if not args.disassembly:
        return promoted
    order = cache_order(overflowing(inputs, "CODE2"), profile.traces, memory.code2_start()) + promoted
    if args.placed_map:
        placed = read_placed(args.placed_map, order, inputs)
        original = {name: span for name, span, _, _ in inputs}
        Refinement(original, placed, profile).refine(order, promoted)
    return order


# TRLC-LINKS: REQ-TC-1643
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("memory", type=Path)
    parser.add_argument("link_map", type=Path)
    parser.add_argument("profile", type=Path)
    parser.add_argument("--disassembly", type=Path)
    parser.add_argument("--placed-map", type=Path)
    args = parser.parse_args()
    if args.placed_map and not args.disassembly:
        parser.error("--placed-map requires --disassembly")
    try:
        memory = Memory(args.memory)
        memory.show(placement(args, memory))
    except InputError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
