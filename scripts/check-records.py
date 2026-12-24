#!/usr/bin/env python3
# ENGMODEL-OWNER-UNIT: FU-TC-POLICY
# SPDX-License-Identifier: GPL-3.0-or-later
"""Are the committed records of the proofs those of the committed sources?

The Kani record (model/generated/kani/results.json) names the hash of each crate it proved, tests
included; the Quint records name the hash of each model. This compares the hashes only, in a
second; the proofs themselves run in CI's jobs `kani` and `quint`. A stale Kani record is renewed
with `scripts/kani.sh CRATE`, a Quint one with `engquint check --model model/engmod.yml --mode both`.

Usage: scripts/check-records.py
"""

import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MODEL = ROOT / "model"
KANI = MODEL / "generated/kani/results.json"
QUINT = {MODEL / "generated/quint/results.json": "modules", MODEL / "test-results/quint-formal.json": "results"}


# TRLC-LINKS: REQ-TC-1617
def crate_files(crate: pathlib.Path) -> list[str]:
    """The files of a crate that engkani hashes, relative and sorted, as far as git knows them."""
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=crate, check=True, capture_output=True, text=True)
    names = [n for n in listed.stdout.split("\0") if n.endswith(".rs") or n.split("/")[-1] in ("Cargo.toml", "Cargo.lock")]
    nested = [n.removesuffix("Cargo.toml") for n in names if n.endswith("/Cargo.toml")]

    # TRLC-LINKS: REQ-TC-1617
    def hashed(name: str) -> bool:
        folders = name.split("/")[:-1]
        skipped = any(f == "target" or f.startswith(".") for f in folders)
        return not skipped and not any(name.startswith(n) for n in nested)

    return sorted(filter(hashed, names), key=str.encode)


# TRLC-LINKS: REQ-TC-1617
def crate_hash(crate: pathlib.Path) -> str:
    """engkani's `sourceSha256` of a crate: the names and hashes of its files."""
    total = hashlib.sha256()
    for name in crate_files(crate):
        content = hashlib.sha256((crate / name).read_bytes()).hexdigest()
        total.update(f"{name}\0{content}\n".encode())
    return total.hexdigest()


# TRLC-LINKS: REQ-TC-1617
def stale_crates() -> list[str]:
    """The crates whose Kani record is of other sources."""
    rows = json.loads(KANI.read_text())["harnesses"]
    recorded = {(r["crateDir"], r["sourceSha256"]) for r in rows}
    return [
        f"{KANI.relative_to(ROOT)}: {folder} has changed since its proofs were recorded"
        for folder, known in sorted(recorded)
        if crate_hash((MODEL / folder).resolve()) != known
    ]


# TRLC-LINKS: REQ-TC-1617
def stale_models() -> list[str]:
    """The Quint models whose record is of another text."""
    found = set()
    for record, key in QUINT.items():
        for row in json.loads(record.read_text())[key]:
            text = (MODEL / row["qntFile"]).read_bytes()
            if hashlib.sha256(text).hexdigest() != row["qntSha256"]:
                found.add(f"{record.relative_to(ROOT)}: {row['qntFile']} has changed since its runs were recorded")
    return sorted(found)


if __name__ == "__main__":
    stale = stale_crates() + stale_models()
    print("\n".join(stale) or "the records of the proofs are those of the sources")
    sys.exit(bool(stale))
