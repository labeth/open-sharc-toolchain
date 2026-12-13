#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# The slowest tests of a nextest JUnit report, as a Markdown table (CI's job summary; docs/ci.md).
#
#   scripts/ci-slowest.sh target/nextest/ci/junit.xml [N]     the N slowest (default 15)
set -eu
[ -f "$1" ] || { echo "no JUnit report $1"; exit 0; }
exec python3 -I - "$1" "${2:-15}" <<'PY'
import sys
import xml.etree.ElementTree as ET

cases = [
    (float(c.get("time", 0)), c.get("classname", ""), c.get("name", ""))
    for c in ET.parse(sys.argv[1]).iter("testcase")
]
total = sum(t for t, _, _ in cases)
print(f"{len(cases)} tests, {total / 60:.1f} test-minutes\n")
print("| s | binary | test |\n|---:|---|---|")
for t, b, n in sorted(cases, reverse=True)[: int(sys.argv[2])]:
    print(f"| {t:.0f} | {b} | {n} |")
PY
