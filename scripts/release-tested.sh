#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-3.0-or-later
# TRLC-LINKS: REQ-TC-1410
# Whether a commit may be released: ci.yml ended with success for exactly this commit, and one of
# those runs tested it with this commit of the simulator (docs/ci.md, Releases). Needs `gh` with
# GH_TOKEN (`actions: read`) and GITHUB_REPOSITORY.
#
#   scripts/release-tested.sh COMMIT SIMULATOR-COMMIT
set -euo pipefail
commit=$1 simulator=$2
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
gh run list --repo "$GITHUB_REPOSITORY" --workflow ci.yml --commit "$commit" --status success \
    --json databaseId --jq '.[].databaseId' > "$work/runs"
[ -s "$work/runs" ] || { echo "no run of ci.yml passed for $commit" >&2; exit 1; }
while read -r run; do
    gh run download "$run" --repo "$GITHUB_REPOSITORY" --name simulator --dir "$work/$run"
    tested=$(cat "$work/$run/simulator")
    if [ "$tested" = "$simulator" ]; then
        echo "run $run tested $commit with simulator $simulator"
        exit 0
    fi
    echo "run $run tested $commit with simulator $tested, not $simulator" >&2
done < "$work/runs"
exit 1
