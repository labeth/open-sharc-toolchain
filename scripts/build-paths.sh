#!/bin/bash
# SPDX-License-Identifier: GPL-3.0-or-later
# ENGMODEL-OWNER-UNIT: FU-TC-POLICY
# The directories of the computer that builds a release stay out of what is released.
#
#   scripts/build-paths.sh flags        rustc flags that name the checkout's parent /src and
#                                       cargo's home /cargo in panic messages, as a TOML list
#   scripts/build-paths.sh check DIR    fails if a file below DIR holds one of the directories
set -euo pipefail
parent=$(cd "$(dirname "$0")/../.." && pwd)
cargo_home=${CARGO_HOME:-$HOME/.cargo}
home=$HOME slash=/ more=
if command -v cygpath > /dev/null; then   # Windows: rustc writes D:\a, and the name of the .pdb file
    parent=$(cygpath -w "$parent") cargo_home=$(cygpath -w "$cargo_home") home=$(cygpath -w "$home") slash=\\
    more=", '-Clink-arg=/PDBALTPATH:%_PDB%', '-Ctarget-feature=+crt-static'"
fi

case "${1:-}" in
flags)
    printf "['--remap-path-prefix=%s=/src', '--remap-path-prefix=%s=/cargo'%s]\n" "$parent" "$cargo_home" "$more"
    ;;
check)
    dir=${2:?the directory to check}
    found=0
    grep -raoF -e "$parent$slash" -e "$cargo_home$slash" -e "$home$slash" "$dir" | sort | uniq -c || found=$?
    # grep ends with 1 when it finds nothing, and with 2 when it could not read a file.
    if [ "$found" -ne 1 ]; then
        echo "files below $dir hold directories of this computer, or could not be read" >&2
        exit 1
    fi
    ;;
*)
    sed -n '5,9p' "$0" >&2
    exit 2
    ;;
esac
