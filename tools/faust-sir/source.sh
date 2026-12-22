# SPDX-License-Identifier: GPL-3.0-or-later
# shellcheck shell=bash
# ENGMODEL-OWNER-UNIT: FU-TC-FAUST-SIR
# The Faust source tree both builds start from (sourced by build.sh and build-wasm.sh, with HERE
# this directory and OUT the output directory): Faust at the pinned commit in SRC, our patches,
# the SIR backend and the faustlibraries at the commit Faust pins them to.

FAUST_VERSION=2.79.3
FAUST_COMMIT=384f648988c05640a42637cb89e7191e9ad7d6eb
FAUST_GIT=${FAUST_GIT:-https://github.com/grame-cncm/faust.git}
SRC=$OUT/faust-$FAUST_VERSION

die() { echo "faust-sir build: $*" >&2; exit 1; }

if [ ! -d "$SRC/.git" ]; then
    git clone --quiet --depth 1 --branch "$FAUST_VERSION" "$FAUST_GIT" "$SRC"
fi
got=$(git -C "$SRC" rev-parse --verify --quiet "refs/tags/$FAUST_VERSION^{commit}")
[ "$got" = "$FAUST_COMMIT" ] || die "tag $FAUST_VERSION is $got, expected $FAUST_COMMIT"

# A clean tree at the pinned commit, then our patches and sources.
git -C "$SRC" checkout --quiet --force "$FAUST_COMMIT"
git -C "$SRC" clean --quiet -fdx -e /libraries
for p in "$HERE"/patches/*.patch; do
    git -C "$SRC" apply --whitespace=nowarn "$p" || die "patch $(basename "$p") does not apply"
done
rm -rf "$SRC/compiler/generator/sir"
if [ "${DEV:-0}" = 1 ]; then
    ln -s "$HERE/src" "$SRC/compiler/generator/sir"
else
    cp -r "$HERE/src" "$SRC/compiler/generator/sir"
fi

# faustlibraries at the commit the Faust tree records (a gitlink, so it is checked by git).
git -C "$SRC" submodule --quiet update --init --depth 1 libraries
