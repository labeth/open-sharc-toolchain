#!/bin/sh
# ENGMODEL-OWNER-UNIT: FU-TC-BENCH
# C-Vise interestingness test of the bug hunt (README.md): p.c in the current directory is
# well defined (x86 -O0 and -O2 agree; the x86-64 sanitizer build runs clean and gcc warns of
# no uninitialised use) and sharc-cc with $HUNT_OPTS still differs from x86, or with
# HUNT_MATCH set fails with output matching that pattern.
# Environment: HUNT_RT (run-time directory), HUNT_BINS (sharc-cc, sharc-hunt), HUNT_OPTS,
# HUNT_CC (sharc-cc or sharc-cc-tv), HUNT_MATCH (optional), HUNT_TARGET (sim, or interp:
# the interpreter on the unoptimised IR differs from x86).
set -u
f=p.c
rt=$HUNT_RT
g="gcc -m32 -ffreestanding -nostdlib -static -DBH_HOST -I $rt"
gcc -m32 -fsyntax-only -Wall -Wextra -Werror=uninitialized -Werror=maybe-uninitialized \
  -Werror=return-type -Werror=implicit-function-declaration -Werror=implicit-int \
  -Werror=int-conversion -Werror=incompatible-pointer-types \
  -Werror=div-by-zero -Werror=array-bounds -Werror=pointer-to-int-cast -O2 -I "$rt" $f \
  >/dev/null 2>&1 || exit 1
gcc -O1 -w -fsanitize=undefined,address -fno-sanitize-recover=all -DBH_HOST -I "$rt" \
  $f "$rt/host_rt64.c" -o san >/dev/null 2>&1 || exit 1
timeout 5 ./san >/dev/null 2>&1 || exit 1
$g -w -O0 $f "$rt/host_rt.c" -lgcc -o x0 >/dev/null 2>&1 || exit 1
$g -w -O2 $f "$rt/host_rt.c" -lgcc -o x2 >/dev/null 2>&1 || exit 1
a=$(timeout 5 ./x0) || exit 1
b=$(timeout 5 ./x2) || exit 1
[ "$a" = "$b" ] || exit 1
# reads of uninitialised locals: the result must not depend on their contents
$g -w -O0 -ftrivial-auto-var-init=pattern $f "$rt/host_rt.c" -lgcc -o xp >/dev/null 2>&1 || exit 1
c=$(timeout 5 ./xp) || exit 1
[ "$a" = "$c" ] || exit 1
if [ "${HUNT_TARGET:-sim}" = interp ]; then
  # the frontend: the unoptimised IR in the interpreter differs from x86
  r=$(timeout 300 "$HUNT_BINS/sharc-hunt" interp $f -I "$rt" 2>/dev/null) || exit 1
  case $r in *done=0000600d*) ;; *) exit 1 ;; esac
  case $r in crc=$a*) exit 1 ;; esac
  exit 0
fi
out=$(timeout 300 "$HUNT_BINS/${HUNT_CC:-sharc-cc}" $HUNT_OPTS -I "$rt" $f -o p.elf 2>&1)
rc=$?
if [ -n "${HUNT_MATCH:-}" ]; then
  if [ $rc -eq 0 ]; then out=$(timeout 600 "$HUNT_BINS/sharc-hunt" sim p.elf 2>&1); fi
  printf '%s' "$out" | grep -qE "$HUNT_MATCH"
  exit $?
fi
[ $rc -eq 0 ] || exit 1
r=$(timeout 600 "$HUNT_BINS/sharc-hunt" sim p.elf) || exit 1
case $r in
  *done=0000600d*) ;;
  *) exit 1 ;;
esac
case $r in crc=$a*) exit 1 ;; esac
exit 0
