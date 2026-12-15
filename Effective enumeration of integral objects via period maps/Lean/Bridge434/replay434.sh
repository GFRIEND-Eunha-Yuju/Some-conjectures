#!/bin/bash
set -eu
cd /mnt/q248/q478-20261214/external
export PATH=$PWD/lean-4.34.1-linux/bin:$PATH
export LEAN_PATH=$PWD/../unified:$PWD/objects:$PWD/mathlib4/.lake/build/lib/lean:$PWD
for dir in "$PWD"/mathlib4/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$dir"; done
ulimit -s 65536
export LEAN_NUM_THREADS=2
for m in "$@"; do
  test -f "$m.olean"
  test "$m.olean" -nt "$m.lean"
  ! grep -E 'error:|sorryAx' "$m.log" || exit 1
done
printf '%s\n' "$@" | xargs -P 10 -n1 bash -c 'if ! cmp -s "$1.hash" "$1.ok" || ! grep -qF "replaying $1" "$1.replay"; then nice -n 10 leanchecker -v "$1" > "$1.replay" 2>&1 && grep -qF "replaying $1" "$1.replay" && cp "$1.hash" "$1.ok" || exit 1; fi; echo "checked $1"' _
for m in "$@"; do sha256sum "$m.lean"; done > bridge.sha256
tar czf evidence.tgz bridge.sha256 $(printf '%s.log %s.replay ' $(for m in "$@"; do echo "$m $m"; done))