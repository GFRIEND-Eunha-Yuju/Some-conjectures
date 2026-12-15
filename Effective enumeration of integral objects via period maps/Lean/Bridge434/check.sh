#!/bin/bash
set -eu
cd /mnt/q248/q478-20261214/external
export PATH=$PWD/lean-4.34.1-linux/bin:$PATH
export LEAN_PATH=$PWD/../unified:$PWD/objects:$PWD/mathlib4/.lake/build/lib/lean:$PWD
for dir in "$PWD"/mathlib4/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$dir"; done
nice -n 10 lean -j1 -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { head -65 "$1.log"; exit 1; }
cat "$1.log"

