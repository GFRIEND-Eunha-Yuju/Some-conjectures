#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
ulimit -c 0
export JOBS=8 REBUILD=1
lean --version
python3 -u remote.py > clean.log
tail -1 clean.log
python3 audit.py
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
lean -j 1 MainAudit.lean >logs/main.log
cat logs/main.log
lean -j 2 --run ReplayLocal.lean $(awk '$3=="OK"{print $4}' logs/summary.txt) >logs/kernel.log
grep KERNEL_REPLAY_OK logs/kernel.log
export LEAN_NUM_THREADS=1
python3 -u replay_single.py >logs/single.log
tail -1 logs/single.log
lean -j 1 TraceClaims.lean >logs/trace.log
