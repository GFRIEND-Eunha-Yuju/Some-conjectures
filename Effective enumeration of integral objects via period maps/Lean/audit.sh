#!/bin/bash
set -eu
ulimit -c 0
ulimit -s 65536
export LEAN_NUM_THREADS=2
cd /mnt/q248/q478-20261214
export PATH=/mnt/q248/lean-4.36.0-linux/bin:$PATH
export LEAN_PATH=.
for dir in /mnt/q248/codespace/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$dir"; done
trap 'tar czf logs.tgz logs' EXIT
grep -v ' PASS$' logs/status.txt && exit 1
lean --version > logs/version.txt
sha256sum Q478/*.lean Q478.lean Audit.lean > logs/source.sha256
nice -n 10 lean -j2 -o Q478.olean Q478.lean > logs/root.txt 2>&1
nice -n 10 lean -j2 Audit.lean > logs/audit.txt 2>&1
python3 replay.py > logs/replay.txt 2>&1
echo 'Replay passed' >> logs/replay.txt

