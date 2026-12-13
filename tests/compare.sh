#!/bin/bash
# Usage: compare.sh TAR_BINARY [WORKDIR]
# Builds a three-file world (about 1.4 MB: two gzip batches at one
# worker; mode 644, whole-second mtimes), archives it with the real tar
# binary (one worker, as the test assumes; the output does not depend on
# it) and with the core's run_create on the same files as a model world
# (tests/check.bend, given the files' owner, group and mtime), and
# compares the archives byte for byte.
# Build and runs are bounded by heavy.sh when it is there.
set -eu
BIN=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
HERE=$(cd "$(dirname "$0")" && pwd)
W=${2:-$(mktemp -d)}
HEAVY=$HOME/Software/bend-benchmarks/tools/heavy.sh
run() { if [ -x "$HEAVY" ]; then "$HEAVY" "$@"; else shift 3; "$@"; fi; }
mkdir -p "$W" && cd "$W"
seq 1 100000 > a.txt
head -c 300000 /dev/urandom > b.bin
yes "the quick brown fox jumps over the lazy dog" | head -c 500000 > c.txt
MT=1700000000
chmod 644 a.txt b.bin c.txt
python3 -I -c "import os; [os.utime(f, ns=(0, $MT * 10**9)) for f in ('a.txt', 'b.bin', 'c.txt')]"
run 200 5000 -- bend "$HERE/check.bend" -o "$W/check.bin"
run 60 2000 -- "$BIN" +RTS --threads 1 -RTS -czf real.tgz a.txt b.bin c.txt
# run_create writes to the standard output, which (as bsdtar) pads the
# last record to 10240 bytes; -cf FILE does not
run 60 2000 -- "$BIN" -cf - a.txt b.bin c.txt > real.tar
run 120 3000 -- "$W/check.bin" "$(id -u)" "$(id -g)" "$MT" "$(id -un)" "$(id -gn)" | tee check.out
grep -q "rt_ok(world, roots): True" check.out && ! grep -q ": False" check.out || { echo "FAIL check.bin"; exit 1; }
cmp real.tgz pure.tgz && echo "run_create gz == tar -czf ($(wc -c < real.tgz) bytes)"
cmp real.tar pure.tar && echo "run_create == tar -cf - ($(wc -c < real.tar) bytes)"
