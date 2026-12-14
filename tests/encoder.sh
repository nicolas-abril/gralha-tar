#!/bin/sh
# Compare encoders on identical bytes, including incomplete chunk trees,
# stored data, empty members and dictionary carry across batch boundaries.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CC:-cc}" -O2 -pthread "$root/tests/encoder.c" -o "$tmp/encoder"
cd "$tmp"
export TAR_C_THREADS=3
: > empty
python3 - <<'PY'
import random
rng = random.Random(42)
with open("data", "wb") as out:
    for _ in range(7):
        out.write(rng.randbytes(110000))
        out.write(b"overlapping matches" * 10000)
PY
"$root/tar" -cf plain.tar empty data
"$root/tar-c" -cf c.tar empty data
cmp plain.tar c.tar
for level in 0 1 2 3 4 5 6 7 8 9; do
  BENDRTS="--threads 1" "$root/tar" "-cz${level}f" ref.gz empty data
  for jobs in 1 3; do
    BENDRTS="--threads $jobs" "$root/tar-fast" "-cz${level}f" fast.gz empty data
    TAR_C_THREADS="$jobs" "$root/tar-c-fast" "-cz${level}f" c-fast.gz empty data
    cmp fast.gz c-fast.gz
    # Stored blocks follow the batch boundaries, which depend on worker count.
    if [ "$level" != 0 ] || [ "$jobs" = 1 ]; then cmp ref.gz fast.gz; fi
    gzip -dc fast.gz > decoded
    cmp plain.tar decoded
  done
  "$root/tar-c" "-cz${level}f" c.gz empty data
  cmp c.gz c-fast.gz
  gzip -dc c.gz > decoded
  cmp c.tar decoded
  if [ "$level" != 0 ]; then
    ./encoder plain.tar "$level" twin.gz
    cmp ref.gz twin.gz
    cmp ref.gz c.gz
  fi
done
# A complete chunk, an exact pair, and an odd tree with a short last leaf.
# The file header and two end records account for 1536 bytes.
for bytes in 253952 507904 508416; do
  head -c "$((bytes - 1536))" data > edge
  "$root/tar" -cf edge.tar edge
  test "$(wc -c < edge.tar)" -eq "$bytes"
  BENDRTS="--threads 2" "$root/tar-fast" -cz6f edge.gz edge
  ./encoder edge.tar 6 twin.gz
  cmp edge.gz twin.gz
  gzip -dc edge.gz > decoded
  cmp edge.tar decoded
done
# The streaming level-0 writer includes a final empty stored block for
# exact multiples of 65535, including empty input.
for bytes in 0 65534 65535 65536 131070; do
  if [ "$bytes" = 0 ]; then : > edge; else head -c "$bytes" data > edge; fi
  ./encoder edge 0 edge.gz
  gzip -dc edge.gz > decoded
  cmp edge decoded
  test "$(wc -c < edge.gz)" -eq "$((18 + bytes + 5 * (bytes / 65535 + 1)))"
done
echo "Encoder comparisons passed"
