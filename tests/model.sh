#!/bin/bash
# The model runners (core.bend "The model's runs") against the real
# binary on the same tree: model_gen.py reads the tree into a model world
# (fs.bend), and the compiled checks (model_tpl.bend) compare the model's
# tar c output with the binary's (plain and gzip'd, byte for byte), and
# run the model's round trips (tar_real, tar_entries, tar_cli), safety
# checks (all_inside, trace_ok, unpriv), the missing-root death and a
# hostile archive. Usage: tests/model.sh TAR_BINARY
set -u
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
D=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d)
G=$D/_model_run.bend
trap 'rm -rf $W $G' EXIT
cd $W
mkdir -p d/e "d/$(printf 'n%.0s' {1..120})" && printf hi > d/f && ln -s f d/l && ln d/f d/g && : > d/e/z && mkfifo p
printf 'caf\xc3\xa9' > "d/$(printf 'caf\xc3\xa9')" && printf x > "d/$(printf 'n%.0s' {1..120})/y"
chmod 640 d/f; chmod 700 d/e; chmod 600 p
# whole-second mtimes everywhere: tar c (as bsdtar) keeps nanoseconds only
# in a member that has a pax header anyway, which fs.bend's entries does
# not model (see meta-state.md)
python3 -I -c "
import os
for i, p in enumerate(['d/f', 'd/e/z', 'p', 'd/l', 'd/caf\xe9', 'd/' + 'n' * 120 + '/y', 'd/' + 'n' * 120, 'd/e', 'd']):
    os.utime(os.fsencode(p) if '\xe9' not in p else b'd/caf\xc3\xa9', ns=(0, (1700000000 + i) * 10**9), follow_symlinks=False)
"
export TAR_THREADS=$(sysctl -n hw.ncpu 2>/dev/null || nproc)
$T -cf - d p > real.tar && $T -czf - d p > real.tgz || { echo "FAIL tar c"; exit 1; }
python3 -I $D/model_gen.py $G real.tar d p || exit 1
bend $G > out.txt 2>&1
fail=0
grep -a "^plain " out.txt | cut -c7- > model.hex; xxd -p real.tar | tr -d '\n' > real.hex; echo >> real.hex
cmp -s model.hex real.hex && echo "ok   model tar c == binary tar -cf - (bytes)" || { echo "FAIL model tar c != binary"; fail=1; }
grep -a "^gz " out.txt | cut -c4- > modelz.hex; xxd -p real.tgz | tr -d '\n' > realz.hex; echo >> realz.hex
cmp -s modelz.hex realz.hex && echo "ok   model tar cz == binary tar -czf - (bytes)" || { echo "FAIL model tar cz != binary"; fail=1; }
grep -a -v "^plain \|^gz \|is available" out.txt
grep -a -q "^FAIL\|rror" out.txt && fail=1
exit $fail
