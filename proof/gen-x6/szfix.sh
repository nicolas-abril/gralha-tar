#!/bin/sh
# a match on a Sigma at size fsize(AB) hands its parts over at len64(AB, 0);
# the stock checker then compares SJF/WJF at len64 against fsize in full and
# overflows. Spell the size as the checker does (run after the generators;
# gen_lf19.py / gen_lf21.py do this themselves, and lf19fix's cost spelling).
D=$(cd "$(dirname "$0")" && pwd); cd "$D/.." && for f in lf13 lf14 lf15 lf24d lf24b; do
  sed -i '' 's/Tar\.fsize(AB)/Tar.len64(AB, U64.U64{0, 0})/g' $f.bend
done
