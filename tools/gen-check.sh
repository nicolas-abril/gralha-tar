#!/usr/bin/env bash
# tools/gen-check.sh: rerun every proof generator into a scratch copy of the
# tree and diff each output against the committed file. Prints one line per
# difference and a total; exit status 1 if any output differs or a generator
# fails.
#
#   GEN_CHECK_DIR=<scratch dir> [LIBS=<bend2-libs tree>] tools/gen-check.sh
#
# The copy is the working tree's tracked and untracked (not ignored) files.
# LIBS (default ../bend2-libs next to this repo) is linked beside the copy
# as bend2-libs: gen_xgv.py reads gzip-frame/proof/gq1.bend and gen_gv1.py
# there (check against the libs tree the tool imports, e.g. an export of
# bend2-libs origin/main).
#
# Kinds of entries below:
#   proof/gen_X.py not named anywhere below: `python3 proof/gen_X.py >
#     proof/X.bend` from the repo root (the common case; a new generator of
#     this shape needs no entry).
#   SO dir out cmd..: run cmd in dir (root or proof), its stdout is out.
#   WR dir "outs" cmd..: run cmd in dir, it writes the files outs itself.
#   HELPERS: imported by generators, or templates; not run.
#
# Removed generators (xwk 8), each a one-shot migration whose output has
# been edited directly since (the output is now the source):
#   proof/gen_xg5.py: xg5.bend is gone (xg6, kb-generic, replaced it).
#   proof/gen_tm.py: printed tm_run.bend.in's R/STOPS for pasting next to a
#     step lemma (tm1-era files); gen_tm3.py reads the template itself.
#   proof/gen-x6/mk_gen_lf8.py, mk_gen_lf9.py (and gen-x6/gen_lf8.py, a
#     stale copy of their first output): turned gen_xf10.py / gen_ls9.py into
#     proof/gen_lf8.py / gen_lf9.py once; those generators have been edited
#     directly since (xwk 1-7) and are the sources now (both reproduce).
#   proof/gen-x6/mk_lf7.py: lf7.bend is gone (xwk 1 step 2, wk2/wk4).
#   proof/gen-x6/mk_lfg.py: printed LFG/LFUELG, pasted into the
#     hand-written lf24b.bend.
#   proof/gen-x6/szfix.sh: a one-time sed over lf13/lf14/lf15/lf24b; the
#     spelling is folded into mk_lf14.py and gen_lf19.py, lf13/lf24b are
#     hand-written.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
LIBS=${LIBS:-$ROOT/../bend2-libs}
S=${GEN_CHECK_DIR:?set GEN_CHECK_DIR to a scratch directory}
export PYTHONDONTWRITEBYTECODE=1
rm -rf "$S/tar" "$S/out" "$S/bend2-libs"
mkdir -p "$S/tar" "$S/out"
ln -s "$(cd "$LIBS" && pwd)" "$S/bend2-libs"
(cd "$ROOT" && git ls-files -co --exclude-standard -z | xargs -0 tar -cf -) | tar -xf - -C "$S/tar"
T=$S/tar

HELPERS="gen_r29lib.py gen_r29v.py gen_r31.py gen_xg41b.py crwit.py
gen-x6/addparam.py gen-x6/kbfix.py gen-x6/kbscan.py gen-x6/oqy.py"

ENTRIES=$(cat <<'EOF'
WR root proof/bh.bend|python3 proof/gen_bh.py
WR root proof/cg3.bend|python3 proof/gen_cg3.py
WR root proof/cg3f.bend|python3 proof/gen_cg3f.py
WR root proof/cg4.bend|python3 proof/gen_cg4.py
WR root proof/cl16.bend|python3 proof/gen_cl16.py
WR root proof/cl17.bend|python3 proof/gen_cl17.py
WR root proof/cl21.bend|python3 proof/gen_cl21.py
WR root proof/cl5.bend proof/cl5t.bend|python3 proof/gen_cl5.py
WR root proof/cl7.bend proof/cl7t.bend|python3 proof/gen_cl7.py
WR root proof/cl8.bend|python3 proof/gen_cl8.py
WR root proof/cr1.bend|python3 proof/gen_cr1.py
WR root proof/cr2.bend|python3 proof/gen_cr2.py
WR root proof/cl4a.bend proof/cl4l0.bend proof/cl4l1.bend proof/cl4l2.bend proof/cl4l3.bend proof/cl4l4.bend proof/cl4l5.bend proof/cl4s.bend|python3 proof/gen_cl4.py proof
WR root proof/su1.bend|python3 proof/gen_su1.py proof/su1.bend
WR root proof/su2.bend|python3 proof/gen_su2.py proof/su2_head.bend.in proof/su2.bend
WR root proof/su3.bend|python3 proof/gen_su3.py proof/su3_head.bend.in proof/su3.bend
WR root proof/su4.bend|python3 proof/gen_su4.py proof/su4_head.bend.in proof/su4.bend
WR root proof/su5.bend|python3 proof/gen_su5.py proof/su5_head.bend.in proof/su5.bend
WR root proof/sx5.bend|python3 proof/gen_sx5.py proof/sx5_head.bend.in proof/sx5_tail.bend.in proof/sx5.bend
WR root proof/sx16.bend|python3 proof/gen_sx16.py proof/sx16_head.bend.in proof/sx16.bend
WR proof proof/cl10h.bend|python3 gen_cl10.py
WR proof proof/xgv.bend|python3 gen_xgv.py xgv.bend
SO root proof/sx7.bend|python3 proof/gen_sx7.py core.bend
SO root proof/sx13.bend|python3 proof/gen_sx13.py core.bend
SO root proof/sx22.bend|python3 proof/gen_sx22.py core.bend
SO root proof/cg8i4.bend|python3 proof/gen_cg8i4.py
SO root proof/cg8i5.bend|python3 proof/gen_cg8i4.py cg8i5
SO root proof/gzr4.bend|python3 proof/gen_gzr4.py
SO root proof/gzr4f.bend|python3 proof/gen_gzr4.py f
SO root proof/gzr6.bend|python3 proof/gen_gzr6.py
SO root proof/gzr6f.bend|python3 proof/gen_gzr6.py f
SO root proof/gzr7.bend|python3 proof/gen_gzr7.py
SO root proof/gzr7f.bend|python3 proof/gen_gzr7.py f
SO root proof/gzr8.bend|python3 proof/gen_gzr8.py
SO root proof/gzr8f.bend|python3 proof/gen_gzr8.py f
SO root proof/pz1.bend|python3 proof/gen_pz1.py
SO root proof/pz0a.bend|python3 proof/gen_pz1.py 0a
SO root proof/rl103.bend|python3 proof/gen_rl103.py
SO root proof/rl104.bend|python3 proof/gen_rl103.py 104
SO root proof/rl107.bend|python3 proof/gen_rl107.py
SO root proof/rl108.bend|python3 proof/gen_rl107.py 108
SO root proof/rl112.bend|python3 proof/gen_rl112.py
SO root proof/rl113.bend|python3 proof/gen_rl112.py 113
SO root proof/rl117.bend|python3 proof/gen_rl117.py
SO root proof/rl118.bend|python3 proof/gen_rl117.py 118
SO root proof/rl23.bend|python3 proof/gen_rl23.py 23
SO root proof/rl24.bend|python3 proof/gen_rl23.py 24
SO root proof/rl85.bend|python3 proof/gen_rl85.py 85
SO root proof/rl86.bend|python3 proof/gen_rl85.py 86
SO root proof/rl126.bend|python3 proof/gen_rl126.py 126
SO root proof/rl127.bend|python3 proof/gen_rl126.py 127
SO root proof/rl128.bend|python3 proof/gen_rl126.py 128
SO root proof/rl129.bend|python3 proof/gen_rl126.py 129
SO root proof/rl130.bend|python3 proof/gen_rl126.py 130
SO root proof/rl131.bend|python3 proof/gen_rl131.py 131
SO root proof/rl132.bend|python3 proof/gen_rl131.py 132
SO root proof/rl133.bend|python3 proof/gen_rl131.py 133
SO root proof/rl134.bend|python3 proof/gen_rl131.py 134
SO root proof/rl135.bend|python3 proof/gen_rl131.py 135
SO root proof/rl139.bend|python3 proof/gen_rl131.py 139
SO root proof/rl137.bend|python3 proof/gen_rl137.py 137
SO root proof/rl138.bend|python3 proof/gen_rl137.py 138
SO root proof/rl146.bend|python3 proof/gen_rl146.py 146
SO root proof/rl147.bend|python3 proof/gen_rl146.py 147
SO root proof/rl148.bend|python3 proof/gen_rl146.py 148
SO root proof/rl149.bend|python3 proof/gen_rl146.py 149
SO root proof/rl154.bend|python3 proof/gen_rl146.py 154
SO root proof/ls24.bend|python3 proof/gen_ls24.py
SO root proof/ls24d.bend|python3 proof/gen_ls24.py d
SO root proof/ls24b.bend|python3 proof/gen_ls24.py b
SO proof proof/cg8k4.bend|python3 gen_cg8k.py 4
SO proof proof/cg8k5.bend|python3 gen_cg8k.py 5
SO proof proof/cg8k6.bend|python3 gen_cg8k.py 6
SO proof proof/cg8k7.bend|python3 gen_cg8k.py 7
SO proof proof/cg8k7a.bend|python3 gen_cg8k.py 7a
SO proof proof/cg8k7b.bend|python3 gen_cg8k.py 7b
SO proof proof/cg8k7c.bend|python3 gen_cg8k.py 7c
SO proof proof/keb4.bend|python3 gen_keb.py 4
SO proof proof/keb6.bend|python3 gen_keb.py 6
SO proof proof/keb9.bend|python3 gen_keb.py 9
SO proof proof/keb10.bend|python3 gen_keb.py 10
SO proof proof/keb12.bend|python3 gen_keb.py 12
SO root proof/lf5.bend|python3 proof/gen-x6/mk_lf5.py
SO root proof/lz5.bend|python3 proof/gen-x6/mk_lz5.py
SO root proof/lf11.bend|python3 proof/gen-x6/mk_lf11.py proof/ls11.bend
SO root proof/lf14.bend|python3 proof/gen-x6/mk_lf14.py
SO root proof/gen_lf15.py|python3 proof/gen-x6/mk_gen_lf15.py proof/gen_xf31.py
WR root proof/lz21.bend proof/lz30.bend proof/lz32.bend proof/lz33.bend proof/lz35.bend|python3 proof/gen-x6/mk_lz.py
EOF
)

fails=0; n=0
named=" $(echo $HELPERS) "
while IFS= read -r line; do
  cmd=${line#*|}; set -- $cmd; named="$named ${2#proof/} "
done <<< "$ENTRIES"
for g in "$T"/proof/gen_*.py "$T"/proof/*.py "$T"/proof/gen-x6/*; do
  r=${g#$T/proof/}
  case "$named" in *" $r "*) continue;; esac
  case "$r" in gen_*.py) ;; *) echo "UNLISTED $r (add it to tools/gen-check.sh)"; fails=$((fails+1)); continue;; esac
  case "$ENTRIES" in *"python3 proof/$r"*) continue;; esac
  b=${r#gen_}; b=${b%.py}
  ENTRIES="$ENTRIES
SO root proof/$b.bend|python3 proof/$r"
done

check() {  # out-path (relative to the repo root)
  if [ ! -f "$ROOT/$1" ]; then echo "MISSING $1 (no committed file)"; return 1; fi
  if cmp -s "$2" "$ROOT/$1"; then return 0; fi
  echo "DIFF $1 ($(diff "$2" "$ROOT/$1" | grep -c '^[<>]') lines)"; return 1
}

while IFS= read -r line; do
  [ -z "$line" ] && continue
  head=${line%%|*}; cmd=${line#*|}
  set -- $head; kind=$1; dir=$2; shift 2; outs="$*"
  [ "$dir" = root ] && wd=$T || wd=$T/proof
  n=$((n+1))
  if [ "$kind" = SO ]; then
    o=$S/out/$(echo "$outs" | tr '/' '_')
    if ! (cd "$wd" && $cmd > "$o" 2> "$o.err"); then echo "FAIL $cmd: $(tail -1 "$o.err")"; fails=$((fails+1)); continue; fi
    check "$outs" "$o" || fails=$((fails+1))
  else
    if ! (cd "$wd" && $cmd > "$S/out/last.log" 2>&1); then echo "FAIL $cmd: $(tail -1 "$S/out/last.log")"; fails=$((fails+1)); continue; fi
    for f in $outs; do check "$f" "$T/$f" || fails=$((fails+1)); done
  fi
done <<< "$ENTRIES"
echo "gen-check: $n generator runs, $fails differences"
[ "$fails" = 0 ]
