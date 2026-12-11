#!/bin/bash
# Pax and GNU header groups read as a stream: groups larger than tar x's
# 1 MiB window (multi-MB records) carrying linkpath, uname, gname, uid,
# gid and mtime; GNU 'K' long link names (symlinks and hard links); a 'g'
# header before an 'x' one in the window; negative fractional mtimes both
# ways with bsdtar; tv listings as bsdtar -tv prints them.
# Extraction is compared with GNU tar's (bsdtar 3.5.3 refuses pax headers
# past 1 MiB) with tests/walk.py --ns. (A pax name starting with gzip's
# magic is checked by tests/units.bend: APFS refuses such names.)
# Usage: tests/pax.sh TAR_BINARY
set -u
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
H=$(cd "$(dirname "$0")" && pwd)
BSD="bsdtar --no-mac-metadata --no-xattrs"
GT=$(command -v gtar || command -v tar)
W=$(mktemp -d)
trap 'chmod -R u+rwx $W 2>/dev/null; rm -rf $W' EXIT
fail=0
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1"; fail=1; }
cd $W
python3 -I - <<'PY'
import tarfile, io
big = 'c' * 3_000_000          # a 3 MB record: the group is past the window
L = '/'.join(['l' * 200] * 3)  # a 602-byte link target
def reg(t, name, data=b'data\n', **kw):
    i = tarfile.TarInfo(name); i.size = len(data); i.mode = 0o644; i.mtime = 1600000000
    for k, v in kw.items(): setattr(i, k, v)
    t.addfile(i, io.BytesIO(data))
def sym(t, name, target, **kw):
    i = tarfile.TarInfo(name); i.type = tarfile.SYMTYPE; i.linkname = target; i.mtime = 1600000000
    for k, v in kw.items(): setattr(i, k, v)
    t.addfile(i)
def dir(t, name):
    i = tarfile.TarInfo(name); i.type = tarfile.DIRTYPE; i.mode = 0o755; i.mtime = 1400000000
    t.addfile(i)
def hard(t, name, target, **kw):
    i = tarfile.TarInfo(name); i.type = tarfile.LNKTYPE; i.linkname = target; i.mtime = 1600000000
    for k, v in kw.items(): setattr(i, k, v)
    t.addfile(i)
# pax: multi-MB groups with long linkpath / uname / gname / ids / mtime
with tarfile.open('big.tar', 'w', format=tarfile.PAX_FORMAT) as t:
    dir(t, 'p')
    reg(t, 'p/' + 'h' * 120, b'target\n')
    i = tarfile.TarInfo('p/sym'); i.type = tarfile.SYMTYPE; i.linkname = L; i.mtime = 1600000000
    i.pax_headers = {'comment': big, 'uname': 'u' * 40, 'gname': 'g' * 40, 'uid': '300000', 'gid': '300001', 'mtime': '1234567890.25'}
    t.addfile(i)
    i = tarfile.TarInfo('p/hard'); i.type = tarfile.LNKTYPE; i.linkname = 'p/' + 'h' * 120; i.mtime = 1600000000
    i.pax_headers = {'comment': big, 'linkpath': 'p/' + 'h' * 120}
    t.addfile(i)
    i = tarfile.TarInfo('p/file'); i.size = 7; i.mode = 0o640
    i.pax_headers = {'comment': big, 'mtime': '1111111111.5', 'uname': 'someone', 'path': 'p/file-' + 'n' * 150}
    t.addfile(i, io.BytesIO(b'after!\n'))
    reg(t, 'p/last', b'last\n')
# GNU: long names and long link names ('L', 'K'), symlink and hard link
with tarfile.open('gnu.tar', 'w', format=tarfile.GNU_FORMAT) as t:
    dir(t, 'q')
    reg(t, 'q/' + 'f' * 150, b'x\n')
    sym(t, 'q/s', L)
    hard(t, 'q/h', 'q/' + 'f' * 150)
    sym(t, 'q/' + 'S' * 130, '../' + 'k' * 120)
# a global header, then a member with a small x header, in the window
with tarfile.open('glob.tar', 'w', format=tarfile.PAX_FORMAT, pax_headers={'comment': 'global'}) as t:
    dir(t, 'g')
    i = tarfile.TarInfo('g/sym'); i.type = tarfile.SYMTYPE; i.linkname = 'z' * 150; i.mtime = 1500000000
    i.pax_headers = {'mtime': '1500000000.75'}
    t.addfile(i)
    reg(t, 'g/f', b'g\n')
# tv: modes with special bits, devices, numeric owners (no names), long
# names, wide sizes, old, future and negative dates
import time
now = int(time.time())
with tarfile.open('tv.tar', 'w', format=tarfile.PAX_FORMAT) as t:
    dir(t, 'v')
    for k, (mode, mt) in enumerate([(0o4755, now - 100), (0o2750, now - 86400 * 200), (0o1777, now + 86400 * 400), (0o6644, -1), (0o7000, 0), (0o644, 2**33)]):
        reg(t, 'v/m%d' % k, b'z' * (k * 1000), mode=mode, mtime=mt, uname='user%d' % k if k % 2 else '', gname='grp' if k % 3 else '', uid=k * 1000, gid=k * 77)
    i = tarfile.TarInfo('v/chr'); i.type = tarfile.CHRTYPE; i.devmajor = 13; i.devminor = 4242; i.mtime = now; t.addfile(i)
    i = tarfile.TarInfo('v/blk'); i.type = tarfile.BLKTYPE; i.devmajor = 1; i.devminor = 2; i.mtime = now; i.uname = 'a-rather-long-user-name'; t.addfile(i)
    i = tarfile.TarInfo('v/fifo'); i.type = tarfile.FIFOTYPE; i.mtime = now; i.gname = 'a-long-group-name-here'; t.addfile(i)
    reg(t, 'v/big', b'', mtime=now)
    sym(t, 'v/s', 'target with spaces')
    hard(t, 'v/h', 'v/m1')
PY
for a in gnu glob tv; do
  $T -tvf $a.tar > tv1.$a 2>&1; bsdtar -tvf $a.tar > tv2.$a 2>&1
  $T -tvf - < $a.tar > tv3.$a 2>&1; gzip -c $a.tar | $T -tvzf - > tv4.$a 2>&1
  if cmp -s tv1.$a tv2.$a && cmp -s tv1.$a tv3.$a && cmp -s tv1.$a tv4.$a; then ok "$a tv (as bsdtar -tv; file, stdin, gzip)"; else bad "$a tv"; diff tv1.$a tv2.$a | head -6; fi
done
# a multi-MB group's values in tv (bsdtar refuses such headers)
$T -tvf big.tar > tv.big 2>&1
if grep -Eq '^lrw-r--r--  0 u{40} g{40} 0 Feb 14  2009 p/sym -> l{200}/l{200}/l{200}$' tv.big \
  && grep -Eq '^-rw-r-----  0 someone +0 +7 Mar 18  2005 p/file-n{150}$' tv.big && grep -Eq '^h.* p/hard link to p/h{120}$' tv.big; then ok "big tv"; else bad "big tv"; cut -c1-120 tv.big; fi
for a in big gnu glob; do
  rm -rf o b; mkdir o b
  (cd o && $T -xf ../$a.tar) 2> err.$a || { bad "$a: tar x failed: $(head -3 err.$a)"; continue; }
  (cd b && $GT -xf ../$a.tar)
  if diff <(python3 -I $H/walk.py b --ns) <(python3 -I $H/walk.py o --ns) > d.$a; then ok "$a x (vs gtar)"; else bad "$a x"; head -10 d.$a; fi
  # the same through the standard input and gzip'd
  rm -rf o2; mkdir o2; gzip -c $a.tar > $a.tgz
  (cd o2 && $T -xzf - < ../$a.tgz) 2> /dev/null
  if diff <(python3 -I $H/walk.py b --ns) <(python3 -I $H/walk.py o2 --ns) > /dev/null; then ok "$a xz stdin"; else bad "$a xz stdin"; fi
done
# negative fractional mtimes: -1.5 s and -0.25 s, both ways
rm -rf n; mkdir n
python3 -I -c "
import os
open('n/a', 'w').write('a'); open('n/b', 'w').write('b')
os.utime('n/a', ns=(0, -1500000000)); os.utime('n/b', ns=(0, -250000000))"
$T -cf n1.tar n/a n/b; $BSD -cf n2.tar n/a n/b
if cmp -s n1.tar n2.tar; then ok "negative mtime: bytes as bsdtar"; else bad "negative mtime: bytes"; cmp n1.tar n2.tar | head -1; fi
want=$(python3 -I $H/walk.py n --ns)
rm -rf o; mkdir o; (cd o && $T -xf ../n2.tar)
if [ "$(python3 -I $H/walk.py o/n --ns)" = "$want" ]; then ok "negative mtime: bsdtar->ours"; else bad "negative mtime: bsdtar->ours"; python3 -I $H/walk.py o/n --ns; fi
rm -rf o; mkdir o; (cd o && bsdtar -xf ../n1.tar)
if [ "$(python3 -I $H/walk.py o/n --ns)" = "$want" ]; then ok "negative mtime: ours->bsdtar"; else bad "negative mtime: ours->bsdtar"; python3 -I $H/walk.py o/n --ns; fi
# global 'g' records apply to every later member (GNU tar's reading):
# mtime and uid/gid/uname/gname from a 'g' header; a member's own 'x'
# record wins; a second 'g' header replaces the first's values
python3 -I - <<'PY'
import tarfile, io
def reg(t, name, data=b'g\n', **kw):
    i = tarfile.TarInfo(name); i.size = len(data); i.mode = 0o644; i.mtime = 1000
    for k, v in kw.items(): setattr(i, k, v)
    t.addfile(i, io.BytesIO(data))
t = tarfile.open('glob.tar', 'w', format=tarfile.PAX_FORMAT, pax_headers={'mtime': '1234567890.5', 'uname': 'gu', 'gname': 'gg', 'uid': '4242', 'gid': '4343'})
reg(t, 'g/a'); reg(t, 'g/b', pax_headers={'mtime': '1300000000'})
t.close()
# a second global header between members: append it by hand
g2 = tarfile.TarInfo('g2'); g2.type = tarfile.XGLTYPE; g2.pax_headers = {'mtime': '1400000000'}
raw = open('glob.tar', 'rb').read().rstrip(b'\0')
raw += g2._create_pax_generic_header({'mtime': '1400000000'}, tarfile.XGLTYPE, 'utf-8')
i = tarfile.TarInfo('g/c'); i.size = 2; i.mode = 0o644; i.mtime = 1000
raw += i.tobuf(tarfile.USTAR_FORMAT) + b'g\n'.ljust(512, b'\0') + b'\0' * 1024
open('glob.tar', 'wb').write(raw)
PY
rm -rf o1 o2; mkdir o1 o2; (cd o1 && $T -xf ../glob.tar) && (cd o2 && $GT -xf ../glob.tar)
if [ "$(python3 -I $H/walk.py o1/g --ns)" = "$(python3 -I $H/walk.py o2/g --ns)" ]; then ok "global 'g' mtime as gtar (x wins, a later g replaces)"; else bad "global 'g' records"; python3 -I $H/walk.py o1/g --ns; python3 -I $H/walk.py o2/g --ns; fi
if [ "$($T -tvf glob.tar | awk '{print $3, $4}' | sort -u)" = "gu gg" ]; then ok "global 'g' uname/gname in tv"; else bad "global 'g' tv"; $T -tvf glob.tar; fi
exit $fail
