#!/bin/bash
# hdrcharset=BINARY: bsdtar 3.5.3 writes it as the first pax record when a
# path, link, uname or gname is not valid UTF-8. APFS refuses such names,
# so the entries are made by python's tarfile (GNU format, raw bytes),
# re-archived by `bsdtar -cf OUT @IN`, and OUT's head compared with
# Hd.head's for the same entry (tests/heads.bend, built here). Case 1 (a
# name starting with gzip's magic) differs from bsdtar's on purpose in the
# pax header's name (see hdr.bend's x_split): there only the records and
# the member's header are compared.
# Usage: tests/hdrcharset.sh
set -u
H=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d)
trap 'rm -rf $W' EXIT
cd $W
bend $H/heads.bend -o heads > build.log 2>&1 || { echo "FAIL build"; tail -5 build.log; exit 1; }
./heads > ours.txt
python3 -I - <<'PY'
import tarfile, io, subprocess
C = [('\x1f\x8bz/f', 0, '', 'u', 'g', 2), ('caf\xe9', 0, '', 'u', 'g', 2), ('sym', 1, 'tar\xe9', 'u', 'g', 0),
     ('okname', 0, '', 'us\xe9r', 'g', 2), ('okname', 0, '', 'u', 'gr\xe9', 2), ('caf\xc3\xa9', 0, '', 'u', 'g', 2),
     ('caf\xe9', 1, 'tar\xc3\xa9', 'us\xc3\xa9r', 'g', 0)] + \
    [(n, 0, '', 'u', 'g', 0) for n in ['a\xed\xa0\x80', 'a\xc0\x80', 'a\xf4\x90\x80\x80', 'a\xf4\x8f\xbf\xbf', 'a\xe2\x82', 'a\xc2\x80', 'a\xe0\x80\x80', 'a\xf5\x80\x80\x80', 'a\x80']]
ours = open('ours.txt').read().split()
fail = 0
for k, (n, sym, l, un, gn, z) in enumerate(C):
    with tarfile.open('in.tar', 'w', format=tarfile.GNU_FORMAT, encoding='latin-1') as t:
        i = tarfile.TarInfo(n); i.mtime = 1600000000; i.mode = 0o644; i.uid = 501; i.gid = 20; i.uname = un; i.gname = gn
        if sym: i.type = tarfile.SYMTYPE; i.linkname = l; t.addfile(i)
        else: i.size = z; t.addfile(i, io.BytesIO(b'hi'[:z]))
    subprocess.run(['bsdtar', '--no-mac-metadata', '--no-xattrs', '-cf', 'out.tar', '@in.tar'], stderr=subprocess.DEVNULL)
    b = open('out.tar', 'rb').read()
    head = b[:len(b) - 1024 - (512 if z else 0)]
    o = bytes.fromhex(ours[k])
    same = (o[512:] == head[512:] and o[:2] == b'./') if k == 0 else o == head
    bin_ = b'hdrcharset=BINARY' in head[512:1024]
    print('%s case %d %r%s' % ('ok  ' if same else 'FAIL', k + 1, n.encode('latin-1'), ' (hdrcharset)' if bin_ else ''))
    fail |= not same
raise SystemExit(fail)
PY
