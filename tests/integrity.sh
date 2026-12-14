#!/bin/sh
# usage: tests/integrity.sh (after make tar); needs bsdtar and python3
fail=0
# integrity tests: corrupted inputs make tar x / tar t exit 1; good ones still extract
T=${1:-"$(dirname "$0")/../tar"}
T=$(cd "$(dirname "$T")" && pwd)/$(basename "$T")
W=$(mktemp -d)
mkdir -p $W/src; cd $W/src
printf 'hello tar\n' > a.txt
head -c 70000 /dev/urandom > b.bin
L=$(printf 'n%.0s' $(seq 1 150)).txt
printf 'long\n' > $L
TAR_ARGS="-cf ../ok.tar a.txt b.bin $L" $T
$T -czf ../ok.tgz a.txt b.bin $L
bsdtar -cf ../bsd.tar a.txt b.bin $L
bsdtar -czf ../bsd.tgz a.txt b.bin $L
bsdtar --format pax -cf ../bsdpax.tar a.txt b.bin $L
cd $W
# flip(file, offset, out): xor the byte at offset with 0x01
flip() { python3 -c "import sys;b=bytearray(open(sys.argv[1],'rb').read());o=int(sys.argv[2]);o=o if o>=0 else len(b)+o;b[o]^=1;open(sys.argv[3],'wb').write(b)" "$1" "$2" "$3"; }
run() { # run name expect args...
  name=$1; want=$2; shift 2
  rm -rf x; mkdir x; cd x
  TAR_ARGS="$*" $T > ../out.txt 2> ../err.txt; rc=$?
  cd ..
  if [ $rc -eq $want ]; then r=ok; else r=FAIL; fail=1; fi
  echo "$r $name: exit $rc $(head -c 80 err.txt | tr '\n' ' ')"
}
cmpx() { cmp x/a.txt src/a.txt && cmp x/b.bin src/b.bin && cmp x/$L src/$L && echo "   files match"; }
run "ours tar xf" 0 -xf ../ok.tar; cmpx
run "ours tgz xzf" 0 -xzf ../ok.tgz; cmpx
run "bsdtar tar xf" 0 -xf ../bsd.tar; cmpx
run "bsdtar tgz xzf" 0 -xzf ../bsd.tgz; cmpx
run "bsdtar pax xf" 0 -xf ../bsdpax.tar; cmpx
run "ours tar tf" 0 -tf ../ok.tar
run "ours tgz tzf" 0 -tzf ../ok.tgz
# damaged gzip: the bytes decoded before the damage are walked (members
# written), then tar reports the damage and exits 1. A bad CRC32/ISIZE
# is only known at the member's end: its data is extracted first (as GNU
# tar does; bsdtar 3.5.3 does not check them and exits 0)
# allx(what): every member written in full
allx() { if cmpx >/dev/null; then echo "   $1: all members written"; else echo "FAIL $1: members not all written"; fail=1; fi; }
# pre(n, a, b): a's first n bytes are b's
pre() { [ "$(head -c $1 "$2" | cksum)" = "$(head -c $1 "$3" | cksum)" ]; }
msg() { if grep -q "$1" err.txt; then :; else echo "FAIL message: want '$1'"; fail=1; fi; }
# a flipped data byte in the middle of the gzip stream: every member
# written (b.bin's data as decoded: not the original), then the CRC error
N=$(wc -c < ok.tgz); flip ok.tgz $((N/2)) bad_data.tgz
run "tgz flipped data byte, xzf" 1 -xzf ../bad_data.tgz; msg "gzip CRC mismatch"
if cmp -s x/a.txt src/a.txt && cmp -s x/$L src/$L && [ "$(wc -c < x/b.bin)" -eq 70000 ]; then echo "   a.txt, the long name and b.bin's 70000 bytes (as decoded) written"; else echo "FAIL flipped data byte: written files"; fail=1; fi
run "tgz flipped data byte, tzf" 1 -tzf ../bad_data.tgz
if [ "$(wc -l < out.txt)" -eq 3 ]; then echo "   3 members listed"; else echo "FAIL flipped data byte, tzf: listed $(wc -l < out.txt)"; fail=1; fi
# flipped CRC byte and ISIZE byte in the trailer, bytes after the gzip
# stream: every member written, then the error
flip ok.tgz -8 bad_crc.tgz; run "tgz flipped CRC byte" 1 -xzf ../bad_crc.tgz; msg "gzip CRC mismatch"; allx "bad CRC"
flip ok.tgz -1 bad_len.tgz; run "tgz flipped ISIZE byte" 1 -xzf ../bad_len.tgz; msg "gzip length mismatch"; allx "bad ISIZE"
cp ok.tgz stray.tgz; printf 'garbage!' >> stray.tgz; run "tgz with stray bytes after it" 1 -xzf ../stray.tgz; msg "bad gzip data"; allx "stray bytes"
# flipped header bytes: the first header's name, a later member's size field, the pax header
flip ok.tar 0 bad_h0.tar; run "tar flipped first header byte" 1 -xf ../bad_h0.tar
flip ok.tar 0 bad_h0.tar; run "tar flipped first header byte, tf" 1 -tf ../bad_h0.tar
flip ok.tar 1030 bad_h1.tar; run "tar flipped byte in the 2nd header (b.bin)" 1 -xf ../bad_h1.tar; ls x | sed 's/^/   wrote: /'
P=$(python3 -c "
import sys;b=open('ok.tar','rb').read()
o=0
while o<len(b):
  if b[o+156:o+157]==b'x': print(o); break
  sz=int(b[o+124:o+136].rstrip(b'\0 ') or b'0',8); o+=512+(sz+511)//512*512
")
flip ok.tar $((P+3)) bad_pax.tar; run "tar flipped pax header byte" 1 -xf ../bad_pax.tar
# cut archives: exit 1; what was read (plain) or decoded (gzip'd) before
# the cut is written (b.bin's data descriptor is closed before tar exits)
head -c $((1536 + 30000)) ok.tar > cut.tar; run "tar cut inside b.bin's data" 1 -xf ../cut.tar
if cmp -s x/a.txt src/a.txt && head -c 30000 src/b.bin | cmp -s - x/b.bin; then echo "   a.txt and b.bin's first 30000 bytes written"; else echo "FAIL cut tar: written bytes"; fail=1; fi
# gzip'd, cut in half (inside b.bin's stored blocks): a.txt and b.bin's
# first 30000 bytes at least. A cut inside a compressed block may leave a
# few bytes (tens) past the real ones: the decoder reads zeros past the
# input's end before it finds it short (deflate/window.bend's avail)
N=$(wc -c < ok.tgz); head -c $((N / 2)) ok.tgz > cut.tgz; run "tgz cut in half" 1 -xzf ../cut.tgz; msg "bad gzip data"
if cmp -s x/a.txt src/a.txt && [ "$(wc -c < x/b.bin)" -ge 30000 ] && pre 30000 x/b.bin src/b.bin; then echo "   a.txt and b.bin's first 30000 bytes written"; else echo "FAIL cut tgz: written bytes"; fail=1; fi
# a multi-window archive (3 x 600 KB, ~1.8 MB decoded) cut at 3/4: the
# members before the cut written in full; the cut one is a prefix
mkdir -p big; head -c 600000 /dev/urandom > big/c1; head -c 600000 /dev/urandom > big/c2; head -c 600000 /dev/urandom > big/c3
(cd big && $T -czf ../big.tgz c1 c2 c3)
N=$(wc -c < big.tgz); head -c $((N * 3 / 4)) big.tgz > bigcut.tgz; run "multi-window tgz cut at 3/4" 1 -xzf ../bigcut.tgz; msg "bad gzip data"
K=$(wc -c < x/c3 2>/dev/null || echo 0)
if cmp -s x/c1 big/c1 && cmp -s x/c2 big/c2 && [ "$K" -ge 100000 ] && pre 100000 x/c3 big/c3; then echo "   c1, c2 and c3's first $K bytes (>= 100000) written"; else echo "FAIL multi-window cut tgz: written bytes"; fail=1; fi
rm -rf $W
exit $fail
