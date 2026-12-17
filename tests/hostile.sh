#!/bin/bash
# Hostile archives for tar x: nothing may be written or linked outside the
# extraction directory, and skipped members make the exit status 2.
# Cases: a symlink then a file (and a hard link) through it; a planted
# symlink parent; an existing symlink at a member's name; '../' and
# absolute names; hard links to ../x and /etc/x; a 65000-byte path more
# than 64 levels deep; a FIFO; a device as non-root; pax path and linkpath
# values with a NUL byte. Then, against bsdtar: a directory member over
# an existing file, symlink or directory; the end pass's directory
# metadata where a later member replaced the directory; a hard link to its
# own name.
# Usage: tests/hostile.sh TAR_BINARY
set -u
T=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
W=$(mktemp -d)
trap 'rm -rf $W' EXIT
mkdir -p $W/outside; echo secret > $W/outside/secret
fail=0
ok() { echo "ok   $1"; }
bad() { echo "FAIL $1"; fail=1; }
untouched() { [ "$(cat $W/outside/secret)" = secret ] && [ "$(ls $W/outside)" = secret ]; }
mk() { # name python-body: builds $W/$1.tar with tarfile (t: the TarFile)
  python3 -I - "$W/$1.tar" "$W/outside" <<PY
import tarfile, io, sys
out, outside = sys.argv[1], sys.argv[2]
t = tarfile.open(out, 'w', format=tarfile.PAX_FORMAT)
def reg(name, data=b'pwned\n'):
    i = tarfile.TarInfo(name); i.size = len(data); i.mode = 0o644; t.addfile(i, io.BytesIO(data))
def sym(name, target):
    i = tarfile.TarInfo(name); i.type = tarfile.SYMTYPE; i.linkname = target; t.addfile(i)
def hard(name, target):
    i = tarfile.TarInfo(name); i.type = tarfile.LNKTYPE; i.linkname = target; t.addfile(i)
def dev(name, kind):
    i = tarfile.TarInfo(name); i.type = kind; i.devmajor = 1; i.devminor = 3; t.addfile(i)
$2
t.close()
PY
}
run() { # case: extract $W/$1.tar in a fresh $W/x.$1 (after setup $2)
  rm -rf $W/x.$1; mkdir $W/x.$1; (cd $W/x.$1 && eval "${2:-:}" && $T -xf $W/$1.tar 2> $W/err.$1); echo $?
}

mk symfile "sym('a', outside); reg('a/secret'); reg('a/new')"
rc=$(run symfile)
untouched && [ -L $W/x.symfile/a ] && [ $rc = 2 ] && ok "symlink then a file through it (rc $rc)" || bad "symlink then file (rc $rc)"

mk symhard "sym('a', outside); reg('f'); hard('a/h', 'f'); hard('g', 'a/secret')"
rc=$(run symhard)
untouched && [ ! -e $W/x.symhard/g ] && [ $rc = 2 ] && ok "hard links through a symlink (rc $rc)" || bad "hard links through a symlink (rc $rc)"

mk planted "reg('p/x'); reg('p/secret')"
rc=$(run planted "ln -s $W/outside p")
untouched && [ $rc = 2 ] && ok "planted symlink parent (rc $rc)" || bad "planted symlink parent (rc $rc)"

mk atname "reg('s')"
rc=$(run atname "ln -s $W/outside/secret s")
untouched && [ -f $W/x.atname/s ] && [ ! -L $W/x.atname/s ] && [ "$(cat $W/x.atname/s)" = pwned ] && [ $rc = 0 ] && ok "symlink at the member's name replaced (rc $rc)" || bad "symlink at name (rc $rc)"

mk dotdot "reg('../outside/secret'); reg('a/../../outside/new'); reg('/abs/x'); reg('ok')"
rc=$(run dotdot)
untouched && [ -f $W/x.dotdot/abs/x ] && [ -f $W/x.dotdot/ok ] && [ $rc = 2 ] && ok "'..' names skipped, '/' stripped (rc $rc)" || bad "dotdot/absolute (rc $rc)"

mk hardout "hard('h1', '../outside/secret'); hard('h2', '/etc/passwd'); hard('h3', outside + '/secret'); reg('ok')"
rc=$(run hardout)
untouched && [ ! -e $W/x.hardout/h1 ] && [ ! -e $W/x.hardout/h2 ] && [ ! -e $W/x.hardout/h3 ] && [ $rc = 2 ] && ok "hard links to ../x and /etc/x refused (rc $rc)" || bad "hard links out (rc $rc)"

mk deep "reg('/'.join(['d%03d' % i + 'x'*196 for i in range(325)]) + '/leaf', b'deep\n')"
rc=$(run deep)
leaf=$(python3 -I -c "
import os, sys
fd = os.open(sys.argv[1], os.O_RDONLY)
for i in range(325): fd = os.open('d%03d' % i + 'x'*196, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
print(os.read(os.open('leaf', os.O_RDONLY, dir_fd=fd), 100).decode().strip())
" $W/x.deep 2>/dev/null)
[ "$leaf" = deep ] && [ $rc = 0 ] && ok "65000-byte path, 325 levels (rc $rc)" || bad "deep path (rc $rc)"

mk fifo "i = tarfile.TarInfo('p'); i.type = tarfile.FIFOTYPE; i.mode = 0o600; t.addfile(i)"
rc=$(run fifo)
[ -p $W/x.fifo/p ] && [ $rc = 0 ] && ok "FIFO (rc $rc)" || bad "FIFO (rc $rc)"

# NUL bytes in pax values (C *at() calls end a name at NUL: "..\0x" would act as "..")
mk nulname "i = tarfile.TarInfo('n1'); i.size = 6; i.pax_headers = {'path': '..\\x00x/secret'}; t.addfile(i, io.BytesIO(b'pwned\\n'))
i = tarfile.TarInfo('n2'); i.size = 6; i.pax_headers = {'path': 'a/\\x00/../../outside/new'}; t.addfile(i, io.BytesIO(b'pwned\\n'))
reg('ok')"
rc=$(run nulname)
untouched && [ -f $W/x.nulname/ok ] && [ "$(ls $W/x.nulname)" = ok ] && [ $rc = 2 ] && ok "pax path with a NUL byte skipped (rc $rc)" || bad "pax path with NUL (rc $rc)"

mk nullink "reg('f')
i = tarfile.TarInfo('h'); i.type = tarfile.LNKTYPE; i.pax_headers = {'linkpath': 'f\\x00/../../outside/secret'}; t.addfile(i)
i = tarfile.TarInfo('s'); i.type = tarfile.SYMTYPE; i.pax_headers = {'linkpath': 'x\\x00y'}; t.addfile(i)
reg('ok')"
rc=$(run nullink)
untouched && [ ! -e $W/x.nullink/h ] && [ ! -L $W/x.nullink/s ] && [ -f $W/x.nullink/ok ] && [ $rc = 2 ] && ok "linkpath with a NUL byte skipped (hard link, symlink) (rc $rc)" || bad "linkpath with NUL (rc $rc)"

mk devs "dev('c', tarfile.CHRTYPE); dev('b', tarfile.BLKTYPE); dev('d/c', tarfile.CHRTYPE); dev('p', tarfile.FIFOTYPE); reg('ok')"
# a file already at a device's name: as non-root the member is skipped
# before anything is asked for it (no unlink, no mknod, no parent made)
rc=$(run devs "echo keep > c")
if [ $(id -u) != 0 ]; then
  [ "$(cat $W/x.devs/c)" = keep ] && [ ! -e $W/x.devs/b ] && [ ! -e $W/x.devs/d ] && [ -p $W/x.devs/p ] && [ -f $W/x.devs/ok ] && [ $rc = 2 ] \
    && [ $(grep -c 'Cannot mknod: Operation not permitted' $W/err.devs) = 3 ] \
    && ok "devices as non-root skipped, nothing touched, FIFO made (rc $rc)" || bad "devices (rc $rc)"
else
  [ -c $W/x.devs/c ] && [ -b $W/x.devs/b ] && ok "devices as root" || bad "devices as root"
fi

# Against bsdtar (3.5.3 here): the same tree after the same archive
# (type, permission bits but a symlink's, mtime, data, link targets) and
# both exit statuses zero or both not (bsdtar exits 1 where we exit 2)
snap() {
  (cd $1 && find . -mindepth 1 | LC_ALL=C sort | while IFS= read -r p; do
    if [ -L "$p" ]; then echo "$p L $(stat -f '%m' "$p") -> $(readlink "$p")"
    elif [ -f "$p" ]; then echo "$p $(stat -f '%HT %Lp %m' "$p") $(cksum < "$p")"
    else echo "$p $(stat -f '%HT %Lp %m' "$p")"; fi
  done)
}
vsb() { # case setup what
  rm -rf $W/v.o.$1 $W/v.b.$1; mkdir $W/v.o.$1 $W/v.b.$1
  (cd $W/v.o.$1 && eval "${2:-:}" && $T -xf $W/$1.tar 2> $W/err.$1); r1=$?
  (cd $W/v.b.$1 && eval "${2:-:}" && bsdtar -xf $W/$1.tar 2> $W/berr.$1); r2=$?
  if [ "$(snap $W/v.o.$1)" = "$(snap $W/v.b.$1)" ] && [ $((r1 == 0)) = $((r2 == 0)) ]; then ok "$3, as bsdtar (rc $r1, bsdtar $r2)"
  else bad "$3: differs from bsdtar (rc $r1, bsdtar $r2)"; diff <(snap $W/v.o.$1) <(snap $W/v.b.$1); fi
}
if command -v bsdtar > /dev/null; then
  # a directory member over an existing non-directory: the non-directory
  # goes, the directory is made (an existing directory is kept)
  mk dirover "i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
reg('d/f')"
  vsb dirover "echo x > d" "directory member over an existing file"
  vsb dirover "mkdir t && ln -s t d" "directory member over a symlink to a directory"
  vsb dirover "ln -s nowhere d" "directory member over a dangling symlink"
  mk dirkeep "i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)"
  vsb dirkeep "mkdir d && chmod 700 d && touch -t 200001010000 d/k" "directory member over an existing directory (kept)"
  mk filedir "reg('d'); i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)"
  vsb filedir "" "a file member, then a directory member of its name"
  # the end pass sets a directory's metadata only if its name still holds
  # the directory made: a file, a symlink or another directory made there
  # later keeps its own
  mk dirgone "i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
i = tarfile.TarInfo('d'); i.size = 3; i.mode = 0o640; i.mtime = 1000000000; t.addfile(i, io.BytesIO(b'hi\n'))
i = tarfile.TarInfo('e'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
i = tarfile.TarInfo('e'); i.type = tarfile.SYMTYPE; i.linkname = 'tgt'; i.mtime = 1000000000; t.addfile(i)
i = tarfile.TarInfo('g'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
reg('g')
i = tarfile.TarInfo('g'); i.type = tarfile.DIRTYPE; i.mode = 0o750; i.mtime = 1222222222; t.addfile(i)"
  vsb dirgone "mkdir tgt && chmod 755 tgt && touch -t 200001010000 tgt" "a directory replaced later by a file, a symlink, a new directory"
  # the same, a new directory in place of the old one under a kept parent
  mk dirgone2 "i = tarfile.TarInfo('p/d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
i = tarfile.TarInfo('p/d'); i.size = 0; t.addfile(i, io.BytesIO(b''))
i = tarfile.TarInfo('p/d'); i.type = tarfile.DIRTYPE; i.mode = 0o750; i.mtime = 1222222222; t.addfile(i)
i = tarfile.TarInfo('p'); i.type = tarfile.DIRTYPE; i.mode = 0o755; i.mtime = 1333333333; t.addfile(i)"
  vsb dirgone2 "" "a directory replaced by a new one, below a parent"
  # a directory member twice (the second over the first: kept)
  mk dirtwice "i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o700; i.mtime = 1111111111; t.addfile(i)
i = tarfile.TarInfo('d'); i.type = tarfile.DIRTYPE; i.mode = 0o750; i.mtime = 1222222222; t.addfile(i)"
  vsb dirtwice "" "a directory member twice"
  # a hard link to its own name: skipped (a message), the file kept
  mk selflink "reg('f', b'data\\n'); hard('f', 'f'); reg('g', b'g\\n'); hard('./g', 'g')"
  vsb selflink "" "a hard link to its own name"
  grep -q 'f: Skipping hardlink pointing to itself' $W/err.selflink && ok "a hard link to its own name: message" || bad "self hard link message"
fi
# bsdtar compares the names as written, so it unlinks the file for these
# and then fails (file lost); we compare cleaned names and keep it
mk selflink2 "reg('f', b'data\\n'); hard('f', './f'); reg('d/g', b'g\\n'); hard('d/g', 'd//g')"
rc=$(run selflink2)
[ "$(cat $W/x.selflink2/f)" = data ] && [ "$(cat $W/x.selflink2/d/g)" = g ] && [ $rc = 2 ] && ok "a hard link to its own name spelled otherwise: file kept (rc $rc)" || bad "self hard link spelled otherwise (rc $rc)"
# The archive a member of itself: a member named like the archive file
# replaces it mid-run, with 6 MiB of members after it (several 1 MiB
# windows, and gzip input fills, still to read). tar x reads the archive
# through the descriptor it opened, so the rest comes from the archive as
# it was: every member made, exit 0, at 1, 4 and 10 threads, plain and
# gzip'd. (bsdtar refuses that member, exit 1, and makes the rest.)
python3 -I - "$W/own" <<'PY'
import os, sys
d = sys.argv[1]; os.makedirs(d)
open(os.path.join(d, 'a'), 'wb').write(b'first\n')
open(os.path.join(d, 'own.tar'), 'wb').write(b'the member named own.tar\n')
open(os.path.join(d, 'own.tgz'), 'wb').write(b'the member named own.tgz\n')
for n in ('z1', 'z2'):
    open(os.path.join(d, n), 'wb').write(os.urandom(3 << 20))
PY
(cd $W/own && python3 -I -c "
import tarfile
for out, mode, own in (('../own.tar', 'w', 'own.tar'), ('../own.tgz', 'w:gz', 'own.tgz')):
    t = tarfile.open(out, mode, format=tarfile.USTAR_FORMAT)
    for n in ('a', own, 'z1', 'z2'): t.add(n)
    t.close()")
for kind in tar tgz; do
  for th in 1 4 10; do
    rm -rf $W/x.own; mkdir $W/x.own; cp $W/own.$kind $W/x.own/
    rc=$(cd $W/x.own && BENDRTS="--threads $th" $T -xf own.$kind 2> $W/err.own$kind$th; echo $?)
    same=1
    for n in a own.$kind z1 z2; do cmp -s $W/own/$n $W/x.own/$n || same=0; done
    [ $rc = 0 ] && [ $same = 1 ] && ok "the archive ($kind) a member of itself, $th threads: all made (rc $rc)" || bad "archive ($kind) a member of itself, $th threads (rc $rc, same $same)"
  done
done
# tar t too reads the archive it opened (a listing never writes; the same
# descriptor path)
[ "$(cd $W && $T -tf own.tar | tr '\n' ' ')" = "a own.tar z1 z2 " ] && ok "tar t of the self-member archive" || bad "tar t of the self-member archive"
command -v bsdtar > /dev/null || echo "SKIP bsdtar comparisons (no bsdtar)"
untouched || bad "outside changed"
for f in $W/err.*; do echo "--- ${f##*/}"; head -3 $f; done
exit $fail
