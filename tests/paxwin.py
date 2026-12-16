"""Large pax headers placed late in tar's 1 MiB window, each with a time limit.

Usage: python3 tests/paxwin.py TAR_BINARY [LIMIT_SECONDS]

Valid: headers of one to many records (33 KiB to 1 MiB) at about 33 KiB and
other offsets, so that the window holds them whole, or their start only.
Damaged: sizes whose end wraps in 32 bits, input cut in or after the header,
malformed records of up to 1 MB that the window holds whole. Every listing
must be the expected one, and come within the limit (default 5 s): records
read past the window's end, or parsed in quadratic time, take 20 s or more.
"""
import gzip
import os
import subprocess
import sys
import tarfile
import tempfile
import time

tool = os.path.abspath(sys.argv[1])
limit = float(sys.argv[2]) if len(sys.argv) > 2 else 5.0
fail = 0


def header(name, size, kind=b"0"):
    i = tarfile.TarInfo(name)
    i.type = kind
    i.size = size
    i.mode = 0o644
    return i.tobuf(tarfile.GNU_FORMAT)      # base-256 sizes from 8 GiB


def pad(b):
    return b + b"\0" * (-len(b) % 512)


def rec(key, value):
    tail = b" " + key + b"=" + value + b"\n"
    n = len(tail) + 1
    while len(str(n)) + len(tail) != n:
        n = len(str(n)) + len(tail)
    return str(n).encode() + tail


def records(total, each):
    r = rec(b"LIBARCHIVE.x", b"v" * each)
    return r * max(1, total // len(r))


def archive(lead, recs, size=None, member=b"after\n"):
    """a member of lead bytes, an x header holding recs, the member it names"""
    return (header("first", lead) + pad(b"d" * lead)
            + header("pax", len(recs) if size is None else size, b"x") + pad(recs)
            + header("plain", len(member)) + pad(member) + b"\0" * 1024)


def run(args, cwd):
    t0 = time.time()
    try:
        r = subprocess.run([tool] + args, cwd=cwd, capture_output=True, timeout=limit)
        return r.returncode, r.stdout, r.stderr, time.time() - t0
    except subprocess.TimeoutExpired:
        return None, b"", b"", time.time() - t0


def check(name, data, want, error=None):
    """want: the names listed; error: a message's part, for a damaged archive"""
    global fail
    with tempfile.TemporaryDirectory() as d:
        open(d + "/a.tar", "wb").write(data)
        open(d + "/a.tgz", "wb").write(gzip.compress(data, 1))
        for args in (["-tf", "a.tar"], ["-tzf", "a.tgz"], ["-tvf", "a.tar"], ["-xzf", "../a.tgz"]):
            os.makedirs(d + "/x", exist_ok=True)
            rc, out, err, took = run(args, d + "/x" if args[0] == "-xzf" else d)
            if rc is None:
                bad = "no answer in %g s" % limit
            elif (rc == 0) != (error is None) or (error or b"") not in err:
                bad = "exit %d, %r" % (rc, err[-100:])
            elif args[0] in ("-tf", "-tzf") and out.split() != want:
                bad = "listed %r" % out[-100:]
            elif args[0] == "-xzf" and sorted(os.listdir(d + "/x")) != sorted(w.decode() for w in want):
                bad = "made %r" % os.listdir(d + "/x")[:5]
            else:
                bad = None
            print("%s %s %s (%.2f s)%s" % ("FAIL" if bad else "ok  ", name, args[0], took, ": " + bad if bad else ""), flush=True)
            fail |= bad is not None


KIB = 1024
named = rec(b"path", b"named")
good = [b"first", b"named"]
# the x header at about 33 KiB, its records to past the window's end
for each in (100, 3000, 50000):
    check("1020 KiB of %d-byte records at 33 KiB" % each, archive(33 * KIB, records(1020 * KIB, each) + named), good)
check("records to the window's last byte", archive(32256, (b"%d x=" % 1015296).ljust(1015295, b"v") + b"\n"), [b"first", b"plain"])
for lead, total in ((33, 33), (33, 900), (500, 600), (900, 200), (1000, 33), (1014, 33), (1023, 1000), (1500, 700)):
    check("%d KiB of records at %d KiB" % (total, lead), archive(lead * KIB, records(total * KIB, 3000) + named), good)
# many records
check("170,000 records", archive(33 * KIB, b"5 a=\n" * 170000 + named), good)
# the header's end wraps in 32 bits, or the size passes them
at = 33 * KIB + 512
for size in (2**32 - at - 512, 2**32 - at, 2**32 - 1, 2**32 - 512, 2**32 + 40, 2**33 + 40, 2**63):
    check("size %d" % size, archive(33 * KIB, records(900 * KIB, 50000), size), [b"first"], b"tar: ")
# the input ends in the x header (fewer than 512 bytes after its offset) or
# in its records
whole = archive(33 * KIB, records(900 * KIB, 50000))
for kept in (1, 200, 511, 513, 100000):
    check("cut %d bytes after the x header's start" % kept, whole[:at + kept], [b"first"], b"tar: ")
# malformed records the window holds whole: the good ones before stand
for what, junk in (("no length", b"x" * (900 * KIB)), ("length 0", b"0 a=b\n" * 150000),
                   ("a length past the end", b"999999999 a=" + b"y" * (900 * KIB))):
    check("malformed, " + what, archive(33 * KIB, named + junk), good)

sys.exit(1 if fail else 0)
