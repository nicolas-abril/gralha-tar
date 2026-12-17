"""Archives cut at header and data boundaries, under every way to read them.

Usage: python3 tests/cuts.py TAR_BINARY [LIMIT_SECONDS]

An archive of three members, the middle one with a header before it (pax x or
g, GNU L or K) or none, small and large, is cut where a header block, data or
its padding ends, and one byte to each side. tar must fail ("unexpected end of
archive", exit 1), except on a member boundary: an archive with no
end-of-archive blocks is accepted there, as bsdtar accepts it. Each cut runs
under -tf, -tvf, -xf, -tzf and -xzf, from a file and from the standard input.
A GNU L or K name ends at its first NUL: what follows (NULs, more than a
block of them, or other bytes) is padding. Whatever the exit code, the
members before the cut are listed or extracted whole. bsdtar (BSDTAR, else the one in PATH; none: skipped) must agree on
success or failure, but for one cut: right after a g header and its data it
accepts the archive, and tar does not.
"""
import gzip
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile

tool = os.path.abspath(sys.argv[1])
limit = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
bsdtar = os.environ.get("BSDTAR", shutil.which("bsdtar"))
fail = runs = 0
differ = set()


def header(name, size, kind=b"0"):
    i = tarfile.TarInfo(name)
    i.type, i.size, i.mode = kind, size, 0o644
    if kind == b"2":
        i.linkname = "target"
    return i.tobuf(tarfile.GNU_FORMAT)      # base-256 sizes from 8 GiB


def pad(b):
    return b"\0" * (-len(b) % 512)


def rec(key, value):
    tail = b" " + key + b"=" + value + b"\n"
    n = len(tail) + 1
    while len(str(n)) + len(tail) != n:
        n = len(str(n)) + len(tail)
    return str(n).encode() + tail


def build(ext, data, member, kind=b"0"):
    """the archive, its cuts (offset, what ends there) and its member ends"""
    out, cuts, ends = b"", [], [0]

    def entry(h, d, what):
        nonlocal out
        out += h
        cuts.append((len(out), what + " header"))
        if d:
            out += d
            cuts.append((len(out), what + " data"))
            if pad(d):
                out += pad(d)
                cuts.append((len(out), what + " padding"))

    entry(header("first", 6), b"first\n", "first")
    ends.append(len(out))
    if ext:
        entry(header("ext", len(data), ext), data, ext.decode())
    entry(header("second", len(member), kind), member, "second")
    ends.append(len(out))
    entry(header("third", 512), b"3" * 512, "third")
    ends.append(len(out))
    return out + b"\0" * 1024, cuts, ends


def call(cmd, args, cwd, stdin):
    try:
        r = subprocess.run([cmd] + args, cwd=cwd, input=stdin, capture_output=True, timeout=limit)
        return r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired:
        return None, b"", b"no answer in %g s" % limit


def read(cmd, mode, stdin, data, zipped):
    """exit code, names listed or files made, message"""
    with tempfile.TemporaryDirectory() as d:
        os.mkdir(d + "/x")
        body = zipped if "z" in mode else data
        if not stdin:
            open(d + "/a", "wb").write(body)
        rc, out, err = call(cmd, [mode, "-" if stdin else "../a"], d + "/x", body if stdin else b"")
        if "x" in mode:
            got = {n: (os.readlink if os.path.islink(p) else lambda q: open(q, "rb").read())(p)
                   for n in os.listdir(d + "/x") for p in [d + "/x/" + n]}
        else:
            got = [l.split(b" -> ")[0].split()[-1].decode() for l in out.splitlines()]
        return rc, got, err


def check(name, data, whole, good, files, theirs=None):
    """whole: the members before the cut; good: tar must succeed; theirs:
    bsdtar must (good, when None)"""
    global fail, runs
    zipped = gzip.compress(data, 1)
    for mode in ("-tf", "-tvf", "-xf", "-tzf", "-xzf"):
        for stdin in (False, True):
            rc, got, err = read(tool, mode, stdin, data, zipped)
            runs += 1
            bad = None
            if rc != (0 if good else 1) or (not good and not err.startswith(b"tar: ")):
                bad = "exit %s, want %d, %r" % (rc, not good, err[-100:])
            elif "t" in mode and (got[:len(whole)] != whole or len(got) > len(whole) + (not good)):
                bad = "listed %r" % got
            elif "x" in mode and (any(got.get(n) != files[n] for n in whole) or len(got) > len(whole) + (not good)):
                bad = "made %r" % sorted(got)
            if bad:
                fail += 1
                print("FAIL %s: %s%s: %s" % (name, mode, " (stdin)" if stdin else "", bad), flush=True)
            if bsdtar:
                rc = read(bsdtar, mode, stdin, data, zipped)[0]
                if (rc == 0) != (good if theirs is None else theirs):
                    fail += 1
                    print("FAIL %s: bsdtar %s%s: exit %s" % (name, mode, " (stdin)" if stdin else "", rc), flush=True)
                elif (rc == 0) != good:
                    differ.add(name)


small, large = b"s" * 20, b"l" * 40000
value = b"v" * 60000
recs = {"small": rec(b"comment", b"c"), "one block": rec(b"comment", b"c" * 498),
        "20 KiB": rec(b"comment", b"c" * 20000), "900 KiB": rec(b"comment", value) * 15}
shapes = [("ordinary", None, b"")]
shapes += [(e + " " + n, e.encode(), d) for e in "xg" for n, d in recs.items()]
shapes += [(e + " " + n, e.encode(), d) for e in "LK"
           for n, d in (("small", b"second\0"), ("long", b"second\0" + b"\0" * 20000),
                        ("no NUL", b"second"), ("NUL then junk", b"second\0junk\0" + b"\0" * 600))]
for shape, ext, data in shapes:
    for msize, member in (("empty", b""), ("small", small), ("large", large)):
        if ext and msize == "large" and len(data) > 1000:
            continue
        # a K header names a link's target
        kind = b"2" if ext == b"K" else b"0"
        if ext == b"K" and msize != "empty":
            continue
        tar, cuts, ends = build(ext, data, member, kind)
        files = {"first": b"first\n", "second": "second" if ext == b"K" else member, "third": b"3" * 512}
        order = ["first", "second", "third"]
        members = ends[1:]
        # past the g header and its data, where the second member starts
        after_g = ends[1] + 512 + len(data) + len(pad(data)) if ext == b"g" else None
        points = {}
        for at, what in cuts:
            for d in (-1, 0, 1):
                points.setdefault(at + d, "%s%s" % (what, {-1: " - 1", 0: "", 1: " + 1"}[d]))
        points.update(dict(cuts))
        for at in sorted(points):
            check("%s, member %s, cut at the end of %s" % (shape, msize, points[at]), tar[:at],
                  [n for n, e in zip(order, members) if e <= at], at in ends, files,
                  True if at == after_g else None)
        check("%s, member %s, whole" % (shape, msize), tar, order, True, files)

# a header whose size is near 2^64 (what follows it, its size and blocks, wraps)
for ext in (b"x", b"g", b"L", b"K"):
    for size in (2**64 - 1536, 2**64 - 1025, 2**64 - 1024, 2**64 - 1023, 2**64 - 1):
        tar = header("first", 6) + b"first\n" + pad(b"first\n") + header("ext", size, ext)
        for rest in (b"", header("second", 0) + b"\0" * 1024):
            check("%s of 2^64 - %d bytes%s" % (ext.decode(), 2**64 - size, ", a member after" if rest else ""),
                  tar + rest, ["first"], False, {"first": b"first\n"})

print("%d runs, %d failures; bsdtar accepts %d archives cut after a g header" % (runs, fail, len(differ)))
sys.exit(1 if fail else 0)
