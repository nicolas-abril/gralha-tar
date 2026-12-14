"""Differential CLI checks. All destructive test cases use temporary files."""
import gzip
import io
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile


def run(binary, *args, status=0, cwd=None, workers=1, stdin=None):
    env = dict(os.environ, TAR_C_THREADS=str(workers), BENDRTS=f"--threads {workers}")
    p = subprocess.run([binary, *args], input=stdin, cwd=cwd, env=env,
                       capture_output=True, timeout=30)
    assert p.returncode == status, (binary, args, p.returncode, p.stderr[:300])
    return p.stdout


def archive(flags, *names, status=0, workers=1):
    results = []
    for binary in twins:
        output = binary.name + ".out"
        run(binary, flags, output, *names, status=status, workers=workers)
        results.append(Path(output).read_bytes())
    assert results[0] == results[1], (flags, names, workers)
    return results[0]


def create_cases():
    root = Path("tree")
    root.mkdir()
    for name in ["z", "a", "Q", "00", "é", "M"]:
        (root / name).write_text(name)
    os.link(root / "a", root / "b")
    (root / "link").symlink_to("z")
    for path in ["tree/", str(root.resolve())]:
        data = archive("-cf", path)
        with tarfile.open(fileobj=io.BytesIO(data)) as t:
            names = t.getnames()
            assert names == sorted(names) and names[0] == path.strip("/")
            assert t.getmember(names[0] + "/b").islnk()
    for flags in ["-cf", "-czf"]:
        a, b = [run(binary, flags, "-", "tree") for binary in twins]
        assert a == b
    data = archive("-czf", "missing", "tree/z", "absent", status=2)
    with tarfile.open(fileobj=io.BytesIO(gzip.decompress(data))) as t:
        assert t.getnames() == ["tree/z"] and t.extractfile("tree/z").read() == b"z"
    Path("keep").write_bytes(b"untouched")
    os.link("keep", "alias")
    Path("through").symlink_to("keep")
    for binary in twins:
        for output in ["keep", "alias", "through"]:
            run(binary, "-czf", output, "tree/z", "keep", status=1)
            assert Path("keep").read_bytes() == b"untouched", (binary, output)
    # The final two zero records can fill a batch or cross its end.
    for extra in [0, 512]:
        Path("edge").write_bytes(bytes(4 * 253952 - 1536 + extra))
        for level in [0, 6]:
            data = archive(f"-cz{level}f", "edge")
            assert len(gzip.decompress(data)) == 4 * 253952 + extra
    # Force a PAX header to straddle the nominal end of a one-worker batch.
    Path("pad").write_bytes(bytes(4 * 253952 - 1024))
    long_name = "x" * 160
    Path(long_name).write_bytes(b"payload" * 180000)
    plain = archive("-cf", "pad", long_name)
    for workers in [1, 3]:
        for level in [0, 1, 6, 9]:
            data = archive(f"-cz{level}f", "pad", long_name, workers=workers)
            assert gzip.decompress(data) == plain


def global_cases():
    for large in [False, True]:
        fields = {"path": "renamed", "linkpath": "wrong", "size": "9",
                  "comment": "x" * (1100000 if large else 1), "mtime": "100"}
        with tarfile.open("global", "w", format=tarfile.PAX_FORMAT, pax_headers=fields) as t:
            for name in ["first", "second"]:
                info = tarfile.TarInfo(name)
                info.size, info.mtime = 1, 86400
                t.addfile(info, io.BytesIO(name[:1].encode()))
            link = tarfile.TarInfo("link")
            link.type, link.linkname = tarfile.SYMTYPE, "second"
            t.addfile(link)
        for binary in twins:
            with tempfile.TemporaryDirectory(dir=".") as dest:
                run(binary, "-xf", "../global", cwd=dest)
                d = Path(dest)
                assert (d / "first").read_bytes() == b"f"
                assert (d / "second").read_bytes() == b"s"
                assert os.readlink(d / "link") == "second"
                assert (d / "first").stat().st_mtime == (86400 if large else 100)


def cut_cases():
    with tarfile.open("whole", "w") as t:
        for name in ["one", "two"]:
            info = tarfile.TarInfo(name)
            info.size = 1100
            t.addfile(info, io.BytesIO(bytes(1100)))
    for n in [3, 511, 512, 600, 1612, 2048, 2051, 2500, 3500, 4096]:
        data = Path("whole").read_bytes()[:n]
        Path("cut").write_bytes(data)
        Path("gz").write_bytes(gzip.compress(data))
        status = 0 if n in (2048, 4096) else 1
        for binary in twins:
            for flags in ["-tf", "-tvf", "-xf", "-tzf", "-xzf"]:
                run(binary, flags, "gz" if "z" in flags else "cut", status=status)
            run(binary, "-tf", "-", stdin=data, status=status)


if __name__ == "__main__":
    twins = [Path(arg).resolve() for arg in sys.argv[1:]]
    assert len(twins) == 2
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        create_cases()
        global_cases()
        cut_cases()
    print("Twin CLI comparisons passed", *(b.name for b in twins))
