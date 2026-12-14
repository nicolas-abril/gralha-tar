#!/usr/bin/env python3
"""Measure create, list and extract on a flat corpus, writing one CSV row per sample."""
import argparse
import csv
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

from resources import digest


def measure(cmd, cwd, env, output):
    with output.open("wb") as stream:
        start = time.perf_counter()
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=stream)
        _, status, usage = os.wait4(proc.pid, 0)
        elapsed = time.perf_counter() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    scale = 1 if sys.platform == "darwin" else 1024
    return (round(elapsed, 6), round(usage.ru_utime + usage.ru_stime, 6),
            round(usage.ru_maxrss * scale / 2**20, 3))


def cases(args):
    # Each tuple is (format, label, command prefix, create flags, read flags).
    for fmt, z in (("tar", ""), ("gzip", "z")):
        for name, path in (("Bend", args.bend), ("C", args.twin),
                           ("Bend integration", args.integration)):
            if path:
                yield fmt, name, [path.resolve()], ["-c" + z + ("6" if z else "") + "f"], z
        flags = ["--no-mac-metadata", "--no-xattrs"] if sys.platform == "darwin" else []
        if z:
            flags += ["--options", "gzip:compression-level=6"]
        yield fmt, "bsdtar", ["bsdtar"], flags + ["-c" + z + "f"], z
    gnu = [args.gnu]
    yield "tar", "GNU tar", gnu, ["-cf"], ""
    for name, codec, level in [("gzip", "gzip", "-6"),
                               ("pigz", f"pigz -p {args.threads}", "-6"),
                               ("zstd", f"zstd -q -T{args.threads}", "-3"),
                               ("xz", f"xz -T{args.threads}", "-1")]:
        if name in ("xz", "zstd") and not args.extra:
            continue
        fmt = "gzip" if name == "pigz" else name
        yield fmt, "GNU tar + " + name, gnu + ["-I", codec + " " + level], ["-cf"], ""


def run(args, work):
    src = args.corpus.resolve()
    files = sorted(src.iterdir())
    if not files or any(p.is_symlink() or not p.is_file() or
                        p.name.startswith("-") or "\n" in p.name for p in files):
        raise SystemExit("Use a nonempty flat corpus of regular files with simple filenames")
    expected = {p.name: digest(p) for p in files}
    names = list(expected)
    env = dict(os.environ, COPYFILE_DISABLE="1", BENDRTS=f"--threads {args.threads}",
               TAR_C_THREADS=str(args.threads), LC_ALL="C")
    listing = work / "listing"
    output = work / "out.tar"
    tools = list(cases(args))
    refs = {}
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["corpus", "files", "input_bytes", "format", "tool", "stage",
                     "run", "wall_s", "cpu_s", "peak_mib", "archive_bytes"])
    corpus = [src.name, len(files), sum(p.stat().st_size for p in files)]

    def verify(folder):
        restored = sorted(folder.iterdir())
        if ([p.name for p in restored] != names or
                any(p.is_symlink() or not p.is_file() or digest(p) != expected[p.name]
                    for p in restored)):
            raise ValueError(f"Incorrect extraction for {name} ({fmt})")

    for stage in ("create", "list", "extract"):
        for i in range(args.reps + 1):
            order = tools[i:] + tools[:i]
            for fmt, name, prefix, flags, z in order:
                archive = output if stage == "create" else refs[fmt]
                with tempfile.TemporaryDirectory(dir=work) as tmp:
                    dest = Path(tmp)
                    if stage == "create":
                        cmd = [*prefix, *flags, archive, *names]
                        sample = measure(cmd, src, env, listing)
                        if i == 0:
                            subprocess.run(["bsdtar", "-xf", archive], cwd=dest,
                                           env=env, check=True)
                            verify(dest)
                            if name == "bsdtar" or fmt in ("xz", "zstd"):
                                refs[fmt] = work / ("reference." + fmt)
                                shutil.copyfile(archive, refs[fmt])
                    else:
                        # The compression level only applies to the writer.
                        reader = list(prefix)
                        if "-I" in reader:
                            reader[-1] = reader[-1].rsplit(" ", 1)[0]
                        mode = "t" if stage == "list" else "x"
                        sample = measure([*reader, "-" + mode + z + "f", archive],
                                         dest, env, listing)
                        if stage == "list" and listing.read_text().splitlines() != names:
                            raise ValueError(f"Incorrect listing for {name} ({fmt})")
                        if stage == "extract":
                            verify(dest)
                    if i:
                        writer.writerow([*corpus, fmt, name, stage, i, *sample,
                                         archive.stat().st_size])
                        sys.stdout.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--bend", type=Path, default=Path("tar"))
    parser.add_argument("--twin", type=Path, default=Path("tar-c"))
    parser.add_argument("--integration", type=Path)
    parser.add_argument("--gnu", default=shutil.which("gtar") or "tar")
    parser.add_argument("--threads", type=int, default=10)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--extra", action="store_true", help="also measure zstd and xz")
    args = parser.parse_args()
    if args.reps < 1 or args.threads < 1:
        parser.error("reps and threads must be positive")
    with tempfile.TemporaryDirectory() as work:
        run(args, Path(work).resolve())
