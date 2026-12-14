#!/usr/bin/env python3
"""Measure a fresh build and gzip creation and optional extraction on an existing flat corpus."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def measure(cmd, cwd, env):
    start = time.perf_counter()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=sys.stderr)
    _, status, usage = os.wait4(proc.pid, 0)
    elapsed = time.perf_counter() - start
    proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise subprocess.CalledProcessError(proc.returncode, cmd)
    scale = 1 if sys.platform == "darwin" else 1024
    return dict(seconds=elapsed, cpu_seconds=usage.ru_utime + usage.ru_stime,
                peak_mib=usage.ru_maxrss * scale / 2**20)


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            sha.update(chunk)
    return sha.hexdigest()


def summarize(runs):
    return dict(median={k: statistics.median(r[k] for r in runs) for k in runs[0]},
                max_mib=max(r["peak_mib"] for r in runs), runs=runs)


def extract(binary, archive, expected, reps, env):
    runs = []
    for i in range(reps + 1):
        with tempfile.TemporaryDirectory() as dest:
            result = measure([binary, "-xzf", archive], dest, env)
            files = list(Path(dest).iterdir())
            if (any(f.is_symlink() or not f.is_file() for f in files) or
                    {f.name: digest(f) for f in files} != expected):
                raise SystemExit("extracted files differ from corpus")
            if i:
                runs.append(result)
    return summarize(runs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--twin", action="store_true")
    parser.add_argument("--extract", action="store_true",
                        help="also time extraction and verify the decoded files")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--match8", action="store_true", help="compare eight bytes per match step")
    parser.add_argument("--hw-crc", action="store_true", help="use polynomial CRC updates on parallel chunks")
    parser.add_argument("--pgo", action="store_true")
    parser.add_argument("--threads", type=int, default=10)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--levels", type=int, nargs="+", default=[1, 6])
    args = parser.parse_args()
    if args.reps < 1 or args.threads < 1 or any(l not in range(10) for l in args.levels):
        parser.error("use positive reps and threads and levels 0 through 9")
    root = Path(__file__).resolve().parents[1]
    files = sorted(args.corpus.iterdir())
    if not files or any(not f.is_file() for f in files):
        parser.error("expected a nonempty directory of regular files")
    env = dict(os.environ, TAR_PGO=str(int(args.pgo)), TAR_COMPACT=str(int(args.compact)),
               TAR_MATCH8=str(int(args.match8)), TAR_HW_CRC=str(int(args.hw_crc)),
               BENDRTS=f"--threads {args.threads}", TAR_C_THREADS=str(args.threads))
    env.setdefault("BEND", "bend")
    env.setdefault("LIBS", "../bend2-libs")
    report = dict(options=vars(args), bend=env["BEND"], libs=env["LIBS"],
                  input_bytes=sum(f.stat().st_size for f in files), levels={})
    if args.extract:
        original = {f.name: digest(f) for f in files}
    with tempfile.TemporaryDirectory() as work:
        binary = Path(work).resolve() / ("tar-c-fast" if args.twin else "tar-fast")
        report["build"] = measure(["sh", "bench/fast.sh", binary], root, env)
        report["binary_bytes"] = binary.stat().st_size
        out = binary.with_suffix(".gz")
        for level in args.levels:
            cmd = [binary, f"-cz{level}f", out, *(f.name for f in files)]
            measure(cmd, args.corpus, env)
            subprocess.run(["gzip", "-t", out], check=True)
            expected = digest(out)
            runs = []
            for _ in range(args.reps):
                runs.append(measure(cmd, args.corpus, env))
                if digest(out) != expected:
                    raise SystemExit(f"output changed at level {level}")
            row = summarize(runs)
            row.update(sha256=expected, output_bytes=out.stat().st_size)
            if args.extract:
                row["extract"] = extract(binary, out, original, args.reps, env)
            report["levels"][level] = row
    print(json.dumps(report, indent=2, default=str))


if __name__ == "__main__":
    main()
