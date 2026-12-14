# Benchmarks

## Stage comparisons

Each stage shows **median elapsed milliseconds / median peak RSS in MiB**.
Archive size comes from creation. Readers share one reference archive per
format, so every gzip reader processes exactly the same bytes. Compare
within a format for equivalent work. zstd and xz are alternatives offered
by external tools.

[585 raw measurements](bench/results/stages.csv) include wall time, CPU time,
peak RSS and exact archive sizes. See also [one vs ten workers](#sequential-and-parallel-creation)
and [compiler time and memory](#commands-and-build-costs).

### Silesia

12 files, 211,938,580 bytes. At gzip level 6 the six writers produced
archives within 0.05 MiB of each other. Gralha C used 35.2 MiB to create
its archive and 3.4 MiB to extract the shared one.

| Format | Tool | Create | List | Extract | Archive (MiB) |
|---|---|---:|---:|---:|---:|
| tar | Gralha Bend 2.0.40 | 64.9 / 18.3 | 2.6 / 2.0 | 59.8 / 3.4 | 202.13 |
| tar | Gralha C | 61.8 / 11.4 | 2.7 / 2.4 | 80.4 / 2.4 | 202.13 |
| tar | Gralha Bend integration | 94.9 / 18.4 | 2.3 / 2.0 | 61.6 / 3.6 | 202.13 |
| tar | bsdtar | 118.8 / 3.1 | 3.1 / 3.1 | 67.9 / 3.1 | 202.13 |
| tar | GNU tar | 86.5 / 1.6 | 3.3 / 1.6 | 111.2 / 1.6 | 202.14 |
| gzip | Gralha Bend 2.0.40 | 776.2 / 59.8 | 846.5 / 4.5 | 885.6 / 4.6 | 65.05 |
| gzip | Gralha C | 470.3 / 35.2 | 607.2 / 3.4 | 642.8 / 3.4 | 65.05 |
| gzip | Gralha Bend integration | 600.8 / 60.2 | 579.6 / 4.6 | 620.0 / 4.8 | 65.05 |
| gzip | bsdtar | 4,262.9 / 3.4 | 190.9 / 3.2 | 237.7 / 3.2 | 65.07 |
| gzip | GNU tar + gzip | 4,232.6 / 1.6 | 215.0 / 1.6 | 234.8 / 1.6 | 65.07 |
| gzip | GNU tar + pigz | 727.4 / 9.9 | 234.7 / 1.6 | 248.5 / 1.6 | 65.09 |
| zstd | GNU tar + zstd | 153.7 / 145.1 | 157.0 / 6.7 | 181.1 / 6.9 | 63.15 |
| xz | GNU tar + xz | 1,342.2 / 142.3 | 306.7 / 98.3 | 328.1 / 98.3 | 56.08 |

### Canterbury

11 files, 2,810,784 bytes. Process startup accounts for a larger share
of these short operations. Small timing differences may vary between runs.

| Format | Tool | Create | List | Extract | Archive (MiB) |
|---|---|---:|---:|---:|---:|
| tar | Gralha Bend 2.0.40 | 4.9 / 18.2 | 2.2 / 2.0 | 3.9 / 3.4 | 2.69 |
| tar | Gralha C | 4.4 / 4.4 | 1.9 / 2.4 | 3.5 / 2.4 | 2.69 |
| tar | Gralha Bend integration | 4.2 / 18.4 | 2.1 / 2.0 | 3.8 / 3.5 | 2.69 |
| tar | bsdtar | 4.7 / 3.1 | 2.9 / 3.1 | 4.8 / 3.1 | 2.69 |
| tar | GNU tar | 4.0 / 1.6 | 2.8 / 1.6 | 5.4 / 1.6 | 2.70 |
| gzip | Gralha Bend 2.0.40 | 16.4 / 38.5 | 12.3 / 4.4 | 14.1 / 4.6 | 0.70 |
| gzip | Gralha C | 11.5 / 15.5 | 8.9 / 3.1 | 10.2 / 3.1 | 0.70 |
| gzip | Gralha Bend integration | 14.7 / 38.6 | 9.1 / 4.5 | 10.5 / 4.8 | 0.70 |
| gzip | bsdtar | 65.8 / 3.4 | 5.0 / 3.2 | 7.0 / 3.2 | 0.70 |
| gzip | GNU tar + gzip | 66.9 / 1.6 | 6.3 / 1.6 | 7.9 / 1.6 | 0.70 |
| gzip | GNU tar + pigz | 20.1 / 6.3 | 6.4 / 1.6 | 7.3 / 1.6 | 0.70 |
| zstd | GNU tar + zstd | 14.2 / 8.0 | 6.5 / 5.6 | 7.4 / 6.0 | 0.60 |
| xz | GNU tar + xz | 65.1 / 13.3 | 23.8 / 5.9 | 24.0 / 5.9 | 0.54 |

### 1,000 small files

1,000 files of 4 KiB each, 4,096,000 bytes in total. The files are
consecutive slices of Silesia’s `dickens`. This workload includes opening
and closing many more files while processing less data than Silesia.

| Format | Tool | Create | List | Extract | Archive (MiB) |
|---|---|---:|---:|---:|---:|
| tar | Gralha Bend 2.0.40 | 45.5 / 18.5 | 13.8 / 2.0 | 97.9 / 3.4 | 4.40 |
| tar | Gralha C | 92.3 / 6.2 | 2.5 / 2.4 | 74.3 / 2.4 | 4.40 |
| tar | Gralha Bend integration | 31.8 / 18.6 | 12.2 / 2.0 | 74.7 / 3.5 | 4.40 |
| tar | bsdtar | 44.9 / 3.1 | 6.0 / 3.1 | 74.3 / 3.2 | 4.40 |
| tar | GNU tar | 20.7 / 1.8 | 4.7 / 1.6 | 57.5 / 1.6 | 4.40 |
| gzip | Gralha Bend 2.0.40 | 66.4 / 44.0 | 25.5 / 4.4 | 116.3 / 4.6 | 1.52 |
| gzip | Gralha C | 94.0 / 21.2 | 16.0 / 3.4 | 88.0 / 3.4 | 1.52 |
| gzip | Gralha Bend integration | 49.4 / 43.9 | 17.5 / 4.5 | 87.4 / 4.8 | 1.52 |
| gzip | bsdtar | 178.2 / 3.4 | 10.2 / 3.2 | 79.1 / 3.3 | 1.52 |
| gzip | GNU tar + gzip | 134.5 / 1.8 | 8.7 / 1.6 | 58.5 / 1.6 | 1.52 |
| gzip | GNU tar + pigz | 39.2 / 6.5 | 9.3 / 1.6 | 59.0 / 1.6 | 1.52 |
| zstd | GNU tar + zstd | 40.1 / 10.6 | 8.2 / 6.4 | 60.0 / 6.7 | 1.43 |
| xz | GNU tar + xz | 101.7 / 23.8 | 33.9 / 9.6 | 59.1 / 9.6 | 1.43 |

### How we measured

- Apple Silicon, macOS, warm filesystem cache. Each stage had one warmup
  and five timed runs per tool, rotating the starting tool between rounds.
  Timings include process startup and file I/O. Listing writes to a file.
  Extraction uses a fresh directory each time. Host load can vary.
- The [runner](bench/stages.py) checked each writer’s warmup archive by
  extracting it with bsdtar. It checked every listing for names and order
  and every extraction for filenames and SHA-256 contents outside the timer.
  bsdtar wrote the tar and gzip references. GNU tar wrote the other two.
- Memory comes from `wait4` for the launched command. It does not sum
  simultaneous memory use across tar and its helper processes.
- Gralha used Bend 2.0.40, Bend `opt/integration` at `2da46c66` and C
  with `-O2 -pthread`. Both Bend builds used `bend2-libs` at `fff0549`.
  A separate install check took 10.59 s and 877 MiB for Bend 2.0.40
  and 0.51 s and 73 MiB for C (one build each).
- Comparisons used bsdtar 3.5.3, GNU tar 1.35, Apple gzip 475, pigz 2.8,
  zstd 1.5.7 and xz 5.8.3. gzip writers used level 6, zstd level 3 and
  xz level 1. Gralha, pigz, zstd and xz had a ten-worker limit for
  compression. bsdtar and gzip compressed sequentially.

### Repeat the stage comparisons

Use Python 3.9+, bsdtar, GNU tar, gzip and pigz. Unpack
[Silesia](https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip) and
[Canterbury](https://corpus.canterbury.ac.nz/resources/cantrbry.tar.gz)
into separate flat directories under `bench/corpus`. From the project root,
run the standard comparison on either corpus.

```sh
make both
python3 bench/stages.py bench/corpus/silesia > silesia.csv
python3 bench/stages.py bench/corpus/canterbury > canterbury.csv
```

For the full set, install zstd, xz and Bun and place the integration
checkout of `bend2-core` beside this repository. The following commands
also generate the small files and save all results in a temporary directory.

```sh
work=$(mktemp -d)
bun ../bend2-core/bend2/main.ts tar.bend -o "$work/integration"
mkdir "$work/small"
python3 - "$work/small" <<'PY'
from pathlib import Path
import os,sys
with open('bench/corpus/silesia/dickens','rb') as src:
    for i in range(1000):
        data=src.read(4096)
        assert len(data)==4096
        path=Path(sys.argv[1])/f'{i:04d}.txt'
        path.write_bytes(data)
        os.utime(path, (1700000000,1700000000))
PY
for corpus in bench/corpus/silesia bench/corpus/canterbury "$work/small"
do
  python3 bench/stages.py "$corpus" --integration "$work/integration" --extra > "$work/$(basename "$corpus").csv"
done
```

The following sections report separate runs. Use comparisons within a
single series to avoid mixing reference archives, build flags or host loads.

## Tool comparison

### Sequential and parallel creation

I used the 12 Silesia files (211,938,580 bytes), Apple Silicon, gzip level 6
and the same native builds as below. The fast builds used Clang -O3
without PGO. The C fast binary was rebuilt with the same flags in
0.60 s (74 MiB peak). No separate proof check was running in this series.

Each configuration had one warmup and five timed creations. I rotated
and reversed the order between rounds. Each number is the median of
the corresponding column. Timings include file I/O and exclude validation.
I hashed every output and unpacked each distinct archive with bsdtar to
verify the input files by SHA-256. All six Gralha Tar builds produced the
same compressed bytes with one and ten workers.

| Tool | Workers | Elapsed s | CPU s | Peak MiB | Archive bytes |
|---|---:|---:|---:|---:|---:|
| Bend 2.0.40 | 1 | 3.570 | 3.564 | 8.5 | 68,214,798 |
| Bend 2.0.40 | 10 | 0.827 | 5.288 | 59.7 | 68,214,798 |
| C | 1 | 2.070 | 2.062 | 5.4 | 68,214,798 |
| C | 10 | 0.478 | 2.914 | 35.0 | 68,214,798 |
| Bend 2.0.40 fast | 1 | 3.569 | 3.564 | 8.5 | 68,214,798 |
| Bend 2.0.40 fast | 10 | 0.748 | 5.266 | 60.3 | 68,214,798 |
| C fast | 1 | 1.947 | 1.938 | 5.4 | 68,214,798 |
| C fast | 10 | 0.410 | 2.816 | 34.8 | 68,214,798 |
| Bend integration | 1 | 2.666 | 2.661 | 8.8 | 68,214,798 |
| Bend integration | 10 | 0.635 | 3.952 | 60.3 | 68,214,798 |
| Bend integration fast | 1 | 2.728 | 2.723 | 8.7 | 68,214,798 |
| Bend integration fast | 10 | 0.582 | 4.023 | 60.6 | 68,214,798 |
| GNU tar + pigz | 1 | 4.333 | 4.333 | 2.1 | 68,247,266 |
| GNU tar + pigz | 10 | 0.807 | 6.359 | 9.8 | 68,247,266 |
| GNU tar + gzip | 1 | 4.242 | 4.267 | 1.7 | 68,228,668 |
| bsdtar | 1 | 4.259 | 4.252 | 3.5 | 68,228,712 |

[All 80 measurements and archive hashes](bench/results/worker-scaling.csv).
Use the creation commands below with 1 and 10 for `BENDRTS="--threads N"`,
`TAR_C_THREADS=N` and `pigz -p N`. Worker counts refer to compression.
GNU tar can run concurrently with a separate compressor even at one
compression worker. bsdtar and gzip have a single setting in this test.
Gralha Tar also changes the batch size with the worker count. A ten-worker
run can keep more input and output in memory at once.

### Earlier creation and extraction comparison

On 2026-12-14 I measured the 12 Silesia files in sorted filename order
(211,938,580 input bytes) on a shared Apple Silicon Mac. A separate
proof check was running during the measurement. Each row gives the
median of five timed runs after one warmup, rotating the order. Times
include local file I/O. The two MiB columns show the peak RSS reported
by `wait4` on macOS. With GNU tar and a separate compressor this does
not measure simultaneous total memory across the pipeline.

| Tool | Create s | CPU s | Create MiB | Extract s | CPU s | Extract MiB | Archive bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Bend 2.0.40 | 1.114 | 5.734 | 59.7 | 1.056 | 0.994 | 4.6 | 68,214,798 |
| C | 0.665 | 3.119 | 35.1 | 0.736 | 0.679 | 3.5 | 68,214,798 |
| bsdtar | 4.446 | 4.323 | 3.5 | 0.325 | 0.253 | 3.4 | 68,228,712 |
| GNU tar + gzip | 4.989 | 4.975 | 1.7 | 0.471 | 0.513 | 1.8 | 68,228,668 |
| GNU tar + pigz | 1.372 | 6.874 | 9.8 | 0.395 | 0.622 | 1.7 | 68,247,266 |
| Bend 2.0.40 fast | 1.018 | 5.665 | 60.3 | 0.989 | 0.944 | 4.6 | 68,214,798 |
| C fast | 0.516 | 2.958 | 34.9 | 0.716 | 0.680 | 3.5 | 68,214,798 |
| Bend integration | 0.893 | 4.353 | 60.3 | 0.734 | 0.673 | 4.8 | 68,214,798 |
| Bend integration fast | 0.693 | 4.264 | 60.6 | 0.713 | 0.663 | 4.8 | 68,214,798 |

I used the native Bend 2.0.40 CLI and, separately, `opt/integration`
at `2da46c66` with no experimental tar patches. The library checkout
was `fff0549`. All six builds produced identical SHA-256 hashes for
the final compressed archives. bsdtar unpacked each warmup archive
and every file matched the input by SHA-256. For extraction I used
the same bsdtar archive in a fresh directory per run. I checked the
extracted files by SHA-256 after warmup and the final run.
[All timed samples](bench/results/release-comparison.csv).

### Commands and build costs

These are single build measurements including native compilation.
The fast builds use Clang -O3 with parallel CRC enabled and PGO off.
Host load varies, and some builds overlapped other tests.

| Build | Command | Seconds | Peak MiB |
|---|---|---:|---:|
| Bend 2.0.40 | `bend tar.bend -o tar` | 10.78 | 873 |
| C | `cc -O2 -pthread tar.c -o tar-c` | 0.51 | 73 |
| Bend 2.0.40 fast | `make TAR_PGO=0 tar-fast` | 14.42 | 852 |
| C fast | `make TAR_PGO=0 tar-c-fast` | 0.68 | 75 |
| Bend integration | `bun ../bend2-core/bend2/main.ts tar.bend -o tar` | 20.26 | 1098 |
| Bend integration fast | `make -B TAR_PGO=0 BEND="bun ../bend2-core/bend2/main.ts" tar-fast` | 24.97 | 1061 |

The integration commands assume a checkout of the specified revision.
The two fast Bend build measurements use the underlying `bench/fast.sh`
script directly. To repeat the creation comparison from the demo
directory on macOS, use the appropriate binary in each command.
Use an output directory outside the corpus.

```sh
bin=$PWD
out=$(mktemp -d)
cd bench/corpus/silesia
export LC_ALL=C COPYFILE_DISABLE=1
BENDRTS="--threads 10" "$bin/tar" -cz6f "$out/bend.tgz" *
TAR_C_THREADS=10 "$bin/tar-c" -cz6f "$out/c.tgz" *
bsdtar --no-mac-metadata --no-xattrs --options gzip:compression-level=6 -czf "$out/bsd.tgz" *
gtar -I 'gzip -6' -cf "$out/gnu.tgz" *
gtar -I 'pigz -p 10 -6' -cf "$out/pigz.tgz" *
```

The comparison tools were bsdtar 3.5.3, GNU tar 1.35, Apple gzip 475
and pigz 2.8. For extraction I ran each tool with `-xzf` on the bsdtar
file, except GNU tar which used `-I gzip -xf` or `-I 'pigz -p 10' -xf`.
The two parallel tools and pigz used a limit of ten workers for creation.
bsdtar and gzip compressed on one thread. Older experiments below
use their own build flags and host conditions.

## Adjacent packed loads, 2026-12-14

I tested the local shift-combining compiler patch on `opt/integration`
at `2da46c66` with libraries at `fff0549`. Both sides of each pair used
identical Bend source, table CRC, ten workers, Clang -O3 without PGO,
and the same 12 Silesia files. One warmup preceded seven rotating runs.
All archives had matching SHA-256 hashes within each level.

| Fast build | Level 1 ms | Level 6 ms | Level 6 CPU s | Level 6 RSS MiB | Build s | Build MiB |
|---|---:|---:|---:|---:|---:|---:|
| Stock compiler and original source | 539 | 720 | 4.17 | 60.6 | 24.18 | 1094 |
| Four-byte, shifts only | 527 | 746 | 4.35 | 60.7 | 26.41 | 1135 |
| Four-byte, adjacent loads fused | 542 | 723 | 4.32 | 60.7 | 24.96 | 1010 |
| Eight-byte, shifts only | 615 | 821 | 4.73 | 60.6 | 31.06 | 1045 |
| Eight-byte, adjacent loads fused | 632 | 799 | 4.67 | 60.6 | 22.72 | 1107 |

Level 1 RSS was 59.4 MiB throughout. Builds are single measurements,
with some overlap between builds. An earlier seven-run level 6 pass
gave 742 to 754 ms for four-byte matching and 795 to 790 ms for eight.
Host load varied. The differences do not establish a repeatable win.

The ARM fast loop went from four data loads to two per four-byte
comparison. In separate instrumented runs, all 41,075,458 four-byte
comparisons at level 1 and all 52,887,423 at level 6 used the fast path.
The eight-byte version still tests its first half before
reading the second. The C twin already reads directly from byte offsets.

The prototype is archived under `bench/adjacent/` and stays off in all
builds. In disposable copies, apply `loads.patch` to the experimental
compiler with its existing funnel rule, and `four.patch` to the library
for the four-byte comparison. For eight bytes, use the original library
with `TAR_MATCH8=1`. The two four-byte builds require the same source
rewrite because the stock library splits the high shift differently.
`windows.bend` exercises byte offsets, bit offsets and array wraparound.
The prototype checks intervening emitted statements with a text filter.
A production rule would need explicit tracking of memory effects.

## Eight-byte matching and ARM CRC, 2026-12-14

The Bend baseline uses `opt/integration` at `29887e97`. The optional
Bend builds use the same revision with local compiler rules for
complementary shifts and reflected polynomial updates. Both rules
match expression structure. The libraries are at `fff0549`.

I used 12 Silesia files (211,938,580 bytes), Clang -O3 without PGO
and ten workers. Each runtime cell shows median elapsed milliseconds
and median peak RSS in MiB. One warmup preceded five timed runs per
binary, rotating the order. The archives matched byte for byte within
each level. Build figures are single fresh builds including emission
and Clang. Build time and peak RSS vary with host load.

| Fast build | Level 1 ms / MiB | Level 6 ms / MiB | Build s | Build MiB |
|---|---:|---:|---:|---:|
| Bend baseline | 439 / 59.3 | 632 / 60.6 | 25.66 | 1200 |
| Bend ARM CRC | 435 / 58.6 | 630 / 60.1 | 24.98 | 1203 |
| Bend eight-byte match | 508 / 58.9 | 742 / 60.6 | 22.33 | 1235 |
| Bend both | 486 / 58.6 | 702 / 60.2 | 28.19 | 1229 |
| C baseline | 363 / 31.4 | 457 / 34.8 | 0.72 | 75 |
| C ARM CRC | 365 / 31.5 | 465 / 34.9 | 0.70 | 75 |
| C both | 351 / 31.3 | 441 / 35.0 | 0.68 | 75 |

Both options also compiled together on the unmodified compiler in
28.01 s with 1015 MiB peak RSS. The stock compiler evaluates the bit
loop. The patched compiler emitted ARM CRC32X for the same source.
In a separate comparison with identical Bend source and both options
enabled, the level 6 median fell from 850 to 689 ms (three measured
runs after warmup, ten workers). Peak RSS was 60.2 and 60.1 MiB.

The compiler rules helped the optional source, but the four-byte
baseline was still faster overall. CRC alone was within 1% of the
baseline at both levels. Both options remain opt-in. See the README
for build flags.

### Scheduling experiments

These are separate paired runs at ten workers on the same host. Compare
within a pair because the system load varied. With table CRC and four-byte
matching, the C rolling queue took 266 vs 367 ms at level 1 and 465 vs
520 ms at level 6. Its peak RSS at level 6 was 26.8 vs 35.1 MiB. The
queue had a separate producer, per-chunk dictionaries and independent
worker scheduling, so this measures the complete queue design.

An experimental native I/O layer around Bend's eight-byte build used a
4 MiB read-ahead buffer and eight 256 KiB output slots. Level 1 went
from 456 to 465 ms and level 6 from 730 to 715 ms. RSS rose about 6 MiB
in both cases. This prototype kept Bend's batch barrier. It tested I/O
overlap only. A rolling compression scheduler remains untested in Bend.
The prototype was discarded.

An earlier Bend implementation that eagerly read four U32 windows per
step took 834 vs 730 ms at level 6. A second experiment moving the whole
prefix loop into one native operation also regressed, to 868 vs 679 ms.
The retained experiment keeps the loop in Bend.

## Matched batch and checksum algorithms, 2026-12-14

Bend used the stock `opt/integration` compiler at `12b30ba4` and libraries
at `fff0549`. Both fast builds used Clang -O3 without PGO on Apple Silicon.
Both use slicing-by-eight CRC, four-byte match extension, 248 KiB chunks
and up to four chunks per worker, capped at 60. The worker count includes
the caller in C. Both tools read the same 12 Silesia files (211,938,580
bytes) and wrote archives to disk. Times and peak RSS are medians of
five alternating runs per binary after one warmup. SHA-256 matched
across the two tools and worker counts at each level.

| Workers | Level | Bend seconds | C seconds | Bend peak MiB | C peak MiB |
|---:|---:|---:|---:|---:|---:|
| 10 | 1 | 0.477 | 0.366 | 59.3 | 31.2 |
| 10 | 6 | 0.754 | 0.521 | 60.6 | 34.9 |
| 32 | 1 | 0.412 | 0.318 | 89.7 | 61.2 |
| 32 | 6 | 0.628 | 0.439 | 95.2 | 73.0 |

Extraction used the same level 6 file at a worker limit of 10. Each
run wrote to a fresh directory. SHA-256 checks of the extracted files
ran outside the timed interval. Build figures are single fresh builds
including Bend emission and Clang.

| Tool | Extract seconds | Extract peak MiB | Build seconds | Build peak MiB | Binary bytes |
|---|---:|---:|---:|---:|---:|
| Bend | 0.701 | 4.78 | 27.28 | 1146.6 | 2,387,800 |
| C | 0.702 | 3.48 | 0.75 | 74.8 | 121,608 |

### Cost of matching the encoder

In a separate interleaved comparison I used the previous C binary
with its rolling queue, ARM CRC path and eight-byte match extension,
and the new C encoder with the same batching and checksum algorithms
as Bend. Each pair used the same worker setting. The previous binary
had a separate producer. All archive hashes matched. These numbers
cover the changes together. They cannot isolate the cost of CRC alone.

| Workers | Level | Previous C seconds | Matched C seconds | Previous peak MiB | Matched peak MiB |
|---:|---:|---:|---:|---:|---:|
| 10 | 1 | 0.235 | 0.285 | 23.3 | 31.3 |
| 10 | 6 | 0.433 | 0.515 | 26.8 | 35.0 |
| 32 | 1 | 0.247 | 0.308 | 65.9 | 61.2 |
| 32 | 6 | 0.332 | 0.416 | 77.8 | 72.7 |

Matching Bend cost 19–25% in elapsed time in this comparison. At ten
workers the larger batch raised peak RSS by about 8 MiB. At 32 workers
the 60-chunk cap and shared dictionaries saved about 5 MiB. For lower
memory use, the C compact build at 32 workers used 48.7 MiB at level 1
and 60.2 MiB at level 6 in a separate run. Its archive hashes matched.
Host load varied between experiments, so compare times within each table.

## Earlier streaming implementation, 2026-12-14

Bend at `opt/integration` (`12b30ba4`, libraries `fff0549`) with parallel
CRC and the updated C twin. Both used Clang -O3 without PGO and the
same worker limit. C uses a separate producer thread and grows its pool
on demand. Both read all 12 Silesia files (211,938,580 bytes), generated
the same metadata and wrote a gzip archive to disk. SHA-256 matched
between twins and worker limits at each level.

Median elapsed time and median process peak RSS over five alternating
runs after a warmup on a shared Apple Silicon host.

| Workers | Level | Bend seconds | C seconds | Bend MiB | C MiB |
|---:|---:|---:|---:|---:|---:|
| 10 | 1 | 0.355 | 0.226 | 59.3 | 23.3 |
| 10 | 6 | 0.567 | 0.353 | 60.6 | 26.9 |
| 32 | 1 | 0.335 | 0.212 | 93.7 | 66.4 |
| 32 | 6 | 0.539 | 0.306 | 101.5 | 77.5 |

Extraction of the same level 6 archive at a worker limit of 10,
with a warmup and five interleaved runs per binary. Each run extracted
into a fresh directory. SHA-256 verification of every file took place
outside the timed interval. The creation figures above predate this
decoder change.

| Decoder | Median seconds | Median CPU seconds | Median peak MiB |
|---|---:|---:|---:|
| Bend | 0.633 | 0.614 | 4.75 |
| C before matching Bend's loop and windows | 0.688 | 0.673 | 1.55 |
| C with matching loop and windows | 0.588 | 0.567 | 3.48 |

The C reader now follows the bounded symbol loop in `deflate/window.bend`
and the bit refill and match copying in `deflate/deflate.bend`. The two
1 MiB buffers account for most of the extra peak memory.

Single fresh builds include Bend emission and Clang. The C executable
implements its own archive formats, DEFLATE encoder and decoder. On
this machine `otool -L` reports only the macOS system library.

| Build | Seconds | Build peak MiB | Binary bytes |
|---|---:|---:|---:|
| Bend | 19.88 | 1138 | 2,370,968 |
| C | 0.63 | 78 | 121,496 |

To measure each build independently with the same settings, set `BEND`
and `LIBS` to the integration compiler and libraries, then run

    python3 bench/resources.py bench/corpus/silesia --threads 10 --extract
    python3 bench/resources.py bench/corpus/silesia --threads 10 --extract --twin

Older figures below predate full input streaming and metadata support
in the C twin. Compare within each experiment, as host load varied.

## Runtime and build costs, 2026-12-14

Bend baseline from `opt/integration` at `12b30ba4`, libraries at `fff0549`,
parallel CRC enabled, single Clang -O3 pass without PGO. The C twin used
Clang -O2 and its default pool. Each comparison used the 12 Silesia
files (211,938,580 bytes), a warmup and five interleaved runs per build.
Values are medians of wall time and process peak RSS. Compare within
each pair because the shared machine's load varied. SHA-256 matched
within each pair at the listed levels.

| Change | Level | Seconds before → after | Peak MiB before → after |
|---|---:|---:|---:|
| C writes completed chunks | 0 | 0.099 → 0.098 | 408 → 206 |
| C writes completed chunks | 1 | 0.246 → 0.226 | 353 → 282 |
| C writes completed chunks | 6 | 0.343 → 0.327 | 348 → 286 |
| Bend compact, 10 workers | 1 | 0.345 → 0.358 | 59 → 45 |
| Bend compact, 10 workers | 6 | 0.589 → 0.573 | 61 → 47 |
| Bend compact, 32 workers | 1 | 0.318 → 0.345 | 97 → 69 |
| Bend compact, 32 workers | 6 | 0.527 → 0.553 | 98 → 71 |

Fresh build samples include Bend emission and Clang. Build RSS is the
highest individual process peak reported by wait4. Build times are single
observations, so small differences and even the spread between the two
Bend builds should be treated cautiously.

| Build | Seconds | Build peak MiB | Binary bytes |
|---|---:|---:|---:|
| Bend baseline | 23.07 | 1144 | 2,370,960 |
| Bend compact | 19.22 | 1158 | 2,370,960 |
| C buffered | 0.314 | 64 | 52,168 |
| C streaming output | 0.311 | 64 | 52,104 |

An experimental `Array.read_le32` intrinsic and matching byte-words
change in separate worktrees took 23.95 s to build, peaked at 1137 MiB
and produced a 2,389,264-byte executable. In a separate interleaved set
at 10 workers it reduced level 1 from 0.360 to 0.330 s but increased
level 6 from 0.564 to 0.595 s. Runtime RSS stayed within 1 MiB. A
prototype eight-byte match loop in generated C moved level 6 from
0.563 to 0.558 s. Neither experiment is enabled in the demo.

Use `bench/resources.py` as described in README.md to collect fresh
build and runtime measurements for either twin. Use the same compiler,
worker count and PGO setting for both sides of each comparison.

## Optimized builds, 2026-12-13

Median elapsed seconds for five interleaved runs on the 12 Silesia files
(211,938,580 input bytes) on a shared Apple Silicon machine. The baseline
was the local binary built before these changes at 4534187. Each run
wrote a real file. Timings include startup and file I/O. Run-to-run load
varied, so compare builds within each row.

| Level | Bend workers | Original | `tar-fast` | Output bytes |
|---|---:|---:|---:|---:|
| 1 | 10 | 0.835 | 0.726 | 75,361,783 |
| 1 | 32 | 0.732 | 0.565 | 75,361,783 |
| 6 | 10 | 1.189 | 1.006 | 68,214,798 |
| 6 | 32 | 0.966 | 0.784 | 68,214,798 |

For each level the original and fast builds produced identical archives.
For level 6 the C twin took 0.403 s before the changes, 0.374 s with
the new worker pool and 0.342 s with profile-guided compilation too.
The old C version launched a thread per chunk. The two new C builds used
their default limit of 40 workers on this host. C timings include its
simpler regular-file tar layer. Its compressed output changed when its
chunk size was aligned with Bend's. `make encoder-test` compares the
encoders on the same tar stream.

To repeat on the current checkout, build with `make tar tar-fast tar-c tar-c-fast`.
From `bench/corpus/silesia`, run the following for each build and level,
alternating order between repetitions. Use a fresh output directory so
output never becomes input.

```sh
out=$(mktemp -d)
for bin in tar tar-fast; do
  BENDRTS="--threads 32" /usr/bin/time -p "../../../$bin" -cz6f "$out/$bin.gz" *
done
cmp "$out/tar.gz" "$out/tar-fast.gz"
for bin in tar-c tar-c-fast; do
  /usr/bin/time -p "../../../$bin" -cz6f "$out/$bin.gz" *
done
cmp "$out/tar-c.gz" "$out/tar-c-fast.gz"
```

## Historical comparison, 2026-11-24

Corpus: the [Silesia corpus](https://sun.aei.polsl.pl/~sdeor/index.php?page=silesia)
(12 files, 211,938,580 bytes), the usual corpus for comparing general-purpose
compressors (lzbench, zstd and libdeflate publish against it). Every command
archives the same 12 files: `tar` with its own gzip, the others as
`bsdtar -cf - FILES | COMPRESSOR`. Each output is decoded by the reference tool and
compared byte for byte with the inputs. The like-for-like rivals are the other
DEFLATE (gzip) encoders: zlib (`gzip`, `bsdtar -z`), pigz and libdeflate. zstd, xz,
bzip2, brotli and lz4 are other formats, listed only for scale.

Machine: Apple M4 (4 performance + 6 efficiency cores), 16 GB, macOS 26, files in
the page cache, Apple's zlib 1.2.12. The machine was shared with other jobs (load
average 5-7), so each figure is the fastest of three runs (one for the other
formats), and the pigz comparison below is interleaved, ten runs each.
CPU is user+sys of the whole process tree; peak RSS is the largest process.

Builds, 2026-11-24:

- **main**: bendlang/bend `main` at 3d5bf43d (Bend 2.0.40).
- **integration**: nicolas-abril/bend `opt/integration` at 1af5908a.
- `tar` imports gralha-deflate 0.1.0.1 and gralha-gzip-frame 0.1.0.1 (the rest
  0.1.0.0). The C twin is `tar.c` (`cc -O2`), the same algorithm in C.

## Summary

| Silesia, 10 threads | Bend (gralha-deflate 0.1.0.0) | Bend now | pigz | pigz faster by |
|---|--:|--:|--:|--:|
| -1 | 0.62 s | 0.48 s | 0.25 s | 1.91x ± 0.09 |
| -6 | 1.25 s | 0.91 s | 0.76 s | 1.19x ± 0.08 |
| -9 | 3.30 s | 2.33 s | 1.85 s | 1.26x ± 0.05 |

(pigz rows: hyperfine, ten interleaved runs; `results/h2h-bend-vs-pigz-*.json`.)

- **Ratio is gzip's.** -1/-6/-9 write 2.811/3.103/3.134 against gzip's
  2.743/3.106/3.133.
- **One thread is now zlib's speed.** 4.52 s at -6 against zlib's 4.32 s (was
  7.11 s).
- **What is left to pigz is the runtime, not the algorithm.** The C twin runs the same
  algorithm in 3.17 s on one thread and 0.53 s on 10 threads, ahead of pigz. Bend
  costs 1.43x the C twin per core, and at -1, where there is little work per byte,
  the batch's serial reading, CRC and writing (about 0.1 s) are half the gap.
- **main vs integration:** the same output; integration is about 3% slower on
  one thread (4.67 s against 4.52 s) and the same on 10 threads.
- **Extraction is unchanged:** 0.96 s against bsdtar's 0.24 s, and it holds the whole
  inflated archive in memory (532 MB). Listing a .tgz costs the same.

## What changed (gralha-deflate 0.1.0.1)

One thread at -6, Silesia, step by step on the C twin (Bend followed each step,
staying byte-identical to it):

| step | C twin | Bend |
|---|--:|--:|
| 0.1.0.0: zlib's matcher, 3-byte hash chains | 6.37 s | 7.05 s |
| 4-byte hash chains + one-entry 3-byte table; a candidate is extended only when its first four bytes and the four ending at the best length agree | 4.44 s | 5.34 s |
| Huffman trees by two queues (the same tree, n log n), codes stored bit-reversed, length/distance codes by log2 | 3.17 s | 4.58 s |
| match extension by `U32.ctz` | | 4.51 s |

With zlib's 3-byte hash, the chain walk visited about 30 candidates a search,
over 90% of them rejected at the first compared byte; on 4-byte hashes far fewer
are visited, and the output got 0.2% smaller.

Tried and dropped:

- A per-chunk window array (one `Array.get` per four-byte read instead of
  `le32_at`'s two): 4% on one thread, nothing on 10, for 75% more memory.
- A native `U32.ctz` in the compiler: no measurable change, because Base's
  `U32.ctz` already compiles to a native popcount (and `comp.ts` is at its token
  cap).
- Larger batches (8 or 16 chunks a worker instead of 4): no change.
- Overlapping a batch's reads and writes with the next one's compression: a Bend
  program's computations share one event loop and run their pure code one at a
  time, so the effects cannot run beside the compression.

## Results

### Create a gzip'd archive, default level (tar + compress)

| command | wall (s) | MB/s | CPU (s) | peak RSS (MB) | bytes | ratio |
|---|--:|--:|--:|--:|--:|--:|
| bend main -6 | 0.88 | 240 | 6.42 | 34 | 68,303,749 | 3.103 |
| bend integration -6 | 0.89 | 239 | 6.61 | 34 | 68,303,749 | 3.103 |
| bend main -6 (1 thread) | 4.52 | 47 | 4.50 | 5 | 68,303,749 | 3.103 |
| bend integration -6 (1 thread) | 4.67 | 45 | 4.65 | 5 | 68,303,749 | 3.103 |
| C twin (tar.c) -6 | 0.53 | 398 | 4.42 | 867 | 68,306,585 | 3.103 |
| bsdtar -czf (zlib -6) | 4.32 | 49 | 4.32 | 4 | 68,228,712 | 3.106 |
| gzip -6 | 4.41 | 48 | 4.35 | 3 | 68,228,782 | 3.106 |
| pigz -6 (10 threads) | 0.78 | 273 | 6.05 | 8 | 68,247,329 | 3.105 |
| pigz -6 -p1 | 4.35 | 49 | 4.41 | 3 | 68,247,329 | 3.105 |
| libdeflate-gzip -6 | 1.51 | 140 | 1.52 | 271 | 67,511,121 | 3.139 |
| zstd -3 | 0.27 | 799 | 0.66 | 60 | 66,218,742 | 3.201 |
| zstd -3 -T0 | 0.15 | 1456 | 0.88 | 151 | 66,218,742 | 3.201 |
| lz4 -1 | 0.13 | 1652 | 0.40 | 45 | 100,936,722 | 2.100 |
| brotli -5 | 2.46 | 86 | 2.46 | 838 | 60,918,421 | 3.479 |

### Levels 1 and 9

| command | wall (s) | MB/s | CPU (s) | peak RSS (MB) | bytes | ratio |
|---|--:|--:|--:|--:|--:|--:|
| bend main -1 | 0.48 | 439 | 3.48 | 34 | 75,391,136 | 2.811 |
| bend main -9 | 2.22 | 96 | 15.57 | 34 | 67,624,457 | 3.134 |
| bend integration -1 | 0.51 | 414 | 3.63 | 34 | 75,391,136 | 2.811 |
| bend integration -9 | 2.27 | 93 | 16.06 | 34 | 67,624,457 | 3.134 |
| gzip -1 | 1.31 | 161 | 1.34 | 3 | 77,260,213 | 2.743 |
| gzip -9 | 10.53 | 20 | 10.61 | 3 | 67,644,311 | 3.133 |
| pigz -1 (10 threads) | 0.26 | 829 | 2.01 | 8 | 77,188,667 | 2.746 |
| pigz -9 (10 threads) | 1.92 | 111 | 14.89 | 8 | 67,666,537 | 3.132 |
| libdeflate-gzip -1 | 0.69 | 305 | 0.70 | 276 | 73,505,871 | 2.883 |
| libdeflate-gzip -9 | 4.28 | 50 | 4.30 | 270 | 66,716,547 | 3.177 |

### Other formats, for scale only (one run)

| command | wall (s) | MB/s | CPU (s) | peak RSS (MB) | bytes | ratio |
|---|--:|--:|--:|--:|--:|--:|
| bzip2 -9 | 10.21 | 21 | 9.99 | 9 | 54,593,415 | 3.882 |
| xz -6 -T0 | 11.82 | 18 | 70.43 | 1087 | 49,500,656 | 4.282 |
| zstd -19 -T0 | 16.72 | 13 | 81.26 | 825 | 52,849,570 | 4.010 |

### Extract and list (all gzip readers read the same `gzip -6` archive)

| command | wall (s) | MB/s (uncompressed) | CPU (s) | peak RSS (MB) |
|---|--:|--:|--:|--:|
| bend main -xzf | 0.96 | 221 | 0.94 | 532 |
| bend integration -xzf | 0.99 | 215 | 0.97 | 532 |
| C twin -xzf | 0.86 | 248 | 0.84 | 271 |
| bsdtar -xzf | 0.24 | 886 | 0.23 | 3 |
| gzip -dc \| bsdtar -x | 0.24 | 889 | 0.31 | 3 |
| pigz -dc \| bsdtar -x | 0.27 | 794 | 0.43 | 3 |
| libdeflate-gzip -dc \| bsdtar -x | 0.31 | 694 | 0.31 | 269 |
| zstd -dc \| bsdtar -x | 0.19 | 1135 | 0.34 | 7 |
| xz -dc -T0 \| bsdtar -x | 0.45 | 466 | 2.31 | 324 |
| bend main -tzf (list) | 0.85 | 248 | 0.85 | 453 |
| bend integration -tzf (list) | 0.88 | 240 | 0.88 | 453 |
| bsdtar -tzf (list) | 0.20 | 1064 | 0.20 | 3 |

## Reproducing

    make tar tar-c
    ./bench/run.sh                     # Silesia, 3 runs; results/ gets the JSON
    BENDS="main=/path/tar-main integration=/path/tar-int" ./bench/run.sh silesia 3

`run.sh` downloads the corpus into `bench/corpus/`. Set `WRAP` to a command prefix
such as a timeout or memory-cap wrapper; each group runs under it. It needs bsdtar, gzip,
pigz, libdeflate-gzip, zstd, xz, bzip2, brotli and lz4 on `PATH`.
