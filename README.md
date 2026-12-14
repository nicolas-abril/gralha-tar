# Gralha Tar

Create, list and extract `.tar` and `.tar.gz` archives. The **Bend** version
has a formally checked core. The **C** twin uses the same commands and
builds from one file. Both implement gzip, DEFLATE and CRC-32 themselves
and require no third-party runtime libraries.

## Install

You need Git and a C compiler with POSIX threads. The Bend version also
needs [Bend](https://github.com/bendlang/bend) and a sibling checkout of
`bend2-libs`. Tested on macOS with Bend 2.0.40.

```sh
git clone https://github.com/nicolas-abril/gralha-tar.git
cd gralha-tar
mkdir -p "$HOME/.local/bin"
export PATH="$HOME/.local/bin:$PATH"
```

**Bend** · Build [tar.bend](tar.bend) and its imports.

```sh
git clone https://github.com/nicolas-abril/bend2-libs.git ../bend2-libs
bend tar.bend -o "$HOME/.local/bin/gralha-tar"
```

<details>
<summary>Build from BendHub without cloning either repository</summary>

With Bend and a C compiler installed, run these commands in an empty directory.

```sh
cat > gralha.bend <<'BEND'
import Base
import gralha-tar-tool@0.3.0.0/tar.bend as Tar

def main() -> IO(Unit):
  Tar.main()
BEND
bend gralha.bend -o gralha-tar
./gralha-tar -cf example.tar gralha.bend
./gralha-tar -tf example.tar
```

</details>

**C** · Build [tar.c](tar.c) alone. You can skip the Bend steps.

```sh
cc -O2 -pthread tar.c -o "$HOME/.local/bin/gralha-tar-c"
```

Both can coexist with your system `tar`. If needed, add the `export PATH`
line to your shell profile for future sessions.

## Use

Run these examples from the project directory. For C, replace
`gralha-tar` with `gralha-tar-c`.

```sh
gralha-tar -czf demo.tar.gz README.md LICENSE   # create
gralha-tar -tzf demo.tar.gz                     # list
mkdir restored && (cd restored && gralha-tar -xzf ../demo.tar.gz)
cmp README.md restored/README.md                # check a restored file
```

| Task | Command |
|---|---|
| Archive a directory without compression | `gralha-tar -cf sources.tar tests` |
| Show permissions, owners and sizes | `gralha-tar -tvf sources.tar` |
| Compress faster at level 1 (default 6) | `gralha-tar -cz1f tests.tgz tests` |
| List an archive from a pipe | `cat demo.tar.gz \| gralha-tar -tzf -` |

Both tools read ustar, pax and GNU long names. They handle directories,
regular files, symbolic links, hard links and FIFOs.

**Extract into an empty directory.** Files can be replaced, and a damaged
archive can leave partial output. Keep the archive outside the directory
you’re packing.

## Performance

On 202 MiB of Silesia data, **Gralha C created the gzip archive fastest**.
On a shared gzip archive, bsdtar listed files fastest and GNU tar with
gzip extracted them fastest.
With [1,000 small files](BENCHMARKS.md#1000-small-files), Gralha Bend
created the archive in 66 ms and Gralha C in 94 ms.

Each stage shows **milliseconds / peak MiB**. Lower is better. These are
five-run medians on Apple Silicon with gzip level 6 and up to ten compression
workers. Memory for multi-process tools is the reported peak RSS, which
can understate total memory across processes.

| Tool | Create | List | Extract | Archive (MiB) |
|---|---:|---:|---:|---:|
| Gralha Bend 2.0.40 | 776.2 / 59.8 | 846.5 / 4.5 | 885.6 / 4.6 | 65.05 |
| Gralha C | 470.3 / 35.2 | 607.2 / 3.4 | 642.8 / 3.4 | 65.05 |
| Gralha Bend integration | 600.8 / 60.2 | 579.6 / 4.6 | 620.0 / 4.8 | 65.05 |
| bsdtar | 4,262.9 / 3.4 | 190.9 / 3.2 | 237.7 / 3.2 | 65.07 |
| GNU tar + gzip | 4,232.6 / 1.6 | 215.0 / 1.6 | 234.8 / 1.6 | 65.07 |
| GNU tar + pigz | 727.4 / 9.9 | 234.7 / 1.6 | 248.5 / 1.6 | 65.09 |

The integration build uses Bend’s development branch `opt/integration`.
[Full results](BENCHMARKS.md#stage-comparisons) cover plain tar, gzip,
zstd and xz across three workloads. Gralha supports plain tar and gzip.

<details>
<summary>How much memory does parallel compression cost?</summary>

In a separate Silesia run, both Gralha versions produced identical bytes
with one and ten workers. To reduce memory use, prefix the create command
with `BENDRTS="--threads 1"` for Bend or `TAR_C_THREADS=1` for C.

| Tool | 1 worker | 10 workers | Speedup | Peak MiB (1 / 10) |
|---|---:|---:|---:|---:|
| Bend 2.0.40 | 3.57 s | 0.83 s | 4.32× | 8.5 / 59.7 |
| C | 2.07 s | 0.48 s | 4.33× | 5.4 / 35.0 |
| Bend integration | 2.67 s | 0.63 s | 4.20× | 8.8 / 60.3 |
| GNU tar + pigz | 4.33 s | 0.81 s | 5.37× | 2.1 / 9.8 |

[Full worker comparison and optimized builds](BENCHMARKS.md#sequential-and-parallel-creation)

</details>

## Proofs and tests

Bend verifies [12 laws](LAWS.bend) about the [default core](core.bend)
against a model filesystem, including round trips and extraction paths.
The [proofs](PROOF.bend) exclude native I/O, the C version and the
optional parallel checksum path.

- `make both` builds local `./tar` and `./tar-c` executables.
- `make TAR_PGO=0 differential-test encoder-test` compares the two versions across all gzip levels. Requires Clang, Python 3 and gzip.
- `make proofs` runs the optional proof check. Allow several GiB of RAM and see the [macOS stack settings](REFERENCE.md#checking-the-proofs).

[Archive formats and options](REFERENCE.md) · [Benchmark details](BENCHMARKS.md) · [MIT license](LICENSE)
