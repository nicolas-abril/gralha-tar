# Archive format, implementation and proofs

See the [quick start](README.md) to build the two tools. This reference
covers the [archive format](#archive-format), [streaming](#streaming),
[optimized builds](#optimized-builds), [pure core](#the-pure-core) and
[the twelve laws](#laws).

## Archive format

Both tools accept flags with or without a leading dash. When invoked
without arguments they read the command from `TAR_ARGS`, for example
`TAR_ARGS="-tf example.tar" ./tar`. The JavaScript backend lacks the descriptor-relative filesystem calls
required for extraction. Use a native build for `tar x`. Bend passes packed arrays through
the foreign effects in `byte-words/io.bend`. Creation walks each named root, streaming one directory at a time, and archives
regular files, directories, symlinks, hard links and FIFOs with their
metadata, in bsdtar's header style; tar x restores them (`tests/meta.sh`
round-trips such a tree against bsdtar and GNU tar). A name over 100
bytes, or a first name starting with gzip's magic, goes in a pax extended
header (one `path=` record), as bsdtar writes; names are at most 65536
bytes. A file of 8 GiB or more gets a pax `size=` record, as bsdtar
writes.

Both tools visit roots in argument order and sort each directory by name
bytes before descending. They strip leading slashes from archive names.
Before truncating a named archive, each native driver compares its device
and inode with every explicit input, including hard links. This preflight
runs outside the pure Bend model and assumes stable paths during the check
and open. A missing root reports an error and exits with status 2 after
finishing the archive of the remaining inputs.

tar x and tar t read pax extended headers (`x`) and GNU long-name and
long-link entries (`L`, `K`) of any size, streaming them through the
window when they do not fit it: a `path=` record or an `L` entry names
the next member, a `size=` record sizes it, and `linkpath=` (or a `K`
entry), `uname=`, `gname=`, `uid=`, `gid=`, `mtime=` (seconds and
nanoseconds; negative values as libarchive reads them: `-2.5` is -2 s
plus 0.5 s) and `SCHILY.devmajor=`/`devminor=` set its metadata, in the
order they come (an empty value keeps the header's field). Global pax headers (`g`) supply
owner, timestamp and device defaults. Global path, linkpath and size
records are ignored. Oversized global headers that cannot fit with a
member header in the read window are skipped. A name or kept value is read up
to 65536 bytes; a longer one stops tar with "tar: a name longer than 65536
bytes" and exit 1, as does a `size=` record that is not a decimal number
below 2^64 ("tar: bad pax size record"). Size fields may be octal with
leading spaces or NULs and a space or NUL terminator, or GNU base-256
(high bit set, a 64-bit big-endian value), so GNU tar's archives of files
of 8 GiB or more read without pax.
As root (euid 0), tar x restores owners from the archive's user and group
names when this system knows them (`getpwnam_r`/`getgrnam_r`, through
posix-at's `uid_raw`/`gid_raw`; the last name looked up is kept), else
from the numeric ids, as GNU tar and bsdtar do; as anyone else, files
belong to the runner. (`tests/units.bend` checks the lookups through the
core's fs layer; the root run itself is not tested here.)
`tar -tv` prints bsdtar's verbose listing: the mode as `ls` shows it, the
link count (0), the owner's name (else uid) and group's (else gid) in
columns that widen as bsdtar's do, the size (a device's `major,minor`),
the date as `ls -l` (local time, through posix-at's `ltime_raw`; the year
instead of the time when over half a year from now), the name, and `->
target` or `link to target`. A plain file listed with `v` is read through
the window (as tar x does) rather than one header at a time.
Our pax header names follow bsdtar's (`dirname/PaxHeader/basename`) except
where that name would start with gzip's magic bytes 31, 139 (a first
component starting with them): then it starts with `./`, so tar's own
gzip detection never misreads the archive.
A path, link, uname or gname that is not valid UTF-8 puts
`hdrcharset=BINARY` first in the pax records, as bsdtar does
(`tests/hdrcharset.sh` compares such heads with bsdtar's).
Headers that end past the window are read after a refill; an archive cut
inside one is "tar: unexpected end of archive" (exit 1), never a silent
end. The `TAR_ARGS` parser accepts up to
4096 words and stops as soon as the environment string ends. Bend's runtime
options go between `+RTS` and `-RTS` or in `BENDRTS`:
`./tar +RTS --threads 8 -RTS -czf out.tgz a b` or
`BENDRTS="--threads 8" ./tar -czf out.tgz a b`.

## Streaming

Creation reads each member's size before writing its header. Both tools
use pread to fill bounded batches directly from regular files.
A plain batch is written as it is; a gzip'd one is checked and compressed.
Base's `IO.thread_count` reads the effective native worker count (`+RTS --threads N`, or its detected
default; one in JavaScript). Each compression task owns at most
248 KiB, so incompressible output fits in its initial 256 KiB Array. The task
count is four times the worker count (capped at sixty), keeping an eight-worker
batch near 8 MiB while leaving enough independent work to balance uneven files
and heterogeneous cores. Bend writes a completed batch before allocating and
producing the next one and carries only the preceding 32 KiB dictionary between
batches.
The LZ77 matcher (gralha-deflate 0.1.0.1) chains on 4-byte hashes with a one-entry
3-byte table beside them, and extends a candidate only when its four bytes at the
start and at the best length both agree.
CRC-32 is updated incrementally in pure Bend. The default build checks
each batch with the slicing-by-8 tables in `crc32.bend` before compression.

Extraction and gzip'd listing stream, in one pass, like bsdtar: the archive
is read through a 1 MiB window (filled from the file a window at a time),
and gzip'd input is decoded into a 1 MiB output window by gzip-frame's
one-pass reader (`reader.bend`, over deflate's sliding-window inflater
`window.bend`), any number of members, each checked against its trailer as
it ends. A member's data is written as far as the window holds it, then
appended window by window; the window sizes are independent of archive size. Metadata and directory
state can grow with the number of entries. Damage (a bad CRC32 or ISIZE, bytes that are not gzip, a bad header,
a cut archive) is reported when it is read, with exit 1; files written
before it stay (a member's CRC is only known at its end). Plain listing of a
file fills one 512-byte header at a time and skips the payloads. Stdin
streams the same way, a window at a time (pipes cannot seek, so skipped
payloads are read and dropped). The inflater copies stored data and
backreferences four bytes at a time where possible, and uses a nine-bit
primary Huffman table with a canonical fallback for longer codes.
`tests/stream.sh TAR` extracts 2500 members of assorted sizes, archived by
bsdtar (pax) and by tar, plain, gzip'd and in 64 KiB gzip members.

## Optimized builds

`make` builds the default `tar` covered by `PROOF.bend`. For faster gzip
creation, build with Clang and its matching `llvm-profdata` (on macOS the
build also looks through `xcrun`).

    make tar-fast tar-c-fast
    ./tar-fast +RTS --threads 32 -RTS -cz6f out.tgz a b
    TAR_C_THREADS=32 ./tar-c-fast -cz6f twin.tgz a b

Both fast targets use profile-guided optimization by default. Training is local and
uses the compiler input as sample data. Try different worker counts on
your machine. C defaults to the online CPU count. `TAR_C_THREADS` sets the
worker limit, including the calling thread. Set both limits explicitly
when benchmarking, especially on hosts with CPU quotas.

For compressed batches larger than 248 KiB, `tar-fast` enables
`parcrc.bend` in a temporary build directory. Each worker checksums the
payload of its chunk, excluding the dictionary. The join tree combines
checksums in stream order using the length of the right subtree. This
path has byte comparison tests and is outside the default formal proofs.
Both twins use slicing-by-eight CRC and extend matches four bytes at
a time. Regular builds checksum each batch before compression. Both
fast builds use the same adjacent-pair tree for parallel checksums.
C dispatches leaves through a pthread pool, and the worker finishing
the second child combines each pair. Bend schedules the branches
through its native runtime. Both finish a batch before writing the
chunks in order. C reuses batch storage and worker scratch space.
Each batch shares one input buffer with up to 32 KiB of history.
Directory listings, hard links and pending directory metadata take
additional memory as the number of entries grows.

On extraction both twins use 1 MiB input and output windows and carry
32 KiB of history. They decode a batch of Huffman symbols sized for the
remaining input and output, using a nine-bit lookup followed by a
canonical code walk on misses. They refill the bit buffer to at least
25 bits and copy matches four bytes at a time when the distance allows.
The C implementation uses direct byte pointers and checks input bounds
even in the last partial window.

Use `make -B TAR_PGO=0 tar-fast tar-c-fast` for single-pass Clang builds.
Add `TAR_COMPACT=1` to cap both tools’ batches at 32 chunks. This fits each
input batch and its dictionary in 8 MiB and affects runs above eight
workers. Smaller batches can reduce throughput. Use `-B` when switching
settings because make does not track environment changes.

### Optional matching and checksum algorithms

Both fast builds accept two independent switches. Both default to off.
The Bend variants use ordinary U32 operations and compile with stock
Bend. The experimental compiler in `../bend2-tar-compiler` recognizes
two expression patterns in any module, regardless of function names.

- `TAR_MATCH8=1` extends matches by up to eight bytes per step. Bend
  compares two successive four-byte windows, skipping the second if
  the first differs or the length limit was reached. The compiler
  combines complementary shifts into one shift of a wider temporary.
  C loads eight bytes at once. Both count equal low bytes with trailing
  zeros and clamp the match length. The build applies `bench/match8.patch`
  to a temporary copy of the encoder.
- `TAR_HW_CRC=1` advances the reflected IEEE checksum over two words
  per iteration in each parallel chunk. The compiler recognizes a
  32-step polynomial recurrence and combines consecutive updates with
  the same polynomial. It can emit ARM CRC32 instructions for IEEE and
  Castagnoli polynomials when the target supports them. Stock Bend
  executes the bit loop, which can be much slower than the default
  table algorithm. The C twin also has a portable fallback.

Neither switch adds a base type or a new Base function. These variants
are outside the default archive proofs. To build and test both, run

    export BEND="bun $PWD/../bend2-tar-compiler/bend2/main.ts"
    make -B TAR_PGO=0 TAR_MATCH8=1 TAR_HW_CRC=1 tar-fast tar-c-fast
    make encoder-test differential-test

Use `make -B TAR_PGO=0 tar-fast tar-c-fast` to return to the default
algorithms. The benchmark runner accepts `--match8` and `--hw-crc`.

To record build time, binary size, peak RSS and compression times in one
JSON report, run from this directory with the Silesia corpus already in
place. Set `BEND` and `LIBS` to select compiler and library checkouts.
The runner builds in a temporary directory, uses one warmup and five
timed runs per level, checks gzip integrity and hashes every archive.
Add `--extract` to time extraction into fresh directories and compare
every decoded file with the corpus by SHA-256 outside the timed interval.
The runner defaults to single-pass Clang. Add `--pgo` to include training and
both Clang passes in the build measurement.

    python3 bench/resources.py bench/corpus/silesia --threads 32
    python3 bench/resources.py bench/corpus/silesia --threads 32 --compact
    python3 bench/resources.py bench/corpus/silesia --threads 32 --twin

`make encoder-test` compares compressed bytes at all ten levels.
Stored blocks split at batch boundaries, so compare level 0 with matching
worker counts. `make differential-test` exercises both build pairs on
directory traversal, output aliases, missing inputs, PAX defaults, batch
boundaries and truncated records. Exact EOF between records is accepted.
An incomplete header, payload or padding is an error.
`make sanitizer-test` repeats the CLI and DEFLATE boundary tests with
AddressSanitizer and UndefinedBehaviorSanitizer enabled for C.
`make smoke` compares the default archive with bsdtar and checks extraction.
See [BENCHMARKS.md](BENCHMARKS.md) for timings.

## The pure core

[core.bend](core.bend) imports pure modules for the filesystem model,
archive format and compression. [tar.bend](tar.bend) performs the I/O.

- `boot()` returns the first request and state. For each answer,
  `step(st, ans)` produces the next request and state. The native
  driver uses `depth() = 64n`, allowing up to 2^64 requests.
- The `Req` and `Ans` types in [core.bend](core.bend) define the full
  interface. For example, `QOpenAt` opens a path relative to a
  directory descriptor, `QPread` reads into an array, and `ARead`
  returns the array, error status and byte count. tar x and tar t open
  their archive once with `QOpenIn` (by name, read-only) and read it only
  through that descriptor with `QStatIn` (fstat: its size) and `QPreadIn`
  (pread); a failed or short read kills tar. The model answers `QOpenIn`
  with the fixed descriptor `afd() = 4294967294`, outside its descriptor
  table, and serves `QStatIn`/`QPreadIn` from the file's bytes as they
  were when it was opened.
- `run_create(w, roots, gz, level, threads)`: the same step against a
  model filesystem (`fs.bend`'s `World`: inodes with metadata, directories,
  symlinks, hard links, FIFOs, devices, users and groups; `fsm.bend` gives
  the *at() calls' meaning over it), answering tar c's standard output.
  `create_died` says whether it died; `create_stream` is the same run with
  tar c's limits off.
- `run_extract(bytes, gz, file, threads, w)`: `tar x -f file` (with
  `threads` threads) into the world `w`, answering the world it leaves;
  `bytes` are on the standard input, read when `file` is `-`; otherwise
  tar x reads `w`'s file of that name. `arch_put(w, file, bytes)` puts the
  bytes there (`arch_has` says they are). `extract_died`, `extract_done`,
  `extract_muts` (the names it changed), `x_trace` and `x_trace_w` (its
  requests and their answers) take the same arguments and look at the
  same run; `run_list(bytes, gz, file, threads)` is tar t. `cli_create` and `cli_extract` run from a command
  line instead.

`world.bend` holds the filesystem views and checks used by the laws (`view`,
`entries`, `expect`, `clear`, `fs_ok`, `rt_ok`, `create_ok`, `all_inside`,
`trace_ok`, `unpriv`, the command lines `c_args` and `x_args`).

## Laws

`LAWS.bend` states the tool's twelve laws in full; `PROOF.bend` proves all
of them using the files in `proof/`. They run `core.bend` against the
model filesystem, with gralha-ustar's
archive model and header reader as the specification of the bytes. Most
laws carry a size premise (`M.small_b`/`M.xsmall_b`: the world's counts
below the machine words' bounds) and, for tar c, that the roots are good
(`Wo.rt_ok`: a well-formed world, distinct single-component names that
exist in the current directory). tar c checks as it goes
(`Wo.create_ok`: every root exists; paths, link targets and owner names
at most 65536 bytes; the archive at most 2^62 bytes) under those premises.
The native CLI can report a missing root and continue with the other inputs.

- `tar_real`: tar c (cf, or czf at any level and thread count) of roots
  that did not die, then tar x into the world with the roots removed,
  gives the roots' trees back as `Wo.expect` sees them (as non-root: owned
  by the runner, devices dropped), from the standard input (`f` is `-`)
  or from a file `f` written with tar c's output (`Wo.in_ok`: a fresh
  single component of the current directory, as typed), with any thread
  count `xthreads` for tar x:
  `{Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}`.
- `tar_entries`: tar t lists the entries tar c saw, with their owner names:
  from the standard input or a file `f` (`Wo.in_ok(Tar.w_empty(), [], f)`),
  any `xthreads`:
  `{Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads) == Wo.entries(w, roots) : List<&2, Fs.Xe>}`.
- `tar_dies`: on a well-formed world whose walks end, tar c dies exactly
  when the check fails:
  `{Tar.create_died(w, roots, gz, level, threads) == Bool.not(Wo.create_ok(w, roots)) : Bool}`.
- `tar_check`: the same world, the check failed: tar c dies
  (`{Tar.create_died(w, roots, gz, level, threads) == True{} : Bool}`).
- `tar_dead_prefix`: for any world and names, a tar c that died left a
  prefix of the stream it was writing (the same run with the checks off):
  `{Wo.is_prefix(Tar.run_create(w, roots, gz, level, threads), Tar.create_stream(w, roots, gz, level, threads)) == True{} : Bool}`.
- `tar_total`: tar x of any bytes, plain or gzip'd, from any file name and
  with any thread count, into any world stops within its requests' bound:
  `{Tar.extract_done(bytes, gz, file, threads, w) == True{} : Bool}`.
- `tar_safe`: every change tar x makes, in any world, is inside the current
  directory and never through a symlink:
  `{Wo.all_inside(Tar.extract_muts(bytes, gz, file, threads, w)) == True{} : Bool}`.
- `tar_safe_any`: whatever the filesystem answers (races, any system),
  every request tar x makes is relative to the current directory or to a
  descriptor from an `O_DIRECTORY|O_NOFOLLOW` open of a safe component,
  opens never follow a symlink, `linkat` never follows, and writes go only
  to descriptors of `O_CREAT|O_EXCL` opens:
  `{Wo.trace_ok(Tar.x_trace(bytes, gz, file, threads, w, answers)) == True{} : Bool}`.
- `tar_unprivileged`: run as non-root, tar x makes no device and changes no
  owner: `{Wo.unpriv(Tar.x_trace_w(bytes, gz, file, threads, w)) == True{} : Bool}`.
- `tar_gz_bad`: gzip'd input that gralha-gzip-frame's SPEC calls damaged
  (`G.Damaged`: a member whose CRC-32 or ISIZE disagrees with its data,
  bytes that cannot begin a member, a CM that is not 8, a reserved FLG
  bit, an FHCRC header CRC16 that is not its header's; a truncated or
  malformed stream) makes tar x die, in any world:
  `{Tar.extract_died(bytes, gz, file, threads, w) == True{} : Bool}` (bytes
  and out shorter than 2^64, bytes are bytes, `Wo.gz_in(bytes, gz)`, and
  tar x finds the bytes where it reads: `Tar.arch_has(bytes, file, w)`). Changes made
  before the damage was read may remain.
- `tar_bad_header`: a header whose checksum fails (read as kind
  `Ustar.bad_kind()`) stops the walk there: nothing more is listed or
  made, the log of entries so far is all:
  `{Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Fs.Xe, files) : List<&2, Fs.Xe>}`.
- `tar_cli`: from the command line, `tar -c[z][v][1-9]f F roots` then
  `tar -x[z][v]f F` into the world tar c left with the roots removed gives
  the roots back as `tar_real` does. F is a fresh single component of the
  current directory (it takes a new inode, so the world has fewer than
  2^64 nodes), or `-`: the archive then goes to the standard output and
  comes back on the standard input. tar x runs with any thread count
  `xthreads`:
  `{Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xthreads), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}`.

The libraries are reached mostly through their laws (their `LAWS.bend`,
filled by their `PROOF.bend`): gralha-crc32's `segment_any` and `append`
give tar cz's CRC across its batches (`proof/cg2.bend`, `cg9b.bend`);
gralha-gzip-frame's `member` and `conforms_u64` give the gzip stream tar
cz writes and that it is a gzip of the archive (`cg1.bend`), `size_any`
its U64 size bound (`cg9b1.bend`), and `gzip` the model's tgz round trip
(`tgz.bend`); gralha-deflate's `compress_depth` (compress reads only the
packed bytes, at any depth with room: `cg2.bend`) and `stream_cons` (the
stream's bytes, batch by batch: `cg1.bend`); gralha-ustar's `read_head`,
`read_end_at` and `head_len` (tar x reads each member's header and the
trailer back from its window: `rl49.bend`), and `archive` and
`archive_bytes` (the tarball side of the tgz round trip: `tgz.bend`);
gralha-u64's `is_zero` (`cr29.bend`). Where no law fits, proofs import
the libraries' lemma files directly (files in gralha-ustar's,
gralha-gzip-frame's and gralha-deflate's `proof/`).
Generic Nat/list lemmas come from gralha-proof-kit (a lemma library by
design).

## Checking the proofs

Bend 2.0.40 reported `ALL PROOFS CHECK` for `PROOF.bend` on macOS with
the larger stack below. This took 16 min 37 s on a shared machine and
used about 9 GiB of resident memory nine minutes into the run. This was
the standard Bend checker. The separate `--verdict` kernel check was
not run.
For a quick check, `make check` builds the program and checks the pure
core without loading the complete proof tree.

    make proofs                      # bend PROOF.bend: ALL PROOFS CHECK
    # If Bend 2.0.40 overflows its stack on macOS, use a subshell
    (ulimit -s 65520 && BUN_JSC_maxPerThreadStackUsage=33554432 make proofs)

BendHub release 0.3.0.0 splits the sources across three packages to
fit the 16 MiB limit per package. The [build example](README.md#install)
only needs the first one and its runtime dependencies.

- `gralha-tar-tool` contains the driver, core and filesystem model.
- `gralha-tar-lemmas` contains the lemmas imported by `proof/wr1.bend`.
- `gralha-tar-proofs` contains the remaining proofs and all twelve laws.

Use `import gralha-tar-tool@0.3.0.0/core.bend as Tar` for the pure core
or `import gralha-tar-proofs@0.3.0.0/PROOF.bend as Proof` for the proofs.
The libraries’ `tools/publish-proved.sh` pins the same core for both.

The proofs need a Bend whose Base has
`Nat.mod.go` (bendlang/bend#2173, 2026-11-18; `bend update`).

## Additional tests

`make smoke` (above), `make integrity` (corrupted archives make
tar x and tar t exit 1), `tests/meta.sh TAR` (metadata round trips with
bsdtar and GNU tar both ways, byte identity, `-tv` as bsdtar's),
`tests/pax.sh TAR` (multi-MB pax groups with long linkpath/uname/ids/mtime,
GNU `L`/`K`, `g` before `x`, negative fractional mtimes, `-tv` of devices,
special modes and numeric owners), `tests/paxwin.py TAR` (pax headers of
33 KiB to 1 MiB late in the window, sizes that wrap in 32 bits, malformed
records: right listings, within a time limit; `tar-c` refuses the malformed
ones instead), `tests/cuts.py TAR` (archives cut where a header, data or
padding ends, listed and extracted from a file and from stdin: an error but
on a member boundary, as bsdtar; `tar-c` still fails it: it accepts a cut
after a pax or GNU header's data), `tests/hostile.sh TAR` (path safety),
`tests/hdrcharset.sh`, `tests/units.bend` (`bend tests/units.bend`: root owner lookups, the
gzip-magic pax name), `tests/big.sh TAR SCRATCH` (files past 4 and 8
GiB), `tests/model.sh TAR` (the model runs against the binary on a real
tree), `tests/compare.sh TAR_BINARY`, which archives a three-file world
(two gzip batches at one worker) with the binary and with `run_create` on
the same files as a model world (`tests/check.bend`), compares the
archives byte for byte, and checks tar_real's round trip on both, and,
compiled with `bend -o` and printing lists of 1s, `tests/threads.bend` and
`tests/threads_gz.bend` (2^30 workers: round trips and the same archive as
15 workers; a batch never passes its limit) and `tests/names.bend` and
`tests/names_magic.bend` (empty, high-byte, gzip-magic, long and too-long
names).
