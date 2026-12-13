# tar

Standalone repository: [nicolas-abril/bend2-tar-demo](https://github.com/nicolas-abril/bend2-tar-demo).
Extracted from `bend3-demos/tar` with its Git history.

Requires Bend 2.0.40 or newer (the `bend` CLI on `PATH`; tested on
bendlang/bend main 3d5bf43d) and a C compiler.
With a neighboring `bend2-core` checkout, use
`make BEND="bun ../bend2-core/bend2/main.ts"`.

A bsdtar-style archiver in Bend: create, list and extract ustar archives,
gzip'd or not, with a DEFLATE encoder (dynamic Huffman over LZ77) and
decoder written in Bend. All of it is a pure step machine, `core.bend`,
which imports the byte, CRC, DEFLATE, gzip and ustar layers of
[bend2-libs](https://github.com/nicolas-abril/bend2-libs) by relative path:
build with a `bend2-libs` checkout next to this directory.
`tar.bend` is only the driver: it performs each request of the
machine (a file's size, a fill of file bytes into an array, an append of
array bytes to the output, a print, ...) as one effect and feeds the
answer back. `Tar.run_create` and `Tar.run_extract` run the same step
against a pure world, so proofs about them are about the code this binary
runs. `tar.c` is the C twin of phase 1 (regular files only, ustar/pax
headers without metadata); it is frozen there and no longer compared:
`make smoke` now compares tar c's output with `bsdtar --no-mac-metadata
--no-xattrs -cf`, which it matches byte for byte for listed files. tar x
needs the posix-at effects (bend2-libs/posix-at): the JavaScript backend
has no *at() calls, so there tar x refuses to run.

The command line is bsdtar's spelling. With no arguments, it is read from
the `TAR_ARGS` environment variable instead:

    ./tar -czvf out.tgz a.txt b.txt
    ./tar -tzf out.tgz
    TAR_ARGS="-xvf in.tar" ./tar
    bend tar.bend -- -tzf out.tgz    # `--` ends bend's own options

Flags: `c` create, `x` extract, `t` list, `f FILE` (`-` for stdin/stdout),
`z` gzip, `v` verbose, `0`-`9` the gzip level (6 by default). Bytes ride
packed word arrays through `byte-words/io.bend`'s foreign effects. tar c
walks each named root, streaming one directory at a time, and archives
regular files, directories, symlinks, hard links and FIFOs with their
metadata, in bsdtar's header style; tar x restores them (`tests/meta.sh`
round-trips such a tree against bsdtar and GNU tar). A name over 100
bytes, or a first name starting with gzip's magic, goes in a pax extended
header (one `path=` record), as bsdtar writes; names are at most 65536
bytes. A file of 8 GiB or more gets a pax `size=` record, as bsdtar
writes.

tar x and tar t read pax extended headers (`x`) and GNU long-name and
long-link entries (`L`, `K`) of any size, streaming them through the
window when they do not fit it: a `path=` record or an `L` entry names
the next member, a `size=` record sizes it, and `linkpath=` (or a `K`
entry), `uname=`, `gname=`, `uid=`, `gid=`, `mtime=` (seconds and
nanoseconds; negative values as libarchive reads them: `-2.5` is -2 s
plus 0.5 s) and `SCHILY.devmajor=`/`devminor=` set its metadata, in the
order they come (an empty value keeps the header's field). Other records
and global pax headers (`g`) are skipped. A name or kept value is read up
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

Creation first takes every member's size, then builds the logical tar
stream in bounded batches: member contents enter a batch by fills (pread
into the array) and leave by appends, so no whole-archive array is built.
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
CRC-32 is updated incrementally in pure Bend (`crc32.bend`'s `fast`:
slicing-by-4 tables, four interleaved streams joined by a GF(2) shift), with
no foreign code.

Extraction and gzip'd listing stream, in one pass, like bsdtar: the archive
is read through a 1 MiB window (filled from the file a window at a time),
and gzip'd input is decoded into a 1 MiB output window by gzip-frame's
one-pass reader (`reader.bend`, over deflate's sliding-window inflater
`window.bend`), any number of members, each checked against its trailer as
it ends. A member's data is written as far as the window holds it, then
appended window by window; peak memory is a few MB whatever the archive's
size. Damage (a bad CRC32 or ISIZE, bytes that are not gzip, a bad header,
a cut archive) is reported when it is read, with exit 1; files written
before it stay (a member's CRC is only known at its end). Plain listing of a
file fills one 512-byte header at a time and skips the payloads. Stdin
streams the same way, a window at a time (pipes cannot seek, so skipped
payloads are read and dropped). The inflater copies stored data and
backreferences four bytes at a time where possible, and uses a nine-bit
primary Huffman table with a canonical fallback for longer codes.
`tests/stream.sh TAR` extracts 2500 members of assorted sizes, archived by
bsdtar (pax) and by tar, plain, gzip'd and in 64 KiB gzip members.

Speed, ratio and memory on the Silesia corpus against gzip, pigz and libdeflate
are in [BENCHMARKS.md](BENCHMARKS.md): gzip's ratio, zlib's speed on one thread,
4.8x gzip on 10 threads and 1.19x behind pigz at -6.

`make` builds `tar`; `make smoke` builds both, archives two files with each,
compares the archives byte for byte (the inputs fit one task), lists, extracts and compares the files.

## The pure core

`core.bend` imports only pure files (`byte-words/words.bend`,
`crc32/crc32.bend`, `deflate/deflate.bend`, `gzip-frame/gzip.bend`,
`ustar/ustar.bend`), so proofs may import it.

- `step(st, ans) -> Go{q, st}`: the answer to the last request in, the next
  request and state out. `boot()` is the first `Go`; a run at `depth()`
  makes at most 2^32 requests (depth d + 1 is depth d twice).
- Requests (`Req`), each one effect: `QArgs`, `QEnv`, `QThreads`, `QSize`,
  `QRead` (a whole file), `QFill` (n bytes of a file at an offset into an
  array), `QPut` (an array's bytes as a whole file), `QAppend` (an array's
  bytes appended to the output), `QSay`/`QPrint` (a line to stderr/stdout),
  `QDie`, `QDone`. Answers (`Ans`): `AGo`, `AArgs`, `AEnv`, `ANum`, `AData`,
  `AArr` (the array handed back).
- `run_create(w, roots, gz, level, threads)`: the same step against a
  model filesystem (`fs.bend`'s `World`: inodes with metadata, directories,
  symlinks, hard links, FIFOs, devices, users and groups; `fsm.bend` gives
  the *at() calls' meaning over it), answering tar c's standard output.
  `create_died` says whether it died; `create_stream` is the same run with
  tar c's limits off.
- `run_extract(bytes, gz, w)`: tar x of an archive's bytes on the standard
  input into the world `w`, answering the world it leaves; `extract_died`,
  `extract_done`, `extract_muts` (the names it changed), `x_trace` and
  `x_trace_w` (its requests and their answers) and `run_list` (tar t)
  look at the same run. `cli_create` and `cli_extract` run from a command
  line instead.

`world.bend` holds the model's views and checks the laws speak of (`view`,
`entries`, `expect`, `clear`, `fs_ok`, `rt_ok`, `create_ok`, `all_inside`,
`trace_ok`, `unpriv`, the command lines `c_args` and `x_args`).

## Laws

`LAWS.bend` states the tool's twelve laws in full; `PROOF.bend` proves all
of them from the files in `proof/`, over the real `core.bend` (not a
model of it) running against the model filesystem, with gralha-ustar's
archive model and header reader as the specification of the bytes. Most
laws carry a size premise (`M.small_b`/`M.xsmall_b`: the world's counts
below the machine words' bounds) and, for tar c, that the roots are good
(`Wo.rt_ok`: a well-formed world, distinct single-component names that
exist in the current directory). tar c checks as it goes
(`Wo.create_ok`: every root exists; paths, link targets and owner names
at most 65536 bytes; the archive at most 2^62 bytes) and dies at the
first failure, its output so far left behind.

- `tar_real`: tar c (cf, or czf at any level and thread count) of roots
  that did not die, then tar x into the world with the roots removed,
  gives the roots' trees back as `Wo.expect` sees them (as non-root: owned
  by the runner, devices dropped):
  `{Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}`.
- `tar_entries`: tar t lists the entries tar c saw, with their owner names:
  `{Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz) == Wo.entries(w, roots) : List<&2, Fs.Xe>}`.
- `tar_dies`: on a well-formed world whose walks end, tar c dies exactly
  when the check fails:
  `{Tar.create_died(w, roots, gz, level, threads) == Bool.not(Wo.create_ok(w, roots)) : Bool}`.
- `tar_check`: the same world, the check failed: tar c dies
  (`{Tar.create_died(w, roots, gz, level, threads) == True{} : Bool}`).
- `tar_dead_prefix`: for any world and names, a tar c that died left a
  prefix of the stream it was writing (the same run with the checks off):
  `{Wo.is_prefix(Tar.run_create(w, roots, gz, level, threads), Tar.create_stream(w, roots, gz, level, threads)) == True{} : Bool}`.
- `tar_total`: tar x of any bytes, plain or gzip'd, into any world stops
  within its requests' bound: `{Tar.extract_done(bytes, gz, w) == True{} : Bool}`.
- `tar_safe`: every change tar x makes, in any world, is inside the current
  directory and never through a symlink:
  `{Wo.all_inside(Tar.extract_muts(bytes, gz, w)) == True{} : Bool}`.
- `tar_safe_any`: whatever the filesystem answers (races, any system),
  every request tar x makes is relative to the current directory or to a
  descriptor from an `O_DIRECTORY|O_NOFOLLOW` open of a safe component,
  opens never follow a symlink, `linkat` never follows, and writes go only
  to descriptors of `O_CREAT|O_EXCL` opens:
  `{Wo.trace_ok(Tar.x_trace(bytes, gz, answers)) == True{} : Bool}`.
- `tar_unprivileged`: run as non-root, tar x makes no device and changes no
  owner: `{Wo.unpriv(Tar.x_trace_w(bytes, gz, w)) == True{} : Bool}`.
- `tar_gz_bad`: gzip'd input that gralha-gzip-frame's SPEC calls damaged
  (`G.Damaged`: a member whose CRC-32 or ISIZE disagrees with its data,
  bytes that cannot begin a member, a CM that is not 8, a reserved FLG
  bit, an FHCRC header CRC16 that is not its header's; a truncated or
  malformed stream) makes tar x die, in any world:
  `{Tar.extract_died(bytes, gz, w) == True{} : Bool}` (bytes and out
  shorter than 2^64, bytes are bytes, `Wo.gz_in(bytes, gz)`). Changes made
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
  comes back on the standard input:
  `{Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}`.

gralha-crc32 and gralha-gzip-frame are reached only through their laws
(their `LAWS.bend`, filled by their `PROOF.bend`): crc32's `fast`,
`segment` and `append` give tar cz's CRC across its batches
(`proof/crcb.bend`) and `keeps` the array it hands back (`gzb.bend`); gzip-frame's `member` gives
the gzip stream tar cz writes (`gzl6.bend`), and `gzip`, `verified_at`,
`rejected` and `size` the reading side (`tgz.bend`, `gx.bend`,
`xb.bend`). gralha-deflate is reached only through its laws too:
`compress_depth` (compress reads only the packed bytes, at any depth with
room: `gzm.bend`), `compress_parts` (a batch of at most 60 chunks gives
fewer than 64 parts: `pg5.bend`) and `stream_cons` (the stream's bytes,
batch by batch: `gzl4.bend`). gralha-ustar is reached only through its
laws as well: `read_header`, `read_pax` and `read_end` (header_at_x and
header_at read each member's header and the trailer back from the packed
archive: `wkx.bend`, `wk1.bend`), `head_len`, `record_len`, `padding` and
`padded` (a member's head and padding sizes: `wkx.bend`, `xm.bend`),
`head_bytes` (the head is bytes: `pd4.bend`, `xm.bend`), `head_magic`
(the archive does not start with gzip's magic: `xm.bend`), and `archive`
and `archive_bytes` (the model's tgz round trip: `tgz.bend`). No proof
here imports a library's `proof/` files. Generic Nat/list lemmas come from
gralha-proof-kit (a lemma library by design); `proof/md.bend` is the
members as Data, for the walk's inductions.
`proof/tgz.bend` also proves the model's tgz round trip from
gralha-gzip-frame's law `gzip`.

Check:

    make proofs                      # bend PROOF.bend: ALL PROOFS CHECK
    # on the cluster, from ../bend2-libs:
    BEND2=<stock bend2> bun tools/rchk.ts ../bend2-tar-demo/PROOF.bend

On BendHub the tool is `gralha-tar-tool`, published from `PACKAGE.bend` (the
proofs plus the IO driver `tar.bend`) by bend2-libs'
`tools/publish-proved.sh`, which rewrites the `../bend2-libs/<dir>/`
imports into the gralha packages; `import gralha-tar-tool@0.2.0.0/core.bend as
Tar` gives the pure core. Its proofs need a Bend whose Base has
`Nat.mod.go` (bendlang/bend#2173, 2026-11-18; `bend update`).

Tests: `make smoke` (above), `make integrity` (corrupted archives make
tar x and tar t exit 1), `tests/meta.sh TAR` (metadata round trips with
bsdtar and GNU tar both ways, byte identity, `-tv` as bsdtar's),
`tests/pax.sh TAR` (multi-MB pax groups with long linkpath/uname/ids/mtime,
GNU `L`/`K`, `g` before `x`, negative fractional mtimes, `-tv` of devices,
special modes and numeric owners), `tests/hostile.sh TAR` (path safety),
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
