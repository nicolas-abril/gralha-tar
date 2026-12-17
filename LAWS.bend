# The tar tool's laws (phase 2: all twelve proved by PROOF.bend). The
# real tool (core.bend) runs against a
# pure filesystem (fs.bend's World: inodes with metadata, directories,
# symlinks, hard links, FIFOs, devices; world.bend's views of it), over gralha-ustar's
# archive model (T.xmembers_ok) and header reader. PROOF.bend proves each
# with a def of the same name; `bend PROOF.bend` prints ALL PROOFS CHECK.
import Base
import ../bend2-libs/ustar/tar.bend as T
import ../bend2-libs/ustar/ustar.bend as Ustar
import ./core.bend as Tar
import ./fs.bend as Fs
import ./world.bend as Wo
import ./small.bend as M
import ./fsm.bend as Fm
import ../bend2-libs/gzip-frame/SPEC.bend as G
import ../bend2-libs/deflate/SPEC.bend as Sp
import ../bend2-libs/byte-words/lists.bend as BL
import ../bend2-libs/proof-kit/packed.bend as Pk
import ../bend2-libs/u64/u64.bend as U64

# tar c / tar x, the real tool (core.bend). tar c streams one directory
# at a time (children in byte order, symlinks never followed, hard links by
# inode, bsdtar's headers); it checks as it goes (Wo.create_ok: names and
# link targets at most 65536 bytes, the archive at most 2^62 bytes) and
# dies at the first failure, its output so far left behind. tar x makes
# every member below the current directory through *at() calls (never
# through a symlink it did not make), restores modes and mtimes exactly
# and owners as root, and skips '..' names.
#
# tar c (cf, or czf at any level and thread count) of roots (Wo.rt_ok:
# distinct single-component names that exist in the current directory)
# that did not die, then tar x into the world with the roots removed, gives
# the roots' trees back as Wo.expect sees them (as non-root: owned by the
# runner, devices dropped). tar x reads the archive from the standard input
# (f "-") or from a file f, a fresh single component of the current
# directory (Wo.in_ok; Tar.arch_put writes it there), with any number of
# threads (xthreads): a gzip'd file of 256 KiB to 512 MiB is decoded in
# parallel at any count but 1 ...
law tar_real:
  for w: Fs.World
  for roots: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {Wo.rt_ok(w, roots) == True{} : Bool}
  for alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool}
  for sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}
  for xthreads: U32
  for f: String
  for fo: {Wo.in_ok(w, roots, f) == True{} : Bool}
  {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}

# ... tar t lists the entries tar c saw, with owner names, the archive on
# the standard input or in a file, with any number of threads ...
law tar_entries:
  for w: Fs.World
  for roots: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {Wo.rt_ok(w, roots) == True{} : Bool}
  for alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool}
  for sm: {M.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}
  for xthreads: U32
  for f: String
  for fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}
  {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads) == Wo.entries(w, roots) : List<&2, Fs.Xe>}

# ... tar c dies exactly when the check fails ...
law tar_dies:
  for w: Fs.World
  for roots: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {Wo.fs_ok(w) == True{} : Bool}
  for we: {M.walks_end(w) == True{} : Bool}
  for sm: {M.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}
  {Tar.create_died(w, roots, gz, level, threads) == Bool.not(Wo.create_ok(w, roots)) : Bool}

# ... and when it fails (an fs_ok world whose every walk ends, within
# the machine-word bounds, as tar_dies) ...
law tar_check:
  for w: Fs.World
  for roots: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {Wo.fs_ok(w) == True{} : Bool}
  for we: {M.walks_end(w) == True{} : Bool}
  for sm: {M.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}
  for bad: {Wo.create_ok(w, roots) == False{} : Bool}
  {Tar.create_died(w, roots, gz, level, threads) == True{} : Bool}

# ... and a tar c that died left a prefix of the stream it was writing
# (Tar.create_stream: the same create with the checks off), for any world
# and names.
law tar_dead_prefix:
  for w: Fs.World
  for roots: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for dead: {Tar.create_died(w, roots, gz, level, threads) == True{} : Bool}
  {Wo.is_prefix(Tar.run_create(w, roots, gz, level, threads), Tar.create_stream(w, roots, gz, level, threads)) == True{} : Bool}

# tar x of any bytes, plain or gzip'd, into any world, with any number of
# threads, stops within its requests' bound. file is where it reads them:
# "-", the standard input (bytes), or any other name, w's file (whatever it
# holds, if it is there) ...
law tar_total:
  for bytes: List<&2, U32>
  for gz: Bool
  for file: String
  for threads: U32
  for w: Fs.World
  {Tar.extract_done(bytes, gz, file, threads, w) == True{} : Bool}

# ... and every change it makes is inside the current directory, never
# through a symlink (Wo.all_inside over the model's mutation log) ...
law tar_safe:
  for bytes: List<&2, U32>
  for gz: Bool
  for file: String
  for threads: U32
  for w: Fs.World
  {Wo.all_inside(Tar.extract_muts(bytes, gz, file, threads, w)) == True{} : Bool}

# ... whatever the filesystem answers (races, any system): every request
# is relative to the current directory or to a descriptor it got from an
# O_DIRECTORY|O_NOFOLLOW open of a safe component of one, opens never
# follow a symlink, linkat never follows, writes go only to descriptors of
# O_CREAT|O_EXCL opens (Wo.trace_ok). The list answers every call; w is
# only read for the archive file ...
law tar_safe_any:
  for bytes: List<&2, U32>
  for gz: Bool
  for file: String
  for threads: U32
  for w: Fs.World
  for answers: List<&1, Tar.Ans>
  {Wo.trace_ok(Tar.x_trace(bytes, gz, file, threads, w, answers)) == True{} : Bool}

# ... and as non-root it makes no device and changes no owner.
law tar_unprivileged:
  for bytes: List<&2, U32>
  for gz: Bool
  for file: String
  for threads: U32
  for w: Fs.World
  for nr: {U32.is_eq(Fs.euid(w), 0) == False{} : Bool}
  {Wo.unpriv(Tar.x_trace_w(bytes, gz, file, threads, w)) == True{} : Bool}

# A gzip'd archive that is damaged (no bytes, stray bytes after its
# members, a bad CRC32 or ISIZE, a bad header or header CRC; not a stream
# cut or corrupt inside) makes tar x die, in any world, with any number of
# threads, read from the standard input (file "-") or from a file that
# holds it when tar x starts (Tar.arch_has: tar x opens the file once and
# reads through that descriptor, so a member that replaces the file does
# not change what is read).
law tar_gz_bad:
  for bytes: List<&2, U32>
  for gz: Bool
  for out: List<&2, U32>
  for v: G.Damaged<bytes, out>
  for isb: {Sp.is_bytes(bytes) == True{} : Bool}
  for hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for gin: {Wo.gz_in(bytes, gz) == True{} : Bool}
  for file: String
  for threads: U32
  for w: Fs.World
  for has: {Tar.arch_has(bytes, file, w) == True{} : Bool}
  {Tar.extract_died(bytes, gz, file, threads, w) == True{} : Bool}

# A header with a bad checksum stops the walk there: nothing more is
# listed or made (the log of entries so far, Fs.Xe, is all).
law tar_bad_header:
  for fuel: Nat
  for f: Nat
  for a: Array<U32>
  for name: String
  for size: U64.U64
  for off: U32
  for n: U32
  for extract: Tar.Xs
  for verbose: Bool
  for files: List<&2, Fs.Xe>
  {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Fs.Xe, files) : List<&2, Fs.Xe>}

# The command line: tar c (-cf F or -czf F, any -v, any -1..-9) of roots,
# then tar x (-xf F or -xzf F, any -v) into the world tar c left with the
# roots removed, gives the roots back. F is a fresh single component of
# the current directory, or "-": the archive then goes to the standard
# output and comes back on the standard input (Tar.cli_out: tar c's
# standard output; the world's /dev/stdin is that stream). F takes a new
# inode, so the world has fewer than 2^64 nodes (hL). tar x runs with any
# number of threads (xthreads), as tar c does.
law tar_cli:
  for z: Bool
  for cv: Bool
  for k: Nat
  for xv: Bool
  for w: Fs.World
  for roots: List<&2, String>
  for threads: U32
  for f: String
  for ok: {Wo.rt_ok(w, roots) == True{} : Bool}
  for fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}
  for sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}
  for hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool}
  for alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool}
  for xthreads: U32
  {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xthreads), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
