# gralha tar's core: every decision a bsdtar-style tar makes, in plain
# Bend, as a step machine. step(st, ans) takes the answer to the last
# request and returns the next request with the new state; a request is
# one dumb effect (a file's size, fill n bytes of a file into an array,
# append bytes of an array to the output, write a file, print a line).
# The real tar (bend2-tar-demo/tar.bend) is a driver that performs each
# request and feeds the answer back; run_create and run_extract below run
# the same step against a pure world, so a proof about them is a proof
# about the code the binary runs.
#
# It imports no effects, directly or not: the command line, the manifest,
# the batch layout and limits, the ustar headers, padding and trailer, the
# CRC, the compression, the gzip frame and the dictionary carry are all
# here.
#
# Create (c, cz): the archive is produced into bounded batches
# (Ustar.Gsrc says where the stream stands); file contents enter a batch
# by fill requests and leave by append requests: plain, the batch itself;
# gzip'd, the batch's CRC and its deflate parts, with the batch's last
# 32 KiB carried as the next one's dictionary. Extract and list (x, t):
# the archive is read through a window, in one pass: a file's bytes are
# filled into it 1 MiB at a time, and gzip'd input is decoded into it by
# gzip-frame's one-pass reader, each member checked against its trailer as
# it ends. Each member becomes a write and appends (or a print) as its
# bytes come. A plain list of a file reads only the headers, by fills at
# their offsets; the standard input is read on in order, never whole.
# Sizes and offsets in the input are 64-bit (U64): any size below 2^64.
#
# Spelling notes: a def recurses only on itself and calls only defs above
# it, so a loop's decision rides in as a parameter its caller computes,
# and a stage that would loop back instead returns a request.
import Base
import ./parcrc.bend as Par
import ../bend2-libs/byte-words/words.bend as Words
import ../bend2-libs/crc32/crc32.bend as Crc32
import ../bend2-libs/deflate/deflate.bend as Deflate
import ../bend2-libs/gzip-frame/gzip.bend as Gzip
import ../bend2-libs/gzip-frame/reader.bend as Rr
import ../bend2-libs/ustar/ustar.bend as Ustar
import ../bend2-libs/u64/u64.bend as U64
import ../bend2-libs/ustar/hdr.bend as Hd
import ./hdr.bend as Hs
import ./fs.bend as Fs
import ./fsm.bend as M
import ./fst.bend as Ft

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def pick_s(c: Bool, a: String, b: String) -> String:
  match c:
    case True{}:
      a
    case False{}:
      b

# Words
# -----

# split at the first space: (word, rest); space says whether s starts with one
def word(s: String, acc: String, space: Bool) -> String & String:
  match s, space:
    case rest, True{}:
      (Ustar.srev(acc, ""), Ustar.sdrop(1n, rest))
    case SNil{}, False{}:
      (Ustar.srev(acc, ""), "")
    case SCon{h, t}, False{}:
      +t2 = t
      word(t2, SCon{h, acc}, Ustar.head_is(t2, 32))

# Keep the last word and stop once no unparsed input remains. Without the
# SNil branch, a generous safety bound would manufacture empty words up to the
# bound on every invocation.
def split(n: Nat, w: String & String) -> List<&2, String>:
  match n, w:
    case 0n, rest:
      []
    case 1n+p, (h, SNil{}):
      [h]
    case 1n+p, (h, SCon{x, xs}):
      +r : String = SCon{x, xs}
      h <> split(p, word(r, "", Ustar.head_is(r, 32)))

def head_empty(l: List<&2, String>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{h, t}:
      String.eq(h, "")

# drops the empty words; e says whether l starts with one
def nonempty(l: List<&2, String>, e: Bool) -> List<&2, String>:
  match l, e:
    case Nil{}, k:
      []
    case Con{h, t}, True{}:
      +t2 = t
      nonempty(t2, head_empty(t2))
    case Con{h, t}, False{}:
      +t2 = t
      h <> nonempty(t2, head_empty(t2))

def words(+s: String) -> List<&2, String>:
  +l = split(4096n, word(s, "", Ustar.head_is(s, 32)))
  nonempty(l, head_empty(l))

def path_pick(f: String, dash: Bool, dev: String) -> String:
  match dash:
    case True{}:
      dev
    case False{}:
      f

def path_in(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdin")

def path_out(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdout")

# Command line
# ------------
# mode 0 none, 1 create, 2 extract, 3 list, 4 bad; "-f" in file until the
# archive name fills it; level is gzip's 0-9, 6 unless a digit flag says

type Opts is Data:
  Opts{mode: U32, gz: Bool, verbose: Bool, file: String, level: U32}

def flag(o: Opts, c: Bool, x: Bool, t: Bool, z: Bool, v: Bool, f: Bool) -> Opts:
  match o, c, x, t, z, v, f:
    case Opts{mode, gz, verbose, file, level}, True{}, k1, k2, k3, k4, k5:
      Opts{1, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, True{}, k2, k3, k4, k5:
      Opts{2, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, True{}, k3, k4, k5:
      Opts{3, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, True{}, k4, k5:
      Opts{mode, True{}, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, True{}, k5:
      Opts{mode, gz, True{}, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, True{}:
      Opts{mode, gz, verbose, "-f", level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, False{}:
      Opts{4, gz, verbose, file, level}

def level_set(o: Opts, +l: U32) -> Opts:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      Opts{mode, gz, verbose, file, l}

def flag_digit(+c: U32, o: Opts, digit: Bool) -> Opts:
  match digit:
    case True{}:
      level_set(o, (c - 48 : U32))
    case False{}:
      flag(o, U32.is_eq(c, 99), U32.is_eq(c, 120), U32.is_eq(c, 116), U32.is_eq(c, 122), U32.is_eq(c, 118), U32.is_eq(c, 102))

def flags(s: String, o: Opts) -> Opts:
  match s:
    case SNil{}:
      o
    case SCon{Chr{c}, t}:
      +cc = c
      flags(t, flag_digit(cc, o, (cc >= 48 : U32) && (cc <= 57 : U32)))

def take_file(o: Opts, args: List<&2, String>, wants: Bool) -> Opts & List<&2, String>:
  match o, args, wants:
    case rest, more, False{}:
      (rest, more)
    case Opts{mode, gz, verbose, file, level}, Nil{}, True{}:
      (Opts{4, gz, verbose, "", level}, [])
    case Opts{mode, gz, verbose, file, level}, Con{h, t}, True{}:
      (Opts{mode, gz, verbose, h, level}, t)

def wants_file(o: Opts) -> Opts & Bool:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +f = file
      (Opts{mode, gz, verbose, f, level}, String.eq(f, "-f"))

def take_file_at(w: Opts & Bool, args: List<&2, String>) -> Opts & List<&2, String>:
  (o, wants) = w
  take_file(o, args, wants)

def strip_dash(s: String, dash: Bool) -> String:
  match s, dash:
    case SCon{h, t}, True{}:
      t
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

def parse(args: List<&2, String>) -> Opts & List<&2, String>:
  match args:
    case Nil{}:
      (Opts{4, False{}, False{}, "", 6}, [])
    case Con{h, t}:
      +s = h
      take_file_at(wants_file(flags(strip_dash(s, Ustar.head_is(s, 45)), Opts{0, False{}, False{}, "", 6})), t)

def args_list(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> args_list(t)

# The dictionary carry
# --------------------
# 8192 words from byte off of src into dst from word 0. Aligned, each word
# moves as is; else each word joins two source words, the high bytes of lo
# (lo / d, d = 2^sh) under the low bytes of hi (hi * m, m = 2^(32 - sh)),
# sh the offset's bit lane.

type Gc is Type:
  Gc{src: Array<U32>, dict: Array<U32>}

def cw_step(r: Array<U32> & U32, dst: Array<U32>, +k: U32) -> Gc:
  (s, v) = r
  Gc{s, Array.set(U32, dst, k, v)}

def cw_loop(n: Nat, st: Gc, +q: U32, +k: U32) -> Gc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Gc{s, t}:
      cw_loop(p, cw_step(Array.get(U32, s, (q + k : U32)), t, k), q, (k + 1 : U32))

type Cp is Type:
  Cp{src: Array<U32>, dst: Array<U32>, lo: U32}

def cs_step(r: Array<U32> & U32, dst: Array<U32>, +lo: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  (s, hi) = r
  +h = hi
  Cp{s, Array.set(U32, dst, k, (lo / d + h * m : U32)), h}

def cs_loop(n: Nat, st: Cp, +q: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cp{s, t, lo}:
      cs_loop(p, cs_step(Array.get(U32, s, (q + k + 1 : U32)), t, lo, k, d, m), q, (k + 1 : U32), d, m)

def cs_gc(st: Cp) -> Gc:
  match st:
    case Cp{s, t, lo}:
      Gc{s, t}

def cs_first(r: Array<U32> & U32, dst: Array<U32>, +q: U32, +sh: U32) -> Gc:
  (s, lo) = r
  cs_gc(cs_loop(8192n, Cp{s, dst, lo}, q, 0, U32.shln(1, U32.to_nat(sh)), U32.shln(1, U32.to_nat((32 - sh : U32)))))

def carry_go(src: Array<U32>, +off: U32, dst: Array<U32>, aligned: Bool) -> Gc:
  match aligned:
    case True{}:
      cw_loop(8192n, Gc{src, dst}, (off >> 2n : U32), 0)
    case False{}:
      cs_first(Array.get(U32, src, (off >> 2n : U32)), dst, (off >> 2n : U32), ((off .&. 3) << 3n : U32))

def carry_copy(src: Array<U32>, +off: U32, dst: Array<U32>) -> Gc:
  carry_go(src, off, dst, U32.is_eq((off .&. 3 : U32), 0))

def gc_pair(g: Gc) -> Array<U32> & Array<U32>:
  match g:
    case Gc{s, t}:
      (s, t)

# Batches
# -------
# Four chunks (deflate's parallel unit, 253952 bytes) per worker, at most
# 60 (clamped before multiplying, so no worker count wraps to 0), keep the
# current wave bounded while leaving enough independent work to balance
# heterogeneous cores and uneven input. A batch holds the 32 KiB
# dictionary and then the payload; plain batches hold no dictionary.

def batch_chunk_budget(+workers: U32) -> U32:
  +w = pick(U32.is_eq(workers, 0), 1, workers)
  pick(U32.is_gt(w, 15), 60, (w * 4 : U32))

def batch_depth(+chunks: U32) -> U32:
  Words.fit(31n, 0, (((32768 + chunks * 253952 : U32) + 3 : U32) / 4 + 3 : U32), False{})

def batch_cap(+depth: U32) -> U32:
  U32.shln(1, U32.to_nat(depth))

def batch_new(+depth: U32, +cap: U32) -> Words.Sink:
  Words.Sink{Array.new(U32, U32.to_nat(depth), 0), cap, 0}

# The machine
# -----------

# What the machine asks for: each is one effect.
#   QArgs: the command line (AArgs); QEnv: an environment variable (AEnv);
#   QThreads: the worker count (ANum).
#   QSize: a file's byte count, any size below 2^64 (ASize).
#   QFill: n bytes of file name from byte off into a from byte start; a
#     comes back (AArr).
#   QFillIn: up to n bytes of the standard input (name), from byte off of
#     it, into a from byte start: the machine asks its bytes in order, so
#     the input is read on where the last read stopped; a comes back with
#     the count read, below n only at the input's end (AData).
#   QOpenIn: the archive tar x and tar t read, opened once by its name (its
#     bytes) for reading, following symlinks: (kind, fd) (AKv). It is the
#     process's own input, not one of the extraction's fs calls (not in its
#     trace); the archive is then read through that descriptor, so it is
#     read as it was when opened, whatever tar x does to the name meanwhile.
#     The model's answer is the fixed afd(), outside the descriptor table
#     (see m_open_in); the machine uses whatever descriptor comes back.
#   QStatIn: fstat of the archive's descriptor fd (AStat; its size).
#   QPreadIn: pread of the archive's descriptor fd: n bytes from byte off
#     into a from byte start (ARead). The driver answers QStatIn and
#     QPreadIn as fstat and pread of fd; they are their own requests so the
#     model tells the archive's reads from tar c's QPread of its files by
#     the request, never by a descriptor number (a model descriptor can be
#     any number below 2^32 - 1, afd() among them).
#   QPut: a's n bytes from byte start, as the whole of file name (AArr).
#   QAppend: the same, appended to name ("/dev/stdout": the standard
#     output) (AArr).
#   QSay, QPrint: a line to stderr, stdout (AGo).
#   QDie: exit 1 with the line; QDone: exit 0.
#   QEntry: a member tar x is about to make (its header, pax values
#     applied): no effect (AGo); the model's runs log it (run_list).
type Req is Type:
  QArgs{}
  QEnv{name: String}
  QThreads{}
  QSize{name: String}
  QFill{name: String, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QFillIn{name: String, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QOpenIn{name: String}
  QStatIn{fd: U32}
  QPreadIn{fd: U32, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QPut{name: String, a: Array<U32>, start: U32, n: U32}
  QAppend{name: String, a: Array<U32>, start: U32, n: U32}
  QSay{line: String}
  QPrint{line: String}
  QDie{line: String}
  QDone{}
  QOpenAt{d: U32, name: String, fl: U32, mode: U32}
  QStatAt{d: U32, name: String, follow: U32}
  QReadDir{fd: U32}
  QReadLinkAt{d: U32, name: String}
  QPread{fd: U32, off: U64.U64, a: Array<U32>, start: U32, n: U32}
  QWrite{fd: U32, a: Array<U32>, start: U32, n: U32}
  QClose{fd: U32}
  QMkdirAt{d: U32, name: String, mode: U32}
  QUnlinkAt{d: U32, name: String, rmdir: U32}
  QSymlinkAt{target: String, d: U32, name: String}
  QLinkAt{od: U32, oname: String, d: U32, name: String}
  QMknodAt{d: U32, name: String, t: U32, mode: U32, maj: U32, min: U32}
  QFMeta{fd: U32, own: U32, uid: U32, gid: U32, mode: U32, mtime: U64.U64, ns: U32}
  QLMetaAt{d: U32, name: String, own: U32, uid: U32, gid: U32, setmode: U32, mode: U32, mtime: U64.U64, ns: U32}
  QWho{}
  QUserName{id: U32}
  QGroupName{id: U32}
  QUserId{name: String}
  QGroupId{name: String}
  QErrText{err: U32}
  QExit{code: U32, line: String}
  QLTime{t: U64.U64}
  QEntry{m: Hd.Mh}

type Ans is Type:
  AGo{}
  AArgs{args: List<String>}
  AEnv{r: Result<&1, &1, U32 & String, String>}
  ANum{n: U32}
  ASize{n: U64.U64}
  AData{r: Array<U32> & U32}
  AArr{a: Array<U32>}
  AKv{k: U32, v: U32}
  AStat{k: U32, v: U32, ws: List<U32>}
  ANames{err: U32, names: List<String>}
  AStr{err: U32, s: String}
  ARead{a: Array<U32>, err: U32, got: U32}
  AWr{a: Array<U32>, err: U32}
  AWho{euid: U32, egid: U32, umask: U32}
  AWords{ws: List<U32>}

# a create's settings: out is the archive's path, payload a batch's bytes;
# chk: tar c's limits checked (names and owner names of at most 65536
# bytes, the archive at most 2^62; off only in the model's create_stream)
type Cfg is Data:
  Cfg{gz: Bool, verbose: Bool, out: String, level: U32, depth: U32, cap: U32, payload: U32, chk: Bool}

def cfg_gz(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      gz

def cfg_verbose(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      verbose

def cfg_out(+c: Cfg) -> String:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      out

def cfg_level(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      level

def cfg_depth(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      depth

def cfg_cap(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      cap

def cfg_chk(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      chk

def cfg_payload(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload, chk}:
      payload

# what follows a gzip batch's parts: the trailer (the last batch), or the
# next batch, seeded with the carried dictionary words
type After is Type:
  KTrailer{crc: U32, total: U32}
  KNext{src: Ustar.Gsrc, dict: Array<U32>, crc: U32, total: U32}

# a pax or GNU value for the next member, read as a stream: w 1 linkpath
# (a pax linkpath= or a GNU 'K' long link), 2 uname, 3 gname, 4 mtime, 5
# uid, 6 gid, 7 SCHILY.devmajor, 8 SCHILY.devminor; s its bytes, reversed
type Kv is Data:
  Kv{w: U32, s: String}

# A pax or GNU header read as a stream (see "Pax and GNU headers" below):
# what is being read: a header (MHead), data skipped (MSkip: a 'g' or 'K'
# header's, or a malformed record's rest), a pax record's length (MLen),
# key (MKey), a path= value (MPath), a size= value (MSize), another
# value, skipped (MVal), or a GNU long name (MName)
type Md is Data:
  MHead{}
  MSkip{}
  MLen{}
  MKey{}
  MPath{}
  MSize{}
  MVal{}
  MName{}
  MKeep{}
  MLink{}

# The read's state: left of the header's data bytes, then pad bytes of
# padding; rl the record's bytes left (in MLen: its length so far, dg
# digits of it; in MSize, dg the value's digits); key the key so far,
# reversed (at most 16 bytes); path the name so far, reversed, pl its
# bytes, hp whether a name is set; size and hs the same for a size; err a
# reason to stop (0 none, 1 a name or value past 65536 bytes, 2 a bad
# size= value); kv the values kept, latest first (the one being read at
# its head)
type Mx is Data:
  Mx{md: Md, left: U64.U64, pad: U32, rl: U64.U64, dg: U32, key: String, path: String, pl: U32, hp: Bool, size: U64.U64, hs: Bool, err: U32, kv: List<&2, Kv>}

# Streaming extract and list: what the walk wants next, at offsets in the
# window (its first byte is 0): a header at t (WHead); the rest of a
# member's data, left bytes from t appended to name, the next header pad
# bytes after them (WData); the same, skipped (WSkip); the archive's end
# (WEnd: gzip'd input is read on to its end, every member checked); or a
# pax or GNU header's read at t (WMeta)
type Want is Type:
  WHead{t: U32}
  WData{fd: U32, m: Hd.Mh, left: U64.U64, t: U32, pad: U32}
  WSkip{left: U64.U64, t: U32, pad: U32}
  WEnd{}
  WMeta{m: Mx, t: U32}

# where the window's bytes come from: a file of size bytes (the window
# holds n bytes of it from its byte base), the standard input (n bytes
# from its byte base; eof: a read came back short), or gzip-frame's
# source over the archive (its output window holds n bytes; eof: every
# member is read and checked). A file is read through its descriptor fd;
# the gzip source's fd is in_fd() for the standard input
type Src is Type:
  CFile{n: U32, base: U64.U64, size: U64.U64, fd: U32}
  CIn{n: U32, base: U64.U64, eof: Bool, path: String}
  CGz{s: Rr.Gs, n: U32, eof: Bool, fd: U32}

# the gzip source's descriptor for the standard input (no descriptor is
# 2^32 - 1)
def in_fd() -> U32:
  4294967295

# The state between a request and its answer. dict is the bytes of
# dictionary at the head of the batch, crc the CRC of the payload so far
# and total its size (mod 2^32, as gzip's ISIZE); fuel bounds a batch's
# fill (as Ustar's fill); a walk's fuel is f (looks until its next
# yield) and o (yields left).
# Create's scan (see "Create, streaming" below)
# ---------------

# an lstat or fstat: type (1 regular, 2 directory, 3 symlink, 4 FIFO, 5
# char device, 6 block device, 7 socket), the 12 mode bits, ids, size,
# mtime (int64 seconds) and its nanoseconds, device and inode, link count,
# and the device numbers of a device
type Stt is Data:
  Stt{t: U32, mode: U32, uid: U32, gid: U32, size: U64.U64, mtime: U64.U64, ns: U32, dev: U64.U64, ino: U64.U64, nlink: U32, maj: U32, min: U32}

# a directory being archived: its descriptor, its members' prefix (its
# path and '/'), and the names left, sorted
type Fr is Data:
  Fr{fd: U32, pre: String, names: List<&2, String>}

# a file archived with more than one link: the next names of it are hard
# links to path
type Hl is Data:
  Hl{dev: U64.U64, ino: U64.U64, path: String, left: U32}

# a user's or group's name, cached
type Nm is Data:
  Nm{id: U32, name: String}

# The scan: the roots left (as given), the directories open (innermost
# first), the descriptor of the member last archived (closed before the
# next; 2^32 - 1 none), the hard links seen, the name caches, whether the
# leading-'/' warning was given, the output file's device and inode
# (not archived into itself), and a bound on the archive's bytes so far
# (each member's mcost)
type Sc is Data:
  Sc{roots: List<&2, String>, frames: List<&2, Fr>, open: U32, links: List<&2, Hl>, users: List<&2, Nm>, groups: List<&2, Nm>, warned: Bool, odev: U64.U64, oino: U64.U64, tot: U64.U64}

# A batch's context: the dictionary bytes at its head, the payload's CRC
# and size so far (mod 2^32), the stream's bytes before the batch, whether
# an error was reported (exit 2 at the end), the settings
type Bx is Data:
  Bx{dict: U32, crc: U32, total: U32, base: U64.U64, bad: Bool, cfg: Cfg}

# Where the archive stream stands: the next member is the scan's (CsNext);
# a member's head (its bytes h, len of them), its data from descriptor fd
# (size bytes; path for messages); data from at; padding; the end's zero
# blocks; done
type Cs is Type:
  CsNext{}
  CsHead{h: String, len: U32, fd: U32, size: U64.U64, path: String}
  CsData{fd: U32, size: U64.U64, at: U64.U64, path: String}
  CsPad{left: U32}
  CsZero{left: U32}
  CsDone{}

# a member waiting for its owner's names: its stat, path (a directory's
# ends in '/'), link, type byte and data descriptor
type Pm is Data:
  Pm{st: Stt, path: String, link: String, kind: U32, fd: U32}

# what a scan request's answer is for
type Sk is Type:
  KGo{}
  KStat{d: U32, name: String, path: String}
  KOpenF{path: String}
  KFstat{fd: U32, path: String}
  KOpenD{st: Stt, path: String}
  KReadD{st: Stt, fd: U32, path: String}
  KLink{st: Stt, path: String}
  KErr{line: String}
  KUser{pm: Pm}
  KGroup{pm: Pm, uname: String}
  KEmit{h: String, fd: U32, size: U64.U64, path: String}

# Extraction's state (the fs layer; see "Extract: the filesystem" below)
# ------------------

# a parent directory held open: its name (a component) and descriptor
type Pd is Data:
  Pd{name: String, fd: U32}

# a directory whose metadata waits for the end: its components, header,
# and the device and inode it had when made (the end pass skips a name
# that holds another file by then)
type Dm is Data:
  Dm{comps: List<&2, String>, m: Hd.Mh, dev: U64.U64, ino: U64.U64}

# a user or group name looked up (as root): the name, whether this
# system knows it, and its id
type Ic is Data:
  Ic{name: String, ok: Bool, id: U32}

# on: extracting (else listing); stk: the parents held open, innermost
# first; defer: the directories made (latest first); root: euid 0 (owners
# restored); bad: an entry was skipped or failed (exit 2 at the end);
# slash: the leading-'/' warning given; at: the offset in the window of
# the member's header group (its pax and GNU headers, if any, then its
# header; 2^32 - 1: the group was read as a stream, its values in kv); kv:
# the values a streamed group set; cu, cg: the last user and group names
# looked up; uw, gw: tar tv's column widths (owner; group and size), as
# bsdtar widens them; gk: the global ('g') pax values read so far, latest
# first, applied to every later member before its own
type Xs is Data:
  Xs{on: Bool, stk: List<&2, Pd>, defer: List<&2, Dm>, root: Bool, bad: Bool, slash: Bool, at: U32, kv: List<&2, Kv>, cu: Ic, cg: Ic, uw: U32, gw: U32, gk: List<&2, Kv>}

# a member being extracted: its header data; the parents still to open
# (outermost first); its last component; all its components; the parents
# held open to close first; its header's offset in the window; fin: a
# deferred directory's metadata at the end (all components are parents);
# raw: the name as archived (for messages); dev, ino: a deferred
# directory's (fin), else 0
type Mc is Data:
  Mc{m: Hd.Mh, todo: List<&2, String>, last: String, comps: List<&2, String>, pops: Nat, off: U32, fin: Bool, raw: String, dev: U64.U64, ino: U64.U64}

# what to go on with: the walk (window, source, fuel), or the end's
# deferred directories (the rest, then exit code and line)
type Cx is Type:
  CxWalk{a: Array<U32>, src: Src, f: Nat, o: U64.U64, v: Bool, off: U32, size: U64.U64, n: U32}
  CxFin{rest: List<&2, Dm>, code: U32, line: String, f: Nat, o: U64.U64}

# what an fs request's answer is for
type Xo is Type:
  XoSay{}
  XoClose{}
  XoOpenP{again: Bool}
  XoMkdirP{}
  XoFinal{}
  XoUnlink{rmdir: Bool}
  XoMeta{}
  XoErr{line: String}
  XoSkip{}
  XoLinkT{todo: List<&2, String>, tfds: List<&2, U32>, tlast: String}
  XoLink{tfds: List<&2, U32>}
  XoTClose{tfds: List<&2, U32>, ok: Bool, err: U32}
  XoUid{}
  XoGid{}
  XoDirSt{made: Bool}
  XoDir2{}
  XoFinSt{}

# the fs layer's next move: a request (and what its answer is for), the
# member done (its data, if any, skipped), or a regular file open to take
# its data
type Fx is Type:
  FxQ{q: Req, xo: Xo, mc: Mc, x: Xs}
  FxSkip{x: Xs}
  FxData{x: Xs, fd: U32, m: Hd.Mh}

# after a gzip batch's parts: the trailer, or the next batch from src with
# the carried dictionary
type Ka is Type:
  KaTrailer{}
  KaNext{src: Cs, dict: Array<U32>}

type St is Type:
  SArgs{}
  SEnv{}
  SThreads{names: List<&2, String>, gz: Bool, verbose: Bool, out: String, level: U32}
  SMan{name: String, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SManSay{rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SCreated{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SHead{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SFillW{fuel: Nat, more: Bool, src: Ustar.Gsrc, cap: U32, pos: U32, dict: U32, crc: U32, total: U32, cfg: Cfg}
  SPlainW{src: Ustar.Gsrc, done: Bool, cfg: Cfg}
  SParts{parts: List<&1, Words.Sink>, k: After, cfg: Cfg}
  SXIn{gz: Bool, extract: Xs, verbose: Bool}
  SWalk{fuel: Nat, a: Array<U32>, off: U32, size: U64.U64, n: U32, extract: Xs, verbose: Bool}
  SXSay{fuel: Nat, a: Array<U32>, name: String, off: U32, size: U64.U64, n: U32, extract: Xs, verbose: Bool}
  SXPut{fuel: Nat, off: U32, size: U64.U64, n: U32, extract: Xs, verbose: Bool}
  SLSize{fd: U32}
  SLFirst{fd: U32, n: U64.U64, got: U32}
  SLNext{o: U64.U64, off: U64.U64, fd: U32, n: U64.U64}
  SLHdr{o: U64.U64, off: U64.U64, fd: U32, n: U64.U64, got: U32}
  SXSize{gz: Bool, extract: Xs, verbose: Bool, fd: U32}
  SXFirst{gz: Bool, extract: Xs, verbose: Bool, fd: U32, size: U64.U64, k: U32}
  SOIn{st: St, src: Src, f: Nat, o: U64.U64}
  SLv{pre: String, t: U64.U64, post: String, k: St}
  SOArr{w: Want, src: Src, f: Nat, o: U64.U64, extract: Xs, verbose: Bool}
  SXa{mc: Mc, xo: Xo, x: Xs, a: Array<U32>, off: U32, size: U64.U64, n: U32, v: Bool}
  SXEnt{r: Fx, a: Array<U32>, off: U32, size: U64.U64, n: U32, v: Bool}
  SXEntW{r: Fx, k: Cx}
  SX{mc: Mc, xo: Xo, x: Xs, k: Cx}
  SXMeta{fd: U32, w: Want, a: Array<U32>, src: Src, f: Nat, o: U64.U64, x: Xs, v: Bool}
  SXClose{w: Want, a: Array<U32>, src: Src, f: Nat, o: U64.U64, x: Xs, v: Bool}
  SXStop{x: Xs, line: String, f: Nat, o: U64.U64}
  SXChk{gz: Bool, v: Bool, file: String}
  SXChk2{gz: Bool, v: Bool, file: String}
  SXWho{gz: Bool, v: Bool, file: String}
  SOIn2{w: Want, base: U64.U64, keep: U32, want: U32, path: String, f: Nat, o: U64.U64, extract: Xs, verbose: Bool}
  SOFeed{w: Want, s: Rr.Gs, start: U32, k: U32, fd: U32, f: Nat, o: U64.U64, extract: Xs, verbose: Bool}
  SOFeedIn{w: Want, s: Rr.Gs, off: U64.U64, start: U32, k: U32, path: String, f: Nat, o: U64.U64, extract: Xs, verbose: Bool}
  SOYield{w: Want, s: Rr.Gs, fd: U32, f: Nat, o: U64.U64, extract: Xs, verbose: Bool}
  SOWin{w: Want, a: Array<U32>, src: Src, o: U64.U64, extract: Xs, verbose: Bool}
  SORd{w: Want, q: Rr.Gq, fd: U32, o: U64.U64, extract: Xs, verbose: Bool}
  SXOpen{gz: Bool, extract: Xs, verbose: Bool}
  SLOpen{}
  SCrOut{rs: List<&2, String>, cfg: Cfg}
  SCrId{rs: List<&2, String>, cfg: Cfg}
  SCrHead{sc: Sc, bx: Bx}
  SScan{k: Sk, sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx}
  SCRead{fuel: Nat, more: Bool, src: Cs, cap: U32, pos: U32, n: U32, path: String, sc: Sc, bx: Bx}
  SCRd{fuel: Nat, more: Bool, src: Cs, a: Array<U32>, cap: U32, pos: U32, sc: Sc, bx: Bx}
  SCPlain{src: Cs, done: Bool, sc: Sc, bx: Bx}
  SCParts{parts: List<&1, Words.Sink>, k: Ka, sc: Sc, bx: Bx}
  SCTrail{bx: Bx}
  SEnd{}
  SDie{}

type Go is Type:
  Go{q: Req, st: St}

def finish() -> Go:
  Go{QDone{}, SEnd{}}

def die(+line: String) -> Go:
  Go{QDie{line}, SDie{}}

def usage() -> Go:
  die("usage: tar -{c|x|t}[zv0-9]f FILE [files..]")

# Create
# ------

# A batch's fill: the stream into ob up to limit bytes. It stops at the
# first member data (FNeed: a fill request, then the rest of the fill), or
# when the batch is full or the stream done (FFull). A header is written
# whole, so a pad goes on only when the header after it fits: the batch
# never passes limit. (When every batch so far ended on its size, headers
# sit at multiples of 512 past dict, as limit does, so this is the same
# test; a batch ended by its fuel mid-member shifts them.)
type Fs is Type:
  FNeed{fuel: Nat, more: Bool, src: Ustar.Gsrc, name: String, at: U64.U64, a: Array<U32>, start: U32, n: U32, cap: U32, pos: U32}
  FFull{bt: Ustar.Bt}

# A member's head goes in whole when it fits before limit (a pax head may
# not, though 512 bytes do); else the batch ends before it.
def head_src(fits: Bool, +nm: String, +sz: U64.U64, rest: List<&1, Ustar.Tm>) -> Ustar.Gsrc:
  match fits:
    case True{}:
      Ustar.GData{nm, sz, U64.zero(), rest}
    case False{}:
      Ustar.GFiles{Ustar.Tm{nm, sz} <> rest}

def head_put(fits: Bool, +nm: String, +sz: U64.U64, ob: Words.Sink) -> Words.Sink:
  match fits:
    case True{}:
      Words.put_str(Ustar.entry_head(nm, sz), ob)
    case False{}:
      ob

def fill_go(fuel: Nat, more: Bool, src: Ustar.Gsrc, ob: Words.Sink, +limit: U32) -> Fs:
  match fuel, more, src, ob:
    case f, m, Ustar.GDone{}, out:
      FFull{Ustar.Bt{Ustar.GDone{}, out, True{}}}
    case f, False{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 0n, True{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 1n+p, True{}, Ustar.GFiles{Nil{}}, out:
      fill_go(p, True{}, Ustar.GZero{1024}, out, limit)
    case 1n+p, True{}, Ustar.GFiles{Con{Ustar.Tm{name, size}, rest}}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +pp = pos
      +next = (pp + Ustar.entry_len(nm, sz) : U32)
      +fits = U32.is_le(next, limit)
      fill_go(p, Bool.and(fits, U32.is_lt(next, limit)), head_src(fits, nm, sz, rest), head_put(fits, nm, sz, Words.Sink{a, cap, pp}), limit)
    case 1n+p, True{}, Ustar.GData{name, size, at, rest}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +aa = at
      +pp = pos
      +take = U64.clamp(U64.sub(sz, aa), (limit - pp : U32))
      +next_at = U64.add_u32(aa, take)
      +next_pos = (pp + take : U32)
      FNeed{p, U32.is_lt(next_pos, limit), Ustar.gs_data_next(nm, sz, next_at, rest, U64.eq(next_at, sz)), nm, aa, a, pp, take, cap, next_pos}
    case 1n+p, True{}, Ustar.GPad{rest, left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_le((next_pos + 512 : U32), limit), Ustar.gs_pad_next(rest, next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)
    case 1n+p, True{}, Ustar.GZero{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_lt(next_pos, limit), Ustar.gs_zero_next(next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)

# the first of a gzip batch's parts (an empty write if there is none)
def emit_first(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts:
    case Nil{}:
      Go{QAppend{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SParts{[], k, cfg}}
    case Con{Words.Sink{a, cap, pos}, t}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, k, cfg}}

def batch_carry(g: Gc, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +total: U32, +cfg: Cfg) -> Go:
  match g:
    case Gc{a, dw}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), False{}), []), KNext{src, dw, crc, total}, cfg)

# the last batch compresses as final; another first carries its last
# 32 KiB, then compresses
def batch_fin(done: Bool, a: Array<U32>, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), True{}), []), KTrailer{crc, total}, cfg)
    case False{}:
      batch_carry(carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, crc, dd, nn, total, cfg)

def batch_gz(r: Array<U32> & U32, src: Ustar.Gsrc, done: Bool, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  (a, crc) = r
  batch_fin(done, a, src, crc, dd, nn, pp, total, cfg)

# a full batch: plain, it is the output; gzip'd, its payload (after dd
# bytes of dictionary) is checked and compressed
def batch_mode(gz: Bool, bt: Ustar.Bt, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match gz, bt:
    case False{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SPlainW{src, done, cfg}}
    case True{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      +pp = pos
      +nn = (pp - dict : U32)
      batch_gz(Crc32.fast(a, dict, nn, crc), src, done, dict, nn, pp, (total + nn : U32), cfg)

def fill_next(fs: Fs, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match fs:
    case FNeed{fuel, more, src, name, at, a, start, n, cap, pos}:
      Go{QFill{name, at, a, start, n}, SFillW{fuel, more, src, cap, pos, dict, crc, total, cfg}}
    case FFull{bt}:
      batch_mode(cfg_gz(cfg), bt, dict, crc, total, cfg)

def fill_start(src: Ustar.Gsrc, ob: Words.Sink, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  fill_next(fill_go(16384n, True{}, src, ob, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)

def trailer_go(ob: Words.Sink, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SEnd{}}

def seed_go(r: Array<U32> & Array<U32>, src: Ustar.Gsrc, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  (dw, dst) = r
  fill_start(src, Words.Sink{dst, cfg_cap(cfg), 32768}, 32768, crc, total, cfg)

# the next part; after the last, the trailer or the next batch
def parts_next(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts, k:
    case Con{Words.Sink{a, cap, pos}, t}, kk:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, kk, cfg}}
    case Nil{}, KTrailer{crc, total}:
      trailer_go(Gzip.trailer(Words.sink_new(), crc, total), cfg)
    case Nil{}, KNext{src, dw, crc, total}:
      seed_go(gc_pair(carry_copy(dw, 0, Array.new(U32, U32.to_nat(cfg_depth(cfg)), 0))), src, crc, total, cfg)

def plain_next(done: Bool, src: Ustar.Gsrc, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      finish()
    case False{}:
      fill_start(src, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def first_batch(members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  fill_start(Ustar.GFiles{members}, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def head_go(ob: Words.Sink, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SHead{members, cfg}}

# the archive's body: the gzip header first, if gzip'd
def begin_body(gz: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match gz:
    case True{}:
      head_go(Gzip.header(Words.sink_new(), cfg_level(cfg)), members, cfg)
    case False{}:
      first_batch(members, cfg)

# the output starts empty (the standard output is left as it is)
def begin(stdout: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match stdout:
    case True{}:
      begin_body(cfg_gz(cfg), members, cfg)
    case False{}:
      Go{QPut{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SCreated{members, cfg}}

# The check
# ---------
# Before anything is written, the manifest is checked: tar c dies (as for
# a missing file) on what it cannot archive faithfully. Each name must be
# safe (name_ok), at most 4096 bytes and named once, and the whole archive
# at most 2^62 bytes (so that no 64-bit count wraps, gzip'd or not; a
# POSIX file holds at most 2^63 - 1 bytes anyway).

# Names on extract: leading '/'s are dropped, and a name that is then
# empty or has a ".." component is not written (as bsdtar does), so every
# file written has a relative path inside the current directory.

# s without its leading '/'s; slash says whether s starts with one
def clean(s: String, slash: Bool) -> String:
  match s, slash:
    case SCon{h, t}, True{}:
      +t2 = t
      clean(t2, Ustar.head_is(t2, 47))
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

# the scan for a ".." component: 0 at a component's start, 1 after a "."
# there, 2 after "..", 3 inside any other component, 4 once one was seen
def dd_step(+st: U32, +c: U32) -> U32:
  pick(U32.is_eq(st, 4), 4, pick(U32.is_eq(c, 47), pick(U32.is_eq(st, 2), 4, 0), pick(U32.is_eq(c, 46), pick(U32.is_lt(st, 2), (st + 1 : U32), 3), 3)))

def dotdot(s: String, +st: U32) -> Bool:
  match s:
    case SNil{}:
      U32.is_eq(st, 2) || U32.is_eq(st, 4)
    case SCon{Chr{c}, t}:
      dotdot(t, dd_step(st, c))

def unsafe(+s: String) -> Bool:
  String.eq(s, "") || dotdot(s, 0)

# a name tar c takes: relative, not empty, no ".." component
def name_ok(+s: String) -> Bool:
  Bool.not(Ustar.head_is(s, 47)) && Bool.not(unsafe(s))

# whether s has at most n bytes
def fits(n: Nat, s: String) -> Bool:
  match n, s:
    case k, SNil{}:
      True{}
    case 0n, SCon{h, t}:
      False{}
    case 1n+p, SCon{h, t}:
      fits(p, t)

# whether s starts with gzip's magic 1f 8b
def magic(s: String) -> Bool:
  match s:
    case SCon{Chr{a}, SCon{Chr{b}, t}}:
      U32.is_eq(a, 31) && U32.is_eq(b, 139)
    case _:
      False{}

# a member the archive holds faithfully: a safe name (name_ok) of at most
# 4096 bytes (a longer name goes in a pax header); any size
def tm_ok(+name: String) -> Bool:
  Bool.and(name_ok(name), fits(4096n, name))

# 2^62, the largest archive tar c writes
def arch_cap() -> U64.U64:
  U64.U64{1073741824, 0}

# the bytes a member takes in the archive (its head, the data, its pad)
def member_cost(+name: String, +size: U64.U64) -> U64.U64:
  U64.add_u32(U64.add_u32(size, Ustar.entry_len(name, size)), Ustar.padding(size))

# the members' bytes so far, saturated at 2^62 + 1, so the count never
# wraps (a name is at most 4096 bytes here, its head at most 6144)
def tot_add(+tot: U64.U64, +name: String, +size: U64.U64) -> U64.U64:
  Bool.pick(U64.U64, Bool.or(U64.lt(arch_cap(), tot), U64.lt(arch_cap(), size)), U64.add_u32(arch_cap(), 1), U64.add(tot, member_cost(name, size)))

# room for an archive whose members take tot bytes: with its two zero
# blocks, at most 2^62 bytes (tot itself at most 2^62 too, so that the sum
# cannot wrap)
def room(+tot: U64.U64) -> Bool:
  Bool.and(U64.le(tot, arch_cap()), U64.le(U64.add_u32(tot, 1024), arch_cap()))

# the manifest checked (ok), its members put back in order
type Ck is Type:
  Ck{ok: Bool, members: List<&1, Ustar.Tm>}

# the checked manifest (a first name with gzip's magic goes in a pax
# header, so the archive never starts with it)
def ck_first(ms: List<&1, Ustar.Tm>, ok: Bool) -> Ck:
  Ck{ok, ms}

# n is none of xs
def unseen(+n: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(Bool.not(String.eq(n, x)), unseen(n, t))

# acc (the manifest, latest first) reversed onto ms, each member checked
# (and its name none of the later ones, seen), and the archive (the
# members and two zero blocks) at most 2^62 bytes
def ck_go(acc: List<&1, Ustar.Tm>, ms: List<&1, Ustar.Tm>, +seen: List<&2, String>, +tot: U64.U64, ok: Bool) -> Ck:
  match acc:
    case Nil{}:
      ck_first(ms, Bool.and(ok, room(tot)))
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      +sz = size
      ck_go(t, Ustar.Tm{nm, sz} <> ms, nm <> seen, tot_add(tot, nm, sz), Bool.and(Bool.and(tm_ok(nm), unseen(nm, seen)), ok))

# what is wrong with the manifest, for the message tar c dies with
def why_go(ms: List<&1, Ustar.Tm>, +seen: List<&2, String>, +tot: U64.U64) -> String:
  match ms:
    case Nil{}:
      pick_s(room(tot), "tar: internal: the manifest checks", "tar: the archive would be larger than 2^62 bytes")
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      +sz = size
      pick_s(name_ok(nm), pick_s(fits(4096n, nm), pick_s(unseen(nm, seen), why_go(t, nm <> seen, tot_add(tot, nm, sz)), "tar: " ++ nm ++ ": named twice"), "tar: " ++ nm ++ ": name longer than 4096 bytes"), "tar: " ++ nm ++ ": unsafe name (absolute, empty, or with a .. component)")

def why(ms: List<&1, Ustar.Tm>) -> String:
  match ms:
    case Nil{}:
      why_go([], [], U64.zero())
    case Con{Ustar.Tm{name, size}, t}:
      +nm = name
      why_go(Ustar.Tm{nm, size} <> t, [], U64.zero())

def man_go(ok: Bool, ms: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match ok:
    case True{}:
      begin(String.eq(cfg_out(cfg), "/dev/stdout"), ms, cfg)
    case False{}:
      die(why(ms))

def man_end(c: Ck, +cfg: Cfg) -> Go:
  match c:
    case Ck{ok, ms}:
      man_go(ok, ms, cfg)

# the manifest: each name's size, in order, before any output
def man_next(names: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match names:
    case Nil{}:
      man_end(ck_go(acc, [], [], U64.zero(), True{}), cfg)
    case Con{h, t}:
      +name = h
      Go{QSize{name}, SMan{name, t, acc, cfg}}

def man_got(verbose: Bool, +name: String, +size: U64.U64, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match verbose:
    case True{}:
      Go{QSay{"a " ++ name}, SManSay{rest, Ustar.Tm{name, size} <> acc, cfg}}
    case False{}:
      man_next(rest, Ustar.Tm{name, size} <> acc, cfg)

def create_cfg(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32, +threads: U32) -> Go:
  +chunks = batch_chunk_budget(threads)
  +depth = batch_depth(chunks)
  man_next(names, [], Cfg{gz, verbose, out, level, depth, batch_cap(depth), (chunks * 253952 : U32), True{}})

# tar c into out (a path; "/dev/stdout" for the standard output)
def create_start(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32) -> Go:
  Go{QThreads{}, SThreads{names, gz, verbose, out, level}}

# Create, streaming
# -----------------
# tar c walks its roots in order, each a whole tree in preorder, one
# directory at a time: a directory is opened (O_DIRECTORY | O_NOFOLLOW),
# its names read and sorted by their bytes, and its members archived one
# by one before the next name is looked at (no pre-scan: memory follows
# the depth and the widest directory, not the tree). Each name is
# lstat'ed (fstatat, no follow): symlinks are archived as such, never
# followed; regular files are opened O_NOFOLLOW and fstat'ed, and their
# data read from that descriptor; a non-directory with more than one link
# is a hard link to the first name archived for its (dev, ino); sockets
# are skipped with a message. Headers are bsdtar's (hdr.bend). The stream
# goes through the same bounded batches as before: a batch that meets
# CsNext pauses (CfScan) while the scan finds the next member.

def no_fd() -> U32:
  4294967295

def stt_zero() -> Stt:
  Stt{0, 0, 0, 0, U64.zero(), U64.zero(), 0, U64.zero(), U64.zero(), 0, 0, 0}

def stt_of(ws: List<U32>) -> Stt:
  match ws:
    case Con{t, Con{m, Con{u, Con{g, Con{sh, Con{sl, Con{mh, Con{ml, Con{ns, Con{dh, Con{dl, Con{ih, Con{il, Con{nl, Con{ma, Con{mi, r}}}}}}}}}}}}}}}}:
      Stt{t, m, u, g, U64.U64{sh, sl}, U64.U64{mh, ml}, ns, U64.U64{dh, dl}, U64.U64{ih, il}, nl, ma, mi}
    case _:
      stt_zero()

# A batch's fill: the stream into ob up to limit bytes. It stops at a
# member's data (CfNeed: a pread, then the rest of the fill), at the next
# member (CfScan: the scan, then the rest of the fill), or when the batch
# is full or the stream done (CfFull). A head goes in whole when it fits
# before limit, else the batch ends before it.
type Cf is Type:
  CfNeed{fuel: Nat, more: Bool, src: Cs, fd: U32, at: U64.U64, a: Array<U32>, start: U32, n: U32, cap: U32, pos: U32, path: String}
  CfScan{fuel: Nat, ob: Words.Sink}
  CfFull{src: Cs, ob: Words.Sink, done: Bool}

def cs_after(fits: Bool, +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String) -> Cs:
  match fits:
    case False{}:
      CsHead{h, len, fd, size, path}
    case True{}:
      Bool.pick(Cs, U64.is_zero(size), CsNext{}, CsData{fd, size, U64.zero(), path})

def cs_put(fits: Bool, +h: String, ob: Words.Sink) -> Words.Sink:
  match fits:
    case True{}:
      Words.put_str(h, ob)
    case False{}:
      ob

def cf_go(fuel: Nat, more: Bool, src: Cs, ob: Words.Sink, +limit: U32) -> Cf:
  match fuel, more, src, ob:
    case f, m, CsDone{}, out:
      CfFull{CsDone{}, out, True{}}
    case f, False{}, s, out:
      CfFull{s, out, False{}}
    case 0n, True{}, s, out:
      CfFull{s, out, False{}}
    case 1n+p, True{}, CsNext{}, out:
      CfScan{p, out}
    case 1n+p, True{}, CsHead{h, len, fd, size, path}, Words.Sink{a, cap, pos}:
      +hh = h
      +ll = len
      +pp = pos
      +next = (pp + ll : U32)
      +fits = U32.is_le(next, limit)
      cf_go(p, Bool.and(fits, U32.is_lt(next, limit)), cs_after(fits, hh, ll, fd, size, path), cs_put(fits, hh, Words.Sink{a, cap, pp}), limit)
    case 1n+p, True{}, CsData{fd, size, at, path}, Words.Sink{a, cap, pos}:
      +sz = size
      +aa = at
      +pp = pos
      +ff = fd
      +ph = path
      +take = U64.clamp(U64.sub(sz, aa), (limit - pp : U32))
      +next_at = U64.add_u32(aa, take)
      +next_pos = (pp + take : U32)
      CfNeed{p, U32.is_lt(next_pos, limit), Bool.pick(Cs, U64.eq(next_at, sz), CsPad{Ustar.padding(sz)}, CsData{ff, sz, next_at, ph}), ff, aa, a, pp, take, cap, next_pos, ph}
    case 1n+p, True{}, CsPad{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      cf_go(p, U32.is_lt(next_pos, limit), Bool.pick(Cs, U32.is_eq(next_left, 0), CsNext{}, CsPad{next_left}), Words.Sink{a, cap, next_pos}, limit)
    case 1n+p, True{}, CsZero{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      cf_go(p, U32.is_lt(next_pos, limit), Bool.pick(Cs, U32.is_eq(next_left, 0), CsDone{}, CsZero{next_left}), Words.Sink{a, cap, next_pos}, limit)

# the fill's limit for a batch with dict bytes of dictionary
def bx_limit(+bx: Bx) -> U32:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      (dict + cfg_payload(cfg) : U32)

def bx_cfg(+bx: Bx) -> Cfg:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      cfg

def bx_bad(+bx: Bx) -> Bx:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      Bx{dict, crc, total, base, True{}, cfg}

# the end's zero blocks: two, and to the standard output (plain) as many
# more as make the stream a multiple of 10240 bytes (bsdtar's blocking;
# a file is not padded, as bsdtar does)
def zeros(+bx: Bx, +pos: U32) -> U32:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      +tot = U64.add_u32(U64.add_u32(base, (pos - dict : U32)), 1024)
      +r = Ustar.divr(tot, 10240)
      (1024 + pick(String.eq(cfg_out(cfg), "/dev/stdout") && Bool.not(cfg_gz(cfg)) && Bool.not(U32.is_eq(r, 0)), (10240 - r : U32), 0) : U32)

def fr_nil(xs: List<&2, Fr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def s_nil(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def sc_done(+sc: Sc) -> Bool:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      U32.is_eq(open, no_fd()) && fr_nil(frames) && s_nil(roots)

def sc_open(+sc: Sc) -> U32:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      open

def sc_frames_of(+sc: Sc) -> List<&2, Fr>:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      frames

def sc_roots_of(+sc: Sc) -> List<&2, String>:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      roots

def sc_warned(+sc: Sc) -> Bool:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      warned

def sc_set_open(+sc: Sc, +fd: U32) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, fd, links, users, groups, warned, odev, oino, tot}

def sc_set_frames(+sc: Sc, fs: List<&2, Fr>) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, fs, open, links, users, groups, warned, odev, oino, tot}

def sc_set_roots(+sc: Sc, rs: List<&2, String>) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{rs, frames, open, links, users, groups, warned, odev, oino, tot}

def sc_set_warned(+sc: Sc) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}

# a root's path in the archive: leading '/'s dropped (bsdtar warns), a
# trailing '/' dropped ("d/" archives as "d/" and "d/f")
def drop_lead(s: String, slash: Bool) -> String:
  match s, slash:
    case SCon{h, t}, True{}:
      +t2 = t
      drop_lead(t2, Ustar.head_is(t2, 47))
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

def root_path(+b: String) -> String:
  +p = drop_lead(b, Ustar.head_is(b, 47))
  +r = drop_lead(Ustar.srev(p, ""), Ustar.head_is(Ustar.srev(p, ""), 47))
  Bool.pick(String, String.eq(r, ""), ".", Ustar.srev(r, ""))

# the scan's next request: close the last member's descriptor; a finished
# directory's; lstat the next name of the innermost directory, or the next
# root (its bytes; warning once about a leading '/')
def sc_root(warn: Bool, +b: String, rt: List<&2, String>, +sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  match warn:
    case True{}:
      Go{QSay{"tar: Removing leading '/' from member names"}, SScan{KGo{}, sc_set_warned(sc), fuel, ob, bx}}
    case False{}:
      Go{QStatAt{4294967295, b, 0}, SScan{KStat{4294967295, b, root_path(b)}, sc_set_roots(sc, rt), fuel, ob, bx}}

def sc_roots(rs: List<&2, String>, +sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  match rs:
    case Nil{}:
      die("tar: internal: the scan is done")
    case Con{r, rt}:
      +b = r
      sc_root(Bool.and(Ustar.head_is(b, 47), Bool.not(sc_warned(sc))), b, rt, sc, fuel, ob, bx)

def sc_names(ns: List<&2, String>, +fd: U32, +pre: String, rest: List<&2, Fr>, +sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  match ns:
    case Nil{}:
      Go{QClose{fd}, SScan{KGo{}, sc_set_frames(sc, rest), fuel, ob, bx}}
    case Con{n, nt}:
      +nm = n
      Go{QStatAt{fd, nm, 0}, SScan{KStat{fd, nm, pre ++ nm}, sc_set_frames(sc, Fr{fd, pre, nt} <> rest), fuel, ob, bx}}

def sc_frames(frames: List<&2, Fr>, +sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  match frames:
    case Con{Fr{fd, pre, ns}, rest}:
      sc_names(ns, fd, pre, rest, sc, fuel, ob, bx)
    case Nil{}:
      sc_roots(sc_roots_of(sc), sc, fuel, ob, bx)

def sc_next_go(closed: Bool, +sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  match closed:
    case False{}:
      Go{QClose{sc_open(sc)}, SScan{KGo{}, sc_set_open(sc, no_fd()), fuel, ob, bx}}
    case True{}:
      sc_frames(sc_frames_of(sc), sc, fuel, ob, bx)

def sc_next(+sc: Sc, fuel: Nat, ob: Words.Sink, bx: Bx) -> Go:
  sc_next_go(U32.is_eq(sc_open(sc), no_fd()), sc, fuel, ob, bx)

def bx_dict(+bx: Bx) -> U32:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      dict

def bx_crc(+bx: Bx) -> U32:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      crc

def bx_total(+bx: Bx) -> U32:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      total

def bx_is_bad(+bx: Bx) -> Bool:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      bad

# the batch's nn payload bytes out: CRC and totals updated
def bx_after(+bx: Bx, +c: U32, +nn: U32) -> Bx:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      Bx{dict, c, (total + nn : U32), U64.add_u32(base, nn), bad, cfg}

def bx_set_dict(+bx: Bx, +d: U32) -> Bx:
  match bx:
    case Bx{dict, crc, total, base, bad, cfg}:
      Bx{d, crc, total, base, bad, cfg}

def cr_out(+bx: Bx) -> String:
  cfg_out(bx_cfg(bx))

# a gzip batch's parts, the first (an empty write if there is none)
def cb_first(parts: List<&1, Words.Sink>, k: Ka, sc: Sc, +bx: Bx) -> Go:
  match parts:
    case Nil{}:
      Go{QAppend{cr_out(bx), Array.new(U32, 2n, 0), 0, 0}, SCParts{[], k, sc, bx}}
    case Con{Words.Sink{a, cap, pos}, t}:
      Go{QAppend{cr_out(bx), a, 0, pos}, SCParts{t, k, sc, bx}}

def cb_carry(g: Gc, src: Cs, +dd: U32, +nn: U32, sc: Sc, +bx: Bx) -> Go:
  match g:
    case Gc{a, dw}:
      cb_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(bx_cfg(bx)), False{}), []), KaNext{src, dw}, sc, bx)

# the last batch compresses as final; another first carries its last
# 32 KiB, then compresses
def cb_fin(done: Bool, a: Array<U32>, src: Cs, +dd: U32, +nn: U32, +pp: U32, sc: Sc, +bx: Bx) -> Go:
  match done:
    case True{}:
      cb_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(bx_cfg(bx)), True{}), []), KaTrailer{}, sc, bx)
    case False{}:
      cb_carry(carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, dd, nn, sc, bx)

def cb_gz(r: Array<U32> & U32, src: Cs, done: Bool, +dd: U32, +nn: U32, +pp: U32, sc: Sc, +bx: Bx) -> Go:
  (a, crc) = r
  cb_fin(done, a, src, dd, nn, pp, sc, bx_after(bx, crc, nn))

# The parallel build computes a CRC on each compression worker. Leave
# stored streams and single chunks on the original path.
def cb_join(b: Par.Batch, k: Ka, +nn: U32, sc: Sc, +bx: Bx) -> Go:
  match b:
    case Par.Batch{parts, +crc, +shift}:
      +c = (Par.mul(shift, bx_crc(bx)) .^. crc : U32)
      cb_first(Deflate.parts_list(parts, []), k, sc, bx_after(bx, c, nn))

def cb_tree(a: Array<U32>, +dd: U32, +nn: U32, final: Bool, k: Ka, sc: Sc, +bx: Bx) -> Go:
  +level = cfg_level(bx_cfg(bx))
  cb_join(Par.tree(Deflate.batch_chunks(a, dd, nn, final), Deflate.cf_of(level)), k, nn, sc, bx)

def cb_next(g: Gc, src: Cs, +dd: U32, +nn: U32, sc: Sc, +bx: Bx) -> Go:
  match g:
    case Gc{a, dw}:
      cb_tree(a, dd, nn, False{}, KaNext{src, dw}, sc, bx)

def cb_select(parallel: Bool, a: Array<U32>, src: Cs, done: Bool, +dd: U32, +nn: U32, +pp: U32, sc: Sc, +bx: Bx) -> Go:
  match parallel:
    case False{}:
      cb_gz(Crc32.fast(a, dd, nn, bx_crc(bx)), src, done, dd, nn, pp, sc, bx)
    case True{}:
      match done:
        case True{}:
          cb_tree(a, dd, nn, True{}, KaTrailer{}, sc, bx)
        case False{}:
          cb_next(carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, dd, nn, sc, bx)

# a full batch out: plain, as it is; gzip'd, its payload checked and
# compressed
def cb_mode(gz: Bool, src: Cs, ob: Words.Sink, done: Bool, sc: Sc, +bx: Bx) -> Go:
  match gz, ob:
    case False{}, Words.Sink{a, cap, pos}:
      +pp = pos
      Go{QAppend{cr_out(bx), a, 0, pp}, SCPlain{src, done, sc, bx_after(bx, bx_crc(bx), pp)}}
    case True{}, Words.Sink{a, cap, pos}:
      +pp = pos
      +dd = bx_dict(bx)
      +nn = (pp - dd : U32)
      cb_select(Par.enabled() && U32.is_gt(nn, 253952) && U32.is_ne(cfg_level(bx_cfg(bx)), 0), a, src, done, dd, nn, pp, sc, bx)

# the end's zero blocks into the batch
def cf_zero(fuel: Nat, ob: Words.Sink, +bx: Bx) -> Cf:
  match ob:
    case Words.Sink{a, cap, pos}:
      +pp = pos
      cf_go(fuel, True{}, CsZero{zeros(bx, pp)}, Words.Sink{a, cap, pp}, bx_limit(bx))

# the end's fill: it fills the zero blocks (or what fits) and ends the batch
def cf_end(cf: Cf, sc: Sc, +bx: Bx) -> Go:
  match cf:
    case CfFull{src, ob, fin}:
      cb_mode(cfg_gz(bx_cfg(bx)), src, ob, fin, sc, bx)
    case _:
      die("tar: internal: the end's zero blocks")

# the fill's request: a member's data read, the scan, or the batch out (at
# the scan's end, the zero blocks go in first)
def cf_next(cf: Cf, +sc: Sc, +bx: Bx, done: Bool) -> Go:
  match cf, done:
    case CfNeed{fuel, more, src, fd, at, a, start, +n, cap, pos, path}, d:
      Go{QPread{fd, at, a, start, n}, SCRead{fuel, more, src, cap, pos, n, path, sc, bx}}
    case CfScan{fuel, ob}, False{}:
      sc_next(sc, fuel, ob, bx)
    case CfScan{fuel, ob}, True{}:
      cf_end(cf_zero(fuel, ob, bx), sc, bx)
    case CfFull{src, ob, fin}, d:
      cb_mode(cfg_gz(bx_cfg(bx)), src, ob, fin, sc, bx)

# the fill resumed (fuel renewed: the scan between is bounded on its own)
def cr_resume(src: Cs, ob: Words.Sink, +sc: Sc, +bx: Bx) -> Go:
  cf_next(cf_go(16384n, True{}, src, ob, bx_limit(bx)), sc, bx, sc_done(sc))

# the end: exit 2 if an error was reported (as GNU tar), else 0
def cr_finish(+bx: Bx) -> Go:
  Bool.pick(Go, bx_is_bad(bx), Go{QExit{2, "tar: Exiting with failure status due to previous errors"}, SDie{}}, finish())

def cr_plain_next(done: Bool, src: Cs, +sc: Sc, +bx: Bx) -> Go:
  match done:
    case True{}:
      cr_finish(bx)
    case False{}:
      +c = bx_cfg(bx)
      cr_resume(src, batch_new(cfg_depth(c), cfg_cap(c)), sc, bx)

def cr_seed(r: Array<U32> & Array<U32>, src: Cs, +sc: Sc, +bx: Bx) -> Go:
  (dw, dst) = r
  cr_resume(src, Words.Sink{dst, cfg_cap(bx_cfg(bx)), 32768}, sc, bx_set_dict(bx, 32768))

def cr_trailer(ob: Words.Sink, +bx: Bx) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cr_out(bx), a, 0, pos}, SCTrail{bx}}

def cr_parts_next(parts: List<&1, Words.Sink>, k: Ka, +sc: Sc, +bx: Bx) -> Go:
  match parts, k:
    case Con{Words.Sink{a, cap, pos}, t}, kk:
      Go{QAppend{cr_out(bx), a, 0, pos}, SCParts{t, kk, sc, bx}}
    case Nil{}, KaTrailer{}:
      cr_trailer(Gzip.trailer(Words.sink_new(), bx_crc(bx), bx_total(bx)), bx)
    case Nil{}, KaNext{src, dw}:
      cr_seed(gc_pair(carry_copy(dw, 0, Array.new(U32, U32.to_nat(cfg_depth(bx_cfg(bx))), 0))), src, sc, bx)

# a pread answered: short (the file shrank) or failed, a warning, the
# bytes missing left zero
def cr_read(ok: Bool, fuel: Nat, more: Bool, src: Cs, a: Array<U32>, +cap: U32, +pos: U32, +path: String, +sc: Sc, +bx: Bx) -> Go:
  match ok:
    case True{}:
      cf_next(cf_go(fuel, more, src, Words.Sink{a, cap, pos}, bx_limit(bx)), sc, bx, sc_done(sc))
    case False{}:
      Go{QSay{"tar: " ++ path ++ ": file shrank or could not be read; padding with zeros"}, SCRd{fuel, more, src, a, cap, pos, sc, bx_bad(bx)}}

# The members
# -----------

def sc_cont(+sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  cf_next(CfScan{fuel, ob}, sc, bx, sc_done(sc))

# an error on path: reported with errno's text; the member skipped, the
# exit status set
def sc_err(+path: String, +what: String, +err: U32, sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  Go{QErrText{err}, SScan{KErr{"tar: " ++ path ++ ": " ++ what ++ ": "}, sc, fuel, ob, bx_bad(bx)}}

# the type byte of a stat's type
def pm_kind(+t: U32) -> U32:
  pick(U32.is_eq(t, 1), 48, pick(U32.is_eq(t, 2), 53, pick(U32.is_eq(t, 3), 50, pick(U32.is_eq(t, 4), 54, pick(U32.is_eq(t, 5), 51, 52)))))

type Fnd is Data:
  Fnd{found: Bool, name: String}

def nm_head_is(xs: List<&2, Nm>, +id: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Nm{i, n}, t}:
      U32.is_eq(i, id)

def nm_look(xs: List<&2, Nm>, +id: U32, hit: Bool) -> Fnd:
  match xs, hit:
    case Con{Nm{i, n}, t}, True{}:
      Fnd{True{}, n}
    case Nil{}, h:
      Fnd{False{}, ""}
    case Con{h, t}, False{}:
      +t2 = t
      nm_look(t2, id, nm_head_is(t2, id))

def nm_find(+xs: List<&2, Nm>, +id: U32) -> Fnd:
  nm_look(xs, id, nm_head_is(xs, id))

def hl_head_is(xs: List<&2, Hl>, +dev: U64.U64, +ino: U64.U64) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Hl{d, i, p, l}, t}:
      U64.eq(d, dev) && U64.eq(i, ino)

def hl_look(xs: List<&2, Hl>, +dev: U64.U64, +ino: U64.U64, hit: Bool) -> Fnd:
  match xs, hit:
    case Con{Hl{d, i, p, l}, t}, True{}:
      Fnd{True{}, p}
    case Nil{}, h:
      Fnd{False{}, ""}
    case Con{h, t}, False{}:
      +t2 = t
      hl_look(t2, dev, ino, hl_head_is(t2, dev, ino))

def sc_users(+sc: Sc) -> List<&2, Nm>:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      users

def sc_groups(+sc: Sc) -> List<&2, Nm>:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      groups

def sc_links(+sc: Sc) -> List<&2, Hl>:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      links

def sc_add_user(+sc: Sc, +id: U32, +n: String) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, links, Nm{id, n} <> users, groups, warned, odev, oino, tot}

def sc_add_group(+sc: Sc, +id: U32, +n: String) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, links, users, Nm{id, n} <> groups, warned, odev, oino, tot}

def sc_add_link(+sc: Sc, +dev: U64.U64, +ino: U64.U64, +p: String, +left: U32) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, Hl{dev, ino, p, left} <> links, users, groups, warned, odev, oino, tot}

# a recorded link used once more: its count of links still to come drops,
# and at zero it is forgotten (libarchive's tar link resolver: a name
# seen again after all links is archived afresh)
def hl_use(xs: List<&2, Hl>, +dev: U64.U64, +ino: U64.U64, hit: Bool) -> List<&2, Hl>:
  match xs, hit:
    case Con{Hl{d, i, p, l}, t}, True{}:
      +l2 = l
      +t2 = t
      Bool.pick(List<&2, Hl>, U32.is_le(l2, 1), t2, Hl{d, i, p, (l2 - 1 : U32)} <> t2)
    case Nil{}, h:
      []
    case Con{h, t}, False{}:
      +t2 = t
      h <> hl_use(t2, dev, ino, hl_head_is(t2, dev, ino))

def sc_use_link(+sc: Sc, +dev: U64.U64, +ino: U64.U64) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, hl_use(links, dev, ino, hl_head_is(links, dev, ino)), users, groups, warned, odev, oino, tot}

def sc_push(+sc: Sc, +f: Fr) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, f <> frames, open, links, users, groups, warned, odev, oino, tot}

def sc_self(+sc: Sc, +st: Stt) -> Bool:
  match sc, st:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      U64.eq(dev, odev) && U64.eq(ino, oino)

def pm_uid(+pm: Pm) -> U32:
  match pm:
    case Pm{st, path, link, kind, fd}:
      match st:
        case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          uid

def pm_gid(+pm: Pm) -> U32:
  match pm:
    case Pm{st, path, link, kind, fd}:
      match st:
        case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          gid

# the member's header, and its data (a regular file's) into the stream
def cr_emit(+h: String, +fd: U32, +size: U64.U64, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  cf_next(cf_go(16384n, True{}, CsHead{h, Hd.slen(h), fd, size, path}, ob, bx_limit(bx)), sc, bx, sc_done(sc))

def pm_out(v: Bool, +h: String, +fd: U32, +size: U64.U64, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match v:
    case True{}:
      Go{QSay{"a " ++ path}, SScan{KEmit{h, fd, size, path}, sc, fuel, ob, bx}}
    case False{}:
      cr_emit(h, fd, size, path, sc, fuel, ob, bx)

# A member's bytes in the archive, bounded from the lengths of its path,
# link, owner names (each at most 65536 here) and its size: at most 4096
# bytes of headers (the pax header block, the records past those strings'
# bytes, padding, the ustar header) and the data with its padding
def mcost(+lp: U32, +ll: U32, +lu: U32, +lg: U32, +size: U64.U64) -> U64.U64:
  U64.add(U64.from_u32((4096 + lp + ll + lu + lg : U32)), U64.add_u32(size, 511))

# the bound so far with one more member, saturated at 2^62 + 1
def tot_next(+tot: U64.U64, +size: U64.U64, +cost: U64.U64) -> U64.U64:
  Bool.pick(U64.U64, Bool.or(U64.lt(arch_cap(), tot), U64.lt(arch_cap(), size)), U64.add_u32(arch_cap(), 1), U64.add(tot, cost))

# tar c's limits: a path, link, or owner name past 65536 bytes (tar x
# would refuse it), or an archive past 2^62 bytes, kills the run (its
# output so far left behind)
def pm_check(chk: Bool, ok: Bool, rm: Bool, +h: String, +ff: U32, +sz: U64.U64, +ph: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match chk, ok, rm:
    case True{}, False{}, r:
      die("tar: " ++ ph ++ ": a name, link or owner name longer than 65536 bytes")
    case True{}, True{}, False{}:
      die("tar: the archive would be larger than 2^62 bytes")
    case c, o, r:
      pm_out(cfg_verbose(bx_cfg(bx)), h, ff, sz, ph, sc, fuel, ob, bx)

def sc_tot(+sc: Sc) -> U64.U64:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      tot

def sc_set_tot(+sc: Sc, +t: U64.U64) -> Sc:
  match sc:
    case Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Sc{roots, frames, open, links, users, groups, warned, odev, oino, t}

# whether the four strings are at most 65536 bytes each
def str4_ok(+a: String, +b: String, +c: String, +d: String) -> Bool:
  fits(65536n, a) && fits(65536n, b) && fits(65536n, c) && fits(65536n, d)

def pm_emit(pm: Pm, +un: String, +gn: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match pm:
    case Pm{st, path, link, kind, fd}:
      match st:
        case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          +k = kind
          +sz = Bool.pick(U64.U64, U32.is_eq(k, 48), size, U64.zero())
          +ph = path
          +lk = link
          +ff = fd
          +t2 = tot_next(sc_tot(sc), sz, mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(un), Hd.slen(gn), sz))
          pm_check(cfg_chk(bx_cfg(bx)), str4_ok(ph, lk, un, gn), room(t2), Hd.head(Hd.Mh{ph, k, mode, uid, gid, sz, mtime, ns, un, gn, lk, maj, min}), ff, sz, ph, sc_set_open(sc_set_tot(sc, t2), ff), fuel, ob, bx)

# the owner's names, from the caches or asked
def pm_ids(fu: Fnd, fg: Fnd, +pm: Pm, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match fu, fg:
    case Fnd{False{}, a}, g:
      Go{QUserName{pm_uid(pm)}, SScan{KUser{pm}, sc, fuel, ob, bx}}
    case Fnd{True{}, un}, Fnd{False{}, b}:
      Go{QGroupName{pm_gid(pm)}, SScan{KGroup{pm, un}, sc, fuel, ob, bx}}
    case Fnd{True{}, un}, Fnd{True{}, gn}:
      pm_emit(pm, un, gn, sc, fuel, ob, bx)

def pm_go(+pm: Pm, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  pm_ids(nm_find(sc_users(sc), pm_uid(pm)), nm_find(sc_groups(sc), pm_gid(pm)), pm, sc, fuel, ob, bx)

# a hard link: a non-directory with more than one link whose (dev, ino)
# was archived before becomes a link to that name; the first is recorded
def pm_hl(f: Fnd, many: Bool, +st: Stt, +path: String, +link: String, +kind: U32, +fd: U32, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match f, many:
    case Fnd{True{}, p}, m:
      match st:
        case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          pm_go(Pm{Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, p, 49, fd}, sc_use_link(sc, dev, ino), fuel, ob, bx)
    case Fnd{False{}, p}, True{}:
      match st:
        case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          pm_go(Pm{Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, link, kind, fd}, sc_add_link(sc, dev, ino, path, (nlink - 1 : U32)), fuel, ob, bx)
    case Fnd{False{}, p}, False{}:
      pm_go(Pm{st, path, link, kind, fd}, sc, fuel, ob, bx)

def pm_link(+st: Stt, +path: String, +link: String, +kind: U32, +fd: U32, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match st:
    case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      +many = Bool.not(U32.is_eq(kind, 53)) && U32.is_lt(1, nlink)
      pm_hl(Bool.pick(Fnd, many, hl_look(sc_links(sc), dev, ino, hl_head_is(sc_links(sc), dev, ino)), Fnd{False{}, ""}), many, st, path, link, kind, fd, sc, fuel, ob, bx)

# a name lstat'ed: by its type, opened (a file, a directory), read (a
# symlink), skipped (a socket), or archived
def sk_type_go(r: Bool, dr: Bool, sy: Bool, so: Bool, +t: U32, +st: Stt, +d: U32, +name: String, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match r, dr, sy, so:
    case True{}, b, c, e:
      Go{QOpenAt{d, name, 81, 0}, SScan{KOpenF{path}, sc, fuel, ob, bx}}
    case False{}, True{}, c, e:
      Go{QOpenAt{d, name, 49, 0}, SScan{KOpenD{st, path}, sc, fuel, ob, bx}}
    case False{}, False{}, True{}, e:
      Go{QReadLinkAt{d, name}, SScan{KLink{st, path}, sc, fuel, ob, bx}}
    case False{}, False{}, False{}, True{}:
      Go{QSay{"tar: " ++ path ++ ": socket ignored"}, SScan{KGo{}, sc, fuel, ob, bx}}
    case False{}, False{}, False{}, False{}:
      pm_link(st, path, "", pm_kind(t), no_fd(), sc, fuel, ob, bx)

def sk_type(+t: U32, +st: Stt, +d: U32, +name: String, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  sk_type_go(U32.is_eq(t, 1), U32.is_eq(t, 2), U32.is_eq(t, 3), U32.is_eq(t, 7), t, st, d, name, path, sc, fuel, ob, bx)

def stt_t(+st: Stt) -> U32:
  match st:
    case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      t

def stt_dev(+st: Stt) -> U64.U64:
  match st:
    case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      dev

def stt_ino(+st: Stt) -> U64.U64:
  match st:
    case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      ino

def sk_stat(ok: Bool, +d: U32, +name: String, +path: String, +v: U32, ws: List<U32>, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match ok:
    case False{}:
      sc_err(path, "Cannot stat", v, sc, fuel, ob, bx)
    case True{}:
      +st = stt_of(ws)
      sk_type(stt_t(st), st, d, name, path, sc, fuel, ob, bx)

def sk_fstat(ok: Bool, self: Bool, +fd: U32, +path: String, +v: U32, +st: Stt, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match ok, self:
    case False{}, s:
      sc_err(path, "Cannot stat", v, sc_set_open(sc, fd), fuel, ob, bx)
    case True{}, True{}:
      Go{QSay{"tar: " ++ path ++ ": Can't add archive to itself"}, SScan{KGo{}, sc_set_open(sc, fd), fuel, ob, bx}}
    case True{}, False{}:
      pm_link(st, path, "", 48, fd, sc, fuel, ob, bx)

def sk_openf(ok: Bool, +v: U32, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match ok:
    case True{}:
      Go{QStatAt{v, "", 0}, SScan{KFstat{v, path}, sc, fuel, ob, bx}}
    case False{}:
      sc_err(path, "Cannot open", v, sc, fuel, ob, bx)

def sk_opend(ok: Bool, st: Stt, +v: U32, +path: String, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match ok:
    case True{}:
      Go{QReadDir{v}, SScan{KReadD{st, v, path}, sc, fuel, ob, bx}}
    case False{}:
      sc_err(path, "Cannot open directory", v, sc, fuel, ob, bx)

def sk_link(ok: Bool, +st: Stt, +path: String, +s: String, +e: U32, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match ok:
    case True{}:
      pm_link(st, path, s, 50, no_fd(), sc, fuel, ob, bx)
    case False{}:
      sc_err(path, "Cannot readlink", e, sc, fuel, ob, bx)

# a scan request's answer
def sk_step(k: Sk, ans: Ans, +sc: Sc, fuel: Nat, ob: Words.Sink, +bx: Bx) -> Go:
  match k, ans:
    case KGo{}, a:
      sc_cont(sc, fuel, ob, bx)
    case KStat{d, name, path}, AStat{k2, v, ws}:
      sk_stat(U32.is_eq(k2, 0), d, name, path, v, ws, sc, fuel, ob, bx)
    case KOpenF{path}, AKv{k2, v}:
      sk_openf(U32.is_eq(k2, 0), v, path, sc, fuel, ob, bx)
    case KFstat{fd, path}, AStat{k2, v, ws}:
      +st = stt_of(ws)
      sk_fstat(U32.is_eq(k2, 0), sc_self(sc, st), fd, path, v, st, sc, fuel, ob, bx)
    case KOpenD{st, path}, AKv{k2, v}:
      sk_opend(U32.is_eq(k2, 0), st, v, path, sc, fuel, ob, bx)
    case KReadD{st, fd, path}, ANames{err, names}:
      +ph = path
      +dp = ph ++ "/"
      pm_link(st, dp, "", 53, no_fd(), sc_push(sc, Fr{fd, dp, Hs.sort(names)}), fuel, ob, bx)
    case KLink{st, path}, AStr{err, s}:
      +e = err
      sk_link(U32.is_eq(e, 0), st, path, s, e, sc, fuel, ob, bx)
    case KErr{line}, AStr{err, s}:
      Go{QSay{line ++ s}, SScan{KGo{}, sc, fuel, ob, bx}}
    case KUser{pm}, AStr{err, s}:
      +p = pm
      pm_go(p, sc_add_user(sc, pm_uid(p), s), fuel, ob, bx)
    case KGroup{pm, un}, AStr{err, +s}:
      +p = pm
      pm_emit(p, un, s, sc_add_group(sc, pm_gid(p), s), fuel, ob, bx)
    case KEmit{h, fd, size, path}, AGo{}:
      cr_emit(h, fd, size, path, sc, fuel, ob, bx)
    case k2, a:
      die("tar: internal: a scan answer the machine did not ask for")

# The start: the output made (a file: emptied, then its device and inode
# taken, so it is not archived into itself), the gzip header, the first
# batch
def cr_gzhead(ob: Words.Sink, sc: Sc, +bx: Bx) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cr_out(bx), a, 0, pos}, SCrHead{sc, bx}}

def cr_body(gz: Bool, +sc: Sc, +cfg: Cfg) -> Go:
  match gz:
    case True{}:
      cr_gzhead(Gzip.header(Words.sink_new(), cfg_level(cfg)), sc, Bx{0, 0, 0, U64.zero(), False{}, cfg})
    case False{}:
      cr_resume(CsNext{}, batch_new(cfg_depth(cfg), cfg_cap(cfg)), sc, Bx{0, 0, 0, U64.zero(), False{}, cfg})

def sc_new(rs: List<&2, String>, +dev: U64.U64, +ino: U64.U64) -> Sc:
  Sc{rs, [], no_fd(), [], [], [], False{}, dev, ino, U64.zero()}

def roots_bytes(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      Hs.utf8(h) <> roots_bytes(t)

def cr_begin(stdout: Bool, rs: List<&2, String>, +cfg: Cfg) -> Go:
  match stdout:
    case True{}:
      cr_body(cfg_gz(cfg), sc_new(rs, U64.zero(), U64.zero()), cfg)
    case False{}:
      Go{QPut{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SCrOut{rs, cfg}}

def cr_cfg(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32, +threads: U32) -> Go:
  +chunks = batch_chunk_budget(threads)
  +depth = batch_depth(chunks)
  cr_begin(String.eq(out, "/dev/stdout"), roots_bytes(names), Cfg{gz, verbose, out, level, depth, batch_cap(depth), (chunks * 253952 : U32), True{}})

def cr_out_st(st: Stt, rs: List<&2, String>, +cfg: Cfg) -> Go:
  match st:
    case Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      cr_body(cfg_gz(cfg), sc_new(rs, dev, ino), cfg)

def cr_out_id(ok: Bool, rs: List<&2, String>, ws: List<U32>, +cfg: Cfg) -> Go:
  match ok:
    case True{}:
      cr_out_st(stt_of(ws), rs, cfg)
    case False{}:
      cr_body(cfg_gz(cfg), sc_new(rs, U64.zero(), U64.zero()), cfg)

# A name's bytes decoded as UTF-8 for printing (a byte that starts no
# valid sequence stays a character of its own)
def u8cont(+s: String, +i: Nat) -> Bool:
  +c = Ustar.sat(s, i)
  (c >= 128 : U32) && (c <= 191 : U32)

def u8in(+c: U32, +lo: U32, +hi: U32) -> Bool:
  (c >= lo : U32) && (c <= hi : U32)

def u8two(+s: String) -> Bool:
  u8in(Ustar.sat(s, 0n), 194, 223) && u8cont(s, 1n)

def u8three(+s: String) -> Bool:
  u8in(Ustar.sat(s, 0n), 224, 239) && u8cont(s, 1n) && u8cont(s, 2n)

def u8four(+s: String) -> Bool:
  u8in(Ustar.sat(s, 0n), 240, 244) && u8cont(s, 1n) && u8cont(s, 2n) && u8cont(s, 3n)

def u8d(fuel: Nat, s: String, +acc: String, two: Bool, three: Bool, four: Bool) -> String:
  match fuel, s, two, three, four:
    case 0n, z, a, b, c:
      Ustar.srev(acc, "")
    case 1n+q, SNil{}, a, b, c:
      Ustar.srev(acc, "")
    case 1n+q, SCon{Chr{c0}, t0}, True{}, b, d:
      +c = c0
      +t = t0
      +r = Ustar.sdrop(1n, t)
      +cp = (((c .&. 31 : U32) << 6n : U32) .|. (Ustar.sat(t, 0n) .&. 63 : U32) : U32)
      u8d(q, r, SCon{Chr{cp}, acc}, u8two(r), u8three(r), u8four(r))
    case 1n+q, SCon{Chr{c0}, t0}, False{}, True{}, d:
      +c = c0
      +t = t0
      +r = Ustar.sdrop(2n, t)
      +cp = ((((c .&. 15 : U32) << 12n : U32) .|. ((Ustar.sat(t, 0n) .&. 63 : U32) << 6n : U32) : U32) .|. (Ustar.sat(t, 1n) .&. 63 : U32) : U32)
      u8d(q, r, SCon{Chr{cp}, acc}, u8two(r), u8three(r), u8four(r))
    case 1n+q, SCon{Chr{c0}, t0}, False{}, False{}, True{}:
      +c = c0
      +t = t0
      +r = Ustar.sdrop(3n, t)
      +cp = (((((c .&. 7 : U32) << 18n : U32) .|. ((Ustar.sat(t, 0n) .&. 63 : U32) << 12n : U32) : U32) .|. ((Ustar.sat(t, 1n) .&. 63 : U32) << 6n : U32) : U32) .|. (Ustar.sat(t, 2n) .&. 63 : U32) : U32)
      u8d(q, r, SCon{Chr{cp}, acc}, u8two(r), u8three(r), u8four(r))
    case 1n+q, SCon{Chr{c0}, t0}, False{}, False{}, False{}:
      +t2 = t0
      u8d(q, t2, SCon{Chr{c0}, acc}, u8two(t2), u8three(t2), u8four(t2))

def u8text(+s: String) -> String:
  u8d(U32.to_nat((Ustar.slen(s, 0) + 1 : U32)), s, "", u8two(s), u8three(s), u8four(s))

# Extract: the filesystem
# -----------------------
# tar x creates each member below the current directory without ever
# following a symlink it did not make, through *at() calls relative to
# directory descriptors: a name is cleaned (leading '/'s dropped, empty
# and "." components dropped; a ".." component skips the member), its
# parents are opened one at a time with O_DIRECTORY | O_NOFOLLOW from the
# parents already held open (a missing one is made, mode 0777 less the
# umask; a symlink or a file there skips the member), and the last
# component is made fresh: a regular file with O_CREAT | O_EXCL |
# O_NOFOLLOW (an old name is unlinked first and the create tried again,
# so data only goes to a file this run made), a directory with mkdirat
# (an existing directory is kept; anything else there, a symlink too, is
# unlinked first), a symlink, FIFO or device with
# symlinkat or mknodat, a hard link with linkat from a target resolved the
# same way (never through a symlink). Modes are restored exactly, mtimes
# always, owners only as root; a directory's metadata waits for the end
# (and is applied before tar dies), deepest last made first. A skipped or
# failed member sets exit status 2 at the end.

def ic0() -> Ic:
  Ic{"", False{}, 0}

def xs_list() -> Xs:
  Xs{False{}, [], [], False{}, False{}, False{}, 0, [], ic0(), ic0(), 6, 13, []}

def xs_new(+root: Bool) -> Xs:
  Xs{True{}, [], [], root, False{}, False{}, 0, [], ic0(), ic0(), 6, 13, []}

def xs_on(+x: Xs) -> Bool:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      on

def xs_bad(+x: Xs) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, True{}, slash, at, kv, cu, cg, uw, gw, gk}

def xs_top(+x: Xs) -> U32:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match stk:
        case Nil{}:
          4294967295
        case Con{Pd{n, fd}, t}:
          fd

def xs_pop(+x: Xs) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match stk:
        case Nil{}:
          Xs{on, [], defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}
        case Con{p, t}:
          Xs{on, t, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}

def xs_push(+x: Xs, +n: String, +fd: U32) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, Pd{n, fd} <> stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}

def xs_defer(+x: Xs, +d: Dm) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, d <> defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}

def xs_at(+x: Xs) -> U32:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      at

def xs_set_at(+x: Xs, +g: U32) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, g, [], cu, cg, uw, gw, gk}

def xs_root(+x: Xs) -> Bool:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      root

def xs_slash(+x: Xs) -> Bool:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      slash

def xs_set_slash(+x: Xs) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, True{}, at, kv, cu, cg, uw, gw, gk}

def xs_is_bad(+x: Xs) -> Bool:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      bad

def xs_take_defer(+x: Xs) -> List<&2, Dm>:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      defer

def xs_no_defer(+x: Xs) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, [], root, bad, slash, at, kv, cu, cg, uw, gw, gk}

def xs_stk(+x: Xs) -> List<&2, Pd>:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      stk

def xs_kv(+x: Xs) -> List<&2, Kv>:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      kv

# a member whose header group was read as a stream, with its values
def xs_set_kv(+x: Xs, +k: List<&2, Kv>) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, 4294967295, k, cu, cg, uw, gw, gk}

def xs_cu(+x: Xs) -> Ic:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      cu

def xs_cg(+x: Xs) -> Ic:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      cg

def xs_set_cu(+x: Xs, +c: Ic) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, at, kv, c, cg, uw, gw, gk}

def xs_set_cg(+x: Xs, +c: Ic) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, at, kv, cu, c, uw, gw, gk}

def xs_set_widths(+x: Xs, +u: U32, +g: U32) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, u, g, gk}

# Names
# -----

def cpush(+cur: String, +acc: List<&2, String>) -> List<&2, String>:
  +w = Ustar.srev(cur, "")
  Bool.pick(List<&2, String>, String.eq(w, "") || String.eq(w, "."), acc, w <> acc)

# s's components, last first (cur: the one being read, reversed)
def comps_go(s: String, +cur: String, +acc: List<&2, String>, sl: Bool) -> List<&2, String>:
  match s, sl:
    case SNil{}, b:
      cpush(cur, acc)
    case SCon{h, t}, True{}:
      +t2 = t
      comps_go(t2, "", cpush(cur, acc), Ustar.head_is(t2, 47))
    case SCon{h, t}, False{}:
      +t2 = t
      comps_go(t2, SCon{h, cur}, acc, Ustar.head_is(t2, 47))

# s's components, '/'-separated, empty and "." ones dropped
def comps(+s: String) -> List<&2, String>:
  List.reverse(&2, String, comps_go(s, "", [], Ustar.head_is(s, 47)))

# s holds a NUL byte (the C *at() calls would end the name there: "..\0x"
# would act as "..")
def has_nul(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, t}:
      U32.is_eq(c, 0) || has_nul(t)

# some component is ".." or holds a NUL byte
def has_dd(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      +c = h
      String.eq(c, "..") || has_nul(c) || has_dd(t)

def lnil(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def lst(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      match t:
        case Nil{}:
          h
        case Con{h2, t2}:
          lst(Con{h2, t2})

def ini(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      match t:
        case Nil{}:
          []
        case Con{h2, t2}:
          h <> ini(Con{h2, t2})

def lnat(xs: List<&2, String>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      (1n + lnat(t) : Nat)

def ldrop(n: Nat, +xs: List<&2, String>) -> List<&2, String>:
  match n, xs:
    case 0n, r:
      r
    case 1n+p, Nil{}:
      []
    case 1n+p, Con{h, t}:
      ldrop(p, t)

# the open parents' names, outermost first
def pd_names(stk: List<&2, Pd>, +acc: List<&2, String>) -> List<&2, String>:
  match stk:
    case Nil{}:
      acc
    case Con{Pd{n, fd}, t}:
      pd_names(t, n <> acc)

# how many leading components two lists share
def common(a: List<&2, String>, +b: List<&2, String>) -> Nat:
  match a, b:
    case Con{x, s}, Con{y, t}:
      Bool.pick(Nat, String.eq(x, y), (1n + common(s, t) : Nat), 0n)
    case _, _:
      0n

# A member planned: the parents to close (those past the shared ones) and
# to open
def mc_plan(+m: Hd.Mh, +cs: List<&2, String>, +parents: List<&2, String>, +last: String, +off: U32, +fin: Bool, +raw: String, +stk: List<&2, Pd>, +dev: U64.U64, +ino: U64.U64) -> Mc:
  +names = pd_names(stk, [])
  +c = common(names, parents)
  Mc{m, ldrop(c, parents), last, cs, lnat(ldrop(c, names)), off, fin, raw, dev, ino}

# Header fields
# -------------

def hb(+s: String, +at: Nat, +n: Nat) -> String:
  Ustar.stake(n, Ustar.sdrop(at, s))

def x8(+v: U64.U64) -> U64.U64:
  +a = U64.add(v, v)
  +b = U64.add(a, a)
  U64.add(b, b)

def x256(+v: U64.U64) -> U64.U64:
  +a = x8(x8(v))
  +b = U64.add(a, a)
  x8(U64.add(b, b))

# a numeric field: octal (after spaces or NULs, up to a non-digit), or
# base-256 (high bit set: the value's low 64 bits, two's complement)
def hoct(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, t}:
      +cc = c
      (cc >= 48 : U32) && (cc <= 55 : U32)

def hblank(s: String, started: Bool) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{c}, t}:
      +cc = c
      Bool.not(started) && (U32.is_eq(cc, 32) || U32.is_eq(cc, 0))

def oct_go(s: String, +v: U64.U64, dig: Bool, blank: Bool) -> U64.U64:
  match s, dig, blank:
    case SNil{}, d, b:
      v
    case SCon{Chr{c}, t}, True{}, b:
      +t2 = t
      oct_go(t2, U64.add_u32(x8(v), (c - 48 : U32)), hoct(t2), False{})
    case SCon{Chr{c}, t}, False{}, True{}:
      +t2 = t
      oct_go(t2, v, hoct(t2), hblank(t2, False{}))
    case SCon{h, t}, False{}, False{}:
      v

def b256_go(s: String, +v: U64.U64) -> U64.U64:
  match s:
    case SNil{}:
      v
    case SCon{Chr{c}, t}:
      b256_go(t, U64.add_u32(x256(v), (c .&. 255 : U32)))

def num_if(b: Bool, +s: String) -> U64.U64:
  match b:
    case True{}:
      b256_go(Ustar.sdrop(1n, s), U64.from_u32((Ustar.head(s) .&. 127 : U32)))
    case False{}:
      oct_go(s, U64.zero(), hoct(s), hblank(s, False{}))

def num(+s: String) -> U64.U64:
  num_if(U32.is_le(128, Ustar.head(s)), s)

def cstrf(+s: String) -> String:
  Ustar.cstr(s, "", Ustar.head_is(s, 0))

def xdig(+c: U32) -> Bool:
  (c >= 48 : U32) && (c <= 57 : U32)

def xmul10(+v: U64.U64, +d: U32) -> U64.U64:
  +x2 = U64.add(v, v)
  +x4 = U64.add(x2, x2)
  +x8 = U64.add(x4, x4)
  U64.add_u32(U64.add(x8, x2), d)


# The member's header fields
# --------------------------

def mh_kind(+m: Hd.Mh) -> U32:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      kind

def mh_path(+m: Hd.Mh) -> String:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      path

def mh_link(+m: Hd.Mh) -> String:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      link

# a header's kind: '0' for a regular file (NUL, '7' and kinds tar does not
# know are written as regular files, as GNU tar does)
def x_kind(+k: U32) -> U32:
  +known = U32.is_eq(k, 49) || U32.is_eq(k, 50) || U32.is_eq(k, 51) || U32.is_eq(k, 52) || U32.is_eq(k, 53) || U32.is_eq(k, 54)
  pick(known, k, 48)

# the member's header (hs: its 512 bytes), with the walk's name and size
def x_mh(+hs: String, +name: String, +size: U64.U64, +kind: U32) -> Hd.Mh:
  +mode = (U64.low(num(hb(hs, 100n, 8n))) .&. 4095 : U32)
  +uid = U64.low(num(hb(hs, 108n, 8n)))
  +gid = U64.low(num(hb(hs, 116n, 8n)))
  +mt = num(hb(hs, 136n, 12n))
  +un = cstrf(hb(hs, 265n, 32n))
  +gn = cstrf(hb(hs, 297n, 32n))
  +ln = cstrf(hb(hs, 157n, 100n))
  +maj = U64.low(num(hb(hs, 329n, 8n)))
  +min = U64.low(num(hb(hs, 337n, 8n)))
  Hd.Mh{name, x_kind(kind), mode, uid, gid, size, mt, 0, un, gn, ln, maj, min}

# A pax header's records (in the window, before the member's header) for
# the member: linkpath, uname, gname, uid, gid, mtime (seconds and
# nanoseconds), SCHILY.devmajor and SCHILY.devminor (path and size are the
# walk's)
def pdec(+s: String) -> U32:
  Ustar.unoctal_dec(s, 0, Ustar.head_digit_dec(s))

def key_go(s: String, +acc: String, eq: Bool) -> String & String:
  match s, eq:
    case SNil{}, e:
      (Ustar.srev(acc, ""), "")
    case SCon{h, t}, True{}:
      (Ustar.srev(acc, ""), t)
    case SCon{h, t}, False{}:
      +t2 = t
      key_go(t2, SCon{h, acc}, Ustar.head_is(t2, 61))

def fst64(r: U64.U64 & Bool) -> U64.U64:
  (n, ov) = r
  n

# an mtime= value, as libarchive reads it: "-" (negative seconds), the
# seconds, then "." and up to 9 digits of nanoseconds, added (so -2.5 is
# -2 s + 0.5 s, as bsdtar writes -1.5 s)
def p_neg(neg: Bool, +v: U64.U64) -> U64.U64:
  match neg:
    case True{}:
      U64.sub(U64.zero(), v)
    case False{}:
      v

def p_secs(+v0: String) -> U64.U64:
  +neg = Ustar.head_is(v0, 45)
  +v = Ustar.sdrop(Bool.pick(Nat, neg, 1n, 0n), v0)
  p_neg(neg, fst64(Ustar.undec(v, U64.zero(), False{}, Ustar.head_digit_dec(v))))

def p_ns(+v0: String) -> U32:
  +v = Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(v0, 45), 1n, 0n), v0)
  +f = Ustar.sdrop_digits(v, Ustar.head_digit_dec(v))
  +g = Ustar.sdrop(1n, f)
  pick(Ustar.head_is(f, 46), Ustar.unoctal_dec(Ustar.stake(9n, Ustar.sdrop_digits(g, False{}) ++ "000000000"), 0, True{}), 0)

def px_put(+k: String, +v: String, +m: Hd.Mh) -> Hd.Mh:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      +mt = String.eq(k, "mtime")
      Hd.Mh{path, kind, mode, pick(String.eq(k, "uid"), pdec(v), uid), pick(String.eq(k, "gid"), pdec(v), gid), size, Bool.pick(U64.U64, mt, p_secs(v), mtime), pick(mt, p_ns(v), ns), Ustar.pick_s(String.eq(k, "uname"), v, uname), Ustar.pick_s(String.eq(k, "gname"), v, gname), Ustar.pick_s(String.eq(k, "linkpath"), v, link), pick(String.eq(k, "SCHILY.devmajor"), pdec(v), maj), pick(String.eq(k, "SCHILY.devminor"), pdec(v), min)}

# a record's value set (an empty one leaves the header's field, as a
# deleted key does)
def px_set_if(empty: Bool, +k: String, +v: String, +m: Hd.Mh) -> Hd.Mh:
  match empty:
    case True{}:
      m
    case False{}:
      px_put(k, v, m)

def px_set(+k: String, +v: String, +m: Hd.Mh) -> Hd.Mh:
  px_set_if(String.eq(v, ""), k, v, m)

def rec_kv(r: String & String, +m: Hd.Mh) -> Hd.Mh:
  (k, v) = r
  +vv = v
  px_set(k, Ustar.stake(U32.to_nat((Ustar.slen(vv, 0) - 1 : U32)), vv), m)

def rec_go(fuel: Nat, +s: String, +m: Hd.Mh) -> Hd.Mh:
  match fuel:
    case 0n:
      m
    case 1n+p:
      +len = U32.to_nat(pdec(s))
      +body = Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(len, s), Ustar.head_digit_dec(s)))
      rec_go(p, Ustar.sdrop(len, s), rec_kv(key_go(body, "", Ustar.head_is(body, 61)), m))

def x_recs(isx: Bool, +s: String, +sz: U32, +m: Hd.Mh) -> Hd.Mh:
  match isx:
    case True{}:
      rec_go(U32.to_nat(((sz >> 3n : U32) + 1 : U32)), hb(s, 512n, U32.to_nat(sz)), m)
    case False{}:
      m

# The headers of a group before its member's (left bytes of s; the
# window held them whole): every 'x' header's records, in order ('g'
# headers are skipped)
def pax_apply(fuel: Nat, go: Bool, +s: String, +left: U32, +m: Hd.Mh) -> Hd.Mh:
  match fuel, go:
    case 1n+p, True{}:
      +sz = U64.low(num(hb(s, 124n, 12n)))
      +skip = (512 + sz + Ustar.pad32(sz) : U32)
      +m2 = x_recs(U32.is_eq(Ustar.sat(s, 156n), 120), s, sz, m)
      pax_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), m2)
    case _, _:
      m

# a streamed group's values (latest first), applied oldest first
def kv_key(+w: U32) -> String:
  pick_s(U32.is_eq(w, 1), "linkpath", pick_s(U32.is_eq(w, 2), "uname", pick_s(U32.is_eq(w, 3), "gname", pick_s(U32.is_eq(w, 4), "mtime", pick_s(U32.is_eq(w, 5), "uid", pick_s(U32.is_eq(w, 6), "gid", pick_s(U32.is_eq(w, 7), "SCHILY.devmajor", "SCHILY.devminor")))))))

def kv_apply(xs: List<&2, Kv>, +m: Hd.Mh) -> Hd.Mh:
  match xs:
    case Nil{}:
      m
    case Con{h, t}:
      match h:
        case Kv{w, s}:
          px_set(kv_key(w), Ustar.srev(s, ""), kv_apply(t, m))

# a kept key's code (k reversed): 1 linkpath, 2 uname, 3 gname, 4 mtime,
# 5 uid, 6 gid, 7 SCHILY.devmajor, 8 SCHILY.devminor, 0 another
def key_code(+k: String) -> U32:
  pick(String.eq(k, "htapknil"), 1, pick(String.eq(k, "emanu"), 2, pick(String.eq(k, "emang"), 3, pick(String.eq(k, "emitm"), 4, pick(String.eq(k, "diu"), 5, pick(String.eq(k, "dig"), 6, pick(String.eq(k, "rojamved.YLIHCS"), 7, pick(String.eq(k, "ronimved.YLIHCS"), 8, 0))))))))

# Global ('g') records: kept for every later member (applied before its
# own 'x' records, after its ustar fields), as GNU tar does. Kept: uname,
# gname, uid, gid, mtime, SCHILY.devmajor, SCHILY.devminor (a global
# path, size or linkpath would name or size every member alike: not
# kept); an empty value keeps nothing. Read from in-window groups (a
# 'g' header streamed past the window is skipped, as before).
def g_rec(r: String & String, +acc: List<&2, Kv>) -> List<&2, Kv>:
  (k, v) = r
  +v1 = v
  +vv = Ustar.stake(U32.to_nat((Ustar.slen(v1, 0) - 1 : U32)), v1)
  +w = key_code(Ustar.srev(k, ""))
  Bool.pick(List<&2, Kv>, U32.is_lt(w, 2) || String.eq(vv, ""), acc, Kv{w, Ustar.srev(vv, "")} <> acc)

def g_go(fuel: Nat, +s: String, +acc: List<&2, Kv>) -> List<&2, Kv>:
  match fuel:
    case 0n:
      acc
    case 1n+p:
      +len = U32.to_nat(pdec(s))
      +body = Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(len, s), Ustar.head_digit_dec(s)))
      g_go(p, Ustar.sdrop(len, s), g_rec(key_go(body, "", Ustar.head_is(body, 61)), acc))

def g_recs(isg: Bool, +s: String, +sz: U32, +acc: List<&2, Kv>) -> List<&2, Kv>:
  match isg:
    case True{}:
      g_go(U32.to_nat(((sz >> 3n : U32) + 1 : U32)), hb(s, 512n, U32.to_nat(sz)), acc)
    case False{}:
      acc

# the group's 'g' headers' records (left bytes of s), onto acc
def g_apply(fuel: Nat, go: Bool, +s: String, +left: U32, +acc: List<&2, Kv>) -> List<&2, Kv>:
  match fuel, go:
    case 1n+p, True{}:
      +sz = U64.low(num(hb(s, 124n, 12n)))
      +skip = (512 + sz + Ustar.pad32(sz) : U32)
      +a2 = g_recs(U32.is_eq(Ustar.sat(s, 156n), 103), s, sz, acc)
      g_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), a2)
    case _, _:
      acc

def xs_gk(+x: Xs) -> List<&2, Kv>:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      gk

# x with its globals after the group at d in gs
def xs_globals(+gs: String, +d: U32, +x: Xs) -> Xs:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, g_apply(U32.to_nat((d >> 9n : U32)), U32.is_lt(0, d), gs, d, gk)}

# the member's header data: its header (at d in gs), under the globals,
# then its group's records (in the window, from gs on) or its streamed
# values (x's kv)
def x_meta(+gs: String, +d: U32, +x: Xs, +name: String, +size: U64.U64, +kind: U32) -> Hd.Mh:
  kv_apply(xs_kv(x), pax_apply(U32.to_nat((d >> 9n : U32)), U32.is_lt(0, d), gs, d, kv_apply(xs_gk(x), x_mh(Ustar.sdrop(U32.to_nat(d), gs), name, size, kind))))

# The fs layer's moves
# --------------------

def mc_with(+mc: Mc, +todo: List<&2, String>, +pops: Nat) -> Mc:
  match mc:
    case Mc{m, t0, last, comps, p0, off, fin, raw, dev, ino}:
      Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}

def mc_m(+mc: Mc) -> Hd.Mh:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      m

def mc_last(+mc: Mc) -> String:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      last

def mc_raw(+mc: Mc) -> String:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      u8text(raw)

def mc_comps(+mc: Mc) -> List<&2, String>:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      comps

def mc_todo(+mc: Mc) -> List<&2, String>:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      todo

# a failure: errno e's text, then "tar: NAME: what: text", the member
# skipped and the exit status 2
def x_fail(+mc: Mc, +x: Xs, +what: String, +e: U32) -> Fx:
  FxQ{QErrText{e}, XoErr{"tar: " ++ mc_raw(mc) ++ ": " ++ what ++ ": "}, mc, xs_bad(x)}

# the last component's metadata (ownership as root; mode unless a symlink)
def x_lmeta_m(+m: Hd.Mh, +mc: Mc, +x: Xs, +setmode: U32) -> Fx:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      FxQ{QLMetaAt{xs_top(x), mc_last(mc), Ustar.b2u(xs_root(x)), uid, gid, setmode, mode, mtime, ns}, XoMeta{}, mc, x}

def tfd_top(+tfds: List<&2, U32>) -> U32:
  match tfds:
    case Nil{}:
      4294967295
    case Con{h, t}:
      h

def x_lmeta(+mc: Mc, +x: Xs, +setmode: U32) -> Fx:
  x_lmeta_m(mc_m(mc), mc, x, setmode)

# a device (kind '3' or '4') is made only as root; as non-root it is
# skipped, with GNU tar's message, and the exit status is 2 (x_own skips it
# before its parents are opened; this is the guard where mknodat is asked)
def x_nod_skip(+mc: Mc, +x: Xs) -> Fx:
  FxQ{QSay{"tar: " ++ mc_raw(mc) ++ ": Cannot mknod: Operation not permitted"}, XoSkip{}, mc, xs_bad(x)}

# as non-root only a FIFO is asked for
def x_nod_u(fifo: Bool, +mode: U32, +maj: U32, +min: U32, +mc: Mc, +x: Xs) -> Fx:
  match fifo:
    case True{}:
      FxQ{QMknodAt{xs_top(x), mc_last(mc), 4, mode, maj, min}, XoFinal{}, mc, x}
    case False{}:
      x_nod_skip(mc, x)

def x_nod_r(root: Bool, +k: U32, +mode: U32, +maj: U32, +min: U32, +mc: Mc, +x: Xs) -> Fx:
  match root:
    case True{}:
      FxQ{QMknodAt{xs_top(x), mc_last(mc), pick(U32.is_eq(k, 54), 4, pick(U32.is_eq(k, 51), 5, 6)), mode, maj, min}, XoFinal{}, mc, x}
    case False{}:
      x_nod_u(U32.is_eq(k, 54), mode, maj, min, mc, x)

def x_nod(+m: Hd.Mh, +mc: Mc, +x: Xs) -> Fx:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      x_nod_r(xs_root(x), kind, mode, maj, min, mc, x)

# a hard link's target: its parents opened from the current directory (no
# directory made), never through a symlink
def x_link_go(+todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Mc, +x: Xs) -> Fx:
  match todo:
    case Nil{}:
      FxQ{QLinkAt{tfd_top(tfds), tlast, xs_top(x), mc_last(mc)}, XoLink{tfds}, mc, x}
    case Con{h, t}:
      FxQ{QOpenAt{tfd_top(tfds), h, 49, 0}, XoLinkT{t, tfds, tlast}, mc, x}

def x_link_start(bad: Bool, +tc: List<&2, String>, +mc: Mc, +x: Xs) -> Fx:
  match bad:
    case True{}:
      FxQ{QSay{"tar: skipping " ++ mc_raw(mc) ++ ": unsafe hard link target"}, XoSkip{}, mc, xs_bad(x)}
    case False{}:
      x_link_go(ini(tc), [], lst(tc), mc, x)

# a symlink, unless its target holds a NUL byte (symlinkat would cut it
# there: skipped, as an unsafe name)
def x_sym(nul: Bool, +mc: Mc, +x: Xs) -> Fx:
  match nul:
    case True{}:
      FxQ{QSay{"tar: skipping " ++ mc_raw(mc) ++ ": symlink target with a NUL byte"}, XoSkip{}, mc, xs_bad(x)}
    case False{}:
      FxQ{QSymlinkAt{mh_link(mc_m(mc)), xs_top(x), mc_last(mc)}, XoFinal{}, mc, x}

# the last component made fresh, by kind
def x_make(dir: Bool, sym: Bool, hl: Bool, nod: Bool, +mc: Mc, +x: Xs) -> Fx:
  match dir, sym, hl, nod:
    case True{}, s, h, n:
      FxQ{QMkdirAt{xs_top(x), mc_last(mc), 448}, XoDir2{}, mc, x}
    case False{}, True{}, h, n:
      x_sym(has_nul(mh_link(mc_m(mc))), mc, x)
    case False{}, False{}, True{}, n:
      +tc = comps(mh_link(mc_m(mc)))
      x_link_start(has_dd(tc) || lnil(tc), tc, mc, x)
    case False{}, False{}, False{}, True{}:
      x_nod(mc_m(mc), mc, x)
    case False{}, False{}, False{}, False{}:
      FxQ{QOpenAt{xs_top(x), mc_last(mc), 30, 384}, XoFinal{}, mc, x}

def x_create(+mc: Mc, +x: Xs) -> Fx:
  +k = mh_kind(mc_m(mc))
  x_make(U32.is_eq(k, 53), U32.is_eq(k, 50), U32.is_eq(k, 49), U32.is_eq(k, 54) || U32.is_eq(k, 51) || U32.is_eq(k, 52), mc, x)

# a hard link to its own name (its cleaned components) is skipped before
# the name is unlinked, as bsdtar does ("Skipping hardlink pointing to
# itself"; bsdtar compares the names as written), exit status 2; else the
# old name goes first
def x_self(same: Bool, +mc: Mc, +x: Xs) -> Fx:
  match same:
    case True{}:
      FxQ{QSay{"tar: " ++ mc_raw(mc) ++ ": Skipping hardlink pointing to itself"}, XoSkip{}, mc, xs_bad(x)}
    case False{}:
      FxQ{QUnlinkAt{xs_top(x), mc_last(mc), 0}, XoUnlink{False{}}, mc, x}

# the parents are open: a deferred directory's metadata (fin), a directory
# made, anything else made after its old name is unlinked
def x_final(fin: Bool, dir: Bool, +mc: Mc, +x: Xs) -> Fx:
  match fin, dir:
    case True{}, d:
      FxQ{QStatAt{xs_top(x), mc_last(mc), 0}, XoFinSt{}, mc, x}
    case False{}, True{}:
      FxQ{QMkdirAt{xs_top(x), mc_last(mc), 448}, XoFinal{}, mc, x}
    case False{}, False{}:
      +mm = mc_m(mc)
      x_self(U32.is_eq(mh_kind(mm), 49) && M.seq(comps(mh_link(mm)), mc_comps(mc)), mc, x)

def mc_fin(+mc: Mc) -> Bool:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      fin

# the next move: close the parents not shared with this member, open (or
# make) the ones it still needs, then make the member
def x_go(+mc: Mc, +x: Xs) -> Fx:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      match todo, pops:
        case td, 1n+p:
          FxQ{QClose{xs_top(x)}, XoClose{}, Mc{m, td, last, comps, p, off, fin, raw, dev, ino}, xs_pop(x)}
        case Con{c, t}, 0n:
          FxQ{QOpenAt{xs_top(x), c, 49, 0}, XoOpenP{False{}}, Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw, dev, ino}, x}
        case Nil{}, 0n:
          +mm = m
          x_final(fin, U32.is_eq(mh_kind(mm), 53), Mc{mm, [], last, comps, 0n, off, fin, raw, dev, ino}, x)

# Owners as root: from the archive's user and group names when this
# system knows them (as GNU tar and bsdtar do), else its numeric ids. A
# name is looked up once in a row (the last user and group looked up are
# kept); an empty name keeps the numeric id.
def ic_new(+n: String, +ok: Bool, +id: U32) -> Ic:
  Ic{n, ok, id}

def ic_name(+c: Ic) -> String:
  match c:
    case Ic{name, ok, id}:
      name

def mh_uname(+m: Hd.Mh) -> String:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      uname

def mh_gname(+m: Hd.Mh) -> String:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      gname

# the member's uid (u) or gid (else) from a lookup that found it
def mh_own(+u: Bool, +c: Ic, +m: Hd.Mh) -> Hd.Mh:
  match c, m:
    case Ic{name, ok, id}, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      +i = id
      +k = ok
      Hd.Mh{path, kind, mode, pick(k && u, i, uid), pick(k && Bool.not(u), i, gid), size, mtime, ns, uname, gname, link, maj, min}

def mc_own(+u: Bool, +c: Ic, +mc: Mc) -> Mc:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      Mc{mh_own(u, c, m), todo, last, comps, pops, off, fin, raw, dev, ino}

# the group's name: none, the last looked up, or a lookup
def x_og_c(none: Bool, hit: Bool, +n: String, +c: Ic, +mc: Mc, +x: Xs) -> Fx:
  match none, hit:
    case True{}, h:
      x_go(mc, x)
    case False{}, True{}:
      x_go(mc_own(False{}, c, mc), x)
    case False{}, False{}:
      FxQ{QGroupId{n}, XoGid{}, mc, x}

def x_og(+mc: Mc, +x: Xs) -> Fx:
  +n = mh_gname(mc_m(mc))
  +c = xs_cg(x)
  x_og_c(String.eq(n, ""), String.eq(n, ic_name(c)), n, c, mc, x)

# the user's name: the same, then the group's
def x_ou_c(none: Bool, hit: Bool, +n: String, +c: Ic, +mc: Mc, +x: Xs) -> Fx:
  match none, hit:
    case True{}, h:
      x_og(mc, x)
    case False{}, True{}:
      x_og(mc_own(True{}, c, mc), x)
    case False{}, False{}:
      FxQ{QUserId{n}, XoUid{}, mc, x}

def x_ou(+mc: Mc, +x: Xs) -> Fx:
  +n = mh_uname(mc_m(mc))
  +c = xs_cu(x)
  x_ou_c(String.eq(n, ""), String.eq(n, ic_name(c)), n, c, mc, x)

# a lookup answered (k 1: found, id v): kept, and the member's id set
def x_uid_ans(+k: U32, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  +c = ic_new(mh_uname(mc_m(mc)), U32.is_eq(k, 1), v)
  x_og(mc_own(True{}, c, mc), xs_set_cu(x, c))

def x_gid_ans(+k: U32, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  +c = ic_new(mh_gname(mc_m(mc)), U32.is_eq(k, 1), v)
  x_go(mc_own(False{}, c, mc), xs_set_cg(x, c))

# a member's start: as root, its owners first; as non-root a device is
# skipped (nothing asked for it)
def x_udev(dev: Bool, +mc: Mc, +x: Xs) -> Fx:
  match dev:
    case True{}:
      x_nod_skip(mc, x)
    case False{}:
      x_go(mc, x)

def x_own(root: Bool, +mc: Mc, +x: Xs) -> Fx:
  match root:
    case True{}:
      x_ou(mc, x)
    case False{}:
      +k = mh_kind(mc_m(mc))
      x_udev(U32.is_eq(k, 51) || U32.is_eq(k, 52), mc, x)

def mc_next(+mc: Mc) -> Mc:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      match todo:
        case Nil{}:
          Mc{m, [], last, comps, pops, off, fin, raw, dev, ino}
        case Con{h, t}:
          Mc{m, t, last, comps, pops, off, fin, raw, dev, ino}

def lhead(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      h

# a parent opened (pushed), missing (made once, then opened again), or not
# a directory one can enter (the member skipped)

def mc_head(+mc: Mc) -> String:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      lhead(todo)

def x_open_p(ok: Bool, noent: Bool, again: Bool, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  match ok, noent, again:
    case True{}, n, a:
      x_go(mc_next(mc), xs_push(x, mc_head(mc), v))
    case False{}, True{}, False{}:
      FxQ{QMkdirAt{xs_top(x), mc_head(mc), 511}, XoMkdirP{}, mc, x}
    case False{}, n, a:
      x_fail(mc, x, "Cannot open " ++ mc_head(mc), v)

def x_made(dir: Bool, sym: Bool, reg: Bool, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  match dir, sym, reg:
    case True{}, s, r:
      FxQ{QStatAt{xs_top(x), mc_last(mc), 0}, XoDirSt{True{}}, mc, x}
    case False{}, True{}, r:
      x_lmeta(mc, x, 0)
    case False{}, False{}, True{}:
      FxData{x, v, mc_m(mc)}
    case False{}, False{}, False{}:
      x_lmeta(mc, x, 1)

# the member made (a directory is looked at first: x_dir_st)
def x_final_ans(ok: Bool, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  match ok:
    case True{}:
      +kind = mh_kind(mc_m(mc))
      x_made(U32.is_eq(kind, 53), U32.is_eq(kind, 50), U32.is_eq(kind, 48), v, mc, x)
    case False{}:
      x_fail(mc, x, "Cannot create", v)

# a directory's mkdirat answered: made, or its name taken (ex: looked at
# by x_dir_st), or failed
def x_final_ex(ok: Bool, ex: Bool, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  match ok, ex:
    case True{}, e:
      x_final_ans(True{}, v, mc, x)
    case False{}, True{}:
      FxQ{QStatAt{xs_top(x), mc_last(mc), 0}, XoDirSt{False{}}, mc, x}
    case False{}, False{}:
      x_final_ans(False{}, v, mc, x)

# a directory's name looked at (fstatat, not following a symlink): a
# directory there (made, or there already: kept) has its metadata
# deferred; anything else (a file, a symlink, as bsdtar) is unlinked and
# the directory made again (XoDir2: a second failure skips it); a
# directory just made that is not one now gets no metadata
def x_dir_st(made: Bool, dir: Bool, +st: Stt, +mc: Mc, +x: Xs) -> Fx:
  match made, dir:
    case m, True{}:
      FxSkip{xs_defer(x, Dm{mc_comps(mc), mc_m(mc), stt_dev(st), stt_ino(st)})}
    case True{}, False{}:
      FxSkip{x}
    case False{}, False{}:
      FxQ{QUnlinkAt{xs_top(x), mc_last(mc), 0}, XoUnlink{False{}}, mc, x}

# a deferred directory's name looked at, at the end (fstatat, not
# following a symlink): its metadata is set only if the name still holds
# the directory made (same device and inode, as GNU tar checks; bsdtar
# checks it is a directory); else it is skipped without a word, as both do
def mc_same(+st: Stt, +mc: Mc) -> Bool:
  match mc:
    case Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      U32.is_eq(stt_t(st), 2) && U64.eq(stt_dev(st), dev) && U64.eq(stt_ino(st), ino)

def x_fin_st(same: Bool, +mc: Mc, +x: Xs) -> Fx:
  match same:
    case True{}:
      x_lmeta(mc, x, 1)
    case False{}:
      FxSkip{x}

# an old name unlinked (or none there); a directory there is removed if
# empty
def x_unlinked(gone: Bool, rmdir: Bool, +mc: Mc, +x: Xs) -> Fx:
  match gone, rmdir:
    case True{}, r:
      x_create(mc, x)
    case False{}, False{}:
      FxQ{QUnlinkAt{xs_top(x), mc_last(mc), 1}, XoUnlink{True{}}, mc, x}
    case False{}, True{}:
      x_create(mc, x)

# a hard link's target's parents closed, then the member done or failed
def x_tclose(+tfds: List<&2, U32>, ok: Bool, +err: U32, +mc: Mc, +x: Xs) -> Fx:
  match tfds, ok:
    case Con{h, t}, o:
      FxQ{QClose{h}, XoTClose{t, o, err}, mc, x}
    case Nil{}, True{}:
      FxSkip{x}
    case Nil{}, False{}:
      x_fail(mc, x, "Cannot hard link", err)

def x_linkt(ok: Bool, +v: U32, +todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Mc, +x: Xs) -> Fx:
  match ok:
    case True{}:
      x_link_go(todo, v <> tfds, tlast, mc, x)
    case False{}:
      x_tclose(tfds, False{}, v, mc, x)

def is_ok(+k: U32) -> Bool:
  U32.is_eq(k, 0)

def x_mkdir_p(ok: Bool, +v: U32, +mc: Mc, +x: Xs) -> Fx:
  match ok:
    case True{}:
      FxQ{QOpenAt{xs_top(x), mc_head(mc), 49, 0}, XoOpenP{True{}}, mc, x}
    case False{}:
      x_fail(mc, x, "Cannot mkdir " ++ mc_head(mc), v)

def x_meta_ans(ok: Bool, +e: U32, +mc: Mc, +x: Xs) -> Fx:
  match ok:
    case True{}:
      FxSkip{x}
    case False{}:
      x_fail(mc, x, "Cannot change metadata", e)

def x_ans(+mc: Mc, xo: Xo, +x: Xs, ans: Ans) -> Fx:
  match xo, ans:
    case XoSay{}, a:
      x_own(xs_root(x), mc, x)
    case XoClose{}, a:
      x_go(mc, x)
    case XoOpenP{again}, AKv{k, v}:
      +kk = k
      x_open_p(is_ok(kk), U32.is_eq(kk, 1), again, v, mc, x)
    case XoMkdirP{}, AKv{k, v}:
      +kk = k
      x_mkdir_p(is_ok(kk) || U32.is_eq(kk, 2), v, mc, x)
    case XoFinal{}, AKv{k, v}:
      +kk = k
      x_final_ex(is_ok(kk), U32.is_eq(mh_kind(mc_m(mc)), 53) && U32.is_eq(kk, 2), v, mc, x)
    case XoUnlink{rmdir}, AKv{k, v}:
      +kk = k
      x_unlinked(is_ok(kk) || U32.is_eq(kk, 1), rmdir, mc, x)
    case XoMeta{}, ANum{e}:
      +ee = e
      x_meta_ans(is_ok(ee), ee, mc, x)
    case XoErr{line}, AStr{e, s}:
      FxQ{QSay{line ++ s}, XoSkip{}, mc, x}
    case XoSkip{}, a:
      FxSkip{x}
    case XoLinkT{todo, tfds, tlast}, AKv{k, v}:
      x_linkt(is_ok(k), v, todo, tfds, tlast, mc, x)
    case XoLink{tfds}, AKv{k, v}:
      x_tclose(tfds, is_ok(k), v, mc, x)
    case XoTClose{tfds, ok, err}, a:
      x_tclose(tfds, ok, err, mc, x)
    case XoUid{}, AKv{k, v}:
      x_uid_ans(k, v, mc, x)
    case XoGid{}, AKv{k, v}:
      x_gid_ans(k, v, mc, x)
    case XoDirSt{made}, AStat{k, v, ws}:
      +st = stt_of(ws)
      x_dir_st(made, is_ok(k) && U32.is_eq(stt_t(st), 2), st, mc, x)
    case XoFinSt{}, AStat{k, v, ws}:
      x_fin_st(is_ok(k) && mc_same(stt_of(ws), mc), mc, x)
    case XoDir2{}, AKv{k, v}:
      x_final_ans(is_ok(k), v, mc, x)
    case o, a:
      FxQ{QSay{"tar: internal: an unexpected answer"}, XoSkip{}, mc, xs_bad(x)}

# The end
# -------
# tar x ends (or dies) after the directories' deferred metadata, latest
# made first; skipped members make its exit status 2

def x_end(ok: Bool, bad: Bool, +line: String) -> Go:
  match ok, bad:
    case True{}, False{}:
      finish()
    case True{}, True{}:
      Go{QExit{2, "tar: Exiting with failure status due to previous errors"}, SDie{}}
    case False{}, b:
      die(line)

def x_q(r: Fx, k: Cx) -> Go:
  match r:
    case FxQ{q, xo, mc, x}:
      Go{q, SX{mc, xo, x, k}}
    case _:
      die("tar: internal: a request expected")

def x_fin_next(rest: List<&2, Dm>, +x: Xs, +line: String, f: Nat, +o: U64.U64) -> Go:
  match rest:
    case Nil{}:
      x_end(String.eq(line, ""), xs_is_bad(x), line)
    case Con{d, t}:
      match d:
        case Dm{cs, m, dev, ino}:
          +cs2 = cs
          +m2 = m
          x_q(x_go(mc_plan(m2, cs2, ini(cs2), lst(cs2), 0, True{}, mh_path(m2), xs_stk(x), dev, ino), x), CxFin{t, 0, line, f, o})

def x_fin(+x: Xs, +line: String, f: Nat, +o: U64.U64) -> Go:
  x_fin_next(xs_take_defer(x), xs_no_defer(x), line, f, o)

# tar x stopped by line (an error) while it wants w: a member's data
# descriptor (WData's) is closed first, then the deferred directories
def x_stop(w: Want, +x: Xs, +line: String, f: Nat, +o: U64.U64) -> Go:
  match w:
    case WData{fd, m, left, t, pad}:
      Go{QClose{fd}, SXStop{x, line, f, o}}
    case WHead{t}:
      x_fin(x, line, f, o)
    case WSkip{left, t, pad}:
      x_fin(x, line, f, o)
    case WEnd{}:
      x_fin(x, line, f, o)
    case WMeta{m, t}:
      x_fin(x, line, f, o)

# The start of a member: skipped if its name is empty ("." or "/": a
# no-op request first) or has a ".." component or a NUL byte, announced if
# verbose
def x_pick(empty: Bool, unsafe: Bool, v: Bool, +mc: Mc, +x: Xs) -> Fx:
  match empty, unsafe, v:
    case True{}, u, w:
      FxQ{QWho{}, XoSkip{}, mc, x}
    case False{}, True{}, w:
      FxQ{QSay{"tar: skipping unsafe name " ++ mc_raw(mc)}, XoSkip{}, mc, xs_bad(x)}
    case False{}, False{}, True{}:
      FxQ{QSay{"x " ++ mc_raw(mc)}, XoSay{}, mc, x}
    case False{}, False{}, False{}:
      x_own(xs_root(x), mc, x)

def x_mem1(r: Fx, a: Array<U32>, +off: U32, +size: U64.U64, +n: U32, +v: Bool) -> Go:
  match r:
    case FxQ{q, xo, mc, x}:
      Go{q, SXa{mc, xo, x, a, off, size, n, v}}
    case _:
      die("tar: internal: a request expected")

def x_begin(r: Array<U32> & String, +g: U32, +x: Xs, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +v: Bool) -> Go:
  (a, gs0) = r
  +gs = gs0
  +d = (off - g : U32)
  +x2 = xs_globals(gs, d, x)
  +m = x_meta(gs, d, x2, name, size, kind)
  +cs = comps(name)
  Go{QEntry{m}, SXEnt{x_pick(lnil(cs), has_dd(cs), v, mc_plan(m, cs, ini(cs), lst(cs), off, False{}, name, xs_stk(x2), U64.zero(), U64.zero()), x2), a, off, size, n, v}}

# a regular file's data written: its metadata, then closed
def x_fmeta(+fd: U32, +m: Hd.Mh, w: Want, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      Go{QFMeta{fd, Ustar.b2u(xs_root(x)), uid, gid, mode, mtime, ns}, SXMeta{fd, w, a, src, f, o, x, v}}


# Extract and list
# ----------------

# tar tv's line, as bsdtar prints it (libarchive's list_item_verbose):
# the mode as ls shows it (with a trailing space), the link count (0: tar
# does not keep it), the owner's name (else its uid and a space) padded to
# the owner column, the group's name (else gid), the size (a device's
# "major,minor") right-aligned so that group and size fill the second
# column, the date (ls -l's: "%b %e %H:%M" within half a year of now, else
# "%b %e  %Y", local time), the name, and " link to T" for a hard link or
# " -> T" for a symlink. The columns start 6 and 13 wide and widen as
# wider entries come (never narrow).
def lv_ch(+c: U32, s: String) -> String:
  SCon{Chr{c}, s}

def lv_type(+k: U32) -> U32:
  pick(U32.is_eq(k, 49), 104, pick(U32.is_eq(k, 50), 108, pick(U32.is_eq(k, 51), 99, pick(U32.is_eq(k, 52), 98, pick(U32.is_eq(k, 53), 100, pick(U32.is_eq(k, 54), 112, 45))))))

def lv_on(+m: U32, +bit: U32) -> Bool:
  Bool.not(U32.is_eq((m .&. bit : U32), 0))

# an execute slot: x, or s/t (with x) and S/T (without) when the special
# bit is set
def lv_x(+m: U32, +xb: U32, +sb: U32, +lo: U32) -> U32:
  +x = lv_on(m, xb)
  pick(lv_on(m, sb), pick(x, lo, (lo - 32 : U32)), pick(x, 120, 45))

def lv_mode(+k: U32, +m: U32) -> String:
  lv_ch(lv_type(k), lv_ch(pick(lv_on(m, 256), 114, 45), lv_ch(pick(lv_on(m, 128), 119, 45), lv_ch(lv_x(m, 64, 2048, 115), lv_ch(pick(lv_on(m, 32), 114, 45), lv_ch(pick(lv_on(m, 16), 119, 45), lv_ch(lv_x(m, 8, 1024, 115), lv_ch(pick(lv_on(m, 4), 114, 45), lv_ch(pick(lv_on(m, 2), 119, 45), lv_ch(lv_x(m, 1, 512, 116), " "))))))))))

def lv_sp(+n: U32) -> String:
  Ustar.sfill(U32.to_nat(n), 32, "")

def umax(+a: U32, +b: U32) -> U32:
  pick(U32.is_lt(a, b), b, a)

# the owner's text (bytes) and the group's
def lv_own(+name: String, +id: U32, +tail: String) -> String:
  pick_s(String.eq(name, ""), Ustar.dec(id, "") ++ tail, name)

def lv_size(+k: U32, +size: U64.U64, +maj: U32, +min: U32) -> String:
  pick_s(U32.is_eq(k, 51) || U32.is_eq(k, 52), Ustar.dec(maj, "") ++ "," ++ Ustar.dec(min, ""), Ustar.dec64(size))

def lv_link(+k: U32, +link: String) -> String:
  pick_s(U32.is_eq(k, 49), " link to " ++ u8text(link), pick_s(U32.is_eq(k, 50), " -> " ++ u8text(link), ""))

# the line's parts before and after the date, the widths after it
type Lv is Data:
  Lv{pre: String, post: String, uw: U32, gw: U32}

def lv_parts(+m: Hd.Mh, +name: String, +uw: U32, +gw: U32) -> Lv:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      +k = kind
      +u = lv_own(uname, uid, " ")
      +ul = Ustar.slen(u, 0)
      +uw2 = umax(uw, ul)
      +g = lv_own(gname, gid, "")
      +gl = Ustar.slen(g, 0)
      +z = lv_size(k, size, maj, min)
      +zl = Ustar.slen(z, 0)
      +gw2 = pick(U32.is_le(gw, (gl + zl : U32)), (gl + zl + 1 : U32), gw)
      Lv{lv_mode(k, mode) ++ " 0 " ++ u8text(u) ++ lv_sp((uw2 - ul : U32)) ++ " " ++ u8text(g) ++ lv_sp((gw2 - gl - zl : U32)) ++ z ++ " ", " " ++ u8text(name) ++ lv_link(k, link), uw2, gw2}

def mh_mtime(+m: Hd.Mh) -> U64.U64:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      mtime

# the line asked for: the date's local time first (QLTime), then printed
def lv_go(r: Lv, +t: U64.U64, +p: Nat, a: Array<U32>, +off: U32, +size: U64.U64, +n: U32, +x: Xs, +v: Bool) -> Go:
  match r:
    case Lv{pre, post, uw, gw}:
      Go{QLTime{t}, SLv{pre, t, post, SWalk{p, a, off, size, n, xs_set_widths(x, uw, gw), v}}}

def lv_wd(+x: Xs, +m: Hd.Mh, +name: String) -> Lv:
  match x:
    case Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      lv_parts(m, name, uw, gw)

def lv_begin(r: Array<U32> & String, +g: U32, +x: Xs, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +p: Nat, +v: Bool) -> Go:
  (a, gs0) = r
  +gs = gs0
  +x2 = xs_globals(gs, (off - g : U32), x)
  +m = x_meta(gs, (off - g : U32), x2, name, size, kind)
  lv_go(lv_wd(x2, m, name), mh_mtime(m), p, a, off, size, n, x2, v)

# the date from the local time words [ok, year, month, day, hour, minute,
# now (hi, lo)]: within half a year (15768000 s) of now, the time, else
# the year
def lv_list(ws: List<U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      []
    case Con{h, t}:
      h <> lv_list(t)

def lv_nth(ws: List<&2, U32>, +i: Nat) -> U32:
  match ws, i:
    case Nil{}, k:
      0
    case Con{h, t}, 0n:
      h
    case Con{h, t}, 1n+k:
      lv_nth(t, k)

def lv_mon(+m: U32) -> String:
  Ustar.stake(3n, Ustar.sdrop(U32.to_nat((3 * pick(U32.is_lt(m, 11), m, 11) : U32)), "JanFebMarAprMayJunJulAugSepOctNovDec"))

def lv_2(+v: U32, +fill: U32) -> String:
  lv_ch(pick(U32.is_lt(v, 10), fill, (48 + v / 10 % 10 : U32)), lv_ch((48 + v % 10 : U32), ""))

def lv_date(+ws: List<&2, U32>, +t: U64.U64) -> String:
  +now : U64.U64 = U64.U64{lv_nth(ws, 6n), lv_nth(ws, 7n)}
  +near = U64.le(U64.add_u32(U64.sub(t, now), 15768000), U64.from_u32(31536000))
  lv_mon(lv_nth(ws, 2n)) ++ " " ++ lv_2(lv_nth(ws, 3n), 32) ++ pick_s(near, " " ++ lv_2(lv_nth(ws, 4n), 48) ++ ":" ++ lv_2(lv_nth(ws, 5n), 48), "  " ++ Ustar.dec(lv_nth(ws, 1n), ""))

# a member listed: its name (t), or its line (tv)
def list_emit(verbose: Bool, +extract: Xs, +kind: U32, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match verbose:
    case False{}:
      Go{QPrint{u8text(name)}, SWalk{p, a, off, size, n, extract, False{}}}
    case True{}:
      +g = pick(U32.is_le(xs_at(extract), off), xs_at(extract), off)
      lv_begin(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, extract, name, size, kind, off, n, p, True{})

def walk_emit(on: Bool, +extract: Xs, +kind: U32, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match on:
    case False{}:
      list_emit(verbose, extract, kind, p, a, name, size, off, n)
    case True{}:
      +g = pick(U32.is_le(xs_at(extract), off), xs_at(extract), off)
      x_begin(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, extract, name, size, kind, off, n, verbose)

# a header with a bad checksum stops the walk there
def walk_sum(bad: Bool, +extract: Xs, +kind: U32, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32) -> Go:
  match bad:
    case True{}:
      x_fin(extract, "tar: header checksum error", 0n, U64.zero())
    case False{}:
      walk_emit(xs_on(extract), extract, kind, verbose, p, a, name, size, off, n)

def walk_live(end: Bool, p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +extract: Xs, +verbose: Bool) -> Go:
  match end:
    case True{}:
      x_fin(extract, "", 0n, U64.zero())
    case False{}:
      +kk = kind
      walk_sum(U32.is_eq(kk, Ustar.bad_kind()), extract, kk, verbose, p, a, name, size, off, n)

# each member of the archive (n bytes of a) from the header h on
def walk_next(fuel: Nat, h: Ustar.Hdr, +n: U32, +extract: Xs, +verbose: Bool) -> Go:
  match fuel, h:
    case 0n, k:
      x_fin(extract, "", 0n, U64.zero())
    case 1n+p, Ustar.Hdr{a, name, size, kind, off, end}:
      walk_live(end, p, a, name, size, kind, off, n, extract, verbose)

# Streaming
# ---------
# tar x and tar t read the archive through a window: a file's bytes,
# filled in 1 MiB at a time; the standard input's, read on in order; or
# the output window of gzip-frame's one-pass reader (reader.bend), which
# decodes every member as the walk takes its bytes and checks each against
# its trailer as it ends. Offsets in the window are U32s (its first byte
# is 0); offsets in the input and sizes are U64s, any size below 2^64. A
# header is read once the window holds it whole (with its pax records)
# and decided by walk_next; a member's data is written as far as the
# window holds it (QPut), the rest appended window by window (QAppend).
# Damage is found as the input is read: tar dies with its message, and
# the files written before it stay.
#
# Fuel: every look at the window spends a unit of a Nat fuel of at most
# xinner(o) = 2^20; when it is spent, the walk asks a yield (QThreads) and
# goes on with xinner(o) more, spending a unit of a U64 count o, set to the
# input's size at the start (so (size + 1) 2^20 looks in all, and no Nat
# past 2^20 at run time). A run ends.

# 2^d v
def pow2v(d: Nat, +v: Nat) -> Nat:
  match d:
    case 0n:
      v
    case 1n+p:
      Nat.double(pow2v(p, v))

# the looks between two yields, 2^20 (it takes the yields' count o apart
# only so that a proof, o unknown, keeps it folded)
def xinner(o: U64.U64) -> Nat:
  match o:
    case U64.U64{hi, lo}:
      pow2v(20n, 1n)

# 2^64 - 1: the yields of a walk of the standard input (its size unknown)
def u64_max() -> U64.U64:
  U64.U64{4294967295, 4294967295}

# a window's bytes: 2^18 words, less 16 bytes
def wcap() -> U32:
  1048560

def umin(+a: U32, +b: U32) -> U32:
  pick(U32.is_lt(a, b), a, b)

# the room in a window of n bytes from t on
def room_at(+t: U32, +n: U32) -> U32:
  pick(U32.is_lt(t, n), (n - t : U32), 0)

# What the walk does next: a request (AcGo), look at the window (AcWin), or
# see where the gzip reader stopped (AcRd)
type Act is Type:
  AcGo{g: Go}
  AcWin{w: Want, a: Array<U32>, src: Src}
  AcRd{w: Want, q: Rr.Gq, fd: U32}

# the want with the window's first s bytes dropped
def w_shift(w: Want, +s: U32) -> Want:
  match w:
    case WHead{t}:
      WHead{(t - s : U32)}
    case WData{fd, m, left, t, pad}:
      WData{fd, m, left, (t - s : U32), pad}
    case WSkip{left, t, pad}:
      WSkip{left, (t - s : U32), pad}
    case WEnd{}:
      WEnd{}
    case WMeta{m, t}:
      WMeta{m, (t - s : U32)}

# the window's byte count, and whether it reaches the input's end
def src_win(src: Src) -> Src & U32 & Bool:
  match src:
    case CFile{n, base, size, fd}:
      +nn = n
      +b = base
      +sz = size
      (CFile{nn, b, sz, fd}, nn, U64.le(U64.sub(sz, b), U64.from_u32(nn)))
    case CIn{n, base, eof, path}:
      +nn = n
      +e = eof
      (CIn{nn, base, e, path}, nn, e)
    case CGz{s, n, eof, fd}:
      +nn = n
      +e = eof
      (CGz{s, nn, e, fd}, nn, e)

# words [q, q + n) of a moved to [k, k + n) (k <= q: in place, upwards)
def sl_set(r: Array<U32> & U32, +k: U32) -> Array<U32>:
  (a, v) = r
  Array.set(U32, a, k, v)

def sl_loop(n: Nat, a: Array<U32>, +q: U32, +k: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      sl_loop(p, sl_set(Array.get(U32, a, (q + k : U32)), k), q, (k + 1 : U32))

# The gzip source as tar drives it: Rr's gs_start/gs_next/gs_fed/gs_go
# with damage held back. Rr.gs_after answers damage with GBad and drops
# the output window, so the bytes decoded before the damage (up to a
# window, ~1 MiB) were never walked: a cut or damaged .tgz extracted
# nothing from its last window. gz_after shows them first, as a window
# that does not reach the end (eof False), the damage kept in the
# reader's status; the walk's next refill (gz_next) then meets it as
# GBad. A bad CRC32 or ISIZE is only known at a member's end, so the
# member's data is extracted first (as GNU tar does), then tar reports.
def gz_after(r: Rr.Rd, +g: Rr.Gi) -> Rr.Gq:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RBadCrc{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}), False{}, g)
        case Rr.RBadSize{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadSize{}}), False{}, g)
        case Rr.RBadData{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadData{}}), False{}, g)
        case Rr.RGo{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, g)
        case Rr.RFull{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}, g)
        case Rr.RIn{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}, g)
        case Rr.RDone{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}, g)

def gz_start(a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32) -> Rr.Gq:
  gz_after(Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), size), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), size, cin})

# the window handed back: a reader whose damage was held back (its window
# walked) now reports it; otherwise Rr.gs_next
def gz_next(a: Array<U32>, s: Rr.Gs, +d: U32) -> Rr.Gq:
  match s:
    case Rr.Gs{r, g}:
      match r:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match st:
            case Rr.RBadCrc{}:
              Rr.GBad{Rr.RBadCrc{}}
            case Rr.RBadSize{}:
              Rr.GBad{Rr.RBadSize{}}
            case Rr.RBadData{}:
              Rr.GBad{Rr.RBadData{}}
            case Rr.RGo{}:
              gz_after(Rr.more(Rr.slide(Rr.put(a, Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}), d), Rr.out_lim()), g)
            case Rr.RFull{}:
              gz_after(Rr.more(Rr.slide(Rr.put(a, Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}), d), Rr.out_lim()), g)
            case Rr.RIn{}:
              gz_after(Rr.more(Rr.slide(Rr.put(a, Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}), d), Rr.out_lim()), g)
            case Rr.RDone{}:
              gz_after(Rr.more(Rr.slide(Rr.put(a, Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}), d), Rr.out_lim()), g)

def gz_fed(a: Array<U32>, +start: U32, +k: U32, s: Rr.Gs) -> Rr.Gq:
  match s:
    case Rr.Gs{r, +g}:
      gz_after(Rr.more(Rr.fed(a, (start + k : U32), U64.eq(U64.add_u32(U64.add_u32(Rr.gi_inb(g), start), k), Rr.gi_size(g)), r), Rr.out_lim()), g)

def gz_go(s: Rr.Gs) -> Rr.Gq:
  match s:
    case Rr.Gs{r, g}:
      gz_after(Rr.more(r, Rr.out_lim()), g)

# whether the source holds back damage (gz_after): then its window is
# all the walk will get, so a header near its end is read as at the
# input's end (hd_go, mt_head) rather than after a refill
def gz_held(r: Rr.Rd) -> Rr.Rd & Bool:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RBadCrc{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}, True{})
        case Rr.RBadSize{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadSize{}}, True{})
        case Rr.RBadData{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadData{}}, True{})
        case Rr.RGo{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, False{})
        case Rr.RFull{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}, False{})
        case Rr.RIn{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}, False{})
        case Rr.RDone{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}, False{})

def src_held_gz(p: Rr.Rd & Bool, +g: Rr.Gi, +n: U32, +eof: Bool, fd: U32) -> Src & Bool:
  (r, h) = p
  (CGz{Rr.Gs{r, g}, n, eof, fd}, h)

def src_held(src: Src) -> Src & Bool:
  match src:
    case CGz{s, n, eof, fd}:
      match s:
        case Rr.Gs{r, g}:
          src_held_gz(gz_held(r), g, n, eof, fd)
    case CFile{n, base, size, fd}:
      (CFile{n, base, size, fd}, False{})
    case CIn{n, base, eof, path}:
      (CIn{n, base, eof, path}, False{})

# The window refilled, its bytes before s (at most the want's offset)
# dropped: a file's window is filled anew from its byte base + s (at most
# the file's end); the standard input's keeps its bytes from s on (s made
# a multiple of 4) and reads on after them; the gzip source's window
# slides (keeping 32 KiB of history, so it may drop less: Rr.drop_for)
# and decodes on.
def refill(f: Nat, +o: U64.U64, w: Want, +s: U32, a: Array<U32>, src: Src, +x: Xs, +v: Bool) -> Act:
  match src:
    case CFile{n, base, size, fd}:
      +b = base
      +sz = size
      +d = fd
      +ss = U64.clamp(U64.sub(sz, b), s)
      +b2 = U64.add_u32(b, ss)
      +k = U64.clamp(U64.sub(sz, b2), wcap())
      AcGo{Go{QPreadIn{d, b2, a, 0, k}, SOArr{w_shift(w, ss), CFile{k, b2, sz, d}, f, o, x, v}}}
    case CIn{n, base, eof, path}:
      +nn = n
      +b = base
      +p = path
      +ss = (umin(s, nn) .&. 4294967292 : U32)
      +keep = (nn - ss : U32)
      +want = (wcap() - keep : U32)
      AcGo{Go{QFillIn{p, U64.add_u32(b, nn), sl_loop(U32.to_nat(((keep + 3 : U32) >> 2n : U32)), a, (ss >> 2n : U32), 0), keep, want}, SOIn2{w_shift(w, ss), U64.add_u32(b, ss), keep, want, p, f, o, x, v}}}
    case CGz{gs, n, eof, fd}:
      +ss = Rr.drop_for(n, s)
      AcRd{w_shift(w, ss), gz_next(a, gs, ss), fd}

# damage the gzip source met, as tar reports it
def gz_msg(st: Rr.Rs) -> String:
  match st:
    case Rr.RBadCrc{}:
      "tar: gzip CRC mismatch"
    case Rr.RBadSize{}:
      "tar: gzip length mismatch"
    case _:
      "tar: bad gzip data (not gzip, damaged or truncated)"

# the gzip source's input filled: from the file (descriptor fd) at off, or
# the standard input read on in order (it may end short: then its size is
# known)
def gz_fill(seq: Bool, w: Want, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +fd: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match seq:
    case True{}:
      AcGo{Go{QFillIn{"/dev/stdin", off, a, start, k}, SOFeedIn{w, s, off, start, k, "/dev/stdin", f, o, x, v}}}
    case False{}:
      AcGo{Go{QPreadIn{fd, off, a, start, k}, SOFeed{w, s, start, k, fd, f, o, x, v}}}

# what the gzip source asks: look at its window, a fill of its input
# window from the file, a yield (the reader's fuel spent: answered, it goes
# on), or damage (a CRC32 or ISIZE that disagrees, or bytes that are not
# gzip)
def rd_step(f: Nat, +o: U64.U64, w: Want, q: Rr.Gq, +fd: U32, +x: Xs, +v: Bool) -> Act:
  match q:
    case Rr.GWin{a, n, eof, s}:
      AcWin{w, a, CGz{s, n, eof, fd}}
    case Rr.GFill{a, +off, +start, +k, s}:
      gz_fill(U32.is_eq(fd, in_fd()), w, a, off, start, k, s, fd, f, o, x, v)
    case Rr.GYield{s}:
      AcGo{Go{QThreads{}, SOYield{w, s, fd, f, o, x, v}}}
    case Rr.GBad{st}:
      AcGo{x_stop(w, x, gz_msg(st), f, o)}

# the standard input ended short after off + got bytes: the source told
# its size
def gs_sized(short: Bool, s: Rr.Gs, +size: U64.U64) -> Rr.Gs:
  match short:
    case True{}:
      match s:
        case Rr.Gs{r, g}:
          match g:
            case Rr.Gi{inb, sz, cin}:
              Rr.Gs{r, Rr.Gi{inb, size, cin}}
    case False{}:
      s

# walk_next's put of a whole member cut to the bytes the window holds; the
# rest is appended as the window moves on
def cut(q: Req, +off: U32, +size: U64.U64, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  die("tar: internal: a put expected")

# walk_next's request, the walk's state kept for its answer
def wrap(g: Go, src: Src, f: Nat, +o: U64.U64) -> Go:
  match g:
    case Go{q, SXa{mc, xo, x, a, off, size, n, v}}:
      Go{q, SX{mc, xo, x, CxWalk{a, src, f, o, v, off, size, n}}}
    case Go{q, SXEnt{r, a, off, size, n, v}}:
      Go{q, SXEntW{r, CxWalk{a, src, f, o, v, off, size, n}}}
    case Go{q, SXPut{p, off, size, n, x, v}}:
      cut(q, off, size, n, src, f, o, x, v)
    case Go{q, SWalk{p, a, off, size, n, x, v}}:
      Go{q, SOIn{SWalk{p, a, off, size, n, x, v}, src, f, o}}
    case Go{q, SLv{pre, t, post, SWalk{p, a, off, size, n, x, v}}}:
      Go{q, SLv{pre, t, post, SOIn{SWalk{p, a, off, size, n, x, v}, src, f, o}}}
    case Go{q, SXSay{p, a, name, off, size, n, x, v}}:
      Go{q, SOIn{SXSay{p, a, name, off, size, n, x, v}, src, f, o}}
    case Go{q, SX{mc, xo, x, CxFin{rest, code, line, f0, o0}}}:
      Go{q, SX{mc, xo, x, CxFin{rest, code, line, f, o}}}
    case Go{q, st}:
      Go{q, st}

# Pax and GNU headers
# -------------------
# A pax header ('x': records "LEN key=value\n"; 'g': global records) or a
# GNU one ('L': the next member's long name; 'K': a long link name) that
# Ustar.header_at_x does not resolve in the window (more_kind: its data
# and the member after it are not in the window whole), or leaves to its
# caller ('L', 'K'), is read here as a stream, window by window, from its
# header on: the records tar does not use and the 'g' and 'K' data are
# skipped as they pass, a path= value or an 'L' name is kept (at most
# 65536 bytes: a longer one stops tar with a message), a size= value read;
# then the member's header is read and walked under them.

# kinds read here (more_kind, x, g, L, K)
def meta_kind(+k: U32) -> Bool:
  U32.is_eq(k, Ustar.more_kind()) || U32.is_eq(k, 120) || U32.is_eq(k, 103) || U32.is_eq(k, 76) || U32.is_eq(k, 75)

def mx_new() -> Mx:
  Mx{MHead{}, U64.zero(), 0, U64.zero(), 0, "", "", 0, False{}, U64.zero(), False{}, 0, []}

def dig10(+c: U32) -> Bool:
  (c >= 48 : U32) && (c <= 57 : U32)

# 10 v + d (no wrap: v has at most 18 digits)
def mul10(+v: U64.U64, +d: U32) -> U64.U64:
  +x2 = U64.add(v, v)
  +x4 = U64.add(x2, x2)
  +x8 = U64.add(x4, x4)
  U64.add_u32(U64.add(x8, x2), d)

# the read's fields
def mx_md_of(+m: Mx) -> Md:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      md

def mx_left(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      left

def mx_rl(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      rl

def mx_dg(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      dg

def mx_key(+m: Mx) -> String:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      key

def mx_path(+m: Mx) -> String:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      path

def mx_pl(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      pl

def mx_size(+m: Mx) -> U64.U64:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      size

def mx_err(+m: Mx) -> U32:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      err

def mx_kv(+m: Mx) -> List<&2, Kv>:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      kv

# the read in mode md with l data bytes left (the rest kept)
def mx_md(+m: Mx, +md: Md, +l: U64.U64) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{md, l, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}

# the same, its record fields set
def mx_r(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +d: U32, +k: String) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{md, l, pad, r, d, k, path, pl, hp, size, hs, err, kv}

# the same, its name set
def mx_p(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +p: String, +n: U32, +h: Bool) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{md, l, pad, r, dg, key, p, n, h, size, hs, err, kv}

# the same, its size set
def mx_z(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +d: U32, +z: U64.U64, +h: Bool) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{md, l, pad, r, d, key, path, pl, hp, z, h, err, kv}

# the same, its kept values set
def mx_k(+m: Mx, +md: Md, +l: U64.U64, +r: U64.U64, +k: List<&2, Kv>) -> Mx:
  match m:
    case Mx{md0, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{md, l, pad, r, dg, key, path, pl, hp, size, hs, err, k}

# a byte onto the value being read (the head of kv)
def kv_cons(xs: List<&2, Kv>, +c: U32) -> List<&2, Kv>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      match h:
        case Kv{w, s}:
          Kv{w, SCon{Chr{c}, s}} <> t

# a pax key's code in Kv (its bytes reversed), 0 for a key tar does not
# keep

def mx_fail(+m: Mx, +e: U32) -> Mx:
  match m:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      Mx{MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, e, kv}

# the next record: its length's digits
def mx_rec(+m: Mx, +l: U64.U64) -> Mx:
  mx_r(m, MLen{}, l, U64.zero(), 0, "")

# MLen: a digit (at most 18 of them; more: malformed, the rest skipped)
def mx_ldig(ok: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match ok:
    case True{}:
      mx_r(m, MLen{}, l, mul10(mx_rl(m), (c - 48 : U32)), (mx_dg(m) + 1 : U32), "")
    case False{}:
      mx_md(m, MSkip{}, l)

# MLen: the space after the digits: the key starts, with the record's
# bytes left r (at least "k=\n", and within the data); else malformed
def mx_lsp(bad: Bool, +r: U64.U64, +m: Mx, +l: U64.U64) -> Mx:
  match bad:
    case False{}:
      mx_r(m, MKey{}, l, r, mx_dg(m), "")
    case True{}:
      mx_md(m, MSkip{}, l)

def mx_len(d: Bool, sp: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match d, sp:
    case True{}, s:
      mx_ldig(U32.is_lt(mx_dg(m), 18), c, m, l)
    case False{}, True{}:
      +dg = mx_dg(m)
      +rl = mx_rl(m)
      +r = U64.sub_u32(rl, (dg + 1 : U32))
      mx_lsp(U32.is_eq(dg, 0) || U64.lt(rl, U64.from_u32((dg + 4 : U32))) || U64.lt(l, r), r, m, l)
    case False{}, False{}:
      mx_md(m, MSkip{}, l)

# MKey: '=' ends the key; the value, r bytes with its newline, follows:
# path= (a value of at most 65536 bytes), size=, one kept for the member
# (w its code; at most 65536 bytes too), or another, skipped
def mx_val(p: Bool, z: Bool, keep: Bool, long: Bool, +w: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match p, z, keep, long:
    case True{}, k, kp, True{}:
      mx_fail(m, 1)
    case True{}, k, kp, False{}:
      mx_p(m, MPath{}, l, r, "", 0, False{})
    case False{}, True{}, kp, lg:
      mx_z(m, MSize{}, l, r, 0, U64.zero(), False{})
    case False{}, False{}, True{}, True{}:
      mx_fail(m, 1)
    case False{}, False{}, True{}, False{}:
      mx_k(m, MKeep{}, l, r, Kv{w, ""} <> mx_kv(m))
    case False{}, False{}, False{}, lg:
      mx_r(m, MVal{}, l, r, mx_dg(m), mx_key(m))

def mx_eq(empty: Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match empty:
    case True{}:
      mx_md(m, MSkip{}, l)
    case False{}:
      +k = mx_key(m)
      +w = key_code(k)
      mx_val(String.eq(k, "htap"), String.eq(k, "ezis"), Bool.not(U32.is_eq(w, 0)), U64.lt(U64.from_u32(65537), r), w, m, l, r)

# MKey: a key byte (the record ending in its key: malformed)
def mx_kb(eq: Bool, end: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match eq, end:
    case True{}, e:
      mx_eq(e, m, l, r)
    case False{}, True{}:
      mx_md(m, MSkip{}, l)
    case False{}, False{}:
      +k = mx_key(m)
      mx_r(m, MKey{}, l, r, mx_dg(m), Ustar.pick_s(U32.is_lt(Ustar.slen(k, 0), 16), SCon{Chr{c}, k}, k))

# MPath: a value byte; the last (its newline) sets the name, an empty one
# deletes it
def mx_pb(end: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match end:
    case True{}:
      +n = mx_pl(m)
      mx_rec(mx_p(m, MPath{}, l, r, mx_path(m), n, Bool.not(U32.is_eq(n, 0))), l)
    case False{}:
      mx_p(m, MPath{}, l, r, SCon{Chr{c}, mx_path(m)}, (mx_pl(m) + 1 : U32), False{})

# MSize: a value byte: a decimal digit (past 2^64: a bad size); the last
# (its newline) sets the size, an empty one deletes it
def mx_sd(r2: U64.U64 & Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  (v, ov) = r2
  match ov:
    case True{}:
      mx_fail(m, 2)
    case False{}:
      mx_z(m, MSize{}, l, r, (mx_dg(m) + 1 : U32), v, False{})

def mx_sb(end: Bool, d: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match end, d:
    case True{}, k:
      +g = mx_dg(m)
      mx_rec(mx_z(m, MSize{}, l, r, g, mx_size(m), Bool.not(U32.is_eq(g, 0))), l)
    case False{}, True{}:
      mx_sd(Ustar.undec(SCon{Chr{c}, SNil{}}, mx_size(m), False{}, True{}), m, l, r)
    case False{}, False{}:
      mx_fail(m, 2)

# MName: an L name's byte; a NUL ends it (the rest is skipped)
def mx_nb(nul: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match nul:
    case True{}:
      mx_md(m, MSkip{}, l)
    case False{}:
      mx_p(m, MName{}, l, mx_rl(m), SCon{Chr{c}, mx_path(m)}, (mx_pl(m) + 1 : U32), True{})

# MKeep: a value byte; the last (its newline) ends the value
def mx_vb(end: Bool, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match end:
    case True{}:
      mx_rec(m, l)
    case False{}:
      mx_k(m, MKeep{}, l, r, kv_cons(mx_kv(m), c))

# MLink: a K name's byte; a NUL ends it (the rest is skipped)
def mx_lb(nul: Bool, +c: U32, +m: Mx, +l: U64.U64) -> Mx:
  match nul:
    case True{}:
      mx_md(m, MSkip{}, l)
    case False{}:
      mx_k(m, MLink{}, l, mx_rl(m), kv_cons(mx_kv(m), c))

def mx_on(md: Md, +c: U32, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match md:
    case MLen{}:
      mx_len(dig10(c), U32.is_eq(c, 32), c, m, l)
    case MKey{}:
      mx_kb(U32.is_eq(c, 61), U64.is_zero(r), c, m, l, r)
    case MPath{}:
      mx_pb(U64.is_zero(r), c, m, l, r)
    case MSize{}:
      mx_sb(U64.is_zero(r), dig10(c), c, m, l, r)
    case MName{}:
      mx_nb(U32.is_eq(c, 0), c, m, l)
    case MKeep{}:
      mx_vb(U64.is_zero(r), c, m, l, r)
    case MLink{}:
      mx_lb(U32.is_eq(c, 0), c, m, l)
    case _:
      m

# one byte c of the data, read
def mx_byte(+m: Mx, +c: U32) -> Mx:
  mx_on(mx_md_of(m), c, m, U64.sub_u32(mx_left(m), 1), U64.sub_u32(mx_rl(m), 1))

# whether the read takes its next byte one at a time: a byte mode, data
# left, no error
def mx_bmode(md: Md, +on: Bool) -> Bool:
  match md:
    case MLen{}:
      on
    case MKey{}:
      on
    case MPath{}:
      on
    case MSize{}:
      on
    case MName{}:
      on
    case MKeep{}:
      on
    case MLink{}:
      on
    case _:
      False{}

def mx_bytes(+m: Mx) -> Bool:
  mx_bmode(mx_md_of(m), Bool.not(U64.is_zero(mx_left(m))) && U32.is_eq(mx_err(m), 0))

# at most k bytes from t read one at a time
type Ms is Type:
  Ms{m: Mx, a: Array<U32>, go: Bool}

def ms_byte(r: Array<U32> & U32, +m: Mx) -> Ms:
  (a, c) = r
  +m2 = mx_byte(m, c)
  Ms{m2, a, mx_bytes(m2)}

def mx_scan(k: Nat, st: Ms, +t: U32) -> Ms & U32:
  match k, st:
    case 0n, s:
      (s, t)
    case 1n+p, Ms{m, a, go}:
      match go:
        case False{}:
          (Ms{m, a, False{}}, t)
        case True{}:
          mx_scan(p, ms_byte(Words.byte_at(a, t), m), (t + 1 : U32))

def mx_scanned(r: Ms & U32, src: Src) -> Act:
  (s, t) = r
  match s:
    case Ms{m, a, go}:
      AcWin{WMeta{m, t}, a, src}

# the member's header h under the read's name and size
def mt_member(+m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match m, h:
    case Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}:
      AcGo{wrap(walk_next(1n, Ustar.Hdr{a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, False{}}, n, xs_set_kv(x, kv), v), src, f, o)}

# a header read in the stream: the end, another pax or GNU header (its
# data read from t + 512), or the member
def mt_kind(xh: Bool, sk: Bool, lh: Bool, kh: Bool, +m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match xh, sk, lh, kh, m, h:
    case True{}, s, l, k, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MLen{}, z, Ustar.padding(z), U64.zero(), 0, "", path, pl, hp, msize, hs, err, kv}, (off + 512 : U32)}, a, src}
    case False{}, True{}, l, k, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MSkip{}, z, Ustar.padding(z), rl, dg, key, path, pl, hp, msize, hs, err, kv}, (off + 512 : U32)}, a, src}
    case False{}, False{}, True{}, k, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MName{}, z, Ustar.padding(z), rl, dg, key, "", 0, True{}, msize, hs, Ustar.pick(U64.lt(U64.from_u32(65537), z), 1, 0), kv}, (off + 512 : U32)}, a, src}
    case False{}, False{}, False{}, True{}, Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}:
      +z = size
      AcWin{WMeta{Mx{MLink{}, z, Ustar.padding(z), rl, dg, key, path, pl, hp, msize, hs, Ustar.pick(U64.lt(U64.from_u32(65537), z), 1, 0), Kv{1, ""} <> kv}, (off + 512 : U32)}, a, src}
    case False{}, False{}, False{}, False{}, r, hd:
      mt_member(r, hd, n, src, f, o, x, v)

def mt_hdr(+m: Mx, h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      match end:
        case True{}:
          AcWin{WEnd{}, a, src}
        case False{}:
          +k = kind
          mt_kind(U32.is_eq(k, 120), U32.is_eq(k, 103), U32.is_eq(k, 76), U32.is_eq(k, 75), m, Ustar.Hdr{a, name, size, k, off, False{}}, n, src, f, o, x, v)

# MHead: the header at t, once the window holds 32 KiB past it (as
# hd_go), or at the input's end (short of 512 bytes there: the archive is
# cut); else the window refilled
# a pax or GNU header at t without 32 KiB past it: read when the source
# holds back damage (src_held) and the window holds it, else the window
# refilled
def mt_held_go(h: Bool, fits: Bool, +m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match h, fits:
    case True{}, True{}:
      mt_hdr(m, Ustar.header_at(a, t, n), n, src, f, o, x, v)
    case True{}, False{}:
      refill(f, o, WMeta{m, t}, t, a, src, x, v)
    case False{}, k:
      refill(f, o, WMeta{m, t}, t, a, src, x, v)

def mt_held(r: Src & Bool, fits: Bool, +m: Mx, a: Array<U32>, +t: U32, +n: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  (src, h) = r
  mt_held_go(h, fits, m, a, src, t, n, f, o, x, v)

def mt_head(far: Bool, eof: Bool, fits: Bool, +m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match far, eof, fits:
    case True{}, e, k:
      mt_hdr(m, Ustar.header_at(a, t, n), n, src, f, o, x, v)
    case False{}, True{}, True{}:
      mt_hdr(m, Ustar.header_at(a, t, n), n, src, f, o, x, v)
    case False{}, True{}, False{}:
      AcGo{x_fin(x, "tar: unexpected end of archive", f, o)}
    case False{}, False{}, k:
      mt_held(src_held(src), k, m, a, t, n, f, o, x, v)

# data left in the window (room bytes from t): skipped (MSkip, MVal: up
# to the record's end) or read a byte at a time
def mt_vadv(done: Bool, +m: Mx, +l: U64.U64, +r: U64.U64) -> Mx:
  match done:
    case True{}:
      mx_rec(m, l)
    case False{}:
      mx_r(m, MVal{}, l, r, mx_dg(m), mx_key(m))

def mt_take(md: Md, +m: Mx, a: Array<U32>, src: Src, +t: U32, +room: U32) -> Act:
  match md:
    case MSkip{}:
      +k = U64.clamp(mx_left(m), room)
      AcWin{WMeta{mx_md(m, MSkip{}, U64.sub_u32(mx_left(m), k)), (t + k : U32)}, a, src}
    case MVal{}:
      +k = U64.clamp(mx_rl(m), room)
      +r2 = U64.sub_u32(mx_rl(m), k)
      AcWin{WMeta{mt_vadv(U64.is_zero(r2), m, U64.sub_u32(mx_left(m), k), r2), (t + k : U32)}, a, src}
    case _:
      mx_scanned(mx_scan(U32.to_nat(U64.clamp(mx_left(m), room)), Ms{m, a, True{}}, t), src)

# the header's data read (on to its padding and the next header), the
# window refilled, or the archive cut short
def mt_data(done: Bool, none: Bool, eof: Bool, +m: Mx, a: Array<U32>, src: Src, +t: U32, +room: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match done, none, eof, m:
    case True{}, k1, k2, Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
      +p = pad
      AcWin{WMeta{Mx{MHead{}, left, p, rl, dg, key, path, pl, hp, size, hs, err, kv}, (t + p : U32)}, a, src}
    case False{}, False{}, k2, r:
      mt_take(mx_md_of(r), r, a, src, t, room)
    case False{}, True{}, True{}, r:
      AcGo{x_fin(x, "tar: unexpected end of archive", f, o)}
    case False{}, True{}, False{}, r:
      refill(f, o, WMeta{r, t}, t, a, src, x, v)

def mt_err(e1: Bool, e2: Bool, md: Md, +m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, +room: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match e1, e2, md:
    case True{}, k, d:
      AcGo{x_fin(x, "tar: a name longer than 65536 bytes", f, o)}
    case False{}, True{}, d:
      AcGo{x_fin(x, "tar: bad pax size record", f, o)}
    case False{}, False{}, MHead{}:
      mt_head(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), eof, U32.is_lt(t, n) && U32.is_le(512, room), m, a, src, t, n, f, o, x, v)
    case False{}, False{}, d:
      mt_data(U64.is_zero(mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v)

# a look at the window in a pax or GNU header's read: stopped by an error,
# or on
def mt_go(+m: Mx, a: Array<U32>, src: Src, +t: U32, +n: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  +e = mx_err(m)
  mt_err(U32.is_eq(e, 1), U32.is_eq(e, 2), mx_md_of(m), m, a, src, t, n, room_at(t, n), eof, f, o, x, v)

# a member walk_next decides; a name past 65536 bytes (a pax path the
# window held whole) stops tar, as in a pax header's read
def hd_name(long: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match long:
    case True{}:
      AcGo{x_fin(x, "tar: a name longer than 65536 bytes", f, o)}
    case False{}:
      AcGo{wrap(walk_next(1n, Ustar.Hdr{a, name, size, kind, off, False{}}, n, x, v), src, f, o)}

# a member's header: a pax or GNU header read as a stream from its offset,
# or the member
def hd_kind(meta: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match meta:
    case True{}:
      AcWin{WMeta{mx_new(), off}, a, src}
    case False{}:
      hd_name(U32.is_lt(65536, Ustar.slen(name, 0)), a, name, size, kind, off, n, src, f, o, x, v)

# a header in the window: the archive's end, or a member walk_next decides
# Ustar also reports end for an incomplete header. Exact EOF is
# allowed, but a partial record or missing payload padding is an error.
def hd_end(short: Bool, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs) -> Act:
  match short:
    case True{}:
      AcGo{x_fin(x, "tar: unexpected end of archive", f, o)}
    case False{}:
      AcWin{WEnd{}, a, src}

def hd_live(h: Ustar.Hdr, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, +off, end}:
      match end:
        case True{}:
          hd_end(U32.is_ne(off, n) && U32.is_lt(n, (off + 512 : U32)), a, src, f, o, x)
        case False{}:
          +k = kind
          hd_kind(meta_kind(k), a, name, size, k, off, n, src, f, o, x, v)

# a header read where the window holds 32 KiB past it: walked when it is
# the archive's end or the window holds its head whole; a head that runs
# past the window is read again after a refill when that moves it (t at
# least 32 KiB), else it is larger than the window
def hd_in(fits: Bool, far: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match fits, far:
    case True{}, k:
      hd_live(Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, xs_set_at(x, t), v)
    case False{}, True{}:
      refill(f, o, WHead{t}, t, a, src, x, v)
    case False{}, False{}:
      AcGo{x_fin(x, "tar: a header larger than the window", f, o)}

def hd_fit(h: Ustar.Hdr, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      +oo = off
      +e = end
      hd_in(e || (U32.is_lt(oo, 4294966784) && U32.is_le((oo + 512 : U32), n)), U32.is_le(32768, t), a, name, size, kind, oo, e, t, n, src, f, o, x, v)

# a header at t without 32 KiB past it: read as at the input's end when
# the source holds back damage (src_held), else the window refilled
def hd_held_go(h: Bool, a: Array<U32>, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match h:
    case True{}:
      hd_live(Ustar.header_at_x(a, t, n), n, src, f, o, xs_set_at(x, t), v)
    case False{}:
      refill(f, o, WHead{t}, t, a, src, x, v)

def hd_held(r: Src & Bool, a: Array<U32>, +t: U32, +n: U32, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  (src, h) = r
  hd_held_go(h, a, t, n, src, f, o, x, v)

# a header at t: read at the input's end, or where the window holds 32 KiB
# past it (every head tar c writes is shorter); else the window refilled
# (dropping at most t: the gzip source keeps 32 KiB of history anyway)
def hd_go(eof: Bool, room: Bool, a: Array<U32>, +t: U32, +n: U32, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match eof, room:
    case True{}, k:
      hd_live(Ustar.header_at_x(a, t, n), n, src, f, o, xs_set_at(x, t), v)
    case False{}, True{}:
      hd_fit(Ustar.header_at_x(a, t, n), t, n, src, f, o, x, v)
    case False{}, False{}:
      hd_held(src_held(src), a, t, n, f, o, x, v)

# data: done (the next header, after the pad), appended as far as the
# window holds it, cut short by the input's end, or the window refilled
def dt_go(done: Bool, none: Bool, eof: Bool, +fd: U32, +mh: Hd.Mh, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match done, none, eof:
    case True{}, k1, k2:
      AcGo{x_fmeta(fd, mh, WHead{(t + pad : U32)}, a, src, f, o, x, v)}
    case False{}, False{}, k2:
      AcGo{Go{QWrite{fd, a, t, take}, SOArr{WData{fd, mh, U64.sub_u32(left, take), (t + take : U32), pad}, src, f, o, x, v}}}
    case False{}, True{}, True{}:
      AcGo{Go{QClose{fd}, SXStop{x, "tar: unexpected end of archive", f, o}}}
    case False{}, True{}, False{}:
      refill(f, o, WData{fd, mh, left, t, pad}, t, a, src, x, v)

# a member's data skipped (listed, or not written): the same, with no
# appends
def sk_go(done: Bool, none: Bool, eof: Bool, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match done, none, eof:
    case True{}, k1, k2:
      AcWin{WHead{(t + pad : U32)}, a, src}
    case False{}, False{}, k2:
      AcWin{WSkip{U64.sub_u32(left, take), (t + take : U32), pad}, a, src}
    case False{}, True{}, True{}:
      AcGo{x_fin(x, "tar: unexpected end of archive", f, o)}
    case False{}, True{}, False{}:
      refill(f, o, WSkip{left, t, pad}, t, a, src, x, v)

# the archive's end: gzip'd input is read on to its end (each member
# checked), a file's rest is not read
def end_src(a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match src:
    case CGz{s, n, eof, fd}:
      +nn = n
      refill(f, o, WEnd{}, nn, a, CGz{s, nn, eof, fd}, x, v)
    case _:
      AcGo{x_fin(x, "", f, o)}

def end_go(eof: Bool, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match eof:
    case True{}:
      AcGo{x_fin(x, "", f, o)}
    case False{}:
      end_src(a, src, f, o, x, v)

def win_want(w: Want, a: Array<U32>, src: Src, +n: U32, +eof: Bool, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  match w:
    case WHead{t}:
      +tt = t
      hd_go(eof, U32.is_lt(32768, n) && U32.is_le(tt, (n - 32768 : U32)), a, tt, n, src, f, o, x, v)
    case WData{fd, mh, left, t, pad}:
      +tt = t
      +l = left
      +take = U64.clamp(l, room_at(tt, n))
      dt_go(U64.is_zero(l), U32.is_eq(take, 0), eof, fd, mh, l, take, tt, pad, a, src, f, o, x, v)
    case WSkip{left, t, pad}:
      +tt = t
      +l = left
      +take = U64.clamp(l, room_at(tt, n))
      sk_go(U64.is_zero(l), U32.is_eq(take, 0), eof, l, take, tt, pad, a, src, f, o, x, v)
    case WEnd{}:
      end_go(eof, a, src, f, o, x, v)
    case WMeta{m, t}:
      mt_go(m, a, src, t, n, eof, f, o, x, v)

def win_go(r: Src & U32 & Bool, w: Want, a: Array<U32>, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Act:
  (src, n, eof) = r
  win_want(w, a, src, n, eof, f, o, x, v)

# the inner fuel spent: a yield, then xinner(o) more (one of o spent), or
# the step limit
def park_win(z: Bool, +o: U64.U64, w: Want, a: Array<U32>, src: Src, +x: Xs, +v: Bool) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      Go{QThreads{}, SOWin{w, a, src, U64.sub_u32(o, 1), x, v}}

def park_rd(z: Bool, +o: U64.U64, w: Want, q: Rr.Gq, +fd: U32, +x: Xs, +v: Bool) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      Go{QThreads{}, SORd{w, q, fd, U64.sub_u32(o, 1), x, v}}

# the walk until its next request (or its inner fuel is spent)
def pl_go(f: Nat, +o: U64.U64, act: Act, +x: Xs, +v: Bool) -> Go:
  match f, act:
    case k, AcGo{g}:
      g
    case 0n, AcWin{w, a, src}:
      park_win(U64.is_zero(o), o, w, a, src, x, v)
    case 0n, AcRd{w, q, fd}:
      park_rd(U64.is_zero(o), o, w, q, fd, x, v)
    case 1n+(+p), AcWin{w, a, src}:
      pl_go(p, o, win_go(src_win(src), w, a, p, o, x, v), x, v)
    case 1n+(+p), AcRd{w, q, fd}:
      pl_go(p, o, rd_step(p, o, w, q, fd, x, v), x, v)


# the fs layer's move taken: its request, or on with the walk (the
# member's data skipped, or written to fd) or with the deferred
# directories
def x_out(r: Fx, k: Cx) -> Go:
  match r, k:
    case FxQ{q, xo, mc, x}, c:
      Go{q, SX{mc, xo, x, c}}
    case FxSkip{x}, CxWalk{a, src, f, o, v, off, size, n}:
      +sz = size
      pl_go(f, o, AcWin{WSkip{sz, (off + 512 : U32), Ustar.padding(sz)}, a, src}, x, v)
    case FxSkip{x}, CxFin{rest, code, line, f, o}:
      x_fin_next(rest, x, line, f, o)
    case FxData{x, fd, m}, CxWalk{a, src, f, o, v, off, size, n}:
      +d = fd
      +s0 = (off + 512 : U32)
      +sz = size
      +mm = U64.clamp(sz, room_at(s0, n))
      Go{QWrite{d, a, s0, mm}, SOArr{WData{d, m, U64.sub_u32(sz, mm), (s0 + mm : U32), Ustar.padding(sz)}, src, f, o, x, v}}
    case FxData{x, fd, m}, CxFin{rest, code, line, f, o}:
      die("tar: internal: data at the end")

# an fs answer spends a unit of the walk's fuel (the deferred pass's
# too): at 0, one of the yields' count o and xinner(o) more, so f + (2^20
# + 1) o drops by one; none left, the step limit
def x_park(z: Bool, r: Fx, k: Cx) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      x_out(r, k)

def x_spend_w(f: Nat, +o: U64.U64, r: Fx, a: Array<U32>, src: Src, +v: Bool, +off: U32, +size: U64.U64, +n: U32) -> Go:
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      x_park(U64.is_zero(o), r, CxWalk{a, src, xinner(o2), o2, v, off, size, n})
    case 1n+p:
      x_out(r, CxWalk{a, src, p, o, v, off, size, n})

def x_spend_f(f: Nat, +o: U64.U64, r: Fx, +rest: List<&2, Dm>, +code: U32, +line: String) -> Go:
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      x_park(U64.is_zero(o), r, CxFin{rest, code, line, xinner(o2), o2})
    case 1n+p:
      x_out(r, CxFin{rest, code, line, p, o})

def x_spend(r: Fx, k: Cx) -> Go:
  match k:
    case CxWalk{a, src, f, o, v, off, size, n}:
      x_spend_w(f, o, r, a, src, v, off, size, n)
    case CxFin{rest, code, line, f, o}:
      x_spend_f(f, o, r, rest, code, line)

def x_wrote(ok: Bool, +err: U32, w: Want, a: Array<U32>, src: Src, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  match ok:
    case True{}:
      pl_go(f, o, AcWin{w, a, src}, x, v)
    case False{}:
      x_stop(w, x, "tar: write error (errno " ++ Ustar.dec(err, "") ++ ")", f, o)

def x_chk(ok: Bool, +fd: U32, gz: Bool, +v: Bool, +file: String) -> Go:
  match ok:
    case True{}:
      Go{QClose{fd}, SXChk2{gz, v, file}}
    case False{}:
      die("tar: x needs a file system (this backend has none)")

# a member's print or message answered: its data skipped, or the put
def so_in(st: St, src: Src, f: Nat, +o: U64.U64) -> Go:
  match st:
    case SWalk{p, a, off, size, n, x, v}:
      +xx = x
      +vv = v
      +sz = size
      pl_go(f, o, AcWin{WSkip{sz, (off + 512 : U32), Ustar.padding(sz)}, a, src}, xx, vv)
    case SXSay{p, a, name, off, size, n, x, v}:
      +oo = off
      cut(QPut{name, a, (oo + 512 : U32), 0}, oo, size, n, src, f, o, x, v)
    case s:
      die("tar: internal: a walk state expected")

# The start: gzip'd input (z, or gzip's magic, as bsdtar detects it) goes
# through the reader, with the first window as its input window; plain
# input is walked in that window. The reader is told the file's size, but
# both walks (gzip'd and plain) yield as the standard input's does
# (2^64 - 1 times): what the reader writes out may be far more than the
# file's bytes. (xinner(size) is xinner(u64_max()), 2^20, kept folded by size.)
def x_gz(z: Bool, a: Array<U32>, +x: Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32) -> Go:
  match z:
    case True{}:
      pl_go(xinner(size), u64_max(), AcRd{WHead{0}, gz_start(a, k, size, 1048576), fd}, x, v)
    case False{}:
      pl_go(xinner(size), u64_max(), AcWin{WHead{0}, a, CFile{k, U64.zero(), size, fd}}, x, v)

def x_first(r: Array<U32> & Bool, gz: Bool, +x: Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32) -> Go:
  (a, magic) = r
  x_gz(gz || magic, a, x, v, fd, size, k)

# the first window of a file of size bytes (descriptor fd)
def x_size(gz: Bool, +x: Xs, +v: Bool, +fd: U32, +size: U64.U64) -> Go:
  +k = U64.clamp(size, wcap())
  Go{QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, k}, SXFirst{gz, x, v, fd, size, k}}

# A read of the archive file: all n bytes asked, or tar dies (an error, or
# a file shorter than its size said)
def rd_full(ok: Bool, g: Go) -> Go:
  match ok:
    case True{}:
      g
    case False{}:
      die("tar: error reading the archive")

def rd_ok(+err: U32, +got: U32, +n: U32) -> Bool:
  U32.is_eq(err, 0) && U32.is_eq(got, n)

# a file window's byte count (the read asked for all of it)
def src_wn(src: Src) -> Src & U32:
  match src:
    case CFile{n, base, size, fd}:
      +nn = n
      (CFile{nn, base, size, fd}, nn)
    case s:
      (s, 0)

def so_read(r: Src & U32, +err: U32, +got: U32, w: Want, a: Array<U32>, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  (src, n) = r
  rd_full(rd_ok(err, got, n), pl_go(f, o, AcWin{w, a, src}, x, v))

# the archive opened (kind 0) or not; then its size (fstat's words, kind 0)
def x_opened(ok: Bool, gz: Bool, +x: Xs, +v: Bool, +fd: U32) -> Go:
  match ok:
    case True{}:
      Go{QStatIn{fd}, SXSize{gz, x, v, fd}}
    case False{}:
      die("tar: cannot open the archive")

def x_sized(ok: Bool, gz: Bool, +x: Xs, +v: Bool, +fd: U32, st: Stt) -> Go:
  match ok, st:
    case True{}, Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      x_size(gz, x, v, fd, size)
    case False{}, s:
      die("tar: cannot read the archive's size")

# tar x (extract) or tar t of the file path (its name as typed)
def x_start(gz: Bool, +x: Xs, +v: Bool, +path: String) -> Go:
  Go{QOpenIn{Hs.utf8(path)}, SXOpen{gz, x, v}}

# The standard input, read on in order (its size is known once a read
# comes back short): gzip'd, the reader is told 2^64 - 1 bytes until then
def in_go(z: Bool, +short: Bool, a: Array<U32>, +got: U32, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  match z:
    case True{}:
      pl_go(xinner(o), o, AcRd{WHead{0}, gz_start(a, got, Bool.pick(U64.U64, short, U64.from_u32(got), o), 1048576), in_fd()}, x, v)
    case False{}:
      pl_go(xinner(o), o, AcWin{WHead{0}, a, CIn{got, U64.zero(), short, "/dev/stdin"}}, x, v)

def in_peek(r: Array<U32> & Bool, +got: U32, gz: Bool, +x: Xs, +v: Bool) -> Go:
  (a, magic) = r
  in_go(gz || magic, U32.is_lt(got, wcap()), a, got, u64_max(), x, v)

# the standard input's first window (gzip'd input is detected by its
# magic, as bsdtar does, with or without z)
def in_first(r: Array<U32> & U32, gz: Bool, +x: Xs, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  in_peek(Gzip.is_gzip(a), g, gz, x, v)

# tar x or tar t of file: streamed from a file, or from the standard input
def x_dash(dash: Bool, gz: Bool, +x: Xs, +v: Bool, +file: String) -> Go:
  match dash:
    case True{}:
      Go{QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, wcap()}, SXIn{gz, x, v}}
    case False{}:
      x_start(gz, x, v, file)

def x_in(gz: Bool, +x: Xs, +v: Bool, +file: String) -> Go:
  x_dash(String.eq(file, "-"), gz, x, v, file)

# A plain archive in a file is listed one header at a time: a 512-byte fill
# at each header's offset, so the payloads are never read. o bounds the
# headers read (the file's size and 4): each takes 512 bytes of the file,
# read at most twice, so it is never spent.
# A pax or GNU header the 16 KiB do not resolve (more_kind, or a GNU long
# name) is listed by the streaming walk from its offset on (at), in
# windows of the file.
def ls_stream(+at: U64.U64, +fd: U32, +n: U64.U64) -> Go:
  +k = U64.clamp(U64.sub_sat(n, at), wcap())
  Go{QPreadIn{fd, at, Array.new(U32, 18n, 0), 0, k}, SOArr{WHead{0}, CFile{k, at, n, fd}, xinner(n), n, xs_list(), False{}}}

# A pax header ('x' or 'g') read in 512 bytes is read again with what
# follows it (up to 16 KiB), so that the member it names comes with it;
# hoff is the member's header within the bytes read. SLHdr tells the second
# read by its length, so it must be more than 512 bytes: when nothing
# follows the header (the archive is cut there), or its size is so near
# 2^64 that want wrapped, the streaming walk reads it.
def ls_again(more: Bool, o: U64.U64, +off: U64.U64, +take: U32, +fd: U32, +n: U64.U64) -> Go:
  match more:
    case True{}:
      Go{QPreadIn{fd, off, Array.new(U32, 12n, 0), 0, take}, SLHdr{o, off, fd, n, take}}
    case False{}:
      ls_stream(off, fd, n)

def ls_big(o: U64.U64, +off: U64.U64, +want: U32, +fd: U32, +n: U64.U64) -> Go:
  +take = U64.clamp(U64.sub_sat(n, off), umin(want, 16384))
  ls_again(U32.is_lt(512, take), o, off, take, fd, n)

def ls_emit(short: Bool, o: U64.U64, +name: String, +size: U64.U64, +start: U64.U64, +fd: U32, +n: U64.U64) -> Go:
  match short:
    case True{}:
      die("tar: unexpected end of archive")
    case False{}:
      Go{QPrint{u8text(name)}, SLNext{o, U64.add_u32(U64.add(start, size), Ustar.padding(size)), fd, n}}

def ls_print(long: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +fd: U32, +n: U64.U64) -> Go:
  match long:
    case True{}:
      die("tar: a name longer than 65536 bytes")
    case False{}:
      +start = U64.add_u32(off, (hoff + 512 : U32))
      +left = U64.sub_sat(n, start)
      short = U64.lt(n, start) || U64.lt(left, size) || U32.is_lt(U64.clamp(U64.sub_sat(left, size), 512), Ustar.padding(size))
      ls_emit(short, o, name, size, start, fd, n)

def ls_live(end: Bool, pax: Bool, meta: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +fd: U32, +n: U64.U64) -> Go:
  match end, pax, meta:
    case True{}, x, y:
      finish()
    case False{}, True{}, y:
      ls_big(o, off, U64.clamp(U64.add_u32(size, (1024 + Ustar.padding(size) : U32)), 16384), fd, n)
    case False{}, False{}, True{}:
      ls_stream(U64.add_u32(off, hoff), fd, n)
    case False{}, False{}, False{}:
      ls_print(U32.is_lt(65536, Ustar.slen(name, 0)), o, name, size, off, hoff, fd, n)

def ls_sum(bad: Bool, end: Bool, pax: Bool, meta: Bool, o: U64.U64, +name: String, +size: U64.U64, +off: U64.U64, +hoff: U32, +fd: U32, +n: U64.U64) -> Go:
  match bad:
    case True{}:
      die("tar: header checksum error")
    case False{}:
      ls_live(end, pax, meta, o, name, size, off, hoff, fd, n)

def ls_go(z: Bool, +o: U64.U64, h: Ustar.Hdr, +off: U64.U64, +fd: U32, +n: U64.U64, +big: Bool) -> Go:
  match z:
    case True{}:
      die("tar: step limit")
    case False{}:
      match h:
        case Ustar.Hdr{a, name, size, kind, hoff, end}:
          +k = kind
          +pax = Bool.and(Bool.not(big), Bool.or(U32.is_eq(k, 120), U32.is_eq(k, 103)))
          ls_sum(U32.is_eq(k, Ustar.bad_kind()), end, pax, meta_kind(k), U64.sub_u32(o, 1), name, size, off, hoff, fd, n)

def ls_checked(short: Bool, +o: U64.U64, h: Ustar.Hdr, +off: U64.U64, +fd: U32, +n: U64.U64, +big: Bool) -> Go:
  match short:
    case True{}:
      die("tar: unexpected end of archive")
    case False{}:
      ls_go(U64.is_zero(o), o, h, off, fd, n, big)

def ls_next(+o: U64.U64, h: Ustar.Hdr, +off: U64.U64, +fd: U32, +n: U64.U64, +big: Bool) -> Go:
  ls_checked(Bool.not(U64.eq(off, n)) && U32.is_lt(U64.clamp(U64.sub_sat(n, off), 512), 512), o, h, off, fd, n, big)

# a header read: 512 bytes as they are, more (ls_big) pax-aware
def ls_hdr(big: Bool, +o: U64.U64, a: Array<U32>, +off: U64.U64, +fd: U32, +n: U64.U64, +got: U32) -> Go:
  match big:
    case True{}:
      ls_next(o, Ustar.header_at_x(a, 0, got), off, fd, n, True{})
    case False{}:
      ls_next(o, Ustar.header_at(a, 0, got), off, fd, n, False{})

def ls_fill(o: U64.U64, +off: U64.U64, +fd: U32, +n: U64.U64) -> Go:
  +take = U64.clamp(U64.sub_sat(n, off), 512)
  Go{QPreadIn{fd, off, Array.new(U32, 8n, 0), 0, take}, SLHdr{o, off, fd, n, take}}

# gzip's magic: the file (already open, its size n known) is listed as
# tar tz lists it
def ls_magic(magic: Bool, a: Array<U32>, +fd: U32, +n: U64.U64, +got: U32) -> Go:
  match magic:
    case True{}:
      x_size(True{}, xs_list(), False{}, fd, n)
    case False{}:
      ls_next(U64.add_u32(n, 4), Ustar.header_at(a, 0, got), U64.zero(), fd, n, False{})

def ls_first(r: Array<U32> & Bool, +fd: U32, +n: U64.U64, +got: U32) -> Go:
  (a, magic) = r
  ls_magic(magic, a, fd, n, got)

def ls_start(+fd: U32, +n: U64.U64) -> Go:
  +take = U64.clamp(n, 512)
  Go{QPreadIn{fd, U64.zero(), Array.new(U32, 8n, 0), 0, take}, SLFirst{fd, n, take}}

# the plain archive opened for tar t (kind 0) or not; then its size
def ls_opened(ok: Bool, +fd: U32) -> Go:
  match ok:
    case True{}:
      Go{QStatIn{fd}, SLSize{fd}}
    case False{}:
      die("tar: cannot open the archive")

def ls_sized(ok: Bool, +fd: U32, st: Stt) -> Go:
  match ok, st:
    case True{}, Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      ls_start(fd, size)
    case False{}, s:
      die("tar: cannot read the archive's size")

# the standard input's window refilled: the kept bytes, then got more
def in_more(r: Array<U32> & U32, w: Want, +base: U64.U64, +keep: U32, +want: U32, +path: String, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  pl_go(f, o, AcWin{w, a, CIn{(keep + g : U32), base, U32.is_lt(g, want), path}}, x, v)

# the gzip source's input read on from the standard input
def fed_in(r: Array<U32> & U32, w: Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, f: Nat, +o: U64.U64, +x: Xs, +v: Bool) -> Go:
  (a, got) = r
  +g = got
  pl_go(f, o, AcRd{w, gz_fed(a, start, g, gs_sized(U32.is_lt(g, k), s, U64.add_u32(off, g))), in_fd()}, x, v)

# Start
# -----

def list_plain(+file: String, +verbose: Bool, stream: Bool) -> Go:
  match stream:
    case True{}:
      Go{QOpenIn{Hs.utf8(path_in(file))}, SLOpen{}}
    case False{}:
      x_in(False{}, xs_list(), verbose, file)

def list_in(gz: Bool, +file: String, +verbose: Bool) -> Go:
  match gz:
    case True{}:
      x_in(True{}, xs_list(), verbose, file)
    case False{}:
      list_plain(file, verbose, Bool.not(String.eq(file, "-")) && Bool.not(verbose))

def run_mode(create: Bool, extract: Bool, list: Bool, gz: Bool, verbose: Bool, +file: String, +level: U32, members: List<&2, String>) -> Go:
  match create, extract, list:
    case True{}, k1, k2:
      create_start(members, gz, verbose, path_out(file), level)
    case False{}, True{}, k2:
      Go{QOpenAt{4294967295, ".", 33, 0}, SXChk{gz, verbose, file}}
    case False{}, False{}, True{}:
      list_in(gz, file, verbose)
    case False{}, False{}, False{}:
      usage()

def start_opts(o: Opts, members: List<&2, String>) -> Go:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +m = mode
      run_mode(U32.is_eq(m, 1), U32.is_eq(m, 2), U32.is_eq(m, 3), gz, verbose, file, level, members)

def start(p: Opts & List<&2, String>) -> Go:
  (o, members) = p
  start_opts(o, members)

# the command line after the program's name, else TAR_ARGS's words
def args_got(args: List<String>) -> Go:
  match args:
    case Con{prog, Con{h, t}}:
      start(parse(args_list(h <> t)))
    case _:
      Go{QEnv{"TAR_ARGS"}, SEnv{}}

def env_got(r: Result<&1, &1, U32 & String, String>) -> Go:
  match r:
    case Done{line}:
      start(parse(words(line)))
    case Fail{e}:
      usage()

# the first request
def boot() -> Go:
  Go{QArgs{}, SArgs{}}

# a bound on a run's requests, for the loops that drive the machine: a
# run at depth d makes at most 2^d of them, so depth() allows 2^64 (an
# archive of up to 2^62 bytes takes fewer)
def depth() -> Nat:
  64n

# The model's tar x and tar t runs (tar.bend drives the real one at
# depth()): their walk fuel (f, o), f looks then a yield, o yields of
# xinner = 2^20 looks each (o < 2^64), spends a unit per look at the
# window and per fs answer (x_spend; the deferred pass after the walk
# goes on with the walk's (f, o)), so f + (2^20 + 1) o < 2^85 drops by
# one each time. Between two units spent a run makes at most a few
# requests (a yield, the reader's 2, a data write and its metadata and
# close), so it stops within 2^85 * 8 = 2^88 steps, and depth 112 (2^112
# steps) bounds it with room to spare
def xdepth() -> Nat:
  112n

# xdepth() whatever the input, spelled as a match on the input so that,
# for an unknown input, a checker unfolding a model run (extract_run,
# x_trace(_w), run_list, cli_extract) stops at the depth instead of running
# its 2^112 steps
def xdepth_in(bytes: List<&2, U32>) -> Nat:
  match bytes:
    case []:
      xdepth()
    case h <> t:
      xdepth()

# a size as the effect answers it: (hi, lo)
def ans_size(r: U32 & U32) -> Ans:
  (hi, lo) = r
  ASize{U64.U64{hi, lo}}

# the posix-at effects' answers
def ans_kv(r: U32 & U32) -> Ans:
  (k, v) = r
  AKv{k, v}

def ans_stat(r: U32 & U32 & List<U32>) -> Ans:
  (k, rest) = r
  (v, ws) = rest
  AStat{k, v, ws}

def ans_names(r: U32 & List<String>) -> Ans:
  (e, ns) = r
  ANames{e, ns}

def ans_str(r: U32 & String) -> Ans:
  (e, s) = r
  AStr{e, s}

def ans_s(s: String) -> Ans:
  AStr{0, s}

def ans_read(r: Array<U32> & U32 & U32) -> Ans:
  (a, rest) = r
  (e, n) = rest
  ARead{a, e, n}

def ans_wr(r: Array<U32> & U32) -> Ans:
  (a, e) = r
  AWr{a, e}

def ans_who(r: U32 & U32 & U32) -> Ans:
  (u, rest) = r
  (g, m) = rest
  AWho{u, g, m}

# The step
# --------

def step(st: St, ans: Ans) -> Go:
  match st, ans:
    case SArgs{}, AArgs{args}:
      args_got(args)
    case SEnv{}, AEnv{r}:
      env_got(r)
    case SThreads{names, gz, verbose, out, level}, ANum{n}:
      cr_cfg(names, gz, verbose, out, level, n)
    case SCrOut{rs, cfg}, AArr{a}:
      +c = cfg
      Go{QStatAt{4294967295, Hs.utf8(cfg_out(c)), 1}, SCrId{rs, c}}
    case SCrId{rs, cfg}, AStat{k, v, ws}:
      cr_out_id(U32.is_eq(k, 0), rs, ws, cfg)
    case SCrHead{sc, bx}, AArr{a}:
      +b = bx
      cr_resume(CsNext{}, batch_new(cfg_depth(bx_cfg(b)), cfg_cap(bx_cfg(b))), sc, b)
    case SScan{k, sc, fuel, ob, bx}, a:
      sk_step(k, a, sc, fuel, ob, bx)
    case SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, ARead{a, err, got}:
      cr_read(U32.is_eq(err, 0) && U32.is_eq(got, n), fuel, more, src, a, cap, pos, path, sc, bx)
    case SCRd{fuel, more, src, a, cap, pos, sc, bx}, AGo{}:
      +b = bx
      +c = sc
      cf_next(cf_go(fuel, more, src, Words.Sink{a, cap, pos}, bx_limit(b)), c, b, sc_done(c))
    case SCPlain{src, done, sc, bx}, AArr{a}:
      cr_plain_next(done, src, sc, bx)
    case SCParts{parts, k, sc, bx}, AArr{a}:
      cr_parts_next(parts, k, sc, bx)
    case SCTrail{bx}, AArr{a}:
      cr_finish(bx)
    case SMan{name, rest, acc, +cfg}, ASize{size}:
      man_got(cfg_verbose(cfg), name, size, rest, acc, cfg)
    case SManSay{rest, acc, cfg}, AGo{}:
      man_next(rest, acc, cfg)
    case SCreated{members, +cfg}, AArr{a}:
      begin_body(cfg_gz(cfg), members, cfg)
    case SHead{members, cfg}, AArr{a}:
      first_batch(members, cfg)
    case SFillW{fuel, more, src, cap, pos, +dict, crc, total, +cfg}, AArr{a}:
      fill_next(fill_go(fuel, more, src, Words.Sink{a, cap, pos}, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)
    case SPlainW{src, done, cfg}, AArr{a}:
      plain_next(done, src, cfg)
    case SParts{parts, k, cfg}, AArr{a}:
      parts_next(parts, k, cfg)
    case SXIn{gz, x, v}, AData{r}:
      in_first(r, gz, x, v)
    case SXOpen{gz, x, v}, AKv{k, fd}:
      x_opened(U32.is_eq(k, 0), gz, x, v, fd)
    case SXSize{gz, x, v, fd}, AStat{k, e, ws}:
      x_sized(U32.is_eq(k, 0), gz, x, v, fd, stt_of(ws))
    case SXFirst{gz, x, v, fd, size, +k}, ARead{a, err, got}:
      rd_full(rd_ok(err, got, k), x_first(Gzip.is_gzip(a), gz, x, v, fd, size, k))
    case SOIn{inner, src, f, o}, AGo{}:
      so_in(inner, src, f, o)
    case SLv{pre, t, post, k}, AWords{ws}:
      Go{QPrint{pre ++ lv_date(lv_list(ws), t) ++ post}, k}
    case SOArr{w, src, f, o, x, v}, ARead{a, err, got}:
      so_read(src_wn(src), err, got, w, a, f, o, x, v)
    case SOArr{w, src, f, o, x, v}, AWr{a, err}:
      +e = err
      x_wrote(U32.is_eq(e, 0), e, w, a, src, f, o, x, v)
    case SXEntW{r, k}, AGo{}:
      x_q(r, k)
    case SX{mc, xo, x, k}, ans:
      x_spend(x_ans(mc, xo, x, ans), k)
    case SXMeta{fd, w, a, src, f, o, x, v}, ANum{e}:
      Go{QClose{fd}, SXClose{w, a, src, f, o, x, v}}
    case SXClose{w, a, src, f, o, x, v}, ANum{e}:
      pl_go(f, o, AcWin{w, a, src}, x, v)
    case SXStop{x, line, f, o}, ANum{e}:
      x_fin(x, line, f, o)
    case SXChk{gz, v, file}, AKv{k, fd}:
      x_chk(U32.is_eq(k, 0), fd, gz, v, file)
    case SXChk2{gz, v, file}, ANum{e}:
      Go{QWho{}, SXWho{gz, v, file}}
    case SXWho{gz, v, file}, AWho{euid, egid, umask}:
      x_in(gz, xs_new(U32.is_eq(euid, 0)), v, file)
    case SOIn2{w, base, keep, want, path, f, o, x, v}, AData{r}:
      in_more(r, w, base, keep, want, path, f, o, x, v)
    case SOFeed{w, s, start, +k, fd, f, o, x, v}, ARead{a, err, got}:
      rd_full(rd_ok(err, got, k), pl_go(f, o, AcRd{w, gz_fed(a, start, k, s), fd}, x, v))
    case SOFeedIn{w, s, off, start, k, path, f, o, x, v}, AData{r}:
      fed_in(r, w, s, off, start, k, path, f, o, x, v)
    case SOYield{w, s, fd, f, o, x, v}, ANum{k}:
      pl_go(f, o, AcRd{w, gz_go(s), fd}, x, v)
    case SOWin{w, a, src, +o, x, v}, ANum{k}:
      pl_go(xinner(o), o, AcWin{w, a, src}, x, v)
    case SORd{w, q, fd, +o, x, v}, ANum{k}:
      pl_go(xinner(o), o, AcRd{w, q, fd}, x, v)
    case SLOpen{}, AKv{k, fd}:
      ls_opened(U32.is_eq(k, 0), fd)
    case SLSize{fd}, AStat{k, e, ws}:
      ls_sized(U32.is_eq(k, 0), fd, stt_of(ws))
    case SLFirst{fd, n, +got}, ARead{a, err, g}:
      rd_full(rd_ok(err, g, got), ls_first(Gzip.is_gzip(a), fd, n, got))
    case SLNext{o, off, fd, n}, AGo{}:
      ls_fill(o, off, fd, n)
    case SLHdr{o, off, fd, n, +got}, ARead{a, err, g}:
      rd_full(rd_ok(err, g, got), ls_hdr(U32.is_lt(512, got), o, a, off, fd, n, got))
    case SEnd{}, x:
      finish()
    case s, x:
      die("tar: internal: an answer the machine did not ask for")

# The model's runs
# ----------------
# The same step against the filesystem model: fs.bend's World and
# fsm.bend's calls (the *at() family, by descriptor numbers that are the
# model's descriptor indices). Each request is answered as the C effects
# answer it, with the error kinds of posix-at; the archive's own reads and
# writes by name (QSize, QFill, QPut, QAppend) go to the world's files
# (names UTF-8 encoded, as the driver's C strings are), "/dev/stdout" to
# the output stream, and the standard input is a byte list.
#
# Who answers the extraction's calls (fst.bend's requests, logged with
# their answers, last first, as fst.trace_ok reads them): the model
# (OqM), any list of answers (OqL: a hostile or racing filesystem; an
# empty list answers kind 6), or a filesystem that accepts every call
# (OqY: descriptors 0, 1, .. handed out; the log of entries made, with
# the data written, is run_list). The model's runs also log every name a
# successful call changed (Fs.Mut: its directory, whether that directory
# is reached from the current one through directories, whether the name
# could have led elsewhere: not a single safe component).

def llen(xs: List<&2, U32>, +acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      llen(t, (acc + 1 : U32))

def inc_sat(+c: U64.U64) -> U64.U64:
  Bool.pick(U64.U64, U64.carry(c, U64.from_u32(1)), c, U64.add(c, U64.from_u32(1)))

def len64(xs: List<&2, U32>, +acc: U64.U64) -> U64.U64:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      len64(t, inc_sat(acc))

def fsize(+xs: List<&2, U32>) -> U64.U64:
  len64(xs, U64.zero())

def wb_set(r: Array<U32> & U32, +q: U32, +sh: U32, +b: U32) -> Array<U32>:
  (a, w) = r
  Array.set(U32, a, q, ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32))

def wb_go(xs: List<&2, U32>, a: Array<U32>, +j: U32) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case Con{h, t}:
      wb_go(t, wb_set(Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), h), (j + 1 : U32))

type Rb is Type:
  Rb{a: Array<U32>, out: List<&2, U32>}

def rb_cons(r: Array<U32> & U32, out: List<&2, U32>) -> Rb:
  (a, b) = r
  Rb{a, b <> out}

def rb_go(n: Nat, st: Rb, +j: U32) -> Rb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Rb{a, out}:
      rb_go(p, rb_cons(Words.byte_at(a, j), out), (j + 1 : U32))

def ended(stop: Bool, st: St) -> Bool:
  match stop, st:
    case True{}, SEnd{}:
      True{}
    case _, _:
      False{}

def strs(xs: List<&2, String>) -> List<String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> strs(t)

# a call's directory argument (4294967295: the current directory)
def m_dir(+d: U32) -> M.Dir:
  Bool.pick(M.Dir, U32.is_eq(d, 4294967295), M.DCwd{}, M.DFd{U32.to_nat(d)})

def m_bit(+f: U32, +b: U32) -> Bool:
  Bool.not(U32.is_eq((f .&. b : U32), 0))

# posix-at's open flags: read 1, write 2, create 4, exclusive 8, no-follow
# 16, directory 32 (non-blocking 64 and truncate 128 mean nothing here)
def m_fl(+f: U32) -> M.Fl:
  M.Fl{m_bit(f, 1), m_bit(f, 2), m_bit(f, 4), m_bit(f, 8), m_bit(f, 16), m_bit(f, 32)}

def m_nk(+t: U32) -> M.Nk:
  Bool.pick(M.Nk, U32.is_eq(t, 4), M.NkFifo{}, Bool.pick(M.Nk, U32.is_eq(t, 5), M.NkChr{}, M.NkBlk{}))

def u_nz(+v: U32) -> Bool:
  Bool.not(U32.is_eq(v, 0))

# posix-at's error kinds, and errnos for the messages
def er_kind(e: M.Er) -> U32:
  match e:
    case M.ENoEnt{}:
      1
    case M.EExist{}:
      2
    case M.ENotDir{}:
      3
    case M.ENotEmpty{}:
      4
    case M.EIsDir{}:
      5
    case M.EOther{}:
      6

def er_no(e: M.Er) -> U32:
  match e:
    case M.ENoEnt{}:
      2
    case M.EExist{}:
      17
    case M.ENotDir{}:
      20
    case M.ENotEmpty{}:
      66
    case M.EIsDir{}:
      21
    case M.EOther{}:
      1

def kind_er(+k: U32) -> M.Er:
  Bool.pick(M.Er, U32.is_eq(k, 1), M.ENoEnt{}, Bool.pick(M.Er, U32.is_eq(k, 2), M.EExist{}, Bool.pick(M.Er, U32.is_eq(k, 3), M.ENotDir{}, Bool.pick(M.Er, U32.is_eq(k, 4), M.ENotEmpty{}, Bool.pick(M.Er, U32.is_eq(k, 5), M.EIsDir{}, M.EOther{})))))

def rs_kv(r: M.Rs) -> Ans:
  match r:
    case M.ROk{v}:
      AKv{0, U32.from_nat(v)}
    case M.RErr{+e}:
      AKv{er_kind(e), er_no(e)}

def rs_err(r: M.Rs) -> U32:
  match r:
    case M.ROk{v}:
      0
    case M.RErr{e}:
      er_no(e)

def kv_rs(+k: U32, +v: U32) -> M.Rs:
  Bool.pick(M.Rs, U32.is_eq(k, 0), M.ROk{U32.to_nat(v)}, M.RErr{kind_er(k)})

def e_rs(+e: U32) -> M.Rs:
  Bool.pick(M.Rs, U32.is_eq(e, 0), M.ROk{0n}, M.RErr{M.EOther{}})

# the extraction's fs requests as fst's (a write's bytes taken from its
# array, which goes back with them), or another request
type Fq is Type:
  FqRq{r: Ft.Rq}
  FqWrite{r: Ft.Rq, a: Array<U32>}
  FqNo{q: Req}

def fq_write(+fd: U32, r: Rb) -> Fq:
  match r:
    case Rb{a, o}:
      FqWrite{Ft.QWrite{U32.to_nat(fd), List.reverse(&2, U32, o)}, a}

def fs_rq(q: Req) -> Fq:
  match q:
    case QOpenAt{d, name, fl, mode}:
      FqRq{Ft.QOpen{m_dir(d), name, m_fl(fl), mode}}
    case QMkdirAt{d, name, mode}:
      FqRq{Ft.QMkdir{m_dir(d), name, mode}}
    case QUnlinkAt{d, name, rmdir}:
      FqRq{Ft.QUnlink{m_dir(d), name, u_nz(rmdir)}}
    case QSymlinkAt{target, d, name}:
      FqRq{Ft.QSymlink{target, m_dir(d), name}}
    case QLinkAt{od, oname, d, name}:
      FqRq{Ft.QLink{m_dir(od), oname, m_dir(d), name}}
    case QMknodAt{d, name, t, mode, maj, min}:
      FqRq{Ft.QMknod{m_dir(d), name, m_nk(t), mode, maj, min}}
    case QWrite{fd, a, start, n}:
      fq_write(fd, rb_go(U32.to_nat(n), Rb{a, []}, start))
    case QClose{fd}:
      FqRq{Ft.QClose{U32.to_nat(fd)}}
    case QFMeta{fd, own, uid, gid, mode, mtime, ns}:
      FqRq{Ft.QFMeta{U32.to_nat(fd), u_nz(own), uid, gid, mode, mtime, ns}}
    case QLMetaAt{d, name, own, uid, gid, setmode, mode, mtime, ns}:
      FqRq{Ft.QLMeta{m_dir(d), name, u_nz(own), uid, gid, u_nz(setmode), mode, mtime, ns}}
    case QWho{}:
      FqRq{Ft.QWho{}}
    case QUserId{name}:
      FqRq{Ft.QUid{name}}
    case QGroupId{name}:
      FqRq{Ft.QGid{name}}
    case q2:
      FqNo{q2}

# The model's answer to an fs request, as the machine reads it
def id_kv(m: Maybe<&2, U32>) -> Ans:
  match m:
    case Some{v}:
      AKv{1, v}
    case None{}:
      AKv{0, 0}

def m_ans(+r: Ft.Rq, +fa: Ft.Ans, +w: Fs.World) -> Ans:
  match r:
    case Ft.QWho{}:
      AWho{Fs.euid(w), Fs.egid(w), Fs.umask(w)}
    case Ft.QUid{n}:
      id_kv(Ft.a_id(fa))
    case Ft.QGid{n}:
      id_kv(Ft.a_id(fa))
    case Ft.QClose{fd}:
      ANum{rs_err(Ft.a_rs(fa))}
    case Ft.QFMeta{fd, ch, u, g, md, t, x}:
      ANum{rs_err(Ft.a_rs(fa))}
    case Ft.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      ANum{rs_err(Ft.a_rs(fa))}
    case _:
      rs_kv(Ft.a_rs(fa))

# a hostile answer as fst reads it (the machine reads it as it is): its
# kind and numbers
type Av is Data:
  VKv{k: U32, v: U32}
  VNum{e: U32}
  VWho{u: U32}
  VWr{e: U32}
  VNo{}

def ans_split(a: Ans) -> Ans & Av:
  match a:
    case AKv{+k, +v}:
      (AKv{k, v}, VKv{k, v})
    case ANum{+e}:
      (ANum{e}, VNum{e})
    case AWho{+u, g, m}:
      (AWho{u, g, m}, VWho{u})
    case AWr{arr, +e}:
      (AWr{arr, e}, VWr{e})
    case a2:
      (a2, VNo{})

def av_kv(v: Av) -> M.Rs:
  match v:
    case VKv{k, x}:
      kv_rs(k, x)
    case _:
      M.RErr{M.EOther{}}

def av_wr(v: Av) -> M.Rs:
  match v:
    case VWr{e}:
      e_rs(e)
    case _:
      M.RErr{M.EOther{}}

def av_num(v: Av) -> M.Rs:
  match v:
    case VNum{e}:
      e_rs(e)
    case _:
      M.RErr{M.EOther{}}

def av_root(v: Av) -> Bool:
  match v:
    case VWho{u}:
      U32.is_eq(u, 0)
    case _:
      False{}

def av_id(v: Av) -> Maybe<&2, U32>:
  match v:
    case VKv{+k, x}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(k, 1), Some{x}, None{})
    case _:
      None{}

def ft_of(+r: Ft.Rq, v: Av) -> Ft.Ans:
  match r:
    case Ft.QWrite{fd, bs}:
      Ft.ARs{av_wr(v)}
    case Ft.QClose{fd}:
      Ft.ARs{av_num(v)}
    case Ft.QFMeta{fd, ch, u, g, md, t, x}:
      Ft.ARs{av_num(v)}
    case Ft.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      Ft.ARs{av_num(v)}
    case Ft.QWho{}:
      Ft.AWho{av_root(v)}
    case Ft.QUid{n}:
      Ft.AId{av_id(v)}
    case Ft.QGid{n}:
      Ft.AId{av_id(v)}
    case _:
      Ft.ARs{av_kv(v)}

# The mutation log: dir reached from the current directory through
# directories (fuel: the node count)
def under_ks(fuel: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +i: Nat) -> Bool:
  match fuel, ks:
    case 0n, k:
      False{}
    case 1n+f, Nil{}:
      False{}
    case 1n+(+f), Con{Fs.Kid{n, +j}, t}:
      +nd = M.nget(ns, j)
      (Nat.is_eq(j, i) && M.is_dir(nd)) || (M.is_dir(nd) && under_ks(f, M.kids_of(nd), ns, i)) || under_ks(1n+f, t, ns, i)

def under(+w: Fs.World, +i: Nat) -> Bool:
  +ns = Fs.nodes(w)
  Nat.is_eq(i, Fs.cwd(w)) || under_ks(M.nlen(ns), M.kids_of(M.nget(ns, Fs.cwd(w))), ns, i)

def mut_at(dr: M.Dr, +w: Fs.World, +name: String) -> List<&2, Fs.Mut>:
  match dr:
    case M.DOk{+i}:
      [Fs.Mut{i, name, under(w, i), Bool.not(M.safe_c(name))}]
    case M.DBad{e}:
      []

def fl_creat(fl: M.Fl) -> Bool:
  match fl:
    case M.Fl{rd, wr, cr, ex, nf, dr}:
      cr

def mut_if(c: Bool, +ps: M.Ps, d: M.Dir, +name: String) -> List<&2, Fs.Mut>:
  match c:
    case True{}:
      mut_at(M.dres(ps, d), M.ps_w(ps), name)
    case False{}:
      []

def mut_rq(+r: Ft.Rq, +ps: M.Ps) -> List<&2, Fs.Mut>:
  match r:
    case Ft.QOpen{d, n, fl, md}:
      mut_if(fl_creat(fl), ps, d, n)
    case Ft.QMkdir{d, n, md}:
      mut_if(True{}, ps, d, n)
    case Ft.QUnlink{d, n, rm}:
      mut_if(True{}, ps, d, n)
    case Ft.QSymlink{t, d, n}:
      mut_if(True{}, ps, d, n)
    case Ft.QLink{od, on, d, n}:
      mut_if(True{}, ps, d, n)
    case Ft.QMknod{d, n, k, md, x, y}:
      mut_if(True{}, ps, d, n)
    case Ft.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      mut_if(True{}, ps, d, n)
    case _:
      []

def fa_ok(fa: Ft.Ans) -> Bool:
  match fa:
    case Ft.ARs{M.ROk{v}}:
      True{}
    case _:
      False{}

def mut_of(ok: Bool, +r: Ft.Rq, +ps: M.Ps) -> List<&2, Fs.Mut>:
  match ok:
    case True{}:
      mut_rq(r, ps)
    case False{}:
      []

# The entry log: a member's header as the entry it makes (a directory's
# path without its '/'; a symlink's mode shown 0777, as fsm's views do)
def ek_of(+k: U32, +m: Fs.Meta, +link: String, +maj: U32, +min: U32) -> Fs.EKind:
  Bool.pick(Fs.EKind, U32.is_eq(k, 53), Fs.EDir{m}, Bool.pick(Fs.EKind, U32.is_eq(k, 50), Fs.ESym{M.m_sym(m), link}, Bool.pick(Fs.EKind, U32.is_eq(k, 54), Fs.EFifo{m}, Bool.pick(Fs.EKind, U32.is_eq(k, 51), Fs.EDev{m, False{}, maj, min}, Bool.pick(Fs.EKind, U32.is_eq(k, 52), Fs.EDev{m, True{}, maj, min}, Bool.pick(Fs.EKind, U32.is_eq(k, 49), Fs.ELink{link}, Fs.EReg{m, []}))))))

def xe_of(+m: Hd.Mh) -> Fs.Xe:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      Fs.Xe{Fs.Ent{Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), ek_of(kind, Fs.Meta{mode, mtime, ns, uid, gid}, link, maj, min)}, uname, gname}

# bytes written go to the latest entry, if a regular file
def xe_data(x: Fs.Xe, +bs: List<&2, U32>) -> Fs.Xe:
  match x:
    case Fs.Xe{Fs.Ent{p, Fs.EReg{m, d}}, u, g}:
      Fs.Xe{Fs.Ent{p, Fs.EReg{m, List.append(&2, U32, d, bs)}}, u, g}
    case x2:
      x2

def log_write(log: List<&2, Fs.Xe>, +r: Ft.Rq) -> List<&2, Fs.Xe>:
  match log, r:
    case Con{x, t}, Ft.QWrite{fd, bs}:
      xe_data(x, bs) <> t
    case l, r2:
      l

# Files by name (the archive's reads and writes; followed like fopen's)
def node_bytes(n: Fs.Node) -> Maybe<&2, List<&2, U32>>:
  match n:
    case Fs.NReg{m, d}:
      Some{d}
    case _:
      None{}

def wf_rv(rv: M.Rv, +ns: List<&2, Fs.Node>) -> Maybe<&2, List<&2, U32>>:
  match rv:
    case M.VHit{d, n, i}:
      node_bytes(M.nget(ns, i))
    case _:
      None{}

def wfile(+w: Fs.World, +nm: String) -> Maybe<&2, List<&2, U32>>:
  wf_rv(M.res(w, Fs.cwd(w), nm, True{}), Fs.nodes(w))

def mbytes(m: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  match m:
    case Some{d}:
      d
    case None{}:
      []

def wp_node(n: Fs.Node, +w: Fs.World, +i: Nat, +bs: List<&2, U32>, app: Bool) -> Fs.World:
  match n, app:
    case Fs.NReg{m, d}, True{}:
      M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{m, List.append(&2, U32, d, bs)}))
    case Fs.NReg{m, d}, False{}:
      M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{m, bs}))
    case n2, a:
      w

def wp_rv(rv: M.Rv, +w: Fs.World, +bs: List<&2, U32>, app: Bool) -> Fs.World:
  match rv:
    case M.VHit{d, n, +i}:
      wp_node(M.nget(Fs.nodes(w), i), w, i, bs, app)
    case M.VMiss{d, n}:
      M.mknode(w, d, n, Fs.NReg{M.new_meta(w, 438), bs})
    case M.VErr{e}:
      w

def wput(+w: Fs.World, +nm: String, +bs: List<&2, U32>, app: Bool) -> Fs.World:
  wp_rv(M.res(w, Fs.cwd(w), nm, True{}), w, bs, app)

def ps_put(ps: M.Ps, +nm: String, +bs: List<&2, U32>, app: Bool) -> M.Ps:
  match ps:
    case M.Ps{w, fds}:
      M.Ps{wput(w, nm, bs, app), fds}

# Reading calls (tar c's)
def st_words(st: M.St) -> List<U32>:
  match st:
    case M.St{t, m, size, ino, nl, ma, mi}:
      match m:
        case Fs.Meta{mode, +mt, ns, uid, gid}:
          +sz = U64.from_nat(size)
          +io = U64.from_nat(ino)
          [t, mode, uid, gid, U64.high(sz), U64.low(sz), U64.high(mt), U64.low(mt), ns, 0, 1, U64.high(io), U64.low(io), U32.from_nat(nl), ma, mi]

def st_ans(r: M.Sr) -> Ans:
  match r:
    case M.SOk{st}:
      AStat{0, 0, st_words(st)}
    case M.SErr{+e}:
      AStat{er_kind(e), er_no(e), []}

def rl_ans(r: M.Rl) -> Ans:
  match r:
    case M.LOk{t}:
      AStr{0, t}
    case M.LErr{e}:
      AStr{er_no(e), ""}

# fstat(fd) (the empty name on a descriptor): the descriptor's inode,
# whatever its kind (fsm's statat reads "" as "." from the descriptor,
# which must then be a directory); else fsm's statat
def fd_stat(f: M.Fd, +ns: List<&2, Fs.Node>) -> M.Sr:
  match f:
    case M.FdOpen{+i, wr, off}:
      M.st_node(M.nget(ns, i), i, M.nlink(ns, i))
    case M.FdNone{}:
      M.SErr{M.EOther{}}

def m_stat(fst: Bool, +ps: M.Ps, +d: U32, +name: String, +follow: Bool) -> M.Sr:
  match fst:
    case True{}:
      fd_stat(M.fget(M.ps_fds(ps), U32.to_nat(d)), Fs.nodes(M.ps_w(ps)))
    case False{}:
      M.statat(ps, m_dir(d), name, follow)

# localtime's words for t: the model's clock is UTC ([ok, year, month
# 0-11, day, hour, minute, now hi, now lo]; ok 0 for t < 0 or t >= 2^39)
def lt_civil(+days: U32, +hour: U32, +min: U32, +now: U64.U64) -> List<U32>:
  +z = (days + 719468 : U32)
  +era = (z / 146097 : U32)
  +doe = (z - (era * 146097) : U32)
  +yoe = ((((doe - (doe / 1460)) + (doe / 36524)) - (doe / 146096)) / 365 : U32)
  +doy = (doe - (((365 * yoe) + (yoe / 4)) - (yoe / 100)) : U32)
  +mp = (((5 * doy) + 2) / 153 : U32)
  +d = ((doy - (((153 * mp) + 2) / 5)) + 1 : U32)
  +m = pick(U32.is_lt(mp, 10), (mp + 3 : U32), (mp - 9 : U32))
  +y = ((yoe + (era * 400)) + pick(U32.is_le(m, 2), 1, 0) : U32)
  [1, y, (m - 1 : U32), d, hour, min, U64.high(now), U64.low(now)]

def lt_words(t: U64.U64, +now: U64.U64) -> List<U32>:
  match t:
    case U64.U64{+hi, +lo}:
      +x = ((hi << 25n) .|. (lo >> 7n) : U32)
      +sod = (((x % 675) * 128) + (lo .&. 127) : U32)
      Bool.pick(List<U32>, U32.is_lt(hi, 128), lt_civil((x / 675 : U32), (sod / 3600 : U32), ((sod % 3600) / 60 : U32), now), [0, 0, 0, 0, 0, 0, U64.high(now), U64.low(now)])

# The runs
# --------

# who answers the extraction's calls
type Oq is Type:
  OqM{}
  OqL{as: List<&1, Ans>}
  OqY{n: U32}

# a run's world (as a process: the model's descriptors too), standard
# input, output so far (reversed), threads, trace of fs requests (last
# first), mutation log, entry log (latest first)
type Mw is Type:
  Mw{os: Oq, ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>}

type Mr is Type:
  Mr{ans: Ans, mw: Mw, stop: Bool}

type Mt is Type:
  Mt{st: St, r: Mr}

def mw_go(a: Ans, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  Mr{a, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}

# the model answers, as an OS with a descriptor limit of 2^32 - 1: an open
# the model answers with a descriptor the machine's word cannot hold
# exactly (2^32 - 1 or more: it would wrap, or read as AT_FDCWD) fails
# with EMFILE (kind 6, errno 24), the model's open not applied, and the
# trace logs that failure
def fd_fits(+v: Nat) -> Bool:
  Bool.not(U32.is_eq(U32.from_nat(v), 4294967295)) && Nat.is_eq(U32.to_nat(U32.from_nat(v)), v)

def rs_fits(r: M.Rs) -> Bool:
  match r:
    case M.ROk{v}:
      fd_fits(v)
    case M.RErr{e}:
      True{}

def m_fits(+r: Ft.Rq, +fa: Ft.Ans) -> Bool:
  match r:
    case Ft.QOpen{d, n, fl, md}:
      rs_fits(Ft.a_rs(fa))
    case _:
      True{}

def m_omf(+ok: Bool, +ps2: M.Ps, +fa: Ft.Ans, +r: Ft.Rq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  +fa2 = Bool.pick(Ft.Ans, ok, fa, Ft.ARs{M.RErr{M.EOther{}}})
  Mr{Bool.pick(Ans, ok, m_ans(r, fa, M.ps_w(ps2)), AKv{6, 24}), Mw{OqM{}, Bool.pick(M.Ps, ok, ps2, ps), inp, out, th, Ft.Ev{r, fa2} <> tr, List.append(&2, Fs.Mut, mut_of(fa_ok(fa2), r, ps), ms), log_write(log, r)}, False{}}

def m_om(mn: Ft.Man, +r: Ft.Rq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match mn:
    case Ft.Man{+ps2, +fa}:
      m_omf(m_fits(r, fa), ps2, fa, r, ps, inp, out, th, tr, ms, log)

def m_omw(mn: Ft.Man, a: Array<U32>, +r: Ft.Rq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match mn:
    case Ft.Man{ps2, +fa}:
      Mr{AWr{a, rs_err(Ft.a_rs(fa))}, Mw{OqM{}, ps2, inp, out, th, Ft.Ev{r, fa} <> tr, ms, log_write(log, r)}, False{}}

# a listed answer (none left: kind 6)
def l_pop(as: List<&1, Ans>) -> Ans & List<&1, Ans>:
  match as:
    case Nil{}:
      (AKv{6, 1}, [])
    case Con{a, t}:
      (a, t)

def m_ol2(s: Ans & Av, rest: List<&1, Ans>, +r: Ft.Rq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  (a, v) = s
  +fa = ft_of(r, v)
  Mr{a, Mw{OqL{rest}, ps, inp, out, th, Ft.Ev{r, fa} <> tr, ms, log_write(log, r)}, False{}}

def m_ol(p: Ans & List<&1, Ans>, +r: Ft.Rq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  (a, rest) = p
  m_ol2(ans_split(a), rest, r, ps, inp, out, th, tr, ms, log)

# every call accepted
def oy_ans(+r: Ft.Rq, +n: U32) -> Ans:
  match r:
    case Ft.QOpen{d, nm, fl, md}:
      AKv{0, n}
    case Ft.QClose{fd}:
      ANum{0}
    case Ft.QFMeta{fd, ch, u, g, md, t, x}:
      ANum{0}
    case Ft.QLMeta{d, nm, ch, u, g, cm, md, t, x}:
      ANum{0}
    case Ft.QWho{}:
      AWho{1, 1, 18}
    case _:
      AKv{0, 0}

def oy_next(+r: Ft.Rq, +n: U32) -> U32:
  match r:
    case Ft.QOpen{d, nm, fl, md}:
      (n + 1 : U32)
    case _:
      n

# a file's size asked for: a missing file ends the run
def m_size(f: Maybe<&2, List<&2, U32>>, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match f:
    case Some{bs}:
      mw_go(ASize{fsize(bs)}, os, ps, inp, out, th, tr, ms, log)
    case None{}:
      Mr{AGo{}, Mw{os, ps, inp, out, th, tr, ms, log}, True{}}

# bytes put (or appended) to the output stream or a file
def m_wr(so: Bool, app: Bool, +nm: String, r: Rb, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match so, r:
    case True{}, Rb{a, o}:
      Mr{AArr{a}, Mw{os, ps, inp, List.append(&2, U32, o, out), th, tr, ms, log}, False{}}
    case False{}, Rb{a, o}:
      Mr{AArr{a}, Mw{os, ps_put(ps, nm, List.reverse(&2, U32, o), app), inp, out, th, tr, ms, log}, False{}}

# n bytes of a file asked for: all there, or the run ends (the driver
# exits on a missing file and on a read past the file's end)
def m_got(full: Bool, +bs: List<&2, U32>, a: Array<U32>, +start: U32, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match full:
    case True{}:
      Mr{AArr{wb_go(bs, a, start)}, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}
    case False{}:
      Mr{AGo{}, Mw{os, ps, inp, out, th, tr, ms, log}, True{}}

def m_fill(f: Maybe<&2, List<&2, U32>>, +off: U64.U64, a: Array<U32>, +start: U32, +n: U32, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match f:
    case Some{d}:
      +bs = List.take(&2, U32, List.drop(&2, U32, d, U64.to_nat(off)), U32.to_nat(n))
      m_got(U32.is_eq(llen(bs, 0), n), bs, a, start, os, ps, inp, out, th, tr, ms, log)
    case None{}:
      Mr{AGo{}, Mw{os, ps, inp, out, th, tr, ms, log}, True{}}

# the archive's open (QOpenIn): fsm's openat read-only from the current
# directory, following symlinks, on the process (whoever answers the
# extraction's fs calls); not in the trace, and not in the process's
# descriptor table: the answer is the fixed descriptor afd(), and the file's
# bytes as of the open are kept in Mw's inp (tar x of a file never reads its
# standard input); QPreadIn and QStatIn read inp and give its size.
# This is faithful: tar x makes nodes only by O_CREAT|O_EXCL opens, mkdirat,
# symlinkat, linkat, mknodat and removes them only by unlinkat, so it never
# writes into a node that exists; the open file's bytes cannot change under
# the descriptor (an unlinked name keeps its node), and the model has no
# other processes. Keeping the descriptor out of the table keeps the
# process's descriptor numbers those of the trace's replay (fst.bend's
# xrun). The driver uses the descriptor the answer gives (tar.bend's
# QOpenIn, then SXOpen's fd), never a fixed number.
def afd() -> U32:
  4294967294

def in_bytes(f: M.Fd, +ps: M.Ps) -> List<&2, U32>:
  match f:
    case M.FdOpen{+i, wr, off}:
      M.data_of(M.nget(Fs.nodes(M.ps_w(ps)), i))
    case M.FdNone{}:
      []

def m_open_in(r: M.Pr, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match r:
    case M.Pr{+ps2, rs}:
      match rs:
        case M.ROk{+fd}:
          Mr{AKv{0, afd()}, Mw{os, ps, in_bytes(M.fget(M.ps_fds(ps2), fd), ps2), out, th, tr, ms, log}, False{}}
        case M.RErr{+e}:
          Mr{AKv{er_kind(e), er_no(e)}, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}

# fstat of the archive (QStatIn): a regular file of inp's size (tar x and
# tar t read only the size)
def in_stat(+inp: List<&2, U32>) -> Ans:
  +sz = U64.from_nat(List.length(&2, U32, inp))
  AStat{0, 0, [0, 0, 0, 0, U64.high(sz), U64.low(sz), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]}

# The other requests: tar's own input and output, tar c's reading calls,
# names, messages, the clock
def m_other(q: Req, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match q:
    case QThreads{}:
      mw_go(ANum{th}, os, ps, inp, out, th, tr, ms, log)
    case QFillIn{name, off, a, start, n}:
      +bs = List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(off)), U32.to_nat(n))
      Mr{AData{(wb_go(bs, a, start), llen(bs, 0))}, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}
    case QSize{name}:
      m_size(wfile(M.ps_w(ps), Hs.utf8(name)), os, ps, inp, out, th, tr, ms, log)
    case QFill{name, off, a, start, n}:
      m_fill(wfile(M.ps_w(ps), Hs.utf8(name)), off, a, start, n, os, ps, inp, out, th, tr, ms, log)
    case QOpenIn{name}:
      m_open_in(M.openat(ps, M.DCwd{}, name, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, 0), os, ps, inp, out, th, tr, ms, log)
    case QPut{+name, a, start, n}:
      m_wr(String.eq(name, "/dev/stdout"), False{}, Hs.utf8(name), rb_go(U32.to_nat(n), Rb{a, []}, start), os, ps, inp, out, th, tr, ms, log)
    case QAppend{+name, a, start, n}:
      m_wr(String.eq(name, "/dev/stdout"), True{}, Hs.utf8(name), rb_go(U32.to_nat(n), Rb{a, []}, start), os, ps, inp, out, th, tr, ms, log)
    case QSay{line}:
      mw_go(AGo{}, os, ps, inp, out, th, tr, ms, log)
    case QPrint{line}:
      mw_go(AGo{}, os, ps, inp, out, th, tr, ms, log)
    case QEntry{m}:
      mw_go(AGo{}, os, ps, inp, out, th, tr, ms, xe_of(m) <> log)
    case QStatAt{+d, +name, follow}:
      mw_go(st_ans(m_stat(String.is_empty(name) && Bool.not(U32.is_eq(d, 4294967295)), ps, d, name, u_nz(follow))), os, ps, inp, out, th, tr, ms, log)
    case QReadDir{fd}:
      mw_go(ANames{0, strs(M.readdir(ps, U32.to_nat(fd)))}, os, ps, inp, out, th, tr, ms, log)
    case QReadLinkAt{d, name}:
      mw_go(rl_ans(M.readlinkat(ps, m_dir(d), name)), os, ps, inp, out, th, tr, ms, log)
    case QPread{fd, off, a, start, n}:
      +bs = M.pread(ps, U32.to_nat(fd), U64.to_nat(off), U32.to_nat(n))
      Mr{ARead{wb_go(bs, a, start), 0, llen(bs, 0)}, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}
    case QStatIn{fd}:
      mw_go(in_stat(inp), os, ps, inp, out, th, tr, ms, log)
    case QPreadIn{fd, +off, a, start, +n}:
      +bs = List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(off)), U32.to_nat(n))
      Mr{ARead{wb_go(bs, a, start), 0, llen(bs, 0)}, Mw{os, ps, inp, out, th, tr, ms, log}, False{}}
    case QUserName{id}:
      mw_go(AStr{0, M.acct_name(Fs.users(M.ps_w(ps)), id)}, os, ps, inp, out, th, tr, ms, log)
    case QGroupName{id}:
      mw_go(AStr{0, M.acct_name(Fs.groups(M.ps_w(ps)), id)}, os, ps, inp, out, th, tr, ms, log)
    case QErrText{err}:
      mw_go(AStr{0, "error " ++ Ustar.dec(err, "")}, os, ps, inp, out, th, tr, ms, log)
    case QLTime{t}:
      mw_go(AWords{lt_words(t, Fs.now(M.ps_w(ps)))}, os, ps, inp, out, th, tr, ms, log)
    case _:
      Mr{AGo{}, Mw{os, ps, inp, out, th, tr, ms, log}, True{}}

def m_q(f: Fq, os: Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Mr:
  match f, os:
    case FqRq{+r}, OqM{}:
      m_om(Ft.mans(ps, r), r, ps, inp, out, th, tr, ms, log)
    case FqWrite{+r, a}, OqM{}:
      m_omw(Ft.mans(ps, r), a, r, inp, out, th, tr, ms, log)
    case FqRq{+r}, OqL{as}:
      m_ol(l_pop(as), r, ps, inp, out, th, tr, ms, log)
    case FqWrite{+r, a}, OqL{as}:
      m_ol(l_pop(as), r, ps, inp, out, th, tr, ms, log)
    case FqRq{+r}, OqY{+n}:
      Mr{oy_ans(r, n), Mw{OqY{oy_next(r, n)}, ps, inp, out, th, tr, ms, log}, False{}}
    case FqWrite{+r, a}, OqY{n}:
      Mr{AWr{a, 0}, Mw{OqY{n}, ps, inp, out, th, tr, ms, log_write(log, r)}, False{}}
    case FqNo{q}, o:
      m_other(q, o, ps, inp, out, th, tr, ms, log)

def m_answer(q: Req, mw: Mw) -> Mr:
  match mw:
    case Mw{os, ps, inp, out, th, tr, ms, log}:
      m_q(fs_rq(q), os, ps, inp, out, th, tr, ms, log)

def m_turn(g: Go, mw: Mw) -> Mt:
  match g:
    case Go{q, st}:
      Mt{st, m_answer(q, mw)}

# 2^d steps (one at d = 0), or fewer if the run stops first
def m_run(+d: Nat, t: Mt) -> Mt:
  match d, t:
    case 0n, Mt{st, Mr{ans, mw, True{}}}:
      Mt{st, Mr{ans, mw, True{}}}
    case 0n, Mt{st, Mr{ans, mw, False{}}}:
      m_turn(step(st, ans), mw)
    case 1n+p, Mt{st, Mr{ans, mw, True{}}}:
      Mt{st, Mr{ans, mw, True{}}}
    case 1n+(+p), Mt{st, Mr{ans, mw, False{}}}:
      m_run(p, m_run(p, Mt{st, Mr{ans, mw, False{}}}))

# at most fuel steps, one at a time
def m_steps(fuel: Nat, t: Mt) -> Mt:
  match fuel, t:
    case 0n, t2:
      t2
    case 1n+p, Mt{st, Mr{ans, mw, True{}}}:
      Mt{st, Mr{ans, mw, True{}}}
    case 1n+p, Mt{st, Mr{ans, mw, False{}}}:
      m_steps(p, m_turn(step(st, ans), mw))

# a run's parts
def mt_ended(t: Mt) -> Bool:
  match t:
    case Mt{st, Mr{ans, mw, stop}}:
      ended(stop, st)

def mt_stop(t: Mt) -> Bool:
  match t:
    case Mt{st, Mr{ans, mw, stop}}:
      stop

def mt_dead(t: Mt) -> Bool:
  match t:
    case Mt{SDie{}, r}:
      True{}
    case _:
      False{}

def mt_out(t: Mt) -> List<&2, U32>:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      List.reverse(&2, U32, out)

def mt_world(t: Mt) -> Fs.World:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      M.ps_w(ps)

def mt_tr(t: Mt) -> List<&2, Ft.Ev>:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      tr

def mt_ms(t: Mt) -> List<&2, Fs.Mut>:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      ms

def mt_log(t: Mt) -> List<&2, Fs.Xe>:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      List.reverse(&2, Fs.Xe, log)

def mw_new(os: Oq, +w: Fs.World, +inp: List<&2, U32>, +th: U32) -> Mw:
  Mw{os, M.Ps{w, []}, inp, [], th, [], [], []}

# a world with nothing but its root directory (the runs whose calls the
# model does not answer)
def w_empty() -> Fs.World:
  Fs.World{[Fs.NDir{Fs.Meta{493, U64.zero(), 0, 0, 0}, []}], 0n, 0n, [], [], 1, 1, 18, U64.zero()}

# tar c
# -----

# tar c's settings for the standard output (checked: chk)
def m_cfg(gz: Bool, +level: U32, +threads: U32, chk: Bool) -> Cfg:
  +chunks = batch_chunk_budget(threads)
  +depth = batch_depth(chunks)
  Cfg{gz, False{}, "/dev/stdout", level, depth, batch_cap(depth), (chunks * 253952 : U32), chk}

# tar c (gz: tar cz at level, with threads workers) of roots (their
# bytes, as names in the current directory) to the standard output, in
# the world w
def create_run(+w: Fs.World, roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32, chk: Bool) -> Mt:
  m_run(depth(), m_turn(cr_begin(True{}, roots, m_cfg(gz, level, threads, chk)), mw_new(OqM{}, w, [], threads)))

# its output (what it wrote before it ended or died)
def run_create(+w: Fs.World, roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> List<&2, U32>:
  mt_out(create_run(w, roots, gz, level, threads, True{}))

# whether it died (exit status not 0: a limit, a name it could not read)
def create_died(+w: Fs.World, roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> Bool:
  Bool.not(mt_ended(create_run(w, roots, gz, level, threads, True{})))

# the same with tar c's limits off: the stream it would write
def create_stream(+w: Fs.World, roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> List<&2, U32>:
  mt_out(create_run(w, roots, gz, level, threads, False{}))

# tar x
# -----

# tar x -f file (gz: xz; gzip'd input is detected either way) with threads
# threads, in the world w with bytes on the standard input, from its start
# (the probe of "."). file is the name as typed: "-" reads bytes; any other
# reads w's file of that name, opened once (QOpenIn) and read through that
# descriptor (bytes is then not read)
def extract_run(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> Mt:
  m_run(xdepth_in(bytes), m_turn(Go{QOpenAt{4294967295, ".", 33, 0}, SXChk{gz, False{}, file}}, mw_new(OqM{}, w, bytes, threads)))

# the world with an archive's bytes where tar x -f file looks for them: w
# for "-" (they are then the standard input), else w with the file written
# as tar c writes it (QPut)
def arch_put_if(dash: Bool, +w: Fs.World, +file: String, +bytes: List<&2, U32>) -> Fs.World:
  match dash:
    case True{}:
      w
    case False{}:
      wput(w, Hs.utf8(file), bytes, False{})

def arch_put(+w: Fs.World, +file: String, +bytes: List<&2, U32>) -> Fs.World:
  arch_put_if(String.eq(file, "-"), w, file, bytes)

# the world it leaves
def run_extract(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> Fs.World:
  mt_world(extract_run(bytes, gz, file, threads, w))

# whether it stopped within its bound
def extract_done(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> Bool:
  mt_stop(extract_run(bytes, gz, file, threads, w))

# whether it died (exit status not 0)
def extract_died(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> Bool:
  mt_dead(extract_run(bytes, gz, file, threads, w))

# whether tar x -f file finds bytes: on the standard input for "-", else
# as the bytes of w's file of that name (the name followed as open(2)
# does), when tar x starts
def lists_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      True{}
    case Con{x, s}, Con{y, t}:
      Bool.and(U32.is_eq(x, y), lists_eq(s, t))
    case _, _:
      False{}

def file_is(f: Maybe<&2, List<&2, U32>>, +bytes: List<&2, U32>) -> Bool:
  match f:
    case Some{d}:
      lists_eq(d, bytes)
    case None{}:
      False{}

def arch_has_if(dash: Bool, +bytes: List<&2, U32>, +file: String, +w: Fs.World) -> Bool:
  match dash:
    case True{}:
      True{}
    case False{}:
      file_is(wfile(w, Hs.utf8(file)), bytes)

def arch_has(+bytes: List<&2, U32>, +file: String, +w: Fs.World) -> Bool:
  arch_has_if(String.eq(file, "-"), bytes, file, w)

# its fs requests and their answers (last first), from its QWho on (the
# probe before it, a read-only open of "." closed at once, is not in the
# trace), answered by the list (x_trace; w is then only read for the
# archive file, and never changes) or by the model (x_trace_w).
def x_trace(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World, answers: List<&1, Ans>) -> List<&2, Ft.Ev>:
  mt_tr(m_run(xdepth_in(bytes), m_turn(Go{QWho{}, SXWho{gz, False{}, file}}, mw_new(OqL{answers}, w, bytes, threads))))

def x_trace_w(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> List<&2, Ft.Ev>:
  mt_tr(m_run(xdepth_in(bytes), m_turn(Go{QWho{}, SXWho{gz, False{}, file}}, mw_new(OqM{}, w, bytes, threads))))

# the names it changed: the changes its trace's requests make, replayed on
# the model from w (fst.bend's extract_muts, each with whether it stayed
# inside the directory it was asked under)
def extract_muts(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> List<&2, Fs.Mut>:
  Ft.extract_muts(x_trace_w(bytes, gz, file, threads, w), w)

# A run whose calls all succeed, logging the entries it makes (each
# member's header with its pax values, and a regular file's data as
# written): xt_turn answers g's request, files the log so far (latest
# first); xt_go runs it fuel steps and gives the log in order
def xt_turn(g: Go, files: List<&2, Fs.Xe>) -> Mt:
  m_turn(g, Mw{OqY{0}, M.Ps{w_empty(), []}, [], [], 1, [], [], files})

def xt_go(fuel: Nat, t: Mt) -> List<&2, Fs.Xe>:
  mt_log(m_steps(fuel, t))

# tar t, as the entries tar x makes of the archive bytes: their paths,
# kinds, metadata, data, links and owner names. They are read from the
# standard input (file "-"), or from the one file of a world
def run_list(+bytes: List<&2, U32>, gz: Bool, +file: String, +threads: U32) -> List<&2, Fs.Xe>:
  mt_log(m_run(xdepth_in(bytes), m_turn(Go{QWho{}, SXWho{gz, False{}, file}}, mw_new(OqY{0}, arch_put(w_empty(), file, bytes), bytes, threads))))

# The command line
# ----------------
# A run from its args (the program's name first; the machine's first
# answer is the args). tar c writes its archive into the world's file
# the args name, or to the standard output for "-"; tar x reads that file
# from the world, or the standard input for "-".

# a create's world and standard output, and whether it died
type Cr is Data:
  Cr{w: Fs.World, out: List<&2, U32>, died: Bool}

def mt_cr(t: Mt) -> Cr:
  match t:
    case Mt{st, Mr{ans, Mw{os, ps, inp, out, th, tr, ms, log}, stop}}:
      Cr{M.ps_w(ps), List.reverse(&2, U32, out), Bool.not(ended(stop, st))}

def cli_create(+w: Fs.World, +args: List<&2, String>, +threads: U32) -> Cr:
  mt_cr(m_run(depth(), m_turn(step(SArgs{}, AArgs{strs(args)}), mw_new(OqM{}, w, [], threads))))

def cli_world(c: Cr) -> Fs.World:
  match c:
    case Cr{w, out, died}:
      w

def cli_out(c: Cr) -> List<&2, U32>:
  match c:
    case Cr{w, out, died}:
      out

def cr_died(c: Cr) -> Bool:
  match c:
    case Cr{w, out, died}:
      died

def cli_create_died(+w: Fs.World, +args: List<&2, String>, +threads: U32) -> Bool:
  cr_died(cli_create(w, args, threads))

# tar x from args with threads threads, in the world w with stdin on the
# standard input: the world it leaves
def cli_extract(+w: Fs.World, +stdin: List<&2, U32>, args: List<&2, String>, +threads: U32) -> Fs.World:
  mt_world(m_run(xdepth_in(stdin), m_turn(step(SArgs{}, AArgs{strs(args)}), mw_new(OqM{}, w, stdin, threads))))
