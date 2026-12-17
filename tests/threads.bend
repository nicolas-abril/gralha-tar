# Regression tests for two create bugs, as pure runs of the core:
#
# 1. A worker count whose 4x wraps (threads = 2^30) made the batch budget
#    0 chunks, and create looped on empty batches until its fuel was spent
#    (run_create([a: [7]], [a], ..) was the first header alone). The budget
#    now clamps the worker count before multiplying.
# 2. A header was written whole even when it passed the batch's limit: a
#    batch ended by its fill fuel mid-member shifts the next batch's
#    headers off the 512 grid, and a pad ending at limit - 1 was followed
#    by a header to limit + 511 (a 60-chunk batch went past 60 chunks). A
#    pad now goes on only when the header after it fits. Reaching that
#    through run_create takes over 11000 members (two batches ended by the
#    16384-step fuel); fill_go is run directly at the shifted position.
#
# Prints a list of 1s (one per check) when all pass:
#   the 2^30 budget is 60 chunks; threads 2^30 round-trips (plain; gzip'd
#   is threads_gz.bend: a 60-chunk batch is a 2^22-word array, slow in the
#   interpreter) and gives the same archive as threads 15; the pad to 1023
#   with limit 1024 ends the batch there, not done, with the next member
#   still to go (fill_go); and the streaming create's fill (cf_go, what
#   tar c runs now) does not start a 512-byte header at 1023 with limit
#   1024 either: the batch ends there, not done, the header still to go.
# The round trip is LAWS.bend's tar_real on a model world (fs.bend): the
# two files in the current directory, tar x into the world with them
# removed, the views compared with Wo.expect's.
import Base
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo

def fm(+mode: U32) -> Fs.Meta:
  Fs.Meta{mode, U64.from_u32(1700000000), 0, 1, 1}

# the files a and b.txt in the current directory (node 0), run as uid 1
def world() -> Fs.World:
  Fs.World{[Fs.NDir{fm(493), [Fs.Kid{"a", 1n}, Fs.Kid{"b.txt", 2n}]}, Fs.NReg{fm(420), [7]}, Fs.NReg{fm(420), [104, 105, 10]}], 0n, 0n, [], [], 1, 1, 18, U64.from_u32(1700000000)}

def names() -> List<&2, String>:
  ["a", "b.txt"]

def big() -> U32:
  1073741824

def leq(xs: List<&2, U32>, ys: List<&2, U32>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{x, xt}, Con{y, yt}:
      leq(xt, yt, ok && U32.is_eq(x, y))
    case a, b:
      False{}

def u64_eq(a: U64.U64, b: U64.U64) -> Bool:
  match a, b:
    case U64.U64{h, l}, U64.U64{i, m}:
      U32.is_eq(h, i) && U32.is_eq(l, m)

def meta_eq(a: Fs.Meta, b: Fs.Meta) -> Bool:
  match a, b:
    case Fs.Meta{m, t, x, u, g}, Fs.Meta{n, s, y, v, h}:
      U32.is_eq(m, n) && u64_eq(t, s) && U32.is_eq(x, y) && U32.is_eq(u, v) && U32.is_eq(g, h)

# only regular files and directories are in these views
def kind_eq(a: Fs.EKind, b: Fs.EKind) -> Bool:
  match a, b:
    case Fs.EReg{m, d}, Fs.EReg{n, e}:
      meta_eq(m, n) && leq(d, e, True{})
    case Fs.EDir{m}, Fs.EDir{n}:
      meta_eq(m, n)
    case x, y:
      False{}

def same(xs: List<&2, Fs.Ent>, ys: List<&2, Fs.Ent>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{Fs.Ent{p, k}, xt}, Con{Fs.Ent{q, l}, yt}:
      same(xt, yt, ok && String.eq(p, q) && kind_eq(k, l))
    case a, b:
      False{}

def b2u(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# tar_real's round trip at 2^30 workers (the world fits its premises:
# rt_ok, and tar c did not die)
def rt(+gz: Bool) -> U32:
  +ok = Wo.rt_ok(world(), names()) && Bool.not(Tar.create_died(world(), names(), gz, 6, big()))
  b2u(ok && same(Wo.view(Tar.run_extract(Tar.run_create(world(), names(), gz, 6, big()), gz, "-", 1, Wo.clear(world(), names())), names()), Wo.expect(world(), names()), True{}))

def as15(+gz: Bool) -> U32:
  b2u(leq(Tar.run_create(world(), names(), gz, 6, big()), Tar.run_create(world(), names(), gz, 6, 15), True{}))

# the fill's end: 1 if at 1023, not done, member b still to go
def fs_end(fs: Tar.Fs) -> U32:
  match fs:
    case Tar.FFull{Ustar.Bt{Ustar.GFiles{Con{m, t}}, Words.Sink{a, cap, pos}, False{}}}:
      b2u(U32.is_eq(pos, 1023))
    case _:
      0

def shifted() -> U32:
  fs_end(Tar.fill_go(10n, True{}, Ustar.GPad{[Ustar.Tm{"b", U64.zero()}], 1}, Words.Sink{Array.new(U32, 9n, 0), 512, 1022}, 1024))

# n x's
def xs(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      SCon{Chr{120}, xs(p)}

# the streaming fill's end: 1 if at 1023, not done, the header still to go
def cf_end(cf: Tar.Cf) -> U32:
  match cf:
    case Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, Words.Sink{a, cap, pos}, False{}}:
      b2u(U32.is_eq(pos, 1023))
    case _:
      0

def cf_shifted() -> U32:
  cf_end(Tar.cf_go(10n, True{}, Tar.CsHead{xs(512n), 512, 5, U64.zero(), "b"}, Words.Sink{Array.new(U32, 9n, 0), 512, 1023}, 1024))

def main() -> List<&2, U32>:
  [b2u(U32.is_eq(Tar.batch_chunk_budget(big()), 60)), rt(False{}), as15(False{}), shifted(), cf_shifted()]
