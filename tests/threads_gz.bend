# threads.bend's round trip at threads = 2^30, gzip'd (a worker count whose
# 4x wrapped made the batch budget 0 chunks and create looped on empty
# batches), and the same gzip'd archive as at threads 15. The round trip
# is LAWS.bend's tar_real on a model world (fs.bend). Prints [1, 1] when
# it passes.
import Base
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

def main() -> List<&2, U32>:
  [rt(True{}), as15(True{})]
