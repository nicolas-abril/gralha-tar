# Names that need a pax header, as LAWS.bend's tar_real on model worlds
# (fs.bend). tar x detects gzip by the magic 1f 8b, with or without z (as
# bsdtar does), so tar c puts a first name starting with those two bytes
# in a pax header (named "./..."), and the archive never starts with it.
# A path over 100 bytes (here 300: 30 nested directories abcdefghi, the
# deepest one's path "abcdefghi/" x 30, and a file f in it) goes in a pax
# header too, as does a name of 65536 bytes (one component: the model's
# directories take any length; tar c's limit is on the whole path); a
# path over 65536 bytes makes tar c die (Wo.create_ok's limit: tar x
# would refuse it).
# Prints [magic plain, magic gzip'd, 300 plain, 300 gzip'd, 65536 plain,
# 65537 dies]: 1 for each as described; expected [1, 1, 1, 1, 1, 1].
# names.bend has the other edge cases. Run it compiled (bend -o): the
# interpreter is slow on the 65536-byte names.
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo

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

def fm(+mode: U32) -> Fs.Meta:
  Fs.Meta{mode, U64.from_u32(1700000000), 0, 1, 1}

# A file's name and data
type F is Data:
  F{name: String, data: List<&2, U32>}

# the files' names, as the roots
def names(fs: List<&2, F>) -> List<&2, String>:
  match fs:
    case Nil{}:
      []
    case Con{F{n, d}, t}:
      n <> names(t)

def kids(fs: List<&2, F>, +i: Nat) -> List<&2, Fs.Kid>:
  match fs:
    case Nil{}:
      []
    case Con{F{n, d}, t}:
      Fs.Kid{n, i} <> kids(t, 1n+i)

def regs(fs: List<&2, F>) -> List<&2, Fs.Node>:
  match fs:
    case Nil{}:
      []
    case Con{F{n, d}, t}:
      Fs.NReg{fm(420), d} <> regs(t)

# a world whose current directory (node 0) holds the files (nodes 1, 2,
# ..) and then the nodes more (their indices after the files'); run as
# uid 1
def world_with(+fs: List<&2, F>, more: List<&2, Fs.Kid>, nodes: List<&2, Fs.Node>) -> Fs.World:
  Fs.World{Fs.NDir{fm(493), List.append(&2, Fs.Kid, kids(fs, 1n), more)} <> List.append(&2, Fs.Node, regs(fs), nodes), 0n, 0n, [], [], 1, 1, 18, U64.from_u32(1700000000)}

def world(+fs: List<&2, F>) -> Fs.World:
  world_with(fs, [], [])

# LAWS.bend's tar_real on w and roots, with its premises (rt_ok, tar c
# did not die): 1 when it holds
def rt_w(+w: Fs.World, +roots: List<&2, String>, +gz: Bool) -> U32:
  +ok = Wo.rt_ok(w, roots) && Bool.not(Tar.create_died(w, roots, gz, 6, 1))
  b2u(ok && same(Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, 6, 1), gz, "-", 1, Wo.clear(w, roots)), roots), Wo.expect(w, roots), True{}))

def rt(+fs: List<&2, F>, +gz: Bool) -> U32:
  rt_w(world(fs), names(fs), gz)

def magic() -> List<&2, F>:
  [F{SCon{Chr{31}, SCon{Chr{139}, "x"}}, [1, 2, 3]}]

def lw(+name: String) -> List<&2, F>:
  [F{"short", [7, 8]}, F{name, [1, 2, 3, 4]}, F{"after", [9]}]

# n copies of "abcdefghij" in front of tail
def long(n: Nat, tail: String) -> String:
  match n:
    case 0n:
      tail
    case 1n+p:
      "abcdefghij" ++ long(p, tail)

# n nested directories abcdefghi from node i, a file f in the deepest
def chain(n: Nat, +i: Nat) -> List<&2, Fs.Node>:
  match n:
    case 0n:
      [Fs.NReg{fm(420), [1, 2, 3, 4]}]
    case 1n+p:
      +p = p
      Fs.NDir{fm(493), [Fs.Kid{Bool.pick(String, Nat.is_eq(p, 0n), "f", "abcdefghi"), 1n+i}]} <> chain(p, 1n+i)

# short and after (nodes 1, 2), the chain from node 3
def deep() -> Fs.World:
  world_with([F{"short", [7, 8]}, F{"after", [9]}], [Fs.Kid{"abcdefghi", 3n}], chain(30n, 3n))

def deep_roots() -> List<&2, String>:
  ["short", "abcdefghi", "after"]

def dies_w(+fs: List<&2, F>) -> U32:
  b2u(Tar.create_died(world(fs), names(fs), False{}, 6, 1) && Bool.not(Wo.create_ok(world(fs), names(fs))))

def main() -> List<&2, U32>:
  [rt(magic(), False{}), rt(magic(), True{}), rt_w(deep(), deep_roots(), False{}), rt_w(deep(), deep_roots(), True{}), rt(lw(long(6553n, "abcdef")), False{}), dies_w(lw(long(6553n, "abcdefg")))]
