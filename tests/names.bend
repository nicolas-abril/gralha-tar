# Names at the edges of tar c's checks, as LAWS.bend's tar_real on model
# worlds (fs.bend: the files in the current directory, the roots their
# names): a root that names nothing, here the empty name (a directory
# cannot hold one), makes tar c die (as a missing file: Wo.create_ok's
# roots_hit), and a name of bytes up to 255 round-trips.
# Prints [empty root dies, high chars]: expected [1, 1]. names_magic.bend
# has the magic and long names.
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

def empty() -> List<&2, F>:
  [F{"b", [6]}]

def dies() -> U32:
  b2u(Tar.create_died(world(empty()), ["", "b"], False{}, 6, 1) && Bool.not(Wo.create_ok(world(empty()), ["", "b"])))

def high() -> List<&2, F>:
  [F{SCon{Chr{255}, SCon{Chr{128}, SCon{Chr{1}, ""}}}, [255, 0, 128]}]

def main() -> List<&2, U32>:
  [dies(), rt(high(), False{})]
