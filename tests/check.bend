# run_create and run_extract against the real tar. Reads a.txt, b.bin and
# c.txt from the current directory into a model world (fs.bend's World:
# the three files in the current directory, with the metadata compare.sh
# gave them and passes on the command line: UID GID MTIME UNAME GNAME),
# runs the core's step machine on it (tar c of the three roots, one
# worker: 1015808-byte batches, so a world over 1 MB spans two gzip
# batches), writes pure.tgz and pure.tar for compare.sh to cmp against
# the binary's archives, and checks tar_real's round trip on both: tar x
# into the world with the roots removed gives them back as Wo.expect sees
# them.
# Usage (compiled): check.bin UID GID MTIME UNAME GNAME
import Base
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/io.bend as WIO
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo

def rb_list(r: Tar.Rb) -> List<&2, U32>:
  match r:
    case Tar.Rb{a, o}:
      List.reverse(&2, U32, o)

# a packed array's n bytes as a list
def to_list(r: Array<U32> & U32) -> List<&2, U32>:
  (a, n) = r
  +nn = n
  rb_list(Tar.rb_go(U32.to_nat(nn), Tar.Rb{a, []}, 0))

def load(names: List<&2, String>) -> IO(List<&2, List<&2, U32>>):
  match names:
    case Nil{}:
      IO.pure(List<&2, List<&2, U32>>, [])
    case Con{h, t}:
      +name = h
      do IO<List<&2, List<&2, U32>>>:
        r : Array<U32> & U32 <- WIO.read(name)
        rest : List<&2, List<&2, U32>> <- load(t)
        return to_list(r) <> rest

def save(+path: String, +bytes: List<&2, U32>) -> IO(Unit):
  +n = Tar.llen(bytes, 0)
  do IO<Unit>:
    a : Array<U32> <- WIO.write(path, Tar.wb_go(bytes, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), 0, n)
    WIO.drop(a)

# The world
# ---------

type Who is Data:
  Who{uid: U32, gid: U32, mtime: U32, uname: String, gname: String}

def fmeta(+who: Who, +mode: U32) -> Fs.Meta:
  match who:
    case Who{u, g, t, un, gn}:
      Fs.Meta{mode, U64.from_u32(t), 0, u, g}

def roots() -> List<&2, String>:
  ["a.txt", "b.bin", "c.txt"]

# the current directory (node 0) holding the files as nodes 1, 2, ..
def kids(ns: List<&2, String>, +i: Nat) -> List<&2, Fs.Kid>:
  match ns:
    case Nil{}:
      []
    case Con{n, t}:
      Fs.Kid{n, i} <> kids(t, 1n+i)

def regs(+who: Who, ds: List<&2, List<&2, U32>>) -> List<&2, Fs.Node>:
  match ds:
    case Nil{}:
      []
    case Con{d, t}:
      Fs.NReg{fmeta(who, 420), d} <> regs(who, t)

def world(+who: Who, ds: List<&2, List<&2, U32>>) -> Fs.World:
  match who:
    case Who{u, g, t, un, gn}:
      Fs.World{Fs.NDir{fmeta(who, 493), kids(roots(), 1n)} <> regs(who, ds), 0n, 0n, [Fs.Acct{un, u}], [Fs.Acct{gn, g}], u, g, 18, U64.from_u32(t)}

# Views compared
# --------------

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

def ents_eq(xs: List<&2, Fs.Ent>, ys: List<&2, Fs.Ent>, ok: Bool) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      ok
    case Con{Fs.Ent{p, k}, xt}, Con{Fs.Ent{q, l}, yt}:
      ents_eq(xt, yt, ok && String.eq(p, q) && kind_eq(k, l))
    case a, b:
      False{}

# tar_real's round trip of an archive of w's roots
def back(+w: Fs.World, +bytes: List<&2, U32>, gz: Bool) -> Bool:
  ents_eq(Wo.view(Tar.run_extract(bytes, gz, "-", 1, Wo.clear(w, roots())), roots()), Wo.expect(w, roots()), True{})

def report(+w: Fs.World, +tgz: List<&2, U32>, +tar: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    Unit <- save("pure.tgz", tgz)
    Unit <- save("pure.tar", tar)
    Unit <- IO.print("rt_ok(world, roots): " ++ Bool.show(Wo.rt_ok(w, roots())))
    Unit <- IO.print("run_create: tgz " ++ U32.show(Tar.llen(tgz, 0)) ++ " bytes, tar " ++ U32.show(Tar.llen(tar, 0)) ++ " bytes")
    Unit <- IO.print("view(run_extract(tgz)) == expect: " ++ Bool.show(back(w, tgz, True{})))
    IO.print("view(run_extract(tar)) == expect: " ++ Bool.show(back(w, tar, False{})))

def check(+w: Fs.World) -> IO(Unit):
  report(w, Tar.run_create(w, roots(), True{}, 6, 1), Tar.run_create(w, roots(), False{}, 6, 1))

def who(args: List<&2, String>) -> Maybe<&2, Who>:
  match args:
    case Con{p, Con{+u, Con{+g, Con{+t, Con{un, Con{gn, Nil{}}}}}}}:
      Some{Who{Tar.pdec(u), Tar.pdec(g), Tar.pdec(t), un, gn}}
    case _:
      None{}

def run(m: Maybe<&2, Who>) -> IO(Unit):
  match m:
    case Some{+w}:
      do IO<Unit>:
        ds : List<&2, List<&2, U32>> <- load(roots())
        check(world(w, ds))
    case None{}:
      IO.die(Unit, 2, "usage: check.bin UID GID MTIME UNAME GNAME")

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    run(who(Tar.args_list(xs)))
