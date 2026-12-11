# The model runners (core.bend's "The model's runs") on a concrete world,
# by evaluation: tar c then tar t gives entries; tar c then tar x into the
# world with the roots removed gives the view back (as root and as a
# user, plain and gzip'd); the traces are safe, unprivileged as a user,
# every change inside; the command line round trip (to a file and to the
# standard output); tar c of a missing root dies, leaving a prefix of
# its stream; a hostile archive ('..', a NUL byte, a symlink then a file
# through it) changes nothing outside and exits 2.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hd
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64

def R.t(+s: U32) -> U64.U64:
  U64.U64{0, s}

def R.m(+mode: U32, +t: U32, +u: U32, +g: U32) -> Fs.Meta:
  Fs.Meta{mode, R.t(t), 7, u, g}

# /: d/ (f, l -> f, g = f, e/ (z)), p (FIFO), x (char device 1,3)
def R.nodes() -> List<&2, Fs.Node>:
  [Fs.NDir{R.m(493, 5, 0, 0), [Fs.Kid{"d", 1n}, Fs.Kid{"p", 5n}, Fs.Kid{"x", 7n}]},
   Fs.NDir{R.m(493, 10, 1000, 100), [Fs.Kid{"f", 2n}, Fs.Kid{"l", 3n}, Fs.Kid{"g", 2n}, Fs.Kid{"e", 4n}]},
   Fs.NReg{R.m(420, 20, 1000, 100), [104, 105]},
   Fs.NSym{R.m(493, 21, 1000, 100), "f"},
   Fs.NDir{R.m(448, 11, 0, 0), [Fs.Kid{"z", 6n}]},
   Fs.NFifo{R.m(384, 22, 1000, 100)},
   Fs.NReg{R.m(256, 23, 1000, 100), []},
   Fs.NDev{R.m(384, 24, 0, 0), False{}, 1, 3}]

def R.w(+u: U32, +g: U32) -> Fs.World:
  Fs.World{R.nodes(), 0n, 0n, [Fs.Acct{"root", 0}, Fs.Acct{"nico", 1000}], [Fs.Acct{"wheel", 0}, Fs.Acct{"staff", 100}], u, g, 18, R.t(99)}

def R.roots() -> List<&2, String>:
  ["d", "p", "x"]

def R.arch(+u: U32, +g: U32, gz: Bool) -> List<&2, U32>:
  Tar.run_create(R.w(u, g), R.roots(), gz, 6, 1)

# tar c
def R.alive() -> {Tar.create_died(R.w(0, 0), R.roots(), False{}, 6, 1) == False{} : Bool}:
  {==}

def R.cok() -> {Wo.create_ok(R.w(0, 0), R.roots()) == True{} : Bool}:
  {==}

# tar_entries
def R.ents() -> {Tar.run_list(R.arch(0, 0, False{}), False{}) == Wo.entries(R.w(0, 0), R.roots()) : List<&2, Fs.Xe>}:
  {==}

# tar_real, root and user
def R.real0() -> {Wo.view(Tar.run_extract(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots())), R.roots()) == Wo.expect(R.w(0, 0), R.roots()) : List<&2, Fs.Ent>}:
  {==}

def R.real1() -> {Wo.view(Tar.run_extract(R.arch(1000, 100, False{}), False{}, Wo.clear(R.w(1000, 100), R.roots())), R.roots()) == Wo.expect(R.w(1000, 100), R.roots()) : List<&2, Fs.Ent>}:
  {==}

# tar x of tar c's archive is fsm's fs_apply of its entries
def R.apply0() -> {Wo.view(Tar.run_extract(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots())), R.roots()) == Wo.view(M.fs_apply(Wo.entries(R.w(0, 0), R.roots()), Wo.clear(R.w(0, 0), R.roots())), R.roots()) : List<&2, Fs.Ent>}:
  {==}

# the extraction's run: done, not dead, safe, inside, unprivileged as a user
def R.done() -> {Tar.extract_done(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots())) == True{} : Bool}:
  {==}

def R.live() -> {Tar.extract_died(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots())) == False{} : Bool}:
  {==}

def R.inside() -> {Wo.all_inside(Tar.extract_muts(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots()))) == True{} : Bool}:
  {==}

def R.safe_w() -> {Wo.trace_ok(Tar.x_trace_w(R.arch(0, 0, False{}), False{}, Wo.clear(R.w(0, 0), R.roots()))) == True{} : Bool}:
  {==}

def R.unpriv() -> {Wo.unpriv(Tar.x_trace_w(R.arch(1000, 100, False{}), False{}, Wo.clear(R.w(1000, 100), R.roots()))) == True{} : Bool}:
  {==}

# any answers: none (every call fails), and descriptors handed out
def R.safe_a0() -> {Wo.trace_ok(Tar.x_trace(R.arch(0, 0, False{}), False{}, [])) == True{} : Bool}:
  {==}

def R.as1() -> List<&1, Tar.Ans>:
  [Tar.AWho{0, 0, 18}, Tar.AKv{0, 7}, Tar.AKv{0, 0}, Tar.AKv{0, 9}, Tar.AKv{0, 9}, Tar.ANum{0}, Tar.AKv{1, 3}, Tar.AKv{0, 4}, Tar.AKv{2, 17}, Tar.AKv{0, 7}]

def R.safe_a1() -> {Wo.trace_ok(Tar.x_trace(R.arch(0, 0, False{}), False{}, R.as1())) == True{} : Bool}:
  {==}

# a missing root: tar c dies, its output a prefix of the stream
def R.miss() -> List<&2, String>:
  ["d", "nope"]

def R.died() -> {Tar.create_died(R.w(0, 0), R.miss(), False{}, 6, 1) == True{} : Bool}:
  {==}

def R.nok() -> {Wo.create_ok(R.w(0, 0), R.miss()) == False{} : Bool}:
  {==}

def R.prefix() -> {Wo.is_prefix(Tar.run_create(R.w(0, 0), R.miss(), False{}, 6, 1), Tar.create_stream(R.w(0, 0), R.miss(), False{}, 6, 1)) == True{} : Bool}:
  {==}

# the command line: -cf a.tar then -xf a.tar; -cf - then -xf -
def R.cr(+f: String) -> Tar.Cr:
  Tar.cli_create(R.w(0, 0), Wo.c_args(False{}, False{}, 10n, f, R.roots()), 1)

def R.cli_f() -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(R.cr("a.tar")), R.roots()), Tar.cli_out(R.cr("a.tar")), Wo.x_args(False{}, False{}, "a.tar")), R.roots()) == Wo.expect(R.w(0, 0), R.roots()) : List<&2, Fs.Ent>}:
  {==}

def R.cli_d() -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(R.cr("-")), R.roots()), Tar.cli_out(R.cr("-")), Wo.x_args(False{}, True{}, "-")), R.roots()) == Wo.expect(R.w(0, 0), R.roots()) : List<&2, Fs.Ent>}:
  {==}

def R.cli_alive() -> {Tar.cli_create_died(R.w(0, 0), Wo.c_args(False{}, False{}, 10n, "a.tar", R.roots()), 1) == False{} : Bool}:
  {==}

# A hostile archive: a symlink s -> / then s/a through it; "../b";
# "c\0/../d" (a NUL byte); then "ok"
def R.bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, t}:
      c <> R.bytes(t)

def R.mh(+p: String, +k: U32, +link: String, +sz: U32) -> Hd.Mh:
  Hd.Mh{p, k, 420, 0, 0, U64.U64{0, sz}, R.t(1), 0, "", "", link, 0, 0}

def R.zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      0 <> R.zeros(k)

def R.reg(+p: String) -> List<&2, U32>:
  List.append(&2, U32, R.bytes(Hd.head(R.mh(p, 48, "", 1))), 120 <> R.zeros(511n))

def R.bad() -> List<&2, U32>:
  List.append(&2, U32, R.bytes(Hd.head(R.mh("s", 50, "/", 0))), List.append(&2, U32, R.reg("s/a"), List.append(&2, U32, R.reg("../b"), List.append(&2, U32, R.reg("c\u{0}/../d"), List.append(&2, U32, R.reg("ok"), R.zeros(1024n))))))

def R.w2() -> Fs.World:
  Wo.clear(R.w(0, 0), R.roots())

def R.bad_in() -> {Wo.all_inside(Tar.extract_muts(R.bad(), False{}, R.w2())) == True{} : Bool}:
  {==}

def R.bad_dies() -> {Tar.extract_died(R.bad(), False{}, R.w2()) == True{} : Bool}:
  {==}

def R.bad_ok() -> {Wo.view(Tar.run_extract(R.bad(), False{}, R.w2()), ["ok", "s", "b", "d", "a"]) == [Fs.Ent{"ok", Fs.EReg{Fs.Meta{420, R.t(1), 0, 0, 0}, [120]}}, Fs.Ent{"s", Fs.ESym{Fs.Meta{511, R.t(1), 0, 0, 0}, "/"}}] : List<&2, Fs.Ent>}:
  {==}

def R.bad_safe() -> {Wo.trace_ok(Tar.x_trace_w(R.bad(), False{}, R.w2())) == True{} : Bool}:
  {==}
