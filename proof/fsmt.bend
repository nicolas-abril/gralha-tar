# fsm.bend on a concrete world, by evaluation: the round trip (view of
# fs_apply(entries, clear) is expect) as root and as a user; hostile
# entries change nothing.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64

def T.t(+s: U32) -> U64.U64:
  U64.U64{0, s}

def T.m(+mode: U32, +t: U32, +u: U32, +g: U32) -> Fs.Meta:
  Fs.Meta{mode, T.t(t), 7, u, g}

# /: d/ (f, l -> f, g = f, e/ (z)), p (FIFO), x (char device 1,3)
def T.nodes() -> List<&2, Fs.Node>:
  [Fs.NDir{T.m(493, 5, 0, 0), [Fs.Kid{"d", 1n}, Fs.Kid{"p", 5n}, Fs.Kid{"x", 7n}]},
   Fs.NDir{T.m(493, 10, 1000, 100), [Fs.Kid{"f", 2n}, Fs.Kid{"l", 3n}, Fs.Kid{"g", 2n}, Fs.Kid{"e", 4n}]},
   Fs.NReg{T.m(420, 20, 1000, 100), [104, 105]},
   Fs.NSym{T.m(511, 21, 1000, 100), "f"},
   Fs.NDir{T.m(448, 11, 0, 0), [Fs.Kid{"z", 6n}]},
   Fs.NFifo{T.m(384, 22, 1000, 100)},
   Fs.NReg{T.m(256, 23, 1000, 100), []},
   Fs.NDev{T.m(384, 24, 0, 0), False{}, 1, 3}]

def T.w(+u: U32, +g: U32) -> Fs.World:
  Fs.World{T.nodes(), 0n, 0n, [Fs.Acct{"root", 0}, Fs.Acct{"nico", 1000}], [Fs.Acct{"wheel", 0}, Fs.Acct{"staff", 100}], u, g, 18, T.t(99)}

def T.roots() -> List<&2, String>:
  ["d", "p", "x"]

def T.ok() -> {M.rt_ok(T.w(0, 0), T.roots()) == True{} : Bool}:
  {==}

def T.ok1() -> {M.rt_ok(T.w(1000, 100), T.roots()) == True{} : Bool}:
  {==}

def T.n() -> {List.length(&2, Fs.Ent, M.view(T.w(0, 0), T.roots())) == 8n : Nat}:
  {==}

def T.link() -> {List.get(&2, Fs.Ent, M.view(T.w(0, 0), T.roots()), 4n) == Some{Fs.Ent{"d/g", Fs.ELink{"d/f"}}} : Maybe<&2, Fs.Ent>}:
  {==}

def T.rt0() -> {M.view(M.fs_apply(M.entries(T.w(0, 0), T.roots()), M.clear(T.w(0, 0), T.roots())), T.roots()) == M.expect(T.w(0, 0), T.roots()) : List<&2, Fs.Ent>}:
  {==}

def T.rt1() -> {M.view(M.fs_apply(M.entries(T.w(1000, 100), T.roots()), M.clear(T.w(1000, 100), T.roots())), T.roots()) == M.expect(T.w(1000, 100), T.roots()) : List<&2, Fs.Ent>}:
  {==}

def T.n1() -> {List.length(&2, Fs.Ent, M.expect(T.w(1000, 100), T.roots())) == 7n : Nat}:
  {==}

def T.x(+p: String, +k: Fs.EKind) -> Fs.Xe:
  Fs.Xe{Fs.Ent{p, k}, "", ""}

# '..', an absolute name's '..', through a symlink (d/l -> f is no
# directory; q -> / is): nothing changes
def T.bad() -> List<&2, Fs.Xe>:
  [T.x("../a", Fs.EReg{T.m(420, 1, 0, 0), [1]}),
   T.x("/d/../../a", Fs.EReg{T.m(420, 1, 0, 0), [1]}),
   T.x("q/a", Fs.EReg{T.m(420, 1, 0, 0), [1]}),
   T.x("d/l/a", Fs.EReg{T.m(420, 1, 0, 0), [1]})]

def T.qw() -> Fs.World:
  Fs.World{M.napp(T.nodes(), [Fs.NSym{T.m(511, 1, 0, 0), "/"}]), 0n, 0n, [], [], 0, 0, 18, T.t(99)}

def T.qw2() -> Fs.World:
  M.addkid(T.qw(), 0n, "q", 8n)

def T.safe() -> {M.fs_apply(T.bad(), T.qw2()) == T.qw2() : Fs.World}:
  {==}

# a NUL byte in a component makes the name unsafe (C would end it there)
def NUL_DD() -> {M.clean(String.append("d/..", SCon{Chr{0}, "x"})) == None{} : Maybe<&2, List<&2, String>>}:
  {==}

def NUL_MID() -> {M.clean(String.append("d/a", SCon{Chr{0}, "b"})) == None{} : Maybe<&2, List<&2, String>>}:
  {==}

def CLEAN_OK() -> {M.clean("./d//a/") == Some{["d", "a"]} : Maybe<&2, List<&2, String>>}:
  {==}

# nanoseconds: dropped from a member without a pax header, kept in one
# that has one (here for a uid past the ustar field)
def T.nsz() -> {M.kx(Fs.EReg{T.m(420, 1, 0, 0), []}, "a", "root", "wheel") == Fs.EReg{Fs.Meta{420, T.t(1), 0, 0, 0}, []} : Fs.EKind}:
  {==}

def T.nsk() -> {M.kx(Fs.EReg{T.m(420, 1, 300000, 0), []}, "a", "", "wheel") == Fs.EReg{T.m(420, 1, 300000, 0), []} : Fs.EKind}:
  {==}

def T.nsd() -> {M.kx(Fs.EDir{T.m(493, 1, 0, 0)}, "d", "root", "wheel") == Fs.EDir{Fs.Meta{493, T.t(1), 0, 0, 0}} : Fs.EKind}:
  {==}
