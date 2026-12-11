# The end of extraction: the deferred directories' metadata (item C).
# Each deferred Df is annotated with Ip{p, i}: the directory its parent
# components lead to and the directory it names there. dfs_ok (a Bool):
# every annotation holds in the world; it survives growing (DFS_GROW).
# FIN_ALL: x_fin over annotated deferred directories gives the world
# finw: each directory's metadata set in turn (fin1), its names kept.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ../../bend2-libs/proof-kit/array.bend as Arr

type Ip is Data:
  Ip{p: Nat, i: Nat}

# m is Some{i}
def meq(m: Maybe<&2, Nat>, +i: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+j}:
      Nat.is_eq(j, i)

def MEQ_S(m: Maybe<&2, Nat>, +i: Nat, +h: {meq(m, i) == True{} : Bool}) -> {m == Some{i} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({None{} == Some{i} : Maybe<&2, Nat>}, h)
    case Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, j, i, F11.NEQ_S(j, i, h))

def MEQ_G(+a: Fs.Node, +b: Fs.Node, +x: String, +i: Nat, +h: {F11.ngrow(a, b) == True{} : Bool}, +hm: {meq(M.kfind(M.kids_of(a), x), i) == True{} : Bool}) -> {meq(M.kfind(M.kids_of(b), x), i) == True{} : Bool}:
  Equal.trans(Bool, meq(M.kfind(M.kids_of(b), x), i), meq(Some{i}, i), True{},
    Equal.cong(Maybe<&2, Nat>, Bool, z => meq(z, i), M.kfind(M.kids_of(b), x), Some{i}, F11.NG_KF(a, b, x, i, h, MEQ_S(M.kfind(M.kids_of(a), x), i, hm))),
    F11.NEQ_R(i))

# a deferred directory's annotation holds
def df_ok(df: M.Df, an: Ip, +ns: List<&2, Fs.Node>, +cw: Nat) -> Bool:
  match df, an:
    case M.Df{+cs, m, un, gn}, Ip{+p, +i}:
      Bool.and(Bool.and(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), M.slast(cs)), i)), Bool.and(M.is_dir(M.nget(ns, i)), M.cname_ok(M.slast(cs))))

def dfs_ok(dfs: List<&2, M.Df>, ans: List<&2, Ip>, +ns: List<&2, Fs.Node>, +cw: Nat) -> Bool:
  match dfs, ans:
    case Nil{}, Nil{}:
      True{}
    case Nil{}, Con{a, r}:
      False{}
    case Con{d, t}, Nil{}:
      False{}
    case Con{d, t}, Con{a, r}:
      Bool.and(df_ok(d, a, ns, cw), dfs_ok(t, r, ns, cw))

def DF_GROW(df: M.Df, an: Ip, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cw: Nat, +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {df_ok(df, an, ns, cw) == True{} : Bool}) -> {df_ok(df, an, ns2, cw) == True{} : Bool}:
  match df, an:
    case M.Df{+cs, m, un, gn}, Ip{+p, +i}:
      +c = M.slast(cs)
      +A = Bool.and(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i))
      +B = Bool.and(M.is_dir(M.nget(ns, i)), M.cname_ok(c))
      +ha = F1.andl(A, B, h)
      +hb = F1.andr(A, B, h)
      F11.ANDT(Bool.and(F11.cpb(M.sinit(cs), ns2, cw, p), meq(M.kfind(M.kids_of(M.nget(ns2, p)), c), i)), Bool.and(M.is_dir(M.nget(ns2, i)), M.cname_ok(c)),
        F11.ANDT(F11.cpb(M.sinit(cs), ns2, cw, p), meq(M.kfind(M.kids_of(M.nget(ns2, p)), c), i),
          F11.CPB_GROW(M.sinit(cs), ns, ns2, cw, p, hg, F1.andl(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i), ha)),
          MEQ_G(M.nget(ns, p), M.nget(ns2, p), c, i, F11.GROWS_NG(ns, ns2, p, hg), F1.andr(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i), ha))),
        F11.ANDT(M.is_dir(M.nget(ns2, i)), M.cname_ok(c),
          F11.NG_DIR(M.nget(ns, i), M.nget(ns2, i), F11.GROWS_NG(ns, ns2, i, hg), F1.andl(M.is_dir(M.nget(ns, i)), M.cname_ok(c), hb)),
          F1.andr(M.is_dir(M.nget(ns, i)), M.cname_ok(c), hb)))

def DFS_GROW(dfs: List<&2, M.Df>, ans: List<&2, Ip>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cw: Nat, +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {dfs_ok(dfs, ans, ns, cw) == True{} : Bool}) -> {dfs_ok(dfs, ans, ns2, cw) == True{} : Bool}:
  match dfs, ans:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{a, r}:
      h
    case Con{d, t}, Nil{}:
      h
    case Con{+d, +t}, Con{+a, +r}:
      F11.ANDT(df_ok(d, a, ns2, cw), dfs_ok(t, r, ns2, cw), DF_GROW(d, a, ns, ns2, cw, hg, F1.andl(df_ok(d, a, ns, cw), dfs_ok(t, r, ns, cw), h)),
        DFS_GROW(t, r, ns, ns2, cw, hg, F1.andr(df_ok(d, a, ns, cw), dfs_ok(t, r, ns, cw), h)))

# one deferred directory's metadata set (its names kept)
def fin1(df: M.Df, an: Ip, +w: Fs.World) -> Fs.World:
  match df, an:
    case M.Df{cs, +m, +un, +gn}, Ip{p, +i}:
      F6.dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, M.meta_of(M.nget(Fs.nodes(w), i))), M.kids_of(M.nget(Fs.nodes(w), i))})

# all of them, last deferred first
def finw(dfs: List<&2, M.Df>, ans: List<&2, Ip>, +w: Fs.World) -> Fs.World:
  match dfs, ans:
    case Nil{}, y:
      w
    case Con{d, t}, Nil{}:
      w
    case Con{d, t}, Con{a, r}:
      finw(t, r, fin1(d, a, w))

def CWD_DS(w: Fs.World, +i: Nat, +n: Fs.Node) -> {Fs.cwd(F6.dset(w, i, n)) == Fs.cwd(w) : Nat}:
  match w:
    case Fs.World{ns, r, c, us, gs, u, g, k, t}:
      {==}

def FRES(+dfs: List<&2, M.Df>, +ans: List<&2, Ip>, +w: Fs.World, +fds: List<&2, M.Fd>) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, f2 => {M.x_fin(dfs, M.Ps{w, fds}) == M.Ps{finw(dfs, ans, w), f2} : M.Ps}>

def FIN_A.g(+cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +t: List<&2, M.Df>, +p: Nat, +i: Nat, +r: List<&2, Ip>, +w: Fs.World, +fds: List<&2, M.Fd>, +W1: Fs.World, +fds4: List<&2, M.Fd>,
    +ef: {fin1(M.Df{cs, m, un, gn}, Ip{p, i}, w) == W1 : Fs.World},
    +e1: {M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fds}) == M.x_fin(t, M.Ps{W1, fds4}) : M.Ps}, res: FRES(t, r, W1, fds4))
    -> FRES(M.Df{cs, m, un, gn} <> t, Ip{p, i} <> r, w, fds):
  match res:
    case (+f2, +e2):
      +F = fin1(M.Df{cs, m, un, gn}, Ip{p, i}, w)
      (f2, Equal.trans(M.Ps, M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fds}), M.x_fin(t, M.Ps{W1, fds4}), M.Ps{finw(t, r, F), f2}, e1,
        Equal.trans(M.Ps, M.x_fin(t, M.Ps{W1, fds4}), M.Ps{finw(t, r, W1), f2}, M.Ps{finw(t, r, F), f2}, e2,
          Equal.cong(Fs.World, M.Ps, z => M.Ps{finw(t, r, z), f2}, W1, F, Equal.sym(Fs.World, F, W1, ef)))))

def FIN_A.f(+cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +t: List<&2, M.Df>, +p: Nat, +i: Nat, +r: List<&2, Ip>, +w: Fs.World, +fds: List<&2, M.Fd>, +W1: Fs.World,
    +ef: {fin1(M.Df{cs, m, un, gn}, Ip{p, i}, w) == W1 : Fs.World}, +h1: {dfs_ok(t, r, Fs.nodes(W1), Fs.cwd(W1)) == True{} : Bool},
    f1: Sigma<&1, &1, List<&2, M.Fd>, fds4 => {M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fds}) == M.x_fin(t, M.Ps{W1, fds4}) : M.Ps}>,
    ih: @+W: Fs.World -> @+f: List<&2, M.Fd> -> @+h: {dfs_ok(t, r, Fs.nodes(W), Fs.cwd(W)) == True{} : Bool} -> FRES(t, r, W, f))
    -> FRES(M.Df{cs, m, un, gn} <> t, Ip{p, i} <> r, w, fds):
  match f1:
    case (+fds4, +e1):
      FIN_A.g(cs, m, un, gn, t, p, i, r, w, fds, W1, fds4, ef, e1, ih(W1, fds4, h1))

def FIN_A.s(+cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +t: List<&2, M.Df>, +p: Nat, +i: Nat, +r: List<&2, Ip>, +w: Fs.World, +fds: List<&2, M.Fd>,
    hp: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), p), +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), p)), M.slast(cs)) == Some{i} : Maybe<&2, Nat>}, +hc: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hr: {dfs_ok(t, r, Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}, dv: F11.ISD(M.nget(Fs.nodes(w), i)),
    ih: @+W: Fs.World -> @+f: List<&2, M.Fd> -> @+h: {dfs_ok(t, r, Fs.nodes(W), Fs.cwd(W)) == True{} : Bool} -> FRES(t, r, W, f))
    -> FRES(M.Df{cs, m, un, gn} <> t, Ip{p, i} <> r, w, fds):
  match dv:
    case (+im, dv1):
      match dv1:
        case (+iks, +hn):
          +ns = Fs.nodes(w)
          +W1 = F6.dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks})
          +ef = Equal.cong(Fs.Node, Fs.World, z => F6.dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, M.meta_of(z)), M.kids_of(z)}), M.nget(ns, i), Fs.NDir{im, iks}, hn)
          +hg = F11.GROWS_DSET(w, i, im, F4.xm(w, m, un, gn, True{}, im), iks, hn)
          +h2 = DFS_GROW(t, r, ns, Fs.nodes(W1), Fs.cwd(w), hg, hr)
          +h1 = Equal.trans(Bool, dfs_ok(t, r, Fs.nodes(W1), Fs.cwd(W1)), dfs_ok(t, r, Fs.nodes(W1), Fs.cwd(w)), True{},
            Equal.cong(Nat, Bool, z => dfs_ok(t, r, Fs.nodes(W1), z), Fs.cwd(W1), Fs.cwd(w), CWD_DS(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks})), h2)
          FIN_A.f(cs, m, un, gn, t, p, i, r, w, fds, W1, ef, h1, F6.FIN1(cs, m, un, gn, t, w, fds, p, i, im, iks, hp, hk, hn, hc), ih)

# FIN_ALL: the deferred directories' metadata, each where its annotation says
def FIN_ALL(dfs: List<&2, M.Df>, ans: List<&2, Ip>, +w: Fs.World, +fds: List<&2, M.Fd>, +h: {dfs_ok(dfs, ans, Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}) -> FRES(dfs, ans, w, fds):
  match dfs, ans:
    case Nil{}, Nil{}:
      (fds, {==})
    case Nil{}, Con{a, r}:
      Arr.C1.Bool.clash.ft(FRES([], Con{a, r}, w, fds), h)
    case Con{d, t}, Nil{}:
      Arr.C1.Bool.clash.ft(FRES(Con{d, t}, [], w, fds), h)
    case Con{M.Df{+cs, +m, +un, +gn}, +t}, Con{Ip{+p, +i}, +r}:
      +ns = Fs.nodes(w)
      +cw = Fs.cwd(w)
      +c = M.slast(cs)
      +D = {M.Df{cs, m, un, gn} : M.Df}
      +I = {Ip{p, i} : Ip}
      +hd = F1.andl(df_ok(D, I, ns, cw), dfs_ok(t, r, ns, cw), h)
      +hr = F1.andr(df_ok(D, I, ns, cw), dfs_ok(t, r, ns, cw), h)
      +A = Bool.and(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i))
      +B = Bool.and(M.is_dir(M.nget(ns, i)), M.cname_ok(c))
      +ha = F1.andl(A, B, hd)
      +hb = F1.andr(A, B, hd)
      hp = F11.CPB_CP(M.sinit(cs), ns, cw, p, F1.andl(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i), ha))
      +hk = MEQ_S(M.kfind(M.kids_of(M.nget(ns, p)), c), i, F1.andr(F11.cpb(M.sinit(cs), ns, cw, p), meq(M.kfind(M.kids_of(M.nget(ns, p)), c), i), ha))
      FIN_A.s(cs, m, un, gn, t, p, i, r, w, fds, hp, hk, F1.andr(M.is_dir(M.nget(ns, i)), M.cname_ok(c), hb), hr,
        F11.DIRV(M.nget(ns, i), F1.andl(M.is_dir(M.nget(ns, i)), M.cname_ok(c), hb)),
        +W => +f => +h3 => FIN_ALL(t, r, W, f, h3))
