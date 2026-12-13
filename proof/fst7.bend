# all_inside (INSIDE): answered by the model from world w, every change
# the machine's trace makes is inside (a directory reached from the
# current one through real directories, by the ghost path of the held
# descriptor), and none follows a symlink. The walk mirrors fst1's: the
# replay's ghost handles are the held directory's (gpush(d, p, R)) on top
# of the outer ones R; R = [] at the entry level, so every unlinkat runs
# with the held directory as the only ghost (S_UNL), and the nested chain
# of a hard link's target runs on top of the link's directory.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ./fst1.bend as S1
import ./fst4.bend as G
import ./fst5.bend as P
import ./fst6.bend as X
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# the invariant's right side: ghosts gs, ok, the replay's state
def hj(+k: T.Kst, +gs: List<&2, T.Gh>, +w0: Fs.World) -> X.Jx:
  X.Jx{gs, True{}, X.xps(X.kx(k, w0))}

# the path of the held directory as its ghost has it
def dp(d: M.Dir, +p: List<&2, String>) -> List<&2, String>:
  match d:
    case M.DCwd{}:
      []
    case M.DFd{x}:
      p

def tg(t: T.Tch, +p: List<&2, String>, +R: List<&2, T.Gh>) -> List<&2, T.Gh>:
  match t:
    case T.TOk{k, d}:
      P.gpush(d, p, R)
    case T.TBad{k}:
      R

# the held directory's ghost path along a chain (the chain's own steps)
def gch(cs: List<&2, String>, t: T.Tch, +mk: Bool, +p: List<&2, String>) -> List<&2, String>:
  match cs, t:
    case Nil{}, x:
      p
    case Con{+c, rest}, T.TOk{+k, +d}:
      gch(rest, T.tch_open(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), mk, d, c), mk, c <> dp(d, p))
    case Con{c, rest}, T.TBad{k}:
      p

def jxb(j: X.Jx, +b: Bool) -> X.Jx:
  match j:
    case X.Jx{g, o, s}:
      X.Jx{g, Bool.and(o, b), s}

def txj(x: T.Tx, +w0: Fs.World) -> X.Jx:
  match x:
    case T.Tx{k, dfs}:
      jxb(X.jx(k, w0), S1.dfs_ok(dfs))

def tx_k(x: T.Tx) -> T.Kst:
  match x:
    case T.Tx{k, dfs}:
      k

# Ghost lists
# -----------

def GPATH(d: M.Dir, +p: List<&2, String>, +R: List<&2, T.Gh>) -> {T.gpath(d, P.gpush(d, p, R)) == Some{dp(d, p)} : Maybe<&2, List<&2, String>>}:
  match d:
    case M.DCwd{}:
      {==}
    case M.DFd{+x}:
      Equal.cong(Bool, Maybe<&2, List<&2, String>>, b => Bool.pick(Maybe<&2, List<&2, String>>, b, Some{p}, T.gfind(R, x)), Nat.is_eq(x, x), True{}, Pk.eq.refl(x))

def NE2(+y: Nat, +q: List<&2, String>, +x: Nat, +p: List<&2, String>, +R: List<&2, T.Gh>, +ps: M.Ps, +hg: {T.gw(T.Gh{y, q} <> T.Gh{x, p} <> R, ps) == True{} : Bool}) -> {Nat.is_eq(y, x) == False{} : Bool}:
  +a = T.gok(q, M.ps_w(ps), M.dres(ps, M.DFd{y}))
  +b = T.gnot(T.Gh{x, p} <> R, y)
  +hb = F1.andr(a, b, F1.andl(Bool.and(a, b), T.gw(T.Gh{x, p} <> R, ps), hg))
  G.NEQ_SYM(x, y, G.NOTT(Nat.is_eq(x, y), F1.andl(Bool.not(Nat.is_eq(x, y)), T.gnot(R, y), hb)))

# the link's directory under the target's
def GPATH2(d: M.Dir, e: M.Dir, +p: List<&2, String>, +q: List<&2, String>, +R: List<&2, T.Gh>, +ps: M.Ps, +hg: {T.gw(P.gpush(e, q, P.gpush(d, p, R)), ps) == True{} : Bool}) -> {T.gpath(d, P.gpush(e, q, P.gpush(d, p, R))) == Some{dp(d, p)} : Maybe<&2, List<&2, String>>}:
  match d, e:
    case M.DCwd{}, e:
      {==}
    case M.DFd{+x}, M.DCwd{}:
      GPATH(M.DFd{x}, p, R)
    case M.DFd{+x}, M.DFd{+y}:
      %Equal.sym(Bool, Nat.is_eq(y, x), False{}, NE2(y, q, x, p, R, ps, hg)) : {Bool.pick(Maybe<&2, List<&2, String>>, _, Some{q}, T.gfind(T.Gh{x, p} <> R, x)) == Some{p} : Maybe<&2, List<&2, String>>}
      GPATH(M.DFd{x}, p, R)

def GRM1(+x: Nat, +p: List<&2, String>, +R: List<&2, T.Gh>) -> {T.grm(T.Gh{x, p} <> R, x) == R : List<&2, T.Gh>}:
  Equal.cong(Bool, List<&2, T.Gh>, b => Bool.pick(List<&2, T.Gh>, b, R, T.Gh{x, p} <> T.grm(R, x)), Nat.is_eq(x, x), True{}, Pk.eq.refl(x))

def GRM2(+y: Nat, +q: List<&2, String>, +x: Nat, +p: List<&2, String>, +R: List<&2, T.Gh>, +hne: {Nat.is_eq(y, x) == False{} : Bool}) -> {T.grm(T.Gh{y, q} <> T.Gh{x, p} <> R, x) == T.Gh{y, q} <> R : List<&2, T.Gh>}:
  %Equal.sym(Bool, Nat.is_eq(y, x), False{}, hne) : {Bool.pick(List<&2, T.Gh>, _, T.Gh{x, p} <> R, T.Gh{y, q} <> T.grm(T.Gh{x, p} <> R, x)) == T.Gh{y, q} <> R : List<&2, T.Gh>}
  Equal.cong(List<&2, T.Gh>, List<&2, T.Gh>, l => T.Gh{y, q} <> l, T.grm(T.Gh{x, p} <> R, x), R, GRM1(x, p, R))

def GRM_NOT(gs: List<&2, T.Gh>, +x: Nat, +h: {T.gnot(gs, x) == True{} : Bool}) -> {T.grm(gs, x) == gs : List<&2, T.Gh>}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +q}, +t}:
      +e = G.NOTT(Nat.is_eq(f, x), F1.andl(Bool.not(Nat.is_eq(f, x)), T.gnot(t, x), h))
      %Equal.sym(Bool, Nat.is_eq(f, x), False{}, e) : {Bool.pick(List<&2, T.Gh>, _, t, T.Gh{f, q} <> T.grm(t, x)) == T.Gh{f, q} <> t : List<&2, T.Gh>}
      Equal.cong(List<&2, T.Gh>, List<&2, T.Gh>, l => T.Gh{f, q} <> l, T.grm(t, x), t, GRM_NOT(t, x, F1.andr(Bool.not(Nat.is_eq(f, x)), T.gnot(t, x), h)))

def HG(+k: T.Kst, +G1: List<&2, T.Gh>, +G2: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, G1, w0) : X.Jx}, +e: {G1 == G2 : List<&2, T.Gh>}) -> {X.jx(k, w0) == hj(k, G2, w0) : X.Jx}:
  Equal.trans(X.Jx, X.jx(k, w0), hj(k, G1, w0), hj(k, G2, w0), h, Equal.cong(List<&2, T.Gh>, X.Jx, g => hj(k, g, w0), G1, G2, e))

# Requests
# --------

def KMKDIR(+k: T.Kst, +d: M.Dir, +c: String, +md: U32, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QMkdir{d, c, md})), w0) == hj(T.ka_k(T.ask(k, T.QMkdir{d, c, md})), gs, w0) : X.Jx}:
  X.JK(k, T.QMkdir{d, c, md}, gs, gs, w0, h, X.S_MKDIR(T.k_ps(k), gs, X.xms(X.kx(k, w0)), d, c, md, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KSYM(+k: T.Kst, +t: String, +d: M.Dir, +c: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QSymlink{t, d, c})), w0) == hj(T.ka_k(T.ask(k, T.QSymlink{t, d, c})), gs, w0) : X.Jx}:
  X.JK(k, T.QSymlink{t, d, c}, gs, gs, w0, h, X.S_SYM(T.k_ps(k), gs, X.xms(X.kx(k, w0)), t, d, c, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KMKNOD(+k: T.Kst, +d: M.Dir, +c: String, +nk: M.Nk, +md: U32, +x: U32, +y: U32, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QMknod{d, c, nk, md, x, y})), w0) == hj(T.ka_k(T.ask(k, T.QMknod{d, c, nk, md, x, y})), gs, w0) : X.Jx}:
  X.JK(k, T.QMknod{d, c, nk, md, x, y}, gs, gs, w0, h, X.S_MKNOD(T.k_ps(k), gs, X.xms(X.kx(k, w0)), d, c, nk, md, x, y, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KLINK(+k: T.Kst, +od: M.Dir, +on: String, +d: M.Dir, +c: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QLink{od, on, d, c})), w0) == hj(T.ka_k(T.ask(k, T.QLink{od, on, d, c})), gs, w0) : X.Jx}:
  X.JK(k, T.QLink{od, on, d, c}, gs, gs, w0, h, X.S_LINK(T.k_ps(k), gs, X.xms(X.kx(k, w0)), od, on, d, c, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KLMETA(+k: T.Kst, +d: M.Dir, +c: String, +ch: Bool, +u: U32, +g: U32, +cm: Bool, +md: U32, +t: U64.U64, +x: U32, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QLMeta{d, c, ch, u, g, cm, md, t, x})), w0) == hj(T.ka_k(T.ask(k, T.QLMeta{d, c, ch, u, g, cm, md, t, x})), gs, w0) : X.Jx}:
  X.JK(k, T.QLMeta{d, c, ch, u, g, cm, md, t, x}, gs, gs, w0, h, X.S_LMETA(T.k_ps(k), gs, X.xms(X.kx(k, w0)), d, c, ch, u, g, cm, md, t, x, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KONEW(+k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_new(), 384})), w0) == hj(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_new(), 384})), gs, w0) : X.Jx}:
  X.JK(k, T.QOpen{d, c, M.fl_new(), 384}, gs, gs, w0, h, X.S_ONEW(T.k_ps(k), gs, X.xms(X.kx(k, w0)), d, c, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KONEWN(+k: T.Kst, +d: M.Dir, +c: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.gnr(gs, T.a_rs(S1.ka_a(T.ask(k, T.QOpen{d, c, M.fl_new(), 384})))) == True{} : Bool}:
  X.JKN(k, T.QOpen{d, c, M.fl_new(), 384}, gs, w0, h, X.S_ONEW_N(T.k_ps(k), gs, d, c, X.XKG(k, gs, w0, h)))

def KODIR(+k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})), w0) == hj(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})), T.gopen(True{}, T.a_rs(S1.ka_a(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}))), Some{p}, c, gs), w0) : X.Jx}:
  X.JKO(k, d, c, p, gs, w0, h, X.S_ODIR(T.k_ps(k), gs, X.xms(X.kx(k, w0)), d, c, p, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hp, hc))

def KUNL(+k: T.Kst, d: M.Dir, +c: String, +rm: Bool, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QUnlink{d, c, rm})), w0) == hj(T.ka_k(T.ask(k, T.QUnlink{d, c, rm})), P.gpush(d, p, []), w0) : X.Jx}:
  match d:
    case M.DCwd{}:
      X.JK(k, T.QUnlink{M.DCwd{}, c, rm}, [], [], w0, h, X.S_UNL(T.k_ps(k), X.xms(X.kx(k, w0)), M.DCwd{}, c, rm, [], X.XKG(k, [], w0, h), X.XKM(k, [], w0, h), {==}, hc))
    case M.DFd{+x}:
      +g0 = {T.Gh{x, p} <> [] : List<&2, T.Gh>}
      X.JK(k, T.QUnlink{M.DFd{x}, c, rm}, g0, g0, w0, h, X.S_UNL(T.k_ps(k), X.xms(X.kx(k, w0)), M.DFd{x}, c, rm, p, X.XKG(k, g0, w0, h), X.XKM(k, g0, w0, h), GPATH(M.DFd{x}, p, []), hc))

def KWR(+k: T.Kst, +fd: Nat, +bs: List<&2, U32>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hn: {T.gnot(gs, fd) == True{} : Bool}) -> {X.jx(T.ka_k(T.ask(k, T.QWrite{fd, bs})), w0) == hj(T.ka_k(T.ask(k, T.QWrite{fd, bs})), gs, w0) : X.Jx}:
  X.JK(k, T.QWrite{fd, bs}, gs, gs, w0, h, X.S_WRITE(T.k_ps(k), gs, X.xms(X.kx(k, w0)), fd, bs, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h), hn))

def KFMETA(+k: T.Kst, +fd: Nat, +ch: Bool, +u: U32, +g: U32, +md: U32, +t: U64.U64, +x: U32, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.ka_k(T.ask(k, T.QFMeta{fd, ch, u, g, md, t, x})), w0) == hj(T.ka_k(T.ask(k, T.QFMeta{fd, ch, u, g, md, t, x})), gs, w0) : X.Jx}:
  X.JK(k, T.QFMeta{fd, ch, u, g, md, t, x}, gs, gs, w0, h, X.S_FMETA(T.k_ps(k), gs, X.xms(X.kx(k, w0)), fd, ch, u, g, md, t, x, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h)))

def KCL(+k: T.Kst, +fd: Nat, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.ka_k(T.ask(k, T.QClose{fd})), w0) == hj(T.ka_k(T.ask(k, T.QClose{fd})), T.grm(gs, fd), w0) : X.Jx}:
  X.JK(k, T.QClose{fd}, gs, T.grm(gs, fd), w0, h, X.S_CLOSE(T.k_ps(k), gs, X.xms(X.kx(k, w0)), fd, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h)))

def KWHO(+k: T.Kst, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.ka_k(T.ask(k, T.QWho{})), w0) == hj(T.ka_k(T.ask(k, T.QWho{})), gs, w0) : X.Jx}:
  X.JK(k, T.QWho{}, gs, gs, w0, h, X.S_WHO(T.k_ps(k), gs, X.xms(X.kx(k, w0)), X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h)))

def KUID(+k: T.Kst, +n: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.ka_k(T.ask(k, T.QUid{n})), w0) == hj(T.ka_k(T.ask(k, T.QUid{n})), gs, w0) : X.Jx}:
  X.JK(k, T.QUid{n}, gs, gs, w0, h, X.S_UID(T.k_ps(k), gs, X.xms(X.kx(k, w0)), n, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h)))

def KGID(+k: T.Kst, +n: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.ka_k(T.ask(k, T.QGid{n})), w0) == hj(T.ka_k(T.ask(k, T.QGid{n})), gs, w0) : X.Jx}:
  X.JK(k, T.QGid{n}, gs, gs, w0, h, X.S_GID(T.k_ps(k), gs, X.xms(X.kx(k, w0)), n, X.XKG(k, gs, w0, h), X.XKM(k, gs, w0, h)))

# closing the held directory
def KCLOSE(+k: T.Kst, d: M.Dir, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, R), w0) : X.Jx}) -> {X.jx(T.kclose_dir(k, d), w0) == hj(T.kclose_dir(k, d), R, w0) : X.Jx}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+x}:
      HG(T.ka_k(T.ask(k, T.QClose{x})), T.grm(T.Gh{x, p} <> R, x), R, w0, KCL(k, x, T.Gh{x, p} <> R, w0, h), GRM1(x, p, R))

# ... under a newer one
def KCLOSE2(+k: T.Kst, d: M.Dir, +p: List<&2, String>, +fd: Nat, +q: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, T.Gh{fd, q} <> P.gpush(d, p, R), w0) : X.Jx}) -> {X.jx(T.kclose_dir(k, d), w0) == hj(T.kclose_dir(k, d), T.Gh{fd, q} <> R, w0) : X.Jx}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+x}:
      +g1 = {T.Gh{fd, q} <> T.Gh{x, p} <> R : List<&2, T.Gh>}
      HG(T.ka_k(T.ask(k, T.QClose{x})), T.grm(g1, x), T.Gh{fd, q} <> R, w0, KCL(k, x, g1, w0, h), GRM2(fd, q, x, p, R, NE2(fd, q, x, p, R, T.k_ps(k), X.XKG(k, g1, w0, h))))

# Reaching a directory
# --------------------

def CHR_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, T.gopen(True{}, r, Some{dp(d, p)}, c, P.gpush(d, p, R)), w0) : X.Jx}) -> {X.jx(S1.tch_k(T.tch_re_r(r, k, d)), w0) == hj(S1.tch_k(T.tch_re_r(r, k, d)), tg(T.tch_re_r(r, k, d), c <> dp(d, p), R), w0) : X.Jx}:
  match r:
    case M.ROk{+fd}:
      KCLOSE2(k, d, p, fd, c <> dp(d, p), R, w0, h)
    case M.RErr{e}:
      KCLOSE(k, d, p, R, w0, h)

def CHR(x: T.Kan, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), T.gopen(True{}, T.a_rs(S1.ka_a(x)), Some{dp(d, p)}, c, P.gpush(d, p, R)), w0) : X.Jx}) -> {X.jx(S1.tch_k(T.tch_re(x, d)), w0) == hj(S1.tch_k(T.tch_re(x, d)), tg(T.tch_re(x, d), c <> dp(d, p), R), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      CHR_R(T.a_rs(a), k, d, c, p, R, w0, h)

def CHM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, R), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tch_mk_r(r, k, d, c)), w0) == hj(S1.tch_k(T.tch_mk_r(r, k, d, c)), tg(T.tch_mk_r(r, k, d, c), c <> dp(d, p), R), w0) : X.Jx}:
  match r:
    case M.ROk{v}:
      CHR(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, c, p, R, w0, KODIR(k, d, c, dp(d, p), P.gpush(d, p, R), w0, h, GPATH(d, p, R), hc))
    case M.RErr{e}:
      KCLOSE(k, d, p, R, w0, h)

def CHM(x: T.Kan, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), P.gpush(d, p, R), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tch_mk(x, d, c)), w0) == hj(S1.tch_k(T.tch_mk(x, d, c)), tg(T.tch_mk(x, d, c), c <> dp(d, p), R), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      CHM_R(T.a_rs(a), k, d, c, p, R, w0, h, hc)

def CHO_E(e: M.Er, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, R), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tch_open_r(M.RErr{e}, k, mk, d, c)), w0) == hj(S1.tch_k(T.tch_open_r(M.RErr{e}, k, mk, d, c)), tg(T.tch_open_r(M.RErr{e}, k, mk, d, c), c <> dp(d, p), R), w0) : X.Jx}:
  match e, mk:
    case M.ENoEnt{}, True{}:
      CHM(T.ask(k, T.QMkdir{d, c, 511}), d, c, p, R, w0, KMKDIR(k, d, c, 511, dp(d, p), P.gpush(d, p, R), w0, h, GPATH(d, p, R), hc), hc)
    case M.ENoEnt{}, False{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EExist{}, True{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EExist{}, False{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.ENotDir{}, True{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.ENotDir{}, False{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.ENotEmpty{}, True{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.ENotEmpty{}, False{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EIsDir{}, True{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EIsDir{}, False{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EOther{}, True{}:
      KCLOSE(k, d, p, R, w0, h)
    case M.EOther{}, False{}:
      KCLOSE(k, d, p, R, w0, h)

def CHO_R(r: M.Rs, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, T.gopen(True{}, r, Some{dp(d, p)}, c, P.gpush(d, p, R)), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tch_open_r(r, k, mk, d, c)), w0) == hj(S1.tch_k(T.tch_open_r(r, k, mk, d, c)), tg(T.tch_open_r(r, k, mk, d, c), c <> dp(d, p), R), w0) : X.Jx}:
  match r, mk:
    case M.ROk{+fd}, True{}:
      KCLOSE2(k, d, p, fd, c <> dp(d, p), R, w0, h)
    case M.ROk{+fd}, False{}:
      KCLOSE2(k, d, p, fd, c <> dp(d, p), R, w0, h)
    case M.RErr{+e}, +m:
      CHO_E(e, m, k, d, c, p, R, w0, h, hc)

def CHO(x: T.Kan, +mk: Bool, +d: M.Dir, +c: String, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), T.gopen(True{}, T.a_rs(S1.ka_a(x)), Some{dp(d, p)}, c, P.gpush(d, p, R)), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tch_open(x, mk, d, c)), w0) == hj(S1.tch_k(T.tch_open(x, mk, d, c)), tg(T.tch_open(x, mk, d, c), c <> dp(d, p), R), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      CHO_R(T.a_rs(a), mk, k, d, c, p, R, w0, h, hc)

# a chain of safe components: the directory it reaches holds a ghost with
# the chain's path, on top of R
def CH(cs: List<&2, String>, t: T.Tch, +mk: Bool, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(S1.tch_k(t), w0) == hj(S1.tch_k(t), tg(t, p, R), w0) : X.Jx}, +hs: {M.all_safe(cs) == True{} : Bool}) -> {X.jx(S1.tch_k(T.tchain(cs, t, mk)), w0) == hj(S1.tch_k(T.tchain(cs, t, mk)), tg(T.tchain(cs, t, mk), gch(cs, t, mk, p), R), w0) : X.Jx}:
  match cs, t:
    case Nil{}, T.TOk{k, d}:
      h
    case Nil{}, T.TBad{k}:
      h
    case Con{+c, +rest}, T.TOk{+k, +d}:
      +hc = F1.andl(M.safe_c(c), M.all_safe(rest), hs)
      +x = T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})
      CH(rest, T.tch_open(x, mk, d, c), mk, c <> dp(d, p), R, w0,
        CHO(x, mk, d, c, p, R, w0, KODIR(k, d, c, dp(d, p), P.gpush(d, p, R), w0, h, GPATH(d, p, R), hc), hc),
        F1.andr(M.safe_c(c), M.all_safe(rest), hs))
    case Con{c, rest}, T.TBad{k}:
      h

# Metadata, unlinking, files
# --------------------------

def FM3(x: T.Kan, +root: Bool, +uid: U32, +fd: Nat, +m: Fs.Meta, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}) -> {X.jx(T.tfm3(x, root, uid, fd, m), w0) == hj(T.tfm3(x, root, uid, fd, m), T.grm(gs, fd), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      +g = M.own_id(T.a_id(a), M.m_gid(m))
      +q = {T.QFMeta{fd, root, uid, g, M.m_mode(m), M.m_mtime(m), M.m_ns(m)} : T.Rq}
      KCL(T.ka_k(T.ask(k, q)), fd, gs, w0, KFMETA(k, fd, root, uid, g, M.m_mode(m), M.m_mtime(m), M.m_ns(m), gs, w0, h))

def FM2(x: T.Kan, +root: Bool, +fd: Nat, +m: Fs.Meta, +gn: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}) -> {X.jx(T.tfm2(x, root, fd, m, gn), w0) == hj(T.tfm2(x, root, fd, m, gn), T.grm(gs, fd), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      FM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), fd, m, gs, w0, KGID(k, gn, gs, w0, h))

def FM1(x: T.Kan, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}) -> {X.jx(T.tfm1(x, fd, m, un, gn), w0) == hj(T.tfm1(x, fd, m, un, gn), T.grm(gs, fd), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      FM2(T.ask(k, T.QUid{un}), T.a_root(a), fd, m, gn, gs, w0, KUID(k, un, gs, w0, h))

# fchown/fchmod/futimens then close: the descriptor's ghost (if any) dropped
def FMX(+k: T.Kst, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}) -> {X.jx(T.tfmeta_x(k, fd, m, un, gn), w0) == hj(T.tfmeta_x(k, fd, m, un, gn), T.grm(gs, fd), w0) : X.Jx}:
  FM1(T.ask(k, T.QWho{}), fd, m, un, gn, gs, w0, KWHO(k, gs, w0, h))

def LM3(x: T.Kan, +root: Bool, +uid: U32, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlm3(x, root, uid, d, c, chmod, m), w0) == hj(T.tlm3(x, root, uid, d, c, chmod, m), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      KLMETA(k, d, c, root, uid, M.own_id(T.a_id(a), M.m_gid(m)), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m), p, gs, w0, h, hp, hc)

def LM2(x: T.Kan, +root: Bool, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +gn: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlm2(x, root, d, c, chmod, m, gn), w0) == hj(T.tlm2(x, root, d, c, chmod, m, gn), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      LM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), d, c, chmod, m, p, gs, w0, KGID(k, gn, gs, w0, h), hp, hc)

def LM1(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlm1(x, d, c, chmod, m, un, gn), w0) == hj(T.tlm1(x, d, c, chmod, m, un, gn), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      LM2(T.ask(k, T.QUid{un}), T.a_root(a), d, c, chmod, m, gn, p, gs, w0, KUID(k, un, gs, w0, h), hp, hc)

def LMR(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlmeta_r(r, k, d, c, chmod, m, un, gn), w0) == hj(T.tlmeta_r(r, k, d, c, chmod, m, un, gn), gs, w0) : X.Jx}:
  match r:
    case M.ROk{v}:
      LM1(T.ask(k, T.QWho{}), d, c, chmod, m, un, gn, p, gs, w0, KWHO(k, gs, w0, h), hp, hc)
    case M.RErr{e}:
      h

def LMX(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlmeta_x(x, d, c, chmod, m, un, gn), w0) == hj(T.tlmeta_x(x, d, c, chmod, m, un, gn), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      LMR(T.a_rs(a), k, d, c, chmod, m, un, gn, p, gs, w0, h, hp, hc)

def TRM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.trm_r(r, k, d, c), w0) == hj(T.trm_r(r, k, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  match r:
    case M.ROk{v}:
      h
    case M.RErr{M.ENoEnt{}}:
      h
    case M.RErr{M.EExist{}}:
      h
    case M.RErr{M.ENotDir{}}:
      h
    case M.RErr{M.ENotEmpty{}}:
      h
    case M.RErr{M.EIsDir{}}:
      KUNL(k, d, c, True{}, p, w0, h, hc)
    case M.RErr{M.EOther{}}:
      h

def TRM(x: T.Kan, +d: M.Dir, +c: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.trm_first(x, d, c), w0) == hj(T.trm_first(x, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TRM_R(T.a_rs(a), k, d, c, p, w0, h, hc)

# an existing name removed first: the held directory is the only ghost
def UNF(+k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tunlink_first(k, d, c), w0) == hj(T.tunlink_first(k, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  TRM(T.ask(k, T.QUnlink{d, c, False{}}), d, c, p, w0, KUNL(k, d, c, False{}, p, w0, h, hc), hc)

def TREG_R(r: M.Rs, +k: T.Kst, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hn: {X.gnr(gs, r) == True{} : Bool}) -> {X.jx(T.treg_r(r, k, data, m, un, gn), w0) == hj(T.treg_r(r, k, data, m, un, gn), gs, w0) : X.Jx}:
  match r:
    case M.ROk{+fd}:
      +k2 = T.ka_k(T.ask(k, T.QWrite{fd, data}))
      HG(T.tfmeta_x(k2, fd, m, un, gn), T.grm(gs, fd), gs, w0, FMX(k2, fd, m, un, gn, gs, w0, KWR(k, fd, data, gs, w0, h, hn)), GRM_NOT(gs, fd, hn))
    case M.RErr{e}:
      h

def TREG(x: T.Kan, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hn: {X.gnr(gs, T.a_rs(S1.ka_a(x))) == True{} : Bool}) -> {X.jx(T.treg(x, data, m, un, gn), w0) == hj(T.treg(x, data, m, un, gn), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TREG_R(T.a_rs(a), k, data, m, un, gn, gs, w0, h, hn)

def TDEV_R(root: Bool, +k: T.Kst, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tdev_r(root, k, d, c, nk, m, maj, min, un, gn), w0) == hj(T.tdev_r(root, k, d, c, nk, m, maj, min, un, gn), P.gpush(d, p, []), w0) : X.Jx}:
  match root:
    case True{}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      LMX(T.ask(u, T.QMknod{d, c, nk, 384, maj, min}), d, c, True{}, m, un, gn, dp(d, p), g0, w0,
        KMKNOD(u, d, c, nk, 384, maj, min, dp(d, p), g0, w0, UNF(k, d, c, p, w0, h, hc), GPATH(d, p, []), hc), GPATH(d, p, []), hc)
    case False{}:
      h

def TDEV(x: T.Kan, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tdev(x, d, c, nk, m, maj, min, un, gn), w0) == hj(T.tdev(x, d, c, nk, m, maj, min, un, gn), P.gpush(d, p, []), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TDEV_R(T.a_root(a), k, d, c, nk, m, maj, min, un, gn, p, w0, h, hc)

# the link: the target's directory held on top of the link's
def TLINK_CH(t: T.Tch, +tc: String, +d: M.Dir, +c: String, +p: List<&2, String>, +p2: List<&2, String>, +w0: Fs.World, +h: {X.jx(S1.tch_k(t), w0) == hj(S1.tch_k(t), tg(t, p2, P.gpush(d, p, [])), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tlink_ch(t, tc, d, c), w0) == hj(T.tlink_ch(t, tc, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  match t:
    case T.TOk{+k, +td}:
      +g0 = P.gpush(d, p, [])
      +g1 = P.gpush(td, p2, g0)
      +hp = GPATH2(d, td, p, p2, [], T.k_ps(k), X.XKG(k, g1, w0, h))
      KCLOSE(T.ka_k(T.ask(k, T.QLink{td, tc, d, c})), td, p2, g0, w0, KLINK(k, td, tc, d, c, dp(d, p), g1, w0, h, hp, hc))
    case T.TBad{+k}:
      h

def TLINK_S(same: Bool, +tcs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +ht: {M.cs_ok(tcs) == True{} : Bool}) -> {X.jx(T.tlink_s(same, tcs, k, d, c), w0) == hj(T.tlink_s(same, tcs, k, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  match same:
    case True{}:
      h
    case False{}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      +t0 = {T.TOk{u, M.DCwd{}} : T.Tch}
      TLINK_CH(T.tchain(M.sinit(tcs), t0, False{}), M.slast(tcs), d, c, p, gch(M.sinit(tcs), t0, False{}, []), w0,
        CH(M.sinit(tcs), t0, False{}, [], g0, w0, UNF(k, d, c, p, w0, h, hc), S1.SINIT(tcs, S1.SAFE(tcs, ht))), hc)

def TLINK_T(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +ht: {S1.mok(t) == True{} : Bool}) -> {X.jx(T.tlink_t(t, cs, k, d, c), w0) == hj(T.tlink_t(t, cs, k, d, c), P.gpush(d, p, []), w0) : X.Jx}:
  match t:
    case None{}:
      h
    case Some{+tcs}:
      TLINK_S(M.seq(tcs, cs), tcs, k, d, c, p, w0, h, hc, ht)

# a non-directory: every change inside, the held directory still the ghost
def TFILE(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +un: String, +gn: String, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tfile(e, cs, k, d, c, un, gn), w0) == hj(T.tfile(e, cs, k, d, c, un, gn), P.gpush(d, p, []), w0) : X.Jx}:
  match e:
    case Fs.EReg{+m, +data}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      +hu = UNF(k, d, c, p, w0, h, hc)
      TREG(T.ask(u, T.QOpen{d, c, M.fl_new(), 384}), data, m, un, gn, g0, w0, KONEW(u, d, c, dp(d, p), g0, w0, hu, GPATH(d, p, []), hc), KONEWN(u, d, c, g0, w0, hu))
    case Fs.ESym{+m, +t}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      +hu = UNF(k, d, c, p, w0, h, hc)
      LMX(T.ask(u, T.QSymlink{t, d, c}), d, c, False{}, m, un, gn, dp(d, p), g0, w0, KSYM(u, t, d, c, dp(d, p), g0, w0, hu, GPATH(d, p, []), hc), GPATH(d, p, []), hc)
    case Fs.EFifo{+m}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      +hu = UNF(k, d, c, p, w0, h, hc)
      LMX(T.ask(u, T.QMknod{d, c, M.NkFifo{}, 384, 0, 0}), d, c, True{}, m, un, gn, dp(d, p), g0, w0, KMKNOD(u, d, c, M.NkFifo{}, 384, 0, 0, dp(d, p), g0, w0, hu, GPATH(d, p, []), hc), GPATH(d, p, []), hc)
    case Fs.EDev{+m, +b, +x, +y}:
      TDEV(T.ask(k, T.QWho{}), d, c, M.blk_nk(b), m, x, y, un, gn, p, w0, KWHO(k, P.gpush(d, p, []), w0, h), hc)
    case Fs.ELink{+to}:
      TLINK_T(M.clean(to), cs, k, d, c, p, w0, h, hc, S1.TCL(to))
    case Fs.EDir{m}:
      h

# Directories, entries
# --------------------

def JB1(J: X.Jx, +b: Bool, +gs: List<&2, T.Gh>, +Pz: M.Ps, +h: {jxb(J, b) == X.Jx{gs, True{}, Pz} : X.Jx}) -> {J == X.Jx{gs, True{}, Pz} : X.Jx}:
  match J:
    case X.Jx{+g, +o, +s}:
      +J0 = {X.Jx{g, Bool.and(o, b), s} : X.Jx}
      +eg = Equal.cong(X.Jx, List<&2, T.Gh>, j => X.jx_gs(j), J0, X.Jx{gs, True{}, Pz}, h)
      +es = Equal.cong(X.Jx, M.Ps, j => X.jx_ps(j), J0, X.Jx{gs, True{}, Pz}, h)
      +ho = F1.andl(o, b, Equal.cong(X.Jx, Bool, j => X.jx_ok(j), J0, X.Jx{gs, True{}, Pz}, h))
      %eg : {X.Jx{g, o, s} == X.Jx{_, True{}, Pz} : X.Jx}
      %es : {X.Jx{g, o, s} == X.Jx{g, True{}, _} : X.Jx}
      %ho : {X.Jx{g, o, s} == X.Jx{g, _, s} : X.Jx}
      {==}

def JB2(J: X.Jx, +b: Bool, +gs: List<&2, T.Gh>, +Pz: M.Ps, +h: {jxb(J, b) == X.Jx{gs, True{}, Pz} : X.Jx}) -> {b == True{} : Bool}:
  match J:
    case X.Jx{+g, +o, +s}:
      F1.andr(o, b, Equal.cong(X.Jx, Bool, j => X.jx_ok(j), X.Jx{g, Bool.and(o, b), s}, X.Jx{gs, True{}, Pz}, h))

def PP(+k: T.Kst, +dfs: List<&2, M.Df>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.Tx{k, dfs}, w0) == hj(k, gs, w0) : X.Jx}:
  %Equal.sym(X.Jx, X.jx(k, w0), hj(k, gs, w0), h) : {jxb(_, S1.dfs_ok(dfs)) == hj(k, gs, w0) : X.Jx}
  %Equal.sym(Bool, S1.dfs_ok(dfs), True{}, hd) : {jxb(hj(k, gs, w0), _) == hj(k, gs, w0) : X.Jx}
  {==}

def PPC(+k: T.Kst, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.Tx{k, M.Df{cs, m, un, gn} <> dfs}, w0) == hj(k, gs, w0) : X.Jx}:
  PP(k, M.Df{cs, m, un, gn} <> dfs, gs, w0, h, S1.AND(M.cs_ok(cs), S1.dfs_ok(dfs), hcs, hd))

def TDM2_R(r: M.Rs, +k: T.Kst, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, gs, w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_mk2_r(r, k, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_mk2_r(r, k, M.Df{cs, m, un, gn}, dfs)), gs, w0) : X.Jx}:
  match r:
    case M.ROk{v}:
      PPC(k, cs, m, un, gn, dfs, gs, w0, h, hcs, hd)
    case M.RErr{e}:
      PP(k, dfs, gs, w0, h, hd)

def TDM2(x: T.Kan, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), gs, w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_mk2(x, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_mk2(x, M.Df{cs, m, un, gn}, dfs)), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TDM2_R(T.a_rs(a), k, cs, m, un, gn, dfs, gs, w0, h, hcs, hd)

def TDEX_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, T.gopen(True{}, r, Some{dp(d, p)}, c, P.gpush(d, p, [])), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_ex_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_ex_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  match r:
    case M.ROk{+fd}:
      +g0 = P.gpush(d, p, [])
      +g1 = {T.Gh{fd, c <> dp(d, p)} <> g0 : List<&2, T.Gh>}
      +k2 = T.ka_k(T.ask(k, T.QClose{fd}))
      PPC(k2, cs, m, un, gn, dfs, g0, w0, HG(k2, T.grm(g1, fd), g0, w0, KCL(k, fd, g1, w0, h), GRM1(fd, c <> dp(d, p), g0)), hcs, hd)
    case M.RErr{e}:
      +g0 = P.gpush(d, p, [])
      +u = T.tunlink_first(k, d, c)
      TDM2(T.ask(u, T.QMkdir{d, c, 448}), cs, m, un, gn, dfs, g0, w0, KMKDIR(u, d, c, 448, dp(d, p), g0, w0, UNF(k, d, c, p, w0, h, hc), GPATH(d, p, []), hc), hcs, hd)

def TDEX(x: T.Kan, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), T.gopen(True{}, T.a_rs(S1.ka_a(x)), Some{dp(d, p)}, c, P.gpush(d, p, [])), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_ex(x, d, c, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_ex(x, d, c, M.Df{cs, m, un, gn}, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TDEX_R(T.a_rs(a), k, d, c, cs, m, un, gn, dfs, p, w0, h, hc, hcs, hd)

def TDMK_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_mk_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_mk_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  match r:
    case M.ROk{v}:
      PPC(k, cs, m, un, gn, dfs, P.gpush(d, p, []), w0, h, hcs, hd)
    case M.RErr{M.EExist{}}:
      TDEX(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, c, cs, m, un, gn, dfs, p, w0, KODIR(k, d, c, dp(d, p), P.gpush(d, p, []), w0, h, GPATH(d, p, []), hc), hc, hcs, hd)
    case M.RErr{M.ENoEnt{}}:
      PP(k, dfs, P.gpush(d, p, []), w0, h, hd)
    case M.RErr{M.ENotDir{}}:
      PP(k, dfs, P.gpush(d, p, []), w0, h, hd)
    case M.RErr{M.ENotEmpty{}}:
      PP(k, dfs, P.gpush(d, p, []), w0, h, hd)
    case M.RErr{M.EIsDir{}}:
      PP(k, dfs, P.gpush(d, p, []), w0, h, hd)
    case M.RErr{M.EOther{}}:
      PP(k, dfs, P.gpush(d, p, []), w0, h, hd)

def TDMK(x: T.Kan, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), P.gpush(d, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tdir_mk(x, d, c, M.Df{cs, m, un, gn}, dfs), w0) == hj(tx_k(T.tdir_mk(x, d, c, M.Df{cs, m, un, gn}, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TDMK_R(T.a_rs(a), k, d, c, cs, m, un, gn, dfs, p, w0, h, hc, hcs, hd)

def TLAST.go(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +p: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}, +hc: {M.safe_c(M.slast(cs)) == True{} : Bool}) -> {txj(T.tlast(e, cs, k, d, un, gn, dfs), w0) == hj(tx_k(T.tlast(e, cs, k, d, un, gn, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  match e:
    case Fs.EDir{+m}:
      +c = M.slast(cs)
      TDMK(T.ask(k, T.QMkdir{d, c, 448}), d, c, cs, m, un, gn, dfs, p, w0, KMKDIR(k, d, c, 448, dp(d, p), P.gpush(d, p, []), w0, h, GPATH(d, p, []), hc), hc, hcs, hd)
    case Fs.EReg{+m, +data}:
      PP(T.tfile(Fs.EReg{m, data}, cs, k, d, M.slast(cs), un, gn), dfs, P.gpush(d, p, []), w0, TFILE(Fs.EReg{m, data}, cs, k, d, M.slast(cs), p, un, gn, w0, h, hc), hd)
    case Fs.ESym{+m, +t}:
      PP(T.tfile(Fs.ESym{m, t}, cs, k, d, M.slast(cs), un, gn), dfs, P.gpush(d, p, []), w0, TFILE(Fs.ESym{m, t}, cs, k, d, M.slast(cs), p, un, gn, w0, h, hc), hd)
    case Fs.EFifo{+m}:
      PP(T.tfile(Fs.EFifo{m}, cs, k, d, M.slast(cs), un, gn), dfs, P.gpush(d, p, []), w0, TFILE(Fs.EFifo{m}, cs, k, d, M.slast(cs), p, un, gn, w0, h, hc), hd)
    case Fs.EDev{+m, +b, +x, +y}:
      PP(T.tfile(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), un, gn), dfs, P.gpush(d, p, []), w0, TFILE(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), p, un, gn, w0, h, hc), hd)
    case Fs.ELink{+to}:
      PP(T.tfile(Fs.ELink{to}, cs, k, d, M.slast(cs), un, gn), dfs, P.gpush(d, p, []), w0, TFILE(Fs.ELink{to}, cs, k, d, M.slast(cs), p, un, gn, w0, h, hc), hd)

def TLAST(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +p: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, P.gpush(d, p, []), w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tlast(e, cs, k, d, un, gn, dfs), w0) == hj(tx_k(T.tlast(e, cs, k, d, un, gn, dfs)), P.gpush(d, p, []), w0) : X.Jx}:
  TLAST.go(e, cs, k, d, p, un, gn, dfs, w0, h, hcs, hd, S1.SLAST(cs, hcs))

def TXCLOSE(x: T.Tx, +d: M.Dir, +p: List<&2, String>, +R: List<&2, T.Gh>, +w0: Fs.World, +h: {txj(x, w0) == hj(tx_k(x), P.gpush(d, p, R), w0) : X.Jx}) -> {txj(T.tx_close(x, d), w0) == hj(tx_k(T.tx_close(x, d)), R, w0) : X.Jx}:
  match x:
    case T.Tx{+k, +dfs}:
      +Pz = X.xps(X.kx(k, w0))
      +g = P.gpush(d, p, R)
      PP(T.kclose_dir(k, d), dfs, R, w0, KCLOSE(k, d, p, R, w0, JB1(X.jx(k, w0), S1.dfs_ok(dfs), g, Pz, h)), JB2(X.jx(k, w0), S1.dfs_ok(dfs), g, Pz, h))

def TXCH(t: T.Tch, +e: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(S1.tch_k(t), w0) == hj(S1.tch_k(t), tg(t, p, []), w0) : X.Jx}, +hcs: {M.cs_ok(cs) == True{} : Bool}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tx_ch(t, e, cs, un, gn, dfs), w0) == hj(tx_k(T.tx_ch(t, e, cs, un, gn, dfs)), [], w0) : X.Jx}:
  match t:
    case T.TOk{+k, +d}:
      TXCLOSE(T.tlast(e, cs, k, d, un, gn, dfs), d, p, [], w0, TLAST(e, cs, k, d, p, un, gn, dfs, w0, h, hcs, hd))
    case T.TBad{+k}:
      PP(k, dfs, [], w0, h, hd)

def TXCL(m: Maybe<&2, List<&2, String>>, +e: Fs.EKind, +un: String, +gn: String, +k: T.Kst, +dfs: List<&2, M.Df>, +w0: Fs.World, +hm: {S1.mok(m) == True{} : Bool}, +h: {X.jx(k, w0) == hj(k, [], w0) : X.Jx}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {txj(T.tx_clean(m, e, un, gn, k, dfs), w0) == hj(tx_k(T.tx_clean(m, e, un, gn, k, dfs)), [], w0) : X.Jx}:
  match m:
    case None{}:
      PP(k, dfs, [], w0, h, hd)
    case Some{+cs}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      TXCH(T.tchain(M.sinit(cs), t0, True{}), e, cs, un, gn, dfs, gch(M.sinit(cs), t0, True{}, []), w0, CH(M.sinit(cs), t0, True{}, [], [], w0, h, S1.SINIT(cs, S1.SAFE(cs, hm))), hm, hd)

# an entry leaves no ghost
def TXENT(x: Fs.Xe, st: T.Tx, +w0: Fs.World, +h: {txj(st, w0) == hj(tx_k(st), [], w0) : X.Jx}) -> {txj(T.tx_ent(x, st), w0) == hj(tx_k(T.tx_ent(x, st)), [], w0) : X.Jx}:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, T.Tx{+k, +dfs}:
      +Pz = X.xps(X.kx(k, w0))
      TXCL(M.clean(p), e, un, gn, k, dfs, w0, S1.TCL(p), JB1(X.jx(k, w0), S1.dfs_ok(dfs), [], Pz, h), JB2(X.jx(k, w0), S1.dfs_ok(dfs), [], Pz, h))

def TXALL(xs: List<&2, Fs.Xe>, +st: T.Tx, +w0: Fs.World, +h: {txj(st, w0) == hj(tx_k(st), [], w0) : X.Jx}) -> {txj(T.tx_all(xs, st), w0) == hj(tx_k(T.tx_all(xs, st)), [], w0) : X.Jx}:
  match xs:
    case Nil{}:
      h
    case Con{+x, t}:
      TXALL(t, T.tx_ent(x, st), w0, TXENT(x, st, w0, h))

# The deferred directories, the run
# ---------------------------------

def TFIN_R(r: M.Rs, +k: T.Kst, +m: Fs.Meta, +un: String, +gn: String, +c: String, +pp: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, T.gopen(True{}, r, Some{pp}, c, gs), w0) : X.Jx}) -> {X.jx(T.tfin_r(r, k, m, un, gn), w0) == hj(T.tfin_r(r, k, m, un, gn), gs, w0) : X.Jx}:
  match r:
    case M.ROk{+fd}:
      +g1 = {T.Gh{fd, c <> pp} <> gs : List<&2, T.Gh>}
      HG(T.tfmeta_x(k, fd, m, un, gn), T.grm(g1, fd), gs, w0, FMX(k, fd, m, un, gn, g1, w0, h), GRM1(fd, c <> pp, gs))
    case M.RErr{e}:
      h

def TFIN_OPEN(x: T.Kan, +m: Fs.Meta, +un: String, +gn: String, +c: String, +pp: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {X.jx(T.ka_k(x), w0) == hj(T.ka_k(x), T.gopen(True{}, T.a_rs(S1.ka_a(x)), Some{pp}, c, gs), w0) : X.Jx}) -> {X.jx(T.tfin_open(x, m, un, gn), w0) == hj(T.tfin_open(x, m, un, gn), gs, w0) : X.Jx}:
  match x:
    case T.Kan{+k, +a}:
      TFIN_R(T.a_rs(a), k, m, un, gn, c, pp, gs, w0, h)

def TFIN_CH(t: T.Tch, +c: String, +m: Fs.Meta, +un: String, +gn: String, +p: List<&2, String>, +w0: Fs.World, +h: {X.jx(S1.tch_k(t), w0) == hj(S1.tch_k(t), tg(t, p, []), w0) : X.Jx}, +hc: {M.safe_c(c) == True{} : Bool}) -> {X.jx(T.tfin_ch(t, c, m, un, gn), w0) == hj(T.tfin_ch(t, c, m, un, gn), [], w0) : X.Jx}:
  match t:
    case T.TOk{+k, +d}:
      +g0 = P.gpush(d, p, [])
      +x = T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})
      KCLOSE(T.tfin_open(x, m, un, gn), d, p, [], w0, TFIN_OPEN(x, m, un, gn, c, dp(d, p), g0, w0, KODIR(k, d, c, dp(d, p), g0, w0, h, GPATH(d, p, []), hc)))
    case T.TBad{k}:
      h

def TXFIN(dfs: List<&2, M.Df>, +k: T.Kst, +w0: Fs.World, +h: {X.jx(k, w0) == hj(k, [], w0) : X.Jx}, +hd: {S1.dfs_ok(dfs) == True{} : Bool}) -> {X.jx(T.tx_fin(dfs, k), w0) == hj(T.tx_fin(dfs, k), [], w0) : X.Jx}:
  match dfs:
    case Nil{}:
      h
    case Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +hcs = F1.andl(M.cs_ok(cs), S1.dfs_ok(t), hd)
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      +ch = T.tchain(M.sinit(cs), t0, False{})
      TXFIN(t, T.tfin_ch(ch, M.slast(cs), m, un, gn), w0,
        TFIN_CH(ch, M.slast(cs), m, un, gn, gch(M.sinit(cs), t0, False{}, []), w0, CH(M.sinit(cs), t0, False{}, [], [], w0, h, S1.SINIT(cs, S1.SAFE(cs, hcs))), S1.SLAST(cs, hcs)),
        F1.andr(M.cs_ok(cs), S1.dfs_ok(t), hd))

def TXSFIN(x: T.Tx, +w0: Fs.World, +h: {txj(x, w0) == hj(tx_k(x), [], w0) : X.Jx}) -> {X.jx(T.txs_fin(x), w0) == hj(T.txs_fin(x), [], w0) : X.Jx}:
  match x:
    case T.Tx{+k, +dfs}:
      +Pz = X.xps(X.kx(k, w0))
      TXFIN(dfs, k, w0, JB1(X.jx(k, w0), S1.dfs_ok(dfs), [], Pz, h), JB2(X.jx(k, w0), S1.dfs_ok(dfs), [], Pz, h))

# answered by the model from world w: the invariant at the run's end
def RUN(+xs: List<&2, Fs.Xe>, +w: Fs.World) -> {X.jx(T.fs_run(xs, T.OM{M.Ps{w, []}}), w) == hj(T.fs_run(xs, T.OM{M.Ps{w, []}}), [], w) : X.Jx}:
  +st = {T.Tx{T.Kst{T.OM{M.Ps{w, []}}, []}, []} : T.Tx}
  TXSFIN(T.tx_all(xs, st), w, TXALL(xs, st, w, {==}))

def XMS(x: T.Xr) -> {X.xms(x) == T.xr_ms(x) : List<&2, Fs.Mut>}:
  match x:
    case T.Xr{ps, gs, ms}:
      {==}

# tar_inside's core: answered by the model from any world, every change
# the extraction makes is inside, none through a symlink
def INSIDE(+xs: List<&2, Fs.Xe>, +w: Fs.World) -> {T.all_inside(T.extract_muts(T.fs_apply_trw(xs, w), w)) == True{} : Bool}:
  +k = T.fs_run(xs, T.OM{M.Ps{w, []}})
  +x = X.kx(k, w)
  %XMS(x) : {T.all_inside(_) == True{} : Bool}
  X.XKM(k, [], w, RUN(xs, w))
