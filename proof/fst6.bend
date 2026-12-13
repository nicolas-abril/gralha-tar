# all_inside, the replay's invariant. jx(k, w0) views a machine state k
# (oracle OM{ps}, trace tr) as Jx{ghosts, ok, ps} of the replay xrun(tr,
# w0); the invariant is jx(k, w0) == Jx{G, True, xps(replay)}: the ghost
# handles are G, the log is all inside and every ghost walks to its
# directory (ok), and the oracle's state is the replay's. One step lemma
# per request shape the machine makes (S_*), and the bridge from the
# machine's ask to the replay's step (JK, JKO for an O_DIRECTORY open, JKN
# for the descriptor an O_CREAT|O_EXCL open gives).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ./fst1.bend as S1
import ./fst4.bend as G
import ./fst5.bend as P
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

type Jx is Data:
  Jx{gs: List<&2, T.Gh>, ok: Bool, ps: M.Ps}

def jx_gs(j: Jx) -> List<&2, T.Gh>:
  match j:
    case Jx{gs, ok, ps}:
      gs

def jx_ok(j: Jx) -> Bool:
  match j:
    case Jx{gs, ok, ps}:
      ok

def jx_ps(j: Jx) -> M.Ps:
  match j:
    case Jx{gs, ok, ps}:
      ps

def xps(x: T.Xr) -> M.Ps:
  match x:
    case T.Xr{ps, gs, ms}:
      ps

def xgs(x: T.Xr) -> List<&2, T.Gh>:
  match x:
    case T.Xr{ps, gs, ms}:
      gs

def xms(x: T.Xr) -> List<&2, Fs.Mut>:
  match x:
    case T.Xr{ps, gs, ms}:
      ms

def xok(x: T.Xr) -> Bool:
  match x:
    case T.Xr{+ps, +gs, ms}:
      Bool.and(T.all_inside(ms), T.gw(gs, ps))

# the replay x seen with the oracle's state P
def jx2(+P: M.Ps, x: T.Xr) -> Jx:
  match x:
    case T.Xr{+ps, +gs, ms}:
      Jx{gs, Bool.and(T.all_inside(ms), T.gw(gs, ps)), P}

def jx(k: T.Kst, +w0: Fs.World) -> Jx:
  match k:
    case T.Kst{T.OM{ps}, tr}:
      jx2(ps, T.xrun(tr, w0))
    case T.Kst{T.OA{as}, tr}:
      Jx{[], False{}, M.Ps{w0, []}}

def kx(k: T.Kst, +w0: Fs.World) -> T.Xr:
  T.xrun(T.k_tr(k), w0)

# an answer's descriptor is no ghost's
def gnr(+gs: List<&2, T.Gh>, r: M.Rs) -> Bool:
  match r:
    case M.ROk{fd}:
      T.gnot(gs, fd)
    case M.RErr{e}:
      True{}

def mget(m: Maybe<&2, List<&2, String>>) -> List<&2, String>:
  match m:
    case None{}:
      []
    case Some{x}:
      x

def mis(m: Maybe<&2, List<&2, String>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      True{}

# Ghost paths
# -----------

def GF.c(b: Bool, +f: Nat, +q: List<&2, String>, +t: List<&2, T.Gh>, +x: Nat, +p: List<&2, String>, +ps: M.Ps, +hb: {Nat.is_eq(f, x) == b : Bool}, +h: {T.gw(T.Gh{f, q} <> t, ps) == True{} : Bool}, +hp: {Bool.pick(Maybe<&2, List<&2, String>>, b, Some{q}, T.gfind(t, x)) == Some{p} : Maybe<&2, List<&2, String>>}, ih: @+h2: {T.gw(t, ps) == True{} : Bool} -> @+hp2: {T.gfind(t, x) == Some{p} : Maybe<&2, List<&2, String>>} -> {T.gok(p, M.ps_w(ps), M.dres(ps, M.DFd{x})) == True{} : Bool}) -> {T.gok(p, M.ps_w(ps), M.dres(ps, M.DFd{x})) == True{} : Bool}:
  match b:
    case True{}:
      +a = T.gok(q, M.ps_w(ps), M.dres(ps, M.DFd{f}))
      +h1 = F1.andl(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h)
      +eq = Equal.cong(Maybe<&2, List<&2, String>>, List<&2, String>, m => mget(m), Some{q}, Some{p}, hp)
      +ef = Pk.eq.true(f, x, hb)
      %ef : {T.gok(p, M.ps_w(ps), M.dres(ps, M.DFd{_})) == True{} : Bool}
      %eq : {T.gok(_, M.ps_w(ps), M.dres(ps, M.DFd{f})) == True{} : Bool}
      F1.andl(a, T.gnot(t, f), h1)
    case False{}:
      +a = T.gok(q, M.ps_w(ps), M.dres(ps, M.DFd{f}))
      ih(F1.andr(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h), hp)

# a ghost handle's path walks to its descriptor's directory
def GF(gs: List<&2, T.Gh>, +x: Nat, +p: List<&2, String>, +ps: M.Ps, +h: {T.gw(gs, ps) == True{} : Bool}, +hp: {T.gfind(gs, x) == Some{p} : Maybe<&2, List<&2, String>>}) -> {T.gok(p, M.ps_w(ps), M.dres(ps, M.DFd{x})) == True{} : Bool}:
  match gs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({T.gok(p, M.ps_w(ps), M.dres(ps, M.DFd{x})) == True{} : Bool}, Equal.cong(Maybe<&2, List<&2, String>>, Bool, m => mis(m), None{}, Some{p}, hp))
    case Con{T.Gh{+f, +q}, +t}:
      GF.c(Nat.is_eq(f, x), f, q, t, x, p, ps, {==}, h, hp, a => b => GF(t, x, p, ps, a, b))

# ... and the current directory's path is []
def GOKD(d: M.Dir, +gs: List<&2, T.Gh>, +p: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}) -> {T.gok(p, w, M.dres(M.Ps{w, fds}, d)) == True{} : Bool}:
  match d:
    case M.DCwd{}:
      +eq = Equal.cong(Maybe<&2, List<&2, String>>, List<&2, String>, m => mget(m), Some{[]}, Some{p}, hp)
      %eq : {T.gok(_, w, M.DOk{Fs.cwd(w)}) == True{} : Bool}
      Pk.eq.refl(Fs.cwd(w))
    case M.DFd{+x}:
      GF(gs, x, p, M.Ps{w, fds}, h, hp)

# the directory argument of a logged call is inside
def INS(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +gs: List<&2, T.Gh>, +p: List<&2, String>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}) -> {T.ins(T.gpath(d, gs), M.Ps{w, fds}, d) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, String>>, T.gpath(d, gs), Some{p}, hp) : {T.ins(_, M.Ps{w, fds}, d) == True{} : Bool}
  GOKD(d, gs, p, w, fds, h, hp)

# Removing a ghost handle
# -----------------------

def GNR.c(b: Bool, +f: Nat, +q: List<&2, String>, +t: List<&2, T.Gh>, +x: Nat, +y: Nat, +h: {T.gnot(T.Gh{f, q} <> t, y) == True{} : Bool}, ih: @+h2: {T.gnot(t, y) == True{} : Bool} -> {T.gnot(T.grm(t, x), y) == True{} : Bool}) -> {T.gnot(Bool.pick(List<&2, T.Gh>, b, t, T.Gh{f, q} <> T.grm(t, x)), y) == True{} : Bool}:
  match b:
    case True{}:
      F1.andr(Bool.not(Nat.is_eq(f, y)), T.gnot(t, y), h)
    case False{}:
      G.AND(Bool.not(Nat.is_eq(f, y)), T.gnot(T.grm(t, x), y), F1.andl(Bool.not(Nat.is_eq(f, y)), T.gnot(t, y), h), ih(F1.andr(Bool.not(Nat.is_eq(f, y)), T.gnot(t, y), h)))

def GNOT_RM(gs: List<&2, T.Gh>, +x: Nat, +y: Nat, +h: {T.gnot(gs, y) == True{} : Bool}) -> {T.gnot(T.grm(gs, x), y) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +q}, +t}:
      GNR.c(Nat.is_eq(f, x), f, q, t, x, y, h, a => GNOT_RM(t, x, y, a))

def GRM.c(b: Bool, +f: Nat, +q: List<&2, String>, +t: List<&2, T.Gh>, +x: Nat, +ps: M.Ps, +hb: {Nat.is_eq(f, x) == b : Bool}, +h: {T.gw(T.Gh{f, q} <> t, ps) == True{} : Bool}, ih: @+h2: {T.gw(t, ps) == True{} : Bool} -> {Bool.and(T.gnot(T.grm(t, x), x), T.gw(T.grm(t, x), ps)) == True{} : Bool}) -> {Bool.and(T.gnot(Bool.pick(List<&2, T.Gh>, b, t, T.Gh{f, q} <> T.grm(t, x)), x), T.gw(Bool.pick(List<&2, T.Gh>, b, t, T.Gh{f, q} <> T.grm(t, x)), ps)) == True{} : Bool}:
  match b:
    case True{}:
      +a = T.gok(q, M.ps_w(ps), M.dres(ps, M.DFd{f}))
      +h1 = F1.andl(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h)
      +ef = Pk.eq.true(f, x, hb)
      +hn = {
        %ef : {T.gnot(t, _) == True{} : Bool}
        F1.andr(a, T.gnot(t, f), h1)
      : {T.gnot(t, x) == True{} : Bool}}
      G.AND(T.gnot(t, x), T.gw(t, ps), hn, F1.andr(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h))
    case False{}:
      +a = T.gok(q, M.ps_w(ps), M.dres(ps, M.DFd{f}))
      +h1 = F1.andl(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h)
      +r = T.grm(t, x)
      +i = ih(F1.andr(Bool.and(a, T.gnot(t, f)), T.gw(t, ps), h))
      +n1 = Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_eq(f, x), False{}, hb)
      G.AND(T.gnot(T.Gh{f, q} <> r, x), T.gw(T.Gh{f, q} <> r, ps),
        G.AND(Bool.not(Nat.is_eq(f, x)), T.gnot(r, x), n1, F1.andl(T.gnot(r, x), T.gw(r, ps), i)),
        G.AND(Bool.and(a, T.gnot(r, f)), T.gw(r, ps),
          G.AND(a, T.gnot(r, f), F1.andl(a, T.gnot(t, f), h1), GNOT_RM(t, x, f, F1.andr(a, T.gnot(t, f), h1))),
          F1.andr(T.gnot(r, x), T.gw(r, ps), i)))

# a close drops the descriptor's ghost handle: the rest still walk, and none
# is the closed descriptor's
def GRM(gs: List<&2, T.Gh>, +x: Nat, +ps: M.Ps, +h: {T.gw(gs, ps) == True{} : Bool}) -> {Bool.and(T.gnot(T.grm(gs, x), x), T.gw(T.grm(gs, x), ps)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +q}, +t}:
      GRM.c(Nat.is_eq(f, x), f, q, t, x, ps, {==}, h, a => GRM(t, x, ps, a))

# The log
# -------

def MUT(+ps: M.Ps, +gs: List<&2, T.Gh>, +d: M.Dir, +c: String, +ms: List<&2, Fs.Mut>, +hi: {T.ins(T.gpath(d, gs), ps, d) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {T.all_inside(T.xmut(ps, gs, d, c, False{}) <> ms) == True{} : Bool}:
  +I = T.ins(T.gpath(d, gs), ps, d)
  +F = Bool.not(Bool.or(Bool.not(M.safe_c(c)), False{}))
  G.AND(Bool.and(I, F), T.all_inside(ms), G.AND(I, F, hi, Equal.cong(Bool, Bool, b => Bool.not(Bool.or(Bool.not(b), False{})), M.safe_c(c), True{}, hc)), hm)

def LOG(r: M.Rs, +m: Fs.Mut, +ms: List<&2, Fs.Mut>, +h1: {T.all_inside(m <> ms) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {T.all_inside(T.xlog(r, m, ms)) == True{} : Bool}:
  match r:
    case M.ROk{v}:
      h1
    case M.RErr{e}:
      hm

def MPS(P0: M.Pr, +gs: List<&2, T.Gh>, +h: {T.gw(gs, M.pr_ps(P0)) == True{} : Bool}) -> {T.gw(gs, T.ma_ps(T.ma_pr(P0))) == True{} : Bool}:
  match P0:
    case M.Pr{ps, r}:
      h

# a logged call: its change inside, the ghosts still walking
def SLOG(+r: M.Rs, +P0: M.Pr, +ps: M.Ps, +gs: List<&2, T.Gh>, +d: M.Dir, +c: String, +ms: List<&2, Fs.Mut>, +hi: {T.ins(T.gpath(d, gs), ps, d) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hw: {T.gw(gs, M.pr_ps(P0)) == True{} : Bool}) -> {Bool.and(T.all_inside(T.xlog(r, T.xmut(ps, gs, d, c, False{}), ms)), T.gw(gs, T.ma_ps(T.ma_pr(P0)))) == True{} : Bool}:
  +m = T.xmut(ps, gs, d, c, False{})
  G.AND(T.all_inside(T.xlog(r, m, ms)), T.gw(gs, T.ma_ps(T.ma_pr(P0))), LOG(r, m, ms, MUT(ps, gs, d, c, ms, hi, hc, hm), hm), MPS(P0, gs, hw))

def JOK(Y: T.Xr, +G2: List<&2, T.Gh>, +hg: {xgs(Y) == G2 : List<&2, T.Gh>}, +h: {xok(Y) == True{} : Bool}) -> {jx2(xps(Y), Y) == Jx{G2, True{}, xps(Y)} : Jx}:
  match Y:
    case T.Xr{+ps, +gs, +ms}:
      %hg : {Jx{gs, Bool.and(T.all_inside(ms), T.gw(gs, ps)), ps} == Jx{_, True{}, ps} : Jx}
      Equal.cong(Bool, Jx, b => Jx{gs, b, ps}, Bool.and(T.all_inside(ms), T.gw(gs, ps)), True{}, h)

# Steps
# -----

def S_MKDIR(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +md: U32, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QMkdir{d, c, md})), T.xstep(T.Xr{ps, gs, ms}, T.QMkdir{d, c, md})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QMkdir{d, c, md}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.mkdirat(Q, d, c, md)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QMkdir{d, c, md}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_NEWAT(Q, M.at(Q, d, c, False{}), Fs.NDir{M.new_meta(w, md), []}, gs, hg)))

def S_SYM(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +t: String, +d: M.Dir, +c: String, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QSymlink{t, d, c})), T.xstep(T.Xr{ps, gs, ms}, T.QSymlink{t, d, c})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QSymlink{t, d, c}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.symlinkat(Q, t, d, c)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QSymlink{t, d, c}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_NEWAT(Q, M.at(Q, d, c, False{}), Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, t}, gs, hg)))

def S_MKNOD(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +k: M.Nk, +md: U32, +x: U32, +y: U32, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QMknod{d, c, k, md, x, y})), T.xstep(T.Xr{ps, gs, ms}, T.QMknod{d, c, k, md, x, y})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QMknod{d, c, k, md, x, y}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.mknodat(Q, d, c, k, md, x, y)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QMknod{d, c, k, md, x, y}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_MKNOD(Bool.and(M.nk_dev(k), Bool.not(M.is_root(w))), M.at(Q, d, c, False{}), Q, M.nk_node(k, M.new_meta(w, md), x, y), gs, hg)))

def S_LINK(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +od: M.Dir, +on: String, +d: M.Dir, +c: String, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QLink{od, on, d, c})), T.xstep(T.Xr{ps, gs, ms}, T.QLink{od, on, d, c})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QLink{od, on, d, c}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.linkat(Q, od, on, d, c)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QLink{od, on, d, c}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_LINK(M.at(Q, od, on, False{}), M.at(Q, d, c, False{}), Q, gs, hg)))

def S_LMETA(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +ch: Bool, +u: U32, +g: U32, +cm: Bool, +md: U32, +t: U64.U64, +x: U32, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QLMeta{d, c, ch, u, g, cm, md, t, x})), T.xstep(T.Xr{ps, gs, ms}, T.QLMeta{d, c, ch, u, g, cm, md, t, x})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QLMeta{d, c, ch, u, g, cm, md, t, x}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.lmetaat(Q, d, c, ch, u, g, cm, md, t, x)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QLMeta{d, c, ch, u, g, cm, md, t, x}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_LMETA(M.at(Q, d, c, False{}), Q, gs, ch, u, g, cm, md, t, x, hg)))

# an O_CREAT|O_EXCL|O_NOFOLLOW open (logged, no ghost)
def S_ONEW(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_new(), 384})), T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_new(), 384})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_new(), 384}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.openat(Q, d, c, M.fl_new(), 384)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QOpen{d, c, M.fl_new(), 384}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          P.P_ONEW(M.at(Q, d, c, M.fl_follow(M.fl_new())), Q, gs, hg)))

def ON.rv(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +hg: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {gnr(gs, T.a_rs(T.ma_a(T.ma_pr(M.op_rv(M.Ps{w, fds}, M.fl_new(), rv, 384))))) == True{} : Bool}:
  match rv:
    case M.VHit{a, b, i}:
      {==}
    case M.VMiss{D, nm}:
      P.GNOT_LEN(w, fds, gs, hg)
    case M.VErr{e}:
      {==}

# ... the descriptor it gives is no ghost's
def S_ONEW_N(ps: M.Ps, +gs: List<&2, T.Gh>, +d: M.Dir, +c: String, +hg: {T.gw(gs, ps) == True{} : Bool}) -> {gnr(gs, T.a_rs(T.ma_a(T.mans(ps, T.QOpen{d, c, M.fl_new(), 384})))) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      ON.rv(M.at(M.Ps{w, fds}, d, c, M.fl_follow(M.fl_new())), w, fds, gs, hg)

def OD.go(dr: M.Dr, +w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +gs: List<&2, T.Gh>, +hd: {M.dres(M.Ps{w, fds}, d) == dr : M.Dr}, +hk: {T.gok(p, w, dr) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hg: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {P.og(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), p, c, gs) == True{} : Bool}:
  match dr:
    case M.DOk{+D}:
      P.P_ODIR(w, fds, d, p, c, D, gs, hd, hc, G.MEQ(T.walk(p, Fs.nodes(w), Fs.cwd(w)), D, hk), hg)
    case M.DBad{e}:
      Arr.C1.Bool.clash.ft({P.og(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), p, c, gs) == True{} : Bool}, hk)

# an O_DIRECTORY|O_NOFOLLOW open (not logged): on success a ghost handle
# with path c <> p
def S_ODIR(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +p: List<&2, String>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, gs) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_dir(), 0})), T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_dir(), 0})) == Jx{T.gopen(True{}, T.a_rs(T.ma_a(T.mans(ps, T.QOpen{d, c, M.fl_dir(), 0}))), Some{p}, c, gs), True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, c, M.fl_dir(), 0}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +O = M.openat(Q, d, c, M.fl_dir(), 0)
      +r = T.a_rs(T.ma_a(T.ma_pr(O)))
      +hgs = Equal.cong(Maybe<&2, List<&2, String>>, List<&2, T.Gh>, m => T.gopen(True{}, r, m, c, gs), T.gpath(d, gs), Some{p}, hp)
      +ho = {
        %Equal.sym(Maybe<&2, List<&2, String>>, T.gpath(d, gs), Some{p}, hp) : {Bool.and(T.all_inside(ms), T.gw(T.gopen(True{}, r, _, c, gs), T.ma_ps(T.ma_pr(O)))) == True{} : Bool}
        G.AND(T.all_inside(ms), P.og(O, p, c, gs), hm, OD.go(M.dres(Q, d), w, fds, d, p, c, gs, {==}, GOKD(d, gs, p, w, fds, hg, hp), hc, hg))
      : {xok(T.xstep(T.Xr{Q, gs, ms}, T.QOpen{d, c, M.fl_dir(), 0})) == True{} : Bool}}
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QOpen{d, c, M.fl_dir(), 0}), T.gopen(True{}, r, Some{p}, c, gs), hgs, ho)

def UN.go(dr: M.Dr, +w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +rm: Bool, +hd: {M.dres(M.Ps{w, fds}, d) == dr : M.Dr}, +hk: {T.gok(p, w, dr) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hg: {T.gw(P.gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(P.gpush(d, p, []), M.pr_ps(M.unlinkat(M.Ps{w, fds}, d, c, rm))) == True{} : Bool}:
  match dr:
    case M.DOk{+D}:
      P.P_UNL(w, fds, d, p, c, rm, D, hd, hc, hg)
    case M.DBad{e}:
      Arr.C1.Bool.clash.ft({T.gw(P.gpush(d, p, []), M.pr_ps(M.unlinkat(M.Ps{w, fds}, d, c, rm))) == True{} : Bool}, hk)

# unlinkat, when the only ghost handle is the held directory's
def S_UNL(ps: M.Ps, +ms: List<&2, Fs.Mut>, +d: M.Dir, +c: String, +rm: Bool, +p: List<&2, String>, +hg: {T.gw(P.gpush(d, p, []), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hp: {T.gpath(d, P.gpush(d, p, [])) == Some{p} : Maybe<&2, List<&2, String>>}, +hc: {M.safe_c(c) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, P.gpush(d, p, []), ms}, T.QUnlink{d, c, rm})), T.xstep(T.Xr{ps, P.gpush(d, p, []), ms}, T.QUnlink{d, c, rm})) == Jx{P.gpush(d, p, []), True{}, xps(T.xstep(T.Xr{ps, P.gpush(d, p, []), ms}, T.QUnlink{d, c, rm}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +gs = P.gpush(d, p, [])
      +P0 = M.unlinkat(Q, d, c, rm)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QUnlink{d, c, rm}), gs, {==},
        SLOG(T.a_rs(T.ma_a(T.ma_pr(P0))), P0, Q, gs, d, c, ms, INS(w, fds, d, gs, p, hg, hp), hc, hm,
          UN.go(M.dres(Q, d), w, fds, d, p, c, rm, {==}, GOKD(d, gs, p, w, fds, hg, hp), hc, hg)))

# a write to a descriptor that is no ghost's
def S_WRITE(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +fd: Nat, +bs: List<&2, U32>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hn: {T.gnot(gs, fd) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QWrite{fd, bs})), T.xstep(T.Xr{ps, gs, ms}, T.QWrite{fd, bs})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QWrite{fd, bs}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.write(Q, fd, bs)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QWrite{fd, bs}), gs, {==},
        G.AND(T.all_inside(ms), T.gw(gs, T.ma_ps(T.ma_pr(P0))), hm, MPS(P0, gs, P.P_WR(Q, M.fget(fds, fd), fd, bs, gs, hn, hg))))

def S_FMETA(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +fd: Nat, +ch: Bool, +u: U32, +g: U32, +md: U32, +t: U64.U64, +x: U32, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QFMeta{fd, ch, u, g, md, t, x})), T.xstep(T.Xr{ps, gs, ms}, T.QFMeta{fd, ch, u, g, md, t, x})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QFMeta{fd, ch, u, g, md, t, x}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.fmeta(Q, fd, ch, u, g, md, t, x)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QFMeta{fd, ch, u, g, md, t, x}), gs, {==},
        G.AND(T.all_inside(ms), T.gw(gs, T.ma_ps(T.ma_pr(P0))), hm, MPS(P0, gs, P.P_FMETA(M.fget(fds, fd), Q, gs, ch, u, g, md, t, x, hg))))

# a close: the descriptor's ghost handle dropped
def S_CLOSE(ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +fd: Nat, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QClose{fd})), T.xstep(T.Xr{ps, gs, ms}, T.QClose{fd})) == Jx{T.grm(gs, fd), True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QClose{fd}))} : Jx}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +R = T.grm(gs, fd)
      +hr = GRM(gs, fd, Q, hg)
      JOK(T.xstep(T.Xr{Q, gs, ms}, T.QClose{fd}), R, {==},
        G.AND(T.all_inside(ms), T.gw(R, T.ma_ps(T.ma_pr(M.close(Q, fd)))), hm,
          MPS(M.close(Q, fd), R, P.P_CLOSE(Q, fd, R, F1.andl(T.gnot(R, fd), T.gw(R, Q), hr), F1.andr(T.gnot(R, fd), T.gw(R, Q), hr)))))

def S_WHO(+ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QWho{})), T.xstep(T.Xr{ps, gs, ms}, T.QWho{})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QWho{}))} : Jx}:
  JOK(T.xstep(T.Xr{ps, gs, ms}, T.QWho{}), gs, {==}, G.AND(T.all_inside(ms), T.gw(gs, ps), hm, hg))

def S_UID(+ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +n: String, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QUid{n})), T.xstep(T.Xr{ps, gs, ms}, T.QUid{n})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QUid{n}))} : Jx}:
  JOK(T.xstep(T.Xr{ps, gs, ms}, T.QUid{n}), gs, {==}, G.AND(T.all_inside(ms), T.gw(gs, ps), hm, hg))

def S_GID(+ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +n: String, +hg: {T.gw(gs, ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {jx2(xps(T.xstep(T.Xr{ps, gs, ms}, T.QGid{n})), T.xstep(T.Xr{ps, gs, ms}, T.QGid{n})) == Jx{gs, True{}, xps(T.xstep(T.Xr{ps, gs, ms}, T.QGid{n}))} : Jx}:
  JOK(T.xstep(T.Xr{ps, gs, ms}, T.QGid{n}), gs, {==}, G.AND(T.all_inside(ms), T.gw(gs, ps), hm, hg))

# The bridge
# ----------

# the replay's state after a step is the model's
def XPS(q: T.Rq, +ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>) -> {xps(T.xstep(T.Xr{ps, gs, ms}, q)) == T.ma_ps(T.mans(ps, q)) : M.Ps}:
  match q:
    case T.QOpen{d, n, fl, md}:
      {==}
    case T.QMkdir{d, n, md}:
      {==}
    case T.QUnlink{d, n, rm}:
      {==}
    case T.QSymlink{t, d, n}:
      {==}
    case T.QLink{od, on, d, n}:
      {==}
    case T.QMknod{d, n, k, md, x, y}:
      {==}
    case T.QWrite{fd, bs}:
      {==}
    case T.QClose{fd}:
      {==}
    case T.QFMeta{fd, ch, u, g, md, t, x}:
      {==}
    case T.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      {==}
    case T.QWho{}:
      {==}
    case T.QUid{n}:
      {==}
    case T.QGid{n}:
      {==}

def XD(X: T.Xr, +ps: M.Ps, +gs: List<&2, T.Gh>, +h: {jx2(ps, X) == Jx{gs, True{}, xps(X)} : Jx}) -> {X == T.Xr{ps, gs, xms(X)} : T.Xr}:
  match X:
    case T.Xr{+ps2, +gs2, +ms}:
      +J = {Jx{gs2, Bool.and(T.all_inside(ms), T.gw(gs2, ps2)), ps} : Jx}
      +eg = Equal.cong(Jx, List<&2, T.Gh>, j => jx_gs(j), J, Jx{gs, True{}, ps2}, h)
      +ep = Equal.cong(Jx, M.Ps, j => jx_ps(j), J, Jx{gs, True{}, ps2}, h)
      %ep : {T.Xr{_, gs2, ms} == T.Xr{ps, gs, ms} : T.Xr}
      %eg : {T.Xr{ps, gs2, ms} == T.Xr{ps, _, ms} : T.Xr}
      {==}

def XOK(X: T.Xr, +ps: M.Ps, +gs: List<&2, T.Gh>, +h: {jx2(ps, X) == Jx{gs, True{}, xps(X)} : Jx}) -> {Bool.and(T.all_inside(xms(X)), T.gw(gs, ps)) == True{} : Bool}:
  match X:
    case T.Xr{+ps2, +gs2, +ms}:
      +J = {Jx{gs2, Bool.and(T.all_inside(ms), T.gw(gs2, ps2)), ps} : Jx}
      +eg = Equal.cong(Jx, List<&2, T.Gh>, j => jx_gs(j), J, Jx{gs, True{}, ps2}, h)
      +ep = Equal.cong(Jx, M.Ps, j => jx_ps(j), J, Jx{gs, True{}, ps2}, h)
      +ho = Equal.cong(Jx, Bool, j => jx_ok(j), J, Jx{gs, True{}, ps2}, h)
      %Equal.sym(M.Ps, ps, ps2, ep) : {Bool.and(T.all_inside(ms), T.gw(gs, _)) == True{} : Bool}
      %eg : {Bool.and(T.all_inside(ms), T.gw(_, ps2)) == True{} : Bool}
      ho

def NOA(-A: Type, +as: List<&2, T.Ans>, +tr: List<&2, T.Ev>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(T.Kst{T.OA{as}, tr}, w0) == Jx{gs, True{}, xps(kx(T.Kst{T.OA{as}, tr}, w0))} : Jx}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Jx, Bool, j => jx_ok(j), Jx{[], False{}, M.Ps{w0, []}}, Jx{gs, True{}, xps(kx(T.Kst{T.OA{as}, tr}, w0))}, h))

# the invariant's facts: the log is inside, the ghosts walk
def XK(k: T.Kst, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}) -> {Bool.and(T.all_inside(xms(kx(k, w0))), T.gw(gs, T.k_ps(k))) == True{} : Bool}:
  match k:
    case T.Kst{T.OM{+ps}, +tr}:
      XOK(T.xrun(tr, w0), ps, gs, h)
    case T.Kst{T.OA{+as}, +tr}:
      NOA({Bool.and(T.all_inside(xms(kx(T.Kst{T.OA{as}, tr}, w0))), T.gw(gs, T.k_ps(T.Kst{T.OA{as}, tr}))) == True{} : Bool}, as, tr, gs, w0, h)

def XKM(+k: T.Kst, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}) -> {T.all_inside(xms(kx(k, w0))) == True{} : Bool}:
  F1.andl(T.all_inside(xms(kx(k, w0))), T.gw(gs, T.k_ps(k)), XK(k, gs, w0, h))

def XKG(+k: T.Kst, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}) -> {T.gw(gs, T.k_ps(k)) == True{} : Bool}:
  F1.andr(T.all_inside(xms(kx(k, w0))), T.gw(gs, T.k_ps(k)), XK(k, gs, w0, h))

def JX(+X: T.Xr, +ps: M.Ps, +q: T.Rq, +gs: List<&2, T.Gh>, +G2: List<&2, T.Gh>, +h: {jx2(ps, X) == Jx{gs, True{}, xps(X)} : Jx}, +hs: {jx2(xps(T.xstep(T.Xr{ps, gs, xms(X)}, q)), T.xstep(T.Xr{ps, gs, xms(X)}, q)) == Jx{G2, True{}, xps(T.xstep(T.Xr{ps, gs, xms(X)}, q))} : Jx}) -> {jx2(T.ma_ps(T.mans(ps, q)), T.xstep(X, q)) == Jx{G2, True{}, xps(T.xstep(X, q))} : Jx}:
  +Y = T.xstep(T.Xr{ps, gs, xms(X)}, q)
  %Equal.sym(T.Xr, X, T.Xr{ps, gs, xms(X)}, XD(X, ps, gs, h)) : {jx2(T.ma_ps(T.mans(ps, q)), T.xstep(_, q)) == Jx{G2, True{}, xps(T.xstep(_, q))} : Jx}
  %XPS(q, ps, gs, xms(X)) : {jx2(_, Y) == Jx{G2, True{}, xps(Y)} : Jx}
  hs

# an ask answered by the model is the replay's step
def JK(k: T.Kst, +q: T.Rq, +gs: List<&2, T.Gh>, +G2: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}, +hs: {jx2(xps(T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, q)), T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, q)) == Jx{G2, True{}, xps(T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, q))} : Jx}) -> {jx(T.ka_k(T.ask(k, q)), w0) == Jx{G2, True{}, xps(kx(T.ka_k(T.ask(k, q)), w0))} : Jx}:
  match k:
    case T.Kst{T.OM{+ps}, +tr}:
      JX(T.xrun(tr, w0), ps, q, gs, G2, h, hs)
    case T.Kst{T.OA{+as}, +tr}:
      NOA({jx(T.ka_k(T.ask(T.Kst{T.OA{as}, tr}, q)), w0) == Jx{G2, True{}, xps(kx(T.ka_k(T.ask(T.Kst{T.OA{as}, tr}, q)), w0))} : Jx}, as, tr, gs, w0, h)

# ... for an O_DIRECTORY|O_NOFOLLOW open: the new ghost from the answer
def JKO(k: T.Kst, +d: M.Dir, +c: String, +p: List<&2, String>, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}, +hs: {jx2(xps(T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, T.QOpen{d, c, M.fl_dir(), 0})), T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, T.QOpen{d, c, M.fl_dir(), 0})) == Jx{T.gopen(True{}, T.a_rs(T.ma_a(T.mans(T.k_ps(k), T.QOpen{d, c, M.fl_dir(), 0}))), Some{p}, c, gs), True{}, xps(T.xstep(T.Xr{T.k_ps(k), gs, xms(kx(k, w0))}, T.QOpen{d, c, M.fl_dir(), 0}))} : Jx}) -> {jx(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})), w0) == Jx{T.gopen(True{}, T.a_rs(S1.ka_a(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}))), Some{p}, c, gs), True{}, xps(kx(T.ka_k(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})), w0))} : Jx}:
  match k:
    case T.Kst{T.OM{+ps}, +tr}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      JX(T.xrun(tr, w0), ps, q, gs, T.gopen(True{}, T.a_rs(T.ma_a(T.mans(ps, q))), Some{p}, c, gs), h, hs)
    case T.Kst{T.OA{+as}, +tr}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      NOA({jx(T.ka_k(T.ask(T.Kst{T.OA{as}, tr}, q)), w0) == Jx{T.gopen(True{}, T.a_rs(S1.ka_a(T.ask(T.Kst{T.OA{as}, tr}, q))), Some{p}, c, gs), True{}, xps(kx(T.ka_k(T.ask(T.Kst{T.OA{as}, tr}, q)), w0))} : Jx}, as, tr, gs, w0, h)

# ... the answer's descriptor
def JKN(k: T.Kst, +q: T.Rq, +gs: List<&2, T.Gh>, +w0: Fs.World, +h: {jx(k, w0) == Jx{gs, True{}, xps(kx(k, w0))} : Jx}, +hn: {gnr(gs, T.a_rs(T.ma_a(T.mans(T.k_ps(k), q)))) == True{} : Bool}) -> {gnr(gs, T.a_rs(S1.ka_a(T.ask(k, q)))) == True{} : Bool}:
  match k:
    case T.Kst{T.OM{+ps}, +tr}:
      hn
    case T.Kst{T.OA{+as}, +tr}:
      NOA({gnr(gs, T.a_rs(S1.ka_a(T.ask(T.Kst{T.OA{as}, tr}, q)))) == True{} : Bool}, as, tr, gs, w0, h)
