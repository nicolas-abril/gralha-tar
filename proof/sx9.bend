# tar_safe on the real machine, layer 9: the replay's requests at the
# stack's top, with only the stack's ghosts walking.
#
# The replay (fst.bend xrun) of tar x's trace keeps, besides its change
# log, a ghost list gs; the invariant tracks T.gw only over the machine's
# open parents (sx8.sg(stk)), and finds each parent's ghost path in gs
# (sx8.gin). xs_ok(stk, x): the replay's log is all inside and the stack's
# ghosts walk to their directories.
#
# Requests (Y = xstep(Xr{ps, gs, ms}, q)), at d = m_dir(stop(stk)) unless
# said: mkdirat, symlinkat, mknodat, linkat's new side, lmetaat, an
# O_CREAT|O_EXCL|O_NOFOLLOW open, unlinkat (any flag): K_MKDIR, K_SYM,
# K_MKNOD, K_LINK, K_LMETA, K_ONEW, K_UNL (xs_ok kept, gs unchanged); a
# parent pushed (an O_DIRECTORY|O_NOFOLLOW open at the top answered ROk{v}
# with a descriptor the word holds, Tar.fd_fits): K_PUSH; the top closed
# (popped): K_POP; another descriptor closed, written, its metadata set:
# K_CLOSEN, K_WRITE, K_FMETA; an O_DIRECTORY open from any directory (a
# link target's parents): K_TOPEN; who/uid/gid: K_ID.
#
# The descriptor limit (core.bend m_om): fd_fits(v) gives the facts the
# stack needs, the word reads back as v (FIT_TN) and is not AT_FDCWD
# (FIT_NE); an O_DIRECTORY open's descriptor is the model's next one (ODV).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./fst5.bend as P
import ./fst6.bend as X6
import ./sx8.bend as S8
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Descriptor words
# ----------------

def FIT_NE(+v: Nat, +h: {Tar.fd_fits(v) == True{} : Bool}) -> {U32.is_eq(U32.from_nat(v), 4294967295) == False{} : Bool}:
  +a = Bool.not(U32.is_eq(U32.from_nat(v), 4294967295))
  +b = Nat.is_eq(U32.to_nat(U32.from_nat(v)), v)
  G.NOTT(U32.is_eq(U32.from_nat(v), 4294967295), F1.andl(a, b, h))

def FIT_TN(+v: Nat, +h: {Tar.fd_fits(v) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(v)) == v : Nat}:
  +a = Bool.not(U32.is_eq(U32.from_nat(v), 4294967295))
  +b = Nat.is_eq(U32.to_nat(U32.from_nat(v)), v)
  Pk.eq.true(U32.to_nat(U32.from_nat(v)), v, F1.andr(a, b, h))

def rs_v(r: M.Rs) -> Nat:
  match r:
    case M.ROk{v}:
      v
    case M.RErr{e}:
      0n

def rs_ok(r: M.Rs) -> Bool:
  match r:
    case M.ROk{v}:
      True{}
    case M.RErr{e}:
      False{}

def ERR_OK(+e: M.Er, +v: Nat, -A: Type, +h: {M.RErr{e} == M.ROk{v} : M.Rs}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(M.Rs, Bool, r => rs_ok(r), M.RErr{e}, M.ROk{v}, h))

# an O_DIRECTORY|O_NOFOLLOW open that succeeds gives the next descriptor
def ODV.n(n: Fs.Node, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +v: Nat, +h: {T.a_rs(T.ma_a(T.ma_pr(M.op_hit(M.Ps{w, fds}, M.fl_dir(), n, i)))) == M.ROk{v} : M.Rs}) -> {M.flen(fds) == v : Nat}:
  match n:
    case Fs.NDir{m, ks}:
      Equal.cong(M.Rs, Nat, r => rs_v(r), M.ROk{M.flen(fds)}, M.ROk{v}, h)
    case Fs.NReg{m, d}:
      ERR_OK(M.ENotDir{}, v, {M.flen(fds) == v : Nat}, h)
    case Fs.NSym{m, t}:
      ERR_OK(M.ENotDir{}, v, {M.flen(fds) == v : Nat}, h)
    case Fs.NFifo{m}:
      ERR_OK(M.ENotDir{}, v, {M.flen(fds) == v : Nat}, h)
    case Fs.NDev{m, b, x, y}:
      ERR_OK(M.ENotDir{}, v, {M.flen(fds) == v : Nat}, h)
    case Fs.NFree{}:
      ERR_OK(M.ENotDir{}, v, {M.flen(fds) == v : Nat}, h)

def ODV.rv(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +v: Nat, +h: {T.a_rs(T.ma_a(T.ma_pr(M.op_rv(M.Ps{w, fds}, M.fl_dir(), rv, 0)))) == M.ROk{v} : M.Rs}) -> {M.flen(fds) == v : Nat}:
  match rv:
    case M.VHit{dd, nn, +i}:
      ODV.n(M.nget(Fs.nodes(w), i), w, fds, i, v, h)
    case M.VMiss{dd, nn}:
      ERR_OK(M.ENoEnt{}, v, {M.flen(fds) == v : Nat}, h)
    case M.VErr{e}:
      ERR_OK(e, v, {M.flen(fds) == v : Nat}, h)

def ODV(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +v: Nat, +h: {T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, T.QOpen{d, c, M.fl_dir(), 0}))) == M.ROk{v} : M.Rs}) -> {M.flen(fds) == v : Nat}:
  ODV.rv(M.at(M.Ps{w, fds}, d, c, M.fl_follow(M.fl_dir())), w, fds, v, h)

# an O_DIRECTORY|O_NOFOLLOW open (any directory) keeps any ghost list walking
def KO.n(n: Fs.Node, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.op_hit(M.Ps{w, fds}, M.fl_dir(), n, i))) == True{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      G.GW_FADD(w, fds, M.FdOpen{i, False{}, 0n}, gs, h)
    case Fs.NReg{m, d}:
      h
    case Fs.NSym{m, t}:
      h
    case Fs.NFifo{m}:
      h
    case Fs.NDev{m, b, x, y}:
      h
    case Fs.NFree{}:
      h

def KO.rv(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.op_rv(M.Ps{w, fds}, M.fl_dir(), rv, 0))) == True{} : Bool}:
  match rv:
    case M.VHit{dd, nn, +i}:
      KO.n(M.nget(Fs.nodes(w), i), w, fds, i, gs, h)
    case M.VMiss{dd, nn}:
      h
    case M.VErr{e}:
      h

# The stack's top
# ---------------

# every stack word is not AT_FDCWD
def swa(stk: List<&2, Tar.Pd>) -> Bool:
  match stk:
    case Nil{}:
      True{}
    case Con{Tar.Pd{n, +fd}, t}:
      Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), swa(t))

def SW_TOP(+stk: List<&2, Tar.Pd>, +h: {swa(stk) == True{} : Bool}) -> S8.stw(stk):
  match stk:
    case Nil{}:
      Unit{}
    case Con{Tar.Pd{+n, +fd}, +t}:
      G.NOTT(U32.is_eq(fd, 4294967295), F1.andl(Bool.not(U32.is_eq(fd, 4294967295)), swa(t), h))

def SW_TL(+n: String, +fd: U32, +t: List<&2, Tar.Pd>, +h: {swa(Tar.Pd{n, fd} <> t) == True{} : Bool}) -> {swa(t) == True{} : Bool}:
  F1.andr(Bool.not(U32.is_eq(fd, 4294967295)), swa(t), h)

def SW_PUSH(+n: String, +v: Nat, +t: List<&2, Tar.Pd>, +hf: {Tar.fd_fits(v) == True{} : Bool}, +h: {swa(t) == True{} : Bool}) -> {swa(Tar.Pd{n, U32.from_nat(v)} <> t) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(v), 4294967295), False{}, FIT_NE(v, hf)) : {Bool.and(Bool.not(_), swa(t)) == True{} : Bool}
  h

# the top's directory argument: its ghost path in the stack's ghosts ...
def GP_SG(+stk: List<&2, Tar.Pd>, +h: {swa(stk) == True{} : Bool}) -> {T.gpath(Tar.m_dir(S8.stop(stk)), S8.sg(stk)) == Some{S8.spath(stk)} : Maybe<&2, List<&2, String>>}:
  match stk:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +x = U32.to_nat(fd)
      +q = {n <> S8.spath(t) : List<&2, String>}
      %Equal.sym(Bool, U32.is_eq(fd, 4294967295), False{}, G.NOTT(U32.is_eq(fd, 4294967295), F1.andl(Bool.not(U32.is_eq(fd, 4294967295)), swa(t), h))) : {T.gpath(Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{x}), T.Gh{x, q} <> S8.sg(t)) == Some{q} : Maybe<&2, List<&2, String>>}
      %Equal.sym(Bool, Nat.is_eq(x, x), True{}, Pk.eq.refl(x)) : {Bool.pick(Maybe<&2, List<&2, String>>, _, Some{q}, T.gfind(S8.sg(t), x)) == Some{q} : Maybe<&2, List<&2, String>>}
      {==}

# ... and in the replay's (from its ghost: sx8.ghd)
def GP_GS(+stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, +h: {swa(stk) == True{} : Bool}, hg: S8.ghd(stk, gs)) -> {T.gpath(Tar.m_dir(S8.stop(stk)), gs) == Some{S8.spath(stk)} : Maybe<&2, List<&2, String>>}:
  match stk:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +x = U32.to_nat(fd)
      %Equal.sym(Bool, U32.is_eq(fd, 4294967295), False{}, G.NOTT(U32.is_eq(fd, 4294967295), F1.andl(Bool.not(U32.is_eq(fd, 4294967295)), swa(t), h))) : {T.gpath(Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{x}), gs) == Some{n <> S8.spath(t)} : Maybe<&2, List<&2, String>>}
      hg

# the top's ghost, read off gin (which is handed back)
def GIN_HD(+stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, h: S8.gin(stk, gs)) -> Sigma<&1, &1, S8.ghd(stk, gs), e => S8.gin(stk, gs)>:
  match stk, h:
    case Nil{}, u:
      (Unit{}, Unit{})
    case Con{Tar.Pd{+n, +fd}, +t}, (+e, r):
      (e, (e, r))

# The invariant over the replay
# -----------------------------

def xs_ok(stk: List<&2, Tar.Pd>, x: T.Xr) -> Bool:
  match x:
    case T.Xr{+ps, gs, +ms}:
      Bool.and(T.all_inside(ms), T.gw(S8.sg(stk), ps))

# a logged call at the top (P0: the model's result), its new state's
# ghosts walking (hw)
def KMUT(+stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +P0: M.Pr, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), M.Ps{w, fds}) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hw: {T.gw(S8.sg(stk), M.pr_ps(P0)) == True{} : Bool}) -> {Bool.and(T.all_inside(T.xlog(T.a_rs(T.ma_a(T.ma_pr(P0))), T.xmut(M.Ps{w, fds}, gs, Tar.m_dir(S8.stop(stk)), c, False{}), ms)), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(P0)))) == True{} : Bool}:
  +r = T.a_rs(T.ma_a(T.ma_pr(P0)))
  +m = T.xmut(M.Ps{w, fds}, gs, Tar.m_dir(S8.stop(stk)), c, False{})
  G.AND(T.all_inside(T.xlog(r, m, ms)), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(P0))),
    X6.LOG(r, m, ms, S8.MUT_TOP(stk, w, fds, gs, c, False{}, ms, SW_TOP(stk, hs), hgd, hg, hc, {==}, hm), hm),
    X6.MPS(P0, S8.sg(stk), hw))

def K_MKDIR(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +md: U32, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QMkdir{Tar.m_dir(S8.stop(stk)), c, md})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.mkdirat(Q, d, c, md), hs, hgd, hg, hc, hm,
        P.P_NEWAT(Q, M.at(Q, d, c, False{}), Fs.NDir{M.new_meta(w, md), []}, S8.sg(stk), hg))

def K_SYM(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +t: String, +c: String, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QSymlink{t, Tar.m_dir(S8.stop(stk)), c})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.symlinkat(Q, t, d, c), hs, hgd, hg, hc, hm,
        P.P_NEWAT(Q, M.at(Q, d, c, False{}), Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, t}, S8.sg(stk), hg))

def K_MKNOD(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +k: M.Nk, +md: U32, +x: U32, +y: U32, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QMknod{Tar.m_dir(S8.stop(stk)), c, k, md, x, y})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.mknodat(Q, d, c, k, md, x, y), hs, hgd, hg, hc, hm,
        P.P_MKNOD(Bool.and(M.nk_dev(k), Bool.not(M.is_root(w))), M.at(Q, d, c, False{}), Q, M.nk_node(k, M.new_meta(w, md), x, y), S8.sg(stk), hg))

def K_LINK(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +od: M.Dir, +on: String, +c: String, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QLink{od, on, Tar.m_dir(S8.stop(stk)), c})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.linkat(Q, od, on, d, c), hs, hgd, hg, hc, hm,
        P.P_LINK(M.at(Q, od, on, False{}), M.at(Q, d, c, False{}), Q, S8.sg(stk), hg))

def K_LMETA(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +ch: Bool, +u: U32, +g: U32, +cm: Bool, +md: U32, +t: U64.U64, +x: U32, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QLMeta{Tar.m_dir(S8.stop(stk)), c, ch, u, g, cm, md, t, x})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.lmetaat(Q, d, c, ch, u, g, cm, md, t, x), hs, hgd, hg, hc, hm,
        P.P_LMETA(M.at(Q, d, c, False{}), Q, S8.sg(stk), ch, u, g, cm, md, t, x, hg))

def K_ONEW(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QOpen{Tar.m_dir(S8.stop(stk)), c, M.fl_new(), 384})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.openat(Q, d, c, M.fl_new(), 384), hs, hgd, hg, hc, hm,
        P.P_ONEW(M.at(Q, d, c, M.fl_follow(M.fl_new())), Q, S8.sg(stk), hg))

# the top's directory is the request's (hdr: the stack's view of it)
def HTD(+stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +D: Nat, +hs: {swa(stk) == True{} : Bool}, +hd: {M.dres(M.Ps{w, fds}, Tar.m_dir(S8.stop(stk))) == M.DOk{D} : M.Dr}) -> {S8.hdr(stk, M.Ps{w, fds}) == S8.dtop(stk, D) : M.Dr}:
  match stk:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +x = U32.to_nat(fd)
      +hn = G.NOTT(U32.is_eq(fd, 4294967295), F1.andl(Bool.not(U32.is_eq(fd, 4294967295)), swa(t), hs))
      +e = {
        %Equal.sym(Bool, U32.is_eq(fd, 4294967295), False{}, hn) : {Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{x}) == M.DFd{x} : M.Dir}
        {==}
      : {Tar.m_dir(fd) == M.DFd{x} : M.Dir}}
      %e : {M.dres(M.Ps{w, fds}, _) == M.DOk{D} : M.Dr}
      hd

def KU.go(dr: M.Dr, +stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +c: String, +rm: Bool, +hd: {M.dres(M.Ps{w, fds}, Tar.m_dir(S8.stop(stk))) == dr : M.Dr}, +hs: {swa(stk) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}, +hg: {T.gw(S8.sg(stk), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(S8.sg(stk), M.pr_ps(M.unlinkat(M.Ps{w, fds}, Tar.m_dir(S8.stop(stk)), c, rm))) == True{} : Bool}:
  match dr:
    case M.DOk{+D}:
      S8.STK_UNL(w, fds, Tar.m_dir(S8.stop(stk)), c, rm, D, stk, hd, hc, HTD(stk, w, fds, D, hs, hd), hg)
    case M.DBad{e}:
      %Equal.sym(M.Dr, M.dres(M.Ps{w, fds}, Tar.m_dir(S8.stop(stk))), M.DBad{e}, hd) : {T.gw(S8.sg(stk), M.pr_ps(M.unl_rv(M.dres_name(_, w, c, False{}), rm, M.Ps{w, fds}))) == True{} : Bool}
      hg

def K_UNL(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +c: String, +rm: Bool, +hs: {swa(stk) == True{} : Bool}, hgd: S8.ghd(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(c) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QUnlink{Tar.m_dir(S8.stop(stk)), c, rm})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      KMUT(stk, w, fds, gs, ms, c, M.unlinkat(Q, d, c, rm), hs, hgd, hg, hc, hm,
        KU.go(M.dres(Q, d), stk, w, fds, c, rm, {==}, hs, hc, hg))

# a parent opened at the top and pushed: its word holds the model's
# descriptor v (fd_fits), its ghost is the replay's newest
def K_PUSH.go(+stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +h: String, +v: Nat, +hs: {swa(stk) == True{} : Bool}, hp: Sigma<&1, &1, S8.ghd(stk, gs), e => S8.gin(stk, gs)>, +hg: {T.gw(S8.sg(stk), M.Ps{w, fds}) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(h) == True{} : Bool}, +hr: {T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0}))) == M.ROk{v} : M.Rs}, +hf: {Tar.fd_fits(v) == True{} : Bool}) -> Sigma<&1, &1, {xs_ok(Tar.Pd{h, U32.from_nat(v)} <> stk, T.xstep(T.Xr{M.Ps{w, fds}, gs, ms}, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0})) == True{} : Bool}, e => S8.gin(Tar.Pd{h, U32.from_nat(v)} <> stk, X6.xgs(T.xstep(T.Xr{M.Ps{w, fds}, gs, ms}, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0})))>:
  match hp:
    case (hd, hgin2):
      +Q = {M.Ps{w, fds} : M.Ps}
      +d = Tar.m_dir(S8.stop(stk))
      +p = S8.spath(stk)
      +O = M.openat(Q, d, h, M.fl_dir(), 0)
      +hpg = GP_GS(stk, gs, hs, hd)
      +og = X6.OD.go(M.dres(Q, d), w, fds, d, p, h, S8.sg(stk), {==}, X6.GOKD(d, S8.sg(stk), p, w, fds, hg, GP_SG(stk, hs)), hc, hg)
      +hw = {
        %hr : {T.gw(T.gopen(True{}, _, Some{p}, h, S8.sg(stk)), T.ma_ps(T.ma_pr(O))) == True{} : Bool}
        og
      : {T.gw(T.Gh{v, h <> p} <> S8.sg(stk), T.ma_ps(T.ma_pr(O))) == True{} : Bool}}
      +hn = {
        %ODV(w, fds, d, h, v, hr) : {T.gnot(S8.sg(stk), _) == True{} : Bool}
        P.GNOT_LEN(w, fds, S8.sg(stk), hg)
      : {T.gnot(S8.sg(stk), v) == True{} : Bool}}
      +tn = FIT_TN(v, hf)
      ({
        %Equal.sym(Nat, U32.to_nat(U32.from_nat(v)), v, tn) : {Bool.and(T.all_inside(ms), T.gw(T.Gh{_, h <> p} <> S8.sg(stk), T.ma_ps(T.ma_pr(O)))) == True{} : Bool}
        G.AND(T.all_inside(ms), T.gw(T.Gh{v, h <> p} <> S8.sg(stk), T.ma_ps(T.ma_pr(O))), hm, hw)
      : {xs_ok(Tar.Pd{h, U32.from_nat(v)} <> stk, T.xstep(T.Xr{Q, gs, ms}, T.QOpen{d, h, M.fl_dir(), 0})) == True{} : Bool}}, {
        %Equal.sym(M.Rs, T.a_rs(T.ma_a(T.ma_pr(O))), M.ROk{v}, hr) : S8.gin(Tar.Pd{h, U32.from_nat(v)} <> stk, T.gopen(True{}, _, T.gpath(d, gs), h, gs))
        %Equal.sym(Maybe<&2, List<&2, String>>, T.gpath(d, gs), Some{p}, hpg) : S8.gin(Tar.Pd{h, U32.from_nat(v)} <> stk, T.gopen(True{}, M.ROk{v}, _, h, gs))
        S8.GIN_TOP(stk, h, U32.from_nat(v), v, gs, tn, hn, hgin2)
      : S8.gin(Tar.Pd{h, U32.from_nat(v)} <> stk, X6.xgs(T.xstep(T.Xr{Q, gs, ms}, T.QOpen{d, h, M.fl_dir(), 0})))})

def K_PUSH(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +h: String, +v: Nat, +hs: {swa(stk) == True{} : Bool}, hgin: S8.gin(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}, +hc: {M.safe_c(h) == True{} : Bool}, +hr: {T.a_rs(T.ma_a(T.mans(ps, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0}))) == M.ROk{v} : M.Rs}, +hf: {Tar.fd_fits(v) == True{} : Bool}) -> Sigma<&1, &1, {xs_ok(Tar.Pd{h, U32.from_nat(v)} <> stk, T.xstep(T.Xr{ps, gs, ms}, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0})) == True{} : Bool}, e => S8.gin(Tar.Pd{h, U32.from_nat(v)} <> stk, X6.xgs(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{Tar.m_dir(S8.stop(stk)), h, M.fl_dir(), 0})))>:
  match ps:
    case M.Ps{+w, +fds}:
      K_PUSH.go(stk, w, fds, gs, ms, h, v, hs, GIN_HD(stk, gs, hgin), hg, hm, hc, hr, hf)

# the top closed: popped
def K_POP(+n: String, +fd: U32, +t: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, hgin: S8.gin(Tar.Pd{n, fd} <> t, gs), +hg: {T.gw(S8.sg(Tar.Pd{n, fd} <> t), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> Sigma<&1, &1, {xs_ok(t, T.xstep(T.Xr{ps, gs, ms}, T.QClose{U32.to_nat(fd)})) == True{} : Bool}, e => S8.gin(t, X6.xgs(T.xstep(T.Xr{ps, gs, ms}, T.QClose{U32.to_nat(fd)})))>:
  match ps:
    case M.Ps{+w, +fds}:
      +x = U32.to_nat(fd)
      +Q = {M.Ps{w, fds} : M.Ps}
      +a = T.gok(n <> S8.spath(t), w, M.dres(Q, M.DFd{x}))
      +b = T.gnot(S8.sg(t), x)
      +cc = T.gw(S8.sg(t), Q)
      +hn = F1.andr(a, b, F1.andl(Bool.and(a, b), cc, hg))
      +ht = F1.andr(Bool.and(a, b), cc, hg)
      (G.AND(T.all_inside(ms), T.gw(S8.sg(t), T.ma_ps(T.ma_pr(M.close(Q, x)))), hm, X6.MPS(M.close(Q, x), S8.sg(t), P.P_CLOSE(Q, x, S8.sg(t), hn, ht))), S8.GIN_POP(n, fd, t, gs, hn, hgin))

# a descriptor that is no stack entry's closed
def K_CLOSEN(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +x: Nat, hgin: S8.gin(stk, gs), +hn: {T.gnot(S8.sg(stk), x) == True{} : Bool}, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> Sigma<&1, &1, {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QClose{x})) == True{} : Bool}, e => S8.gin(stk, X6.xgs(T.xstep(T.Xr{ps, gs, ms}, T.QClose{x})))>:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      (G.AND(T.all_inside(ms), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(M.close(Q, x)))), hm, X6.MPS(M.close(Q, x), S8.sg(stk), P.P_CLOSE(Q, x, S8.sg(stk), hn, hg))), S8.GIN_RM(stk, gs, x, hn, hgin))

# a write to a descriptor that is no stack entry's
def K_WRITE(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +fd: Nat, +bs: List<&2, U32>, +hn: {T.gnot(S8.sg(stk), fd) == True{} : Bool}, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QWrite{fd, bs})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      G.AND(T.all_inside(ms), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(M.write(Q, fd, bs)))), hm, X6.MPS(M.write(Q, fd, bs), S8.sg(stk), P.P_WR(Q, M.fget(fds, fd), fd, bs, S8.sg(stk), hn, hg)))

# a descriptor's metadata set
def K_FMETA(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +fd: Nat, +ch: Bool, +u: U32, +g: U32, +md: U32, +t: U64.U64, +x: U32, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QFMeta{fd, ch, u, g, md, t, x})) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +P0 = M.fmeta(Q, fd, ch, u, g, md, t, x)
      G.AND(T.all_inside(ms), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(P0))), hm, X6.MPS(P0, S8.sg(stk), P.P_FMETA(M.fget(fds, fd), Q, S8.sg(stk), ch, u, g, md, t, x, hg)))

# who am I, a user's or group's id
def K_WHO(+stk: List<&2, Tar.Pd>, +ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QWho{})) == True{} : Bool}:
  G.AND(T.all_inside(ms), T.gw(S8.sg(stk), ps), hm, hg)

def K_UID(+stk: List<&2, Tar.Pd>, +ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +n: String, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QUid{n})) == True{} : Bool}:
  G.AND(T.all_inside(ms), T.gw(S8.sg(stk), ps), hm, hg)

def K_GID(+stk: List<&2, Tar.Pd>, +ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +n: String, +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QGid{n})) == True{} : Bool}:
  G.AND(T.all_inside(ms), T.gw(S8.sg(stk), ps), hm, hg)

# an O_DIRECTORY|O_NOFOLLOW open from any directory (a link target's
# parents): the stack's ghosts still walk; a new ghost is no stack entry's
def TO.go(r: M.Rs, gp: Maybe<&2, List<&2, String>>, +stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, +h: String, hn: @+v: Nat -> @+e: {r == M.ROk{v} : M.Rs} -> {T.gnot(S8.sg(stk), v) == True{} : Bool}, hgin: S8.gin(stk, gs)) -> S8.gin(stk, T.gopen(True{}, r, gp, h, gs)):
  match r, gp:
    case M.ROk{+v}, Some{+p}:
      S8.GIN_PUSH(stk, v, h <> p, gs, hn(v, {==}), hgin)
    case M.ROk{v}, None{}:
      hgin
    case M.RErr{e}, Some{p}:
      hgin
    case M.RErr{e}, None{}:
      hgin

def K_TOPEN(+stk: List<&2, Tar.Pd>, ps: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>, +d: M.Dir, +h: String, hgin: S8.gin(stk, gs), +hg: {T.gw(S8.sg(stk), ps) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> Sigma<&1, &1, {xs_ok(stk, T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, h, M.fl_dir(), 0})) == True{} : Bool}, e => S8.gin(stk, X6.xgs(T.xstep(T.Xr{ps, gs, ms}, T.QOpen{d, h, M.fl_dir(), 0})))>:
  match ps:
    case M.Ps{+w, +fds}:
      +Q = {M.Ps{w, fds} : M.Ps}
      +O = M.openat(Q, d, h, M.fl_dir(), 0)
      (G.AND(T.all_inside(ms), T.gw(S8.sg(stk), T.ma_ps(T.ma_pr(O))), hm, X6.MPS(O, S8.sg(stk), KO.rv(M.at(Q, d, h, M.fl_follow(M.fl_dir())), w, fds, S8.sg(stk), hg))),
        TO.go(T.a_rs(T.ma_a(T.ma_pr(O))), T.gpath(d, gs), stk, gs, h, +v => +e => {
            %ODV(w, fds, d, h, v, e) : {T.gnot(S8.sg(stk), _) == True{} : Bool}
            P.GNOT_LEN(w, fds, S8.sg(stk), hg)
          : {T.gnot(S8.sg(stk), v) == True{} : Bool}}, hgin))
