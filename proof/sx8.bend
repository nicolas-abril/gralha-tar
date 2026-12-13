# tar_safe on the real machine, layer 8: the open parents' ghost paths.
#
# tar x holds its open parents in Xs.stk (top first), each opened from the
# one below it (QOpenAt{xs_top(x), name, 49, 0}), so the top's names from
# the current directory are the stack's names (spath, last first) and each
# entry's ghost handle is sg's. The replay's (fst.bend) mutations are
# inside when the directory argument's ghost walks to its directory: the
# invariant keeps T.gw over the stack's ghosts only (a handle the machine
# forgot may go stale, harmlessly).
#
# unlinkat (any flag) of a name in the top directory keeps the stack's
# ghosts walking (STK_UNL): the removed inode has no kids, while every
# stack directory has one (the top: the name removed; a lower one: the
# next entry's name, from its walk), so no ghost's directory is removed
# (fst4's gpre for CRm). This is fst7's "unlink only while the held
# directory is the only open one" for the real walk: no such condition is
# needed.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./fst5.bend as P
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# The stack's ghosts
# ------------------

# the top's names from the current directory (last first)
def spath(stk: List<&2, Tar.Pd>) -> List<&2, String>:
  match stk:
    case Nil{}:
      []
    case Con{Tar.Pd{n, fd}, t}:
      n <> spath(t)

def sg(stk: List<&2, Tar.Pd>) -> List<&2, T.Gh>:
  match stk:
    case Nil{}:
      []
    case Con{Tar.Pd{+n, fd}, +t}:
      T.Gh{U32.to_nat(fd), n <> spath(t)} <> sg(t)

# the top entry's directory (none: DBad)
def hdr(stk: List<&2, Tar.Pd>, +ps: M.Ps) -> M.Dr:
  match stk:
    case Nil{}:
      M.DBad{M.EOther{}}
    case Con{Tar.Pd{n, fd}, t}:
      M.dres(ps, M.DFd{U32.to_nat(fd)})

# a directory with a kid named c (DBad: nothing asked)
def hkid(dr: M.Dr, +ns: List<&2, Fs.Node>, +c: String) -> Bool:
  match dr:
    case M.DOk{e}:
      G.mok(M.kfind(M.kids_of(M.nget(ns, e)), c))
    case M.DBad{x}:
      True{}

# Small facts
# -----------

def MEQ_MOK(m: Maybe<&2, Nat>, +e: Nat, +h: {T.meq(m, e) == True{} : Bool}) -> {G.mok(m) == True{} : Bool}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({G.mok(None{}) == True{} : Bool}, h)
    case Some{j}:
      {==}

# a directory with a kid is not the removed (kid-less) inode
def NKI.b(b: Bool, +ns: List<&2, Fs.Node>, +e: Nat, +i: Nat, +c: String, +hb: {Nat.is_eq(e, i) == b : Bool}, +hk: {G.mok(M.kfind(M.kids_of(M.nget(ns, e)), c)) == True{} : Bool}, +hkn: {G.knil(M.kids_of(M.nget(ns, i))) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      +ei = Pk.eq.true(e, i, hb)
      +kn = G.KNIL(M.kids_of(M.nget(ns, i)), hkn)
      +E = {
        %Equal.sym(Nat, e, i, ei) : {G.mok(M.kfind(M.kids_of(M.nget(ns, _)), c)) == False{} : Bool}
        %Equal.sym(List<&2, Fs.Kid>, M.kids_of(M.nget(ns, i)), [], kn) : {G.mok(M.kfind(_, c)) == False{} : Bool}
        {==}
      : {G.mok(M.kfind(M.kids_of(M.nget(ns, e)), c)) == False{} : Bool}}
      Arr.C1.Bool.clash.ft({Bool.not(True{}) == True{} : Bool}, Equal.trans(Bool, False{}, G.mok(M.kfind(M.kids_of(M.nget(ns, e)), c)), True{}, Equal.sym(Bool, G.mok(M.kfind(M.kids_of(M.nget(ns, e)), c)), False{}, E), hk))
    case False{}:
      {==}

def DNI(dr: M.Dr, +ns: List<&2, Fs.Node>, +c0: String, +D: Nat, +t0: U64.U64, +c: String, +i: Nat, +hk: {hkid(dr, ns, c0) == True{} : Bool}, +hkn: {G.knil(M.kids_of(M.nget(ns, i))) == True{} : Bool}) -> {G.dpre(G.CRm{D, t0, c, i}, dr) == True{} : Bool}:
  match dr:
    case M.DOk{+e}:
      NKI.b(Nat.is_eq(e, i), ns, e, i, c0, {==}, hk, hkn)
    case M.DBad{x}:
      {==}

# a lower entry's directory has the next entry's name as a kid
def HK2(+p: List<&2, String>, +w: Fs.World, +n: String, dr: M.Dr, dr0: M.Dr, +ha: {T.gok(p, w, dr) == True{} : Bool}, +hb: {T.gok(n <> p, w, dr0) == True{} : Bool}) -> {hkid(dr, Fs.nodes(w), n) == True{} : Bool}:
  match dr, dr0:
    case M.DBad{x}, d0:
      {==}
    case M.DOk{+e}, M.DBad{y}:
      Arr.C1.Bool.clash.ft({hkid(M.DOk{e}, Fs.nodes(w), n) == True{} : Bool}, hb)
    case M.DOk{+e}, M.DOk{+e0}:
      +hw = G.MEQ(T.walk(p, Fs.nodes(w), Fs.cwd(w)), e, ha)
      +hm = {
        %hw : {T.meq(T.wstep(_, Fs.nodes(w), n), e0) == True{} : Bool}
        hb
      : {T.meq(M.kfind(M.kids_of(M.nget(Fs.nodes(w), e)), n), e0) == True{} : Bool}}
      MEQ_MOK(M.kfind(M.kids_of(M.nget(Fs.nodes(w), e)), n), e0, hm)

def HKT(t: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +n: String, +dr0: M.Dr, +h0: {T.gok(n <> spath(t), w, dr0) == True{} : Bool}, +ht: {T.gw(sg(t), M.Ps{w, fds}) == True{} : Bool}) -> {hkid(hdr(t, M.Ps{w, fds}), Fs.nodes(w), n) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n2, +fd2}, +t2}:
      +f = U32.to_nat(fd2)
      +p = {n2 <> spath(t2) : List<&2, String>}
      +dr = M.dfd(M.fget(fds, f), Fs.nodes(w))
      +a = T.gok(p, w, dr)
      +b = T.gnot(sg(t2), f)
      +c = T.gw(sg(t2), M.Ps{w, fds})
      +ha = F1.andl(a, b, F1.andl(Bool.and(a, b), c, ht))
      HK2(p, w, n, dr, dr0, ha, h0)

# every stack ghost's directory is not the removed kid-less inode i, given
# the top's has a kid c0
def SKP(stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +c0: String, +D: Nat, +t0: U64.U64, +c: String, +i: Nat, +hk: {hkid(hdr(stk, M.Ps{w, fds}), Fs.nodes(w), c0) == True{} : Bool}, +hkn: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}, +hg: {T.gw(sg(stk), M.Ps{w, fds}) == True{} : Bool}) -> {G.gpre(G.CRm{D, t0, c, i}, sg(stk), M.Ps{w, fds}) == True{} : Bool}:
  match stk:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +ch = {G.CRm{D, t0, c, i} : G.Chg}
      +f = U32.to_nat(fd)
      +p = {n <> spath(t) : List<&2, String>}
      +dr = M.dfd(M.fget(fds, f), Fs.nodes(w))
      +a = T.gok(p, w, dr)
      +b = T.gnot(sg(t), f)
      +cc = T.gw(sg(t), M.Ps{w, fds})
      +ha = F1.andl(a, b, F1.andl(Bool.and(a, b), cc, hg))
      +hr = F1.andr(Bool.and(a, b), cc, hg)
      +hd = DNI(dr, Fs.nodes(w), c0, D, t0, c, i, hk, hkn)
      +hkt = HKT(t, w, fds, n, dr, ha, hr)
      G.AND(G.dpre(ch, dr), G.gpre(ch, sg(t), M.Ps{w, fds}), hd, SKP(t, w, fds, n, D, t0, c, i, hkt, hkn, hr))

# unlinkat, any ghost list
# ------------------------

# a kid-less kid removed: every ghost walks on if none is its directory
def GW_RMG(w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +c: String, +D: Nat, +i: Nat, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +hkn: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}, +hp: {G.gpre(G.CRm{D, Fs.now(w), c, i}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{M.rmkid(w, D, c), fds}) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
      +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
      +ch = {G.CRm{D, t, c, i} : G.Chg}
      +hm = {
        %Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, hK) : {T.meq(_, i) == True{} : Bool}
        Pk.eq.refl(i)
      : {T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i) == True{} : Bool}}
      +hok = G.AND(T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i), G.knil(M.kids_of(M.nget(ns, i))), hm, hkn)
      G.GW(ch, W0, fds, gs, hok, hp, h)
def U2.node(+w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +c: String, +D: Nat, +i: Nat, n: Fs.Node, rm: Bool, +hn: {M.nget(Fs.nodes(w), i) == n : Fs.Node}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, hP: @+i2: Nat -> @+hK2: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i2} : Maybe<&2, Nat>} -> @+hkn2: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i2))) == True{} : Bool} -> {G.gpre(G.CRm{D, Fs.now(w), c, i2}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.unl_node(rm, n, M.Ps{w, fds}, D, c))) == True{} : Bool}:
  match n, rm:
    case Fs.NDir{m, Nil{}}, True{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDir{m, []}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)
    case Fs.NDir{m, Con{x, t}}, True{}:
      h
    case Fs.NDir{m, ks}, False{}:
      h
    case Fs.NReg{m, dt}, True{}:
      h
    case Fs.NReg{m, dt}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{m, dt}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)
    case Fs.NSym{m, tg}, True{}:
      h
    case Fs.NSym{m, tg}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NSym{m, tg}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)
    case Fs.NFifo{m}, True{}:
      h
    case Fs.NFifo{m}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFifo{m}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)
    case Fs.NDev{m, b, x, y}, True{}:
      h
    case Fs.NDev{m, b, x, y}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDev{m, b, x, y}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)
    case Fs.NFree{}, True{}:
      h
    case Fs.NFree{}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFree{}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMG(w, fds, gs, c, D, i, hK, hk, hP(i, hK, hk), h)

def U2.hit(+w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +c: String, +D: Nat, +i: Nat, +rm: Bool, +hc: {M.safe_c(c) == True{} : Bool}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, hP: @+i2: Nat -> @+hK2: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i2} : Maybe<&2, Nat>} -> @+hkn2: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i2))) == True{} : Bool} -> {G.gpre(G.CRm{D, Fs.now(w), c, i2}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.unl_rv(M.VHit{D, c, i}, rm, M.Ps{w, fds}))) == True{} : Bool}:
  %Equal.sym(Bool, Bool.or(M.is_dot(c), M.is_dotdot(c)), False{}, P.sc_dots(c, hc)) : {T.gw(gs, M.pr_ps(M.unl_hit(_, rm, M.Ps{w, fds}, D, c, i))) == True{} : Bool}
  U2.node(w, fds, gs, c, D, i, M.nget(Fs.nodes(w), i), rm, {==}, hK, hP, h)

def U2.n(+w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +c: String, +D: Nat, +i: Nat, +rm: Bool, n: Fs.Node, +hc: {M.safe_c(c) == True{} : Bool}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, hP: @+i2: Nat -> @+hK2: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i2} : Maybe<&2, Nat>} -> @+hkn2: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i2))) == True{} : Bool} -> {G.gpre(G.CRm{D, Fs.now(w), c, i2}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.unl_rv(F1.rv_lk(M.lk_node(n, i), D, c), rm, M.Ps{w, fds}))) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      h
    case Fs.NDir{m, ks}:
      U2.hit(w, fds, gs, c, D, i, rm, hc, hK, hP, h)
    case Fs.NReg{m, dt}:
      U2.hit(w, fds, gs, c, D, i, rm, hc, hK, hP, h)
    case Fs.NSym{m, tg}:
      U2.hit(w, fds, gs, c, D, i, rm, hc, hK, hP, h)
    case Fs.NFifo{m}:
      U2.hit(w, fds, gs, c, D, i, rm, hc, hK, hP, h)
    case Fs.NDev{m, b, x, y}:
      U2.hit(w, fds, gs, c, D, i, rm, hc, hK, hP, h)

def U2.k(+w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +c: String, +D: Nat, +rm: Bool, K: Maybe<&2, Nat>, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == K : Maybe<&2, Nat>}, +hc: {M.safe_c(c) == True{} : Bool}, hP: @+i2: Nat -> @+hK2: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i2} : Maybe<&2, Nat>} -> @+hkn2: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i2))) == True{} : Bool} -> {G.gpre(G.CRm{D, Fs.now(w), c, i2}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.unl_rv(F1.rv_lk(M.lk_find(K, Fs.nodes(w)), D, c), rm, M.Ps{w, fds}))) == True{} : Bool}:
  match K:
    case None{}:
      h
    case Some{+i}:
      U2.n(w, fds, gs, c, D, i, rm, M.nget(Fs.nodes(w), i), hc, hK, hP, h)

# unlinkat of a safe name in directory d (D): any ghost list none of whose
# directories is a kid-less kid of D named c
def P_UNLG(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +rm: Bool, +D: Nat, +gs: List<&2, T.Gh>, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {M.safe_c(c) == True{} : Bool}, hP: @+i2: Nat -> @+hK2: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i2} : Maybe<&2, Nat>} -> @+hkn2: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i2))) == True{} : Bool} -> {G.gpre(G.CRm{D, Fs.now(w), c, i2}, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.unlinkat(M.Ps{w, fds}, d, c, rm))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +K = M.kfind(M.kids_of(M.nget(ns, D)), c)
  %Equal.sym(M.Rv, M.at(M.Ps{w, fds}, d, c, False{}), F1.rv_lk(M.lk_find(K, ns), D, c), P.ATRs(M.Ps{w, fds}, d, D, c, hc, hD)) : {T.gw(gs, M.pr_ps(M.unl_rv(_, rm, M.Ps{w, fds}))) == True{} : Bool}
  U2.k(w, fds, gs, c, D, rm, K, {==}, hc, hP, h)

# unlinkat in the stack's top
# ---------------------------

# the top's directory D (no stack: nothing)
def dtop(stk: List<&2, Tar.Pd>, +D: Nat) -> M.Dr:
  match stk:
    case Nil{}:
      M.DBad{M.EOther{}}
    case Con{p, t}:
      M.DOk{D}

def HKTOP(stk: List<&2, Tar.Pd>, +ns: List<&2, Fs.Node>, +D: Nat, +c: String, +i: Nat, +hK: {M.kfind(M.kids_of(M.nget(ns, D)), c) == Some{i} : Maybe<&2, Nat>}) -> {hkid(dtop(stk, D), ns, c) == True{} : Bool}:
  match stk:
    case Nil{}:
      {==}
    case Con{p, t}:
      %Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, hK) : {G.mok(_) == True{} : Bool}
      {==}

# unlinkat (any flag) of a safe name in the top directory (d's, D) keeps
# every stack ghost walking to its directory
def STK_UNL(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +rm: Bool, +D: Nat, +stk: List<&2, Tar.Pd>, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {M.safe_c(c) == True{} : Bool}, +htd: {hdr(stk, M.Ps{w, fds}) == dtop(stk, D) : M.Dr}, +h: {T.gw(sg(stk), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(sg(stk), M.pr_ps(M.unlinkat(M.Ps{w, fds}, d, c, rm))) == True{} : Bool}:
  P_UNLG(w, fds, d, c, rm, D, sg(stk), hD, hc,
    +i2 => +hK2 => +hkn2 => SKP(stk, w, fds, c, D, Fs.now(w), c, i2, {
        %Equal.sym(M.Dr, hdr(stk, M.Ps{w, fds}), dtop(stk, D), htd) : {hkid(_, Fs.nodes(w), c) == True{} : Bool}
        HKTOP(stk, Fs.nodes(w), D, c, i2, hK2)
      : {hkid(hdr(stk, M.Ps{w, fds}), Fs.nodes(w), c) == True{} : Bool}}, hkn2, h),
    h)

# A change at the top is inside
# -----------------------------

# the top's descriptor word (none: AT_FDCWD), as Tar.xs_top
def stop(stk: List<&2, Tar.Pd>) -> U32:
  match stk:
    case Nil{}:
      4294967295
    case Con{Tar.Pd{n, fd}, t}:
      fd

# the replay's ghost for the top's descriptor is the stack's
def ghd(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>) -> Type:
  match stk:
    case Nil{}:
      Unit
    case Con{Tar.Pd{+n, +fd}, +t}:
      {T.gfind(gs, U32.to_nat(fd)) == Some{n <> spath(t)} : Maybe<&2, List<&2, String>>}

# the top's word is not AT_FDCWD
def stw(stk: List<&2, Tar.Pd>) -> Type:
  match stk:
    case Nil{}:
      Unit
    case Con{Tar.Pd{n, +fd}, t}:
      {U32.is_eq(fd, 4294967295) == False{} : Bool}

# xmut's inside flag for a request at the top's word
def INS_TOP(stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, hne: stw(stk), hgin: ghd(stk, gs), +hg: {T.gw(sg(stk), M.Ps{w, fds}) == True{} : Bool}) -> {T.ins(T.gpath(Tar.m_dir(stop(stk)), gs), M.Ps{w, fds}, Tar.m_dir(stop(stk))) == True{} : Bool}:
  match stk:
    case Nil{}:
      Pk.eq.refl(Fs.cwd(w))
    case Con{Tar.Pd{+n, +fd}, +t}:
      +x = U32.to_nat(fd)
      +p = {n <> spath(t) : List<&2, String>}
      +dr = M.dfd(M.fget(fds, x), Fs.nodes(w))
      +a = T.gok(p, w, dr)
      +b = T.gnot(sg(t), x)
      +cc = T.gw(sg(t), M.Ps{w, fds})
      +ha = F1.andl(a, b, F1.andl(Bool.and(a, b), cc, hg))
      %Equal.sym(Bool, U32.is_eq(fd, 4294967295), False{}, hne) : {T.ins(T.gpath(Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{x}), gs), M.Ps{w, fds}, Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{x})) == True{} : Bool}
      %Equal.sym(Maybe<&2, List<&2, String>>, T.gfind(gs, x), Some{p}, hgin) : {T.ins(_, M.Ps{w, fds}, M.DFd{x}) == True{} : Bool}
      ha

# a safe name changed at the top, not followed: the log stays inside
def MUT_TOP(+stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +gs: List<&2, T.Gh>, +n: String, +fol: Bool, +ms: List<&2, Fs.Mut>, hne: stw(stk), hgin: ghd(stk, gs), +hg: {T.gw(sg(stk), M.Ps{w, fds}) == True{} : Bool}, +hc: {M.safe_c(n) == True{} : Bool}, +hf: {fol == False{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {T.all_inside(T.xmut(M.Ps{w, fds}, gs, Tar.m_dir(stop(stk)), n, fol) <> ms) == True{} : Bool}:
  +d = Tar.m_dir(stop(stk))
  +hi = INS_TOP(stk, w, fds, gs, hne, hgin, hg)
  %Equal.sym(Bool, T.ins(T.gpath(d, gs), M.Ps{w, fds}, d), True{}, hi) : {Bool.and(Bool.and(_, Bool.not(Bool.or(Bool.not(M.safe_c(n)), fol))), T.all_inside(ms)) == True{} : Bool}
  %Equal.sym(Bool, M.safe_c(n), True{}, hc) : {Bool.and(Bool.and(True{}, Bool.not(Bool.or(Bool.not(_), fol))), T.all_inside(ms)) == True{} : Bool}
  %Equal.sym(Bool, fol, False{}, hf) : {Bool.and(Bool.and(True{}, Bool.not(Bool.or(False{}, _))), T.all_inside(ms)) == True{} : Bool}
  hm

# a change logged only when the call succeeded
def XLOG(r: M.Rs, +m: Fs.Mut, +ms: List<&2, Fs.Mut>, +h1: {T.all_inside(m <> ms) == True{} : Bool}, +hm: {T.all_inside(ms) == True{} : Bool}) -> {T.all_inside(T.xlog(r, m, ms)) == True{} : Bool}:
  match r:
    case M.ROk{v}:
      h1
    case M.RErr{e}:
      hm

# The replay's ghosts for the stack
# ---------------------------------

# every stack entry's descriptor has the stack's path as its (newest)
# ghost in the replay
def gin(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>) -> Type:
  match stk:
    case Nil{}:
      Unit
    case Con{Tar.Pd{+n, +fd}, +t}:
      Sigma<&1, &1, {T.gfind(gs, U32.to_nat(fd)) == Some{n <> spath(t)} : Maybe<&2, List<&2, String>>}, e => gin(t, gs)>

def GFR.c(b: Bool, +g: Nat, +p: List<&2, String>, +t: List<&2, T.Gh>, +x: Nat, +f: Nat, +hb: {Nat.is_eq(g, x) == b : Bool}, +hne: {Nat.is_eq(f, x) == False{} : Bool}, +ih: {T.gfind(T.grm(t, x), f) == T.gfind(t, f) : Maybe<&2, List<&2, String>>}) -> {T.gfind(Bool.pick(List<&2, T.Gh>, b, t, T.Gh{g, p} <> T.grm(t, x)), f) == Bool.pick(Maybe<&2, List<&2, String>>, Nat.is_eq(g, f), Some{p}, T.gfind(t, f)) : Maybe<&2, List<&2, String>>}:
  match b:
    case True{}:
      +gx = Pk.eq.true(g, x, hb)
      %Equal.sym(Nat, g, x, gx) : {T.gfind(t, f) == Bool.pick(Maybe<&2, List<&2, String>>, Nat.is_eq(_, f), Some{p}, T.gfind(t, f)) : Maybe<&2, List<&2, String>>}
      %Equal.sym(Bool, Nat.is_eq(x, f), False{}, G.NEQ_SYM(f, x, hne)) : {T.gfind(t, f) == Bool.pick(Maybe<&2, List<&2, String>>, _, Some{p}, T.gfind(t, f)) : Maybe<&2, List<&2, String>>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, List<&2, String>>, T.gfind(T.grm(t, x), f), T.gfind(t, f), ih) : {Bool.pick(Maybe<&2, List<&2, String>>, Nat.is_eq(g, f), Some{p}, _) == Bool.pick(Maybe<&2, List<&2, String>>, Nat.is_eq(g, f), Some{p}, T.gfind(t, f)) : Maybe<&2, List<&2, String>>}
      {==}

# closing another descriptor leaves a ghost's lookup
def GFR(gs: List<&2, T.Gh>, +x: Nat, +f: Nat, +hne: {Nat.is_eq(f, x) == False{} : Bool}) -> {T.gfind(T.grm(gs, x), f) == T.gfind(gs, f) : Maybe<&2, List<&2, String>>}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+g, +p}, +t}:
      GFR.c(Nat.is_eq(g, x), g, p, t, x, f, {==}, hne, GFR(t, x, f, hne))

# a new ghost for a descriptor that is no stack entry's
def GIN_PUSH(stk: List<&2, Tar.Pd>, +v: Nat, +q: List<&2, String>, +gs: List<&2, T.Gh>, +hn: {T.gnot(sg(stk), v) == True{} : Bool}, h: gin(stk, gs)) -> gin(stk, T.Gh{v, q} <> gs):
  match stk, h:
    case Nil{}, u:
      Unit{}
    case Con{Tar.Pd{+n, +fd}, +t}, (e, r):
      +x = U32.to_nat(fd)
      +a = Bool.not(Nat.is_eq(x, v))
      +b = T.gnot(sg(t), v)
      +hx = G.NEQ_SYM(x, v, G.NOTT(Nat.is_eq(x, v), F1.andl(a, b, hn)))
      ({
        %Equal.sym(Bool, Nat.is_eq(v, x), False{}, hx) : {Bool.pick(Maybe<&2, List<&2, String>>, _, Some{q}, T.gfind(gs, x)) == Some{n <> spath(t)} : Maybe<&2, List<&2, String>>}
        e
      : {T.gfind(T.Gh{v, q} <> gs, x) == Some{n <> spath(t)} : Maybe<&2, List<&2, String>>}}, GIN_PUSH(t, v, q, gs, F1.andr(a, b, hn), r))

# a closed descriptor that is no stack entry's
def GIN_RM(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, +v: Nat, +hn: {T.gnot(sg(stk), v) == True{} : Bool}, h: gin(stk, gs)) -> gin(stk, T.grm(gs, v)):
  match stk, h:
    case Nil{}, u:
      Unit{}
    case Con{Tar.Pd{+n, +fd}, +t}, (e, r):
      +x = U32.to_nat(fd)
      +a = Bool.not(Nat.is_eq(x, v))
      +b = T.gnot(sg(t), v)
      +hx = G.NOTT(Nat.is_eq(x, v), F1.andl(a, b, hn))
      (Equal.trans(Maybe<&2, List<&2, String>>, T.gfind(T.grm(gs, v), x), T.gfind(gs, x), Some{n <> spath(t)}, GFR(gs, v, x, hx), e), GIN_RM(t, gs, v, F1.andr(a, b, hn), r))

# a parent opened at the top: its ghost (the replay's newest) is the new
# top's (hv: the machine's word reads back as the model's descriptor)
def GIN_TOP(+stk: List<&2, Tar.Pd>, +h: String, +fd: U32, +v: Nat, +gs: List<&2, T.Gh>, +hv: {U32.to_nat(fd) == v : Nat}, +hn: {T.gnot(sg(stk), v) == True{} : Bool}, hg: gin(stk, gs)) -> gin(Tar.Pd{h, fd} <> stk, T.Gh{v, h <> spath(stk)} <> gs):
  +q = {h <> spath(stk) : List<&2, String>}
  ({
    %Equal.sym(Nat, U32.to_nat(fd), v, hv) : {T.gfind(T.Gh{v, q} <> gs, _) == Some{q} : Maybe<&2, List<&2, String>>}
    %Equal.sym(Bool, Nat.is_eq(v, v), True{}, Pk.eq.refl(v)) : {Bool.pick(Maybe<&2, List<&2, String>>, _, Some{q}, T.gfind(gs, v)) == Some{q} : Maybe<&2, List<&2, String>>}
    {==}
  : {T.gfind(T.Gh{v, q} <> gs, U32.to_nat(fd)) == Some{q} : Maybe<&2, List<&2, String>>}}, GIN_PUSH(stk, v, q, gs, hn, hg))

# the top closed (popped)
def GIN_POP(+n: String, +fd: U32, +t: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, +hn: {T.gnot(sg(t), U32.to_nat(fd)) == True{} : Bool}, h: gin(Tar.Pd{n, fd} <> t, gs)) -> gin(t, T.grm(gs, U32.to_nat(fd))):
  match h:
    case (e, r):
      GIN_RM(t, gs, U32.to_nat(fd), hn, r)
