# bridge-clitgt, part 2: the target facts cl16 needs, per request (tf),
# and the model lemmas that make them from J's parts: a found kid's hit
# is old and not c when the kid is not c (HNK, HNR); a name looked up
# in a directory d is not the archive F when d = c (DNOK: F is fresh in
# c, the name is found there); an open regular file's descriptor (HFDR).
# The roots: the head root b of the scan's roots (roots_ok in c, the run
# invariant) gives tf (ROOTF), its kid not c by the count (NOCR, ct1's
# RH: the roots' walk has at most K entries, b's own walk more if b's
# kid were c). (Hand-written.)
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../core.bend as Tar
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr12.bend as C12
import ./cl9.bend as C9
import ./cl10.bend as C10
import ./cl16.bend as CL16
import ./ct1.bend as T1

# The facts, per request
# ----------------------

# a name looked up in d (no follow): a good name, not the archive in c,
# its hit old and not c
def tn(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Bool:
  Bool.and(M.cname_ok(name), Bool.and(CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name), CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w)))))

# a descriptor's node old and not c
def tfd(+fd: U32, +w: Fs.World, +fds: List<&2, M.Fd>) -> Bool:
  CL16.hfd(M.fget(fds, U32.to_nat(fd)), Fs.cwd(w), M.nlen(Fs.nodes(w)))

# what cl16 needs of a request, in the stdout run's world (w, fds)
def tf(q: Tar.Req, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Bool:
  match q:
    case Tar.QStatAt{+d, +name, +follow}:
      Bool.and(Bool.not(Tar.u_nz(follow)), Bool.pick(Bool, Bool.and(String.is_empty(name), Bool.not(U32.is_eq(d, 4294967295))), tfd(d, w, fds), tn(d, name, w, fds, F)))
    case Tar.QOpenAt{+d, +name, +fl, mode}:
      Bool.and(Bool.not(M.fl_follow(Tar.m_fl(fl))), Bool.and(Bool.not(CL16.flcr(Tar.m_fl(fl))), tn(d, name, w, fds, F)))
    case Tar.QReadLinkAt{+d, +name}:
      tn(d, name, w, fds, F)
    case Tar.QReadDir{+fd}:
      tfd(fd, w, fds)
    case Tar.QPread{+fd, off, a, start, n}:
      tfd(fd, w, fds)
    case _:
      True{}

# tn's parts, as cl16's hypotheses hc, hx, hr
def TNC(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {tn(d, name, w, fds, F) == True{} : Bool}) -> {M.cname_ok(name) == True{} : Bool}:
  F1.andl(M.cname_ok(name), Bool.and(CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name), CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w)))), h)

def TNX(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {tn(d, name, w, fds, F) == True{} : Bool}) -> {CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name) == True{} : Bool}:
  +X = CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name)
  +R = CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w)))
  F1.andl(X, R, F1.andr(M.cname_ok(name), Bool.and(X, R), h))

def TNR(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {tn(d, name, w, fds, F) == True{} : Bool}) -> {CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w))) == True{} : Bool}:
  +X = CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name)
  +R = CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w)))
  F1.andr(X, R, F1.andr(M.cname_ok(name), Bool.and(X, R), h))

def TNI(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +hc: {M.cname_ok(name) == True{} : Bool},
    +hx: {CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name) == True{} : Bool},
    +hr: {CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w))) == True{} : Bool}) -> {tn(d, name, w, fds, F) == True{} : Bool}:
  F11.ANDT(M.cname_ok(name), Bool.and(CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name), CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w)))), hc,
    F11.ANDT(CL16.dno(M.dres(M.Ps{w, fds}, Tar.m_dir(d)), Fs.cwd(w), F, name), CL16.hn(M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w))), hx, hr))

# a good name's lstat: its facts are tn's
def TFS(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {tn(d, name, w, fds, F) == True{} : Bool}) -> {tf(Tar.QStatAt{d, name, 0}, w, fds, F) == True{} : Bool}:
  %Equal.sym(Bool, String.is_empty(name), False{}, F1.cn_ne(name, TNC(d, name, w, fds, F, h))) : {Bool.and(Bool.not(Tar.u_nz(0)), Bool.pick(Bool, Bool.and(_, Bool.not(U32.is_eq(d, 4294967295))), tfd(d, w, fds), tn(d, name, w, fds, F))) == True{} : Bool}
  h

# Hits
# ----

# a found kid other than C
def mne(m: Maybe<&2, Nat>, +C: Nat) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+i}:
      Bool.not(Nat.is_eq(i, C))

def HIT(+ns: List<&2, Fs.Node>, +i: Nat, +C: Nat, +hne: {Nat.is_eq(i, C) == False{} : Bool}, +hf: {M.is_free(M.nget(ns, i)) == False{} : Bool})
    -> {Bool.and(Bool.not(Nat.is_eq(i, C)), Nat.is_lt(i, M.nlen(ns))) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(i, C), False{}, hne) : {Bool.and(Bool.not(_), Nat.is_lt(i, M.nlen(ns))) == True{} : Bool}
  C10.NF_LT(ns, i, hf)

def HNN(n: Fs.Node, +ns: List<&2, Fs.Node>, +i: Nat, +d: Nat, +c: String, +C: Nat, +hn: {M.nget(ns, i) == n : Fs.Node}, +hne: {Nat.is_eq(i, C) == False{} : Bool})
    -> {CL16.hn(F1.rv_lk(M.lk_node(n, i), d, c), C, M.nlen(ns)) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      {==}
    case Fs.NDir{+m, +ks}:
      HIT(ns, i, C, hne, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NDir{m, ks}, hn))
    case Fs.NReg{+m, +dt}:
      HIT(ns, i, C, hne, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NReg{m, dt}, hn))
    case Fs.NSym{+m, +t}:
      HIT(ns, i, C, hne, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NSym{m, t}, hn))
    case Fs.NFifo{+m}:
      HIT(ns, i, C, hne, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NFifo{m}, hn))
    case Fs.NDev{+m, +b, +x, +y}:
      HIT(ns, i, C, hne, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NDev{m, b, x, y}, hn))

def HNK(m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>, +d: Nat, +c: String, +C: Nat, +h: {mne(m, C) == True{} : Bool})
    -> {CL16.hn(F1.rv_lk(M.lk_find(m, ns), d, c), C, M.nlen(ns)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      HNN(M.nget(ns, i), ns, i, d, c, C, {==}, C9.NOTT(Nat.is_eq(i, C), h))

# a good name's hit in d, its kid not c
def HNR(+w: Fs.World, +d: Nat, +name: String, +hc: {M.cname_ok(name) == True{} : Bool}, +h: {mne(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), name), Fs.cwd(w)) == True{} : Bool})
    -> {CL16.hn(M.res(w, d, name, False{}), Fs.cwd(w), M.nlen(Fs.nodes(w))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +m = M.kfind(M.kids_of(M.nget(ns, d)), name)
  Equal.trans(Bool, CL16.hn(M.res(w, d, name, False{}), Fs.cwd(w), M.nlen(ns)), CL16.hn(F1.rv_lk(M.lk_find(m, ns), d, name), Fs.cwd(w), M.nlen(ns)), True{},
    Equal.cong(M.Rv, Bool, r => CL16.hn(r, Fs.cwd(w), M.nlen(ns)), M.res(w, d, name, False{}), F1.rv_lk(M.lk_find(m, ns), d, name), F1.RES(w, d, name, hc)),
    HNK(m, ns, d, name, Fs.cwd(w), h))

# Not the archive
# ---------------

def SN(m: Maybe<&2, Nat>, +h1: {Maybe.is_some(&2, Nat, m) == True{} : Bool}, +h2: {Maybe.is_none(&2, Nat, m) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match m:
    case None{}:
      h1
    case Some{i}:
      h2

def DNF.c(e: Bool, +ks: List<&2, Fs.Kid>, +F: String, +name: String, +he: {String.eq(F, name) == e : Bool},
    +hn: {Maybe.is_none(&2, Nat, M.kfind(ks, F)) == True{} : Bool}, +hs: {Maybe.is_some(&2, Nat, M.kfind(ks, name)) == True{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      +ef = F1.seqs(F, name, he)
      +hn2 = Equal.trans(Bool, Maybe.is_none(&2, Nat, M.kfind(ks, name)), Maybe.is_none(&2, Nat, M.kfind(ks, F)), True{}, Equal.cong(String, Bool, z => Maybe.is_none(&2, Nat, M.kfind(ks, z)), name, F, Equal.sym(String, F, name, ef)), hn)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, SN(M.kfind(ks, name), hs, hn2))

def DNOK.c(e: Bool, +ns: List<&2, Fs.Node>, +d: Nat, +c: Nat, +F: String, +name: String, +he: {Nat.is_eq(d, c) == e : Bool},
    +hn: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, c)), F)) == True{} : Bool}, +hs: {Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, d)), name)) == True{} : Bool})
    -> {Bool.or(Bool.not(e), Bool.not(String.eq(F, name))) == True{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      +ed = C10.EQN(d, c, he)
      +hs2 = Equal.trans(Bool, Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, c)), name)), Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, d)), name)), True{},
        Equal.cong(Nat, Bool, z => Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, z)), name)), c, d, Equal.sym(Nat, d, c, ed)), hs)
      %Equal.sym(Bool, String.eq(F, name), False{}, DNF.c(String.eq(F, name), M.kids_of(M.nget(ns, c)), F, name, {==}, hn, hs2)) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}
      {==}

# a name found in d is not the archive when d = c (F fresh in c)
def DNOK(+ns: List<&2, Fs.Node>, +d: Nat, +c: Nat, +F: String, +name: String,
    +hn: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, c)), F)) == True{} : Bool}, +hs: {Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, d)), name)) == True{} : Bool})
    -> {CL16.dno1(d, c, F, name) == True{} : Bool}:
  DNOK.c(Nat.is_eq(d, c), ns, d, c, F, name, {==}, hn, hs)

# Descriptors
# -----------

# a non-directory is not c
def HNE.c(e: Bool, +ns: List<&2, Fs.Node>, +i: Nat, +c: Nat, +he: {Nat.is_eq(i, c) == e : Bool}, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hr: {M.is_dir(M.nget(ns, i)) == False{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      +ei = C10.EQN(i, c, he)
      Equal.trans(Bool, True{}, M.is_dir(M.nget(ns, i)), False{},
        Equal.trans(Bool, True{}, M.is_dir(M.nget(ns, c)), M.is_dir(M.nget(ns, i)), Equal.sym(Bool, M.is_dir(M.nget(ns, c)), True{}, hd), Equal.cong(Nat, Bool, z => M.is_dir(M.nget(ns, z)), c, i, Equal.sym(Nat, i, c, ei))), hr)

def HNE(+ns: List<&2, Fs.Node>, +i: Nat, +c: Nat, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hr: {M.is_dir(M.nget(ns, i)) == False{} : Bool}) -> {Nat.is_eq(i, c) == False{} : Bool}:
  HNE.c(Nat.is_eq(i, c), ns, i, c, {==}, hd, hr)

# an open descriptor on a regular file (or any non-directory node)
def HFDR(f: M.Fd, +ns: List<&2, Fs.Node>, +c: Nat, +i: Nat, +hf: {f == M.FdOpen{i, False{}, 0n} : M.Fd}, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +hr: {M.is_dir(M.nget(ns, i)) == False{} : Bool}, +hnf: {M.is_free(M.nget(ns, i)) == False{} : Bool}) -> {CL16.hfd(f, c, M.nlen(ns)) == True{} : Bool}:
  %Equal.sym(M.Fd, f, M.FdOpen{i, False{}, 0n}, hf) : {CL16.hfd(_, c, M.nlen(ns)) == True{} : Bool}
  HIT(ns, i, c, HNE(ns, i, c, hd, hr), hnf)

# The roots
# ---------

# one root's walk: its kid's part
def VR1(+w: Fs.World, +b: String, +acc: M.Va, +hc: {M.cname_ok(b) == True{} : Bool})
    -> {C12.ln(M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), acc)) == Nat.add(T1.kcm(M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b), M.nlen(Fs.nodes(w)), Fs.nodes(w)), C12.ln(acc)) : Nat}:
  +ns = Fs.nodes(w)
  +c = Fs.cwd(w)
  +mb = M.kfind(M.kids_of(M.nget(ns, c)), b)
  Equal.trans(Nat, C12.ln(M.vroot(M.res(w, c, b, False{}), True{}, w, M.root_path(b), acc)), C12.ln(M.vroot(F1.rv_lk(M.lk_find(mb, ns), c, b), True{}, w, M.root_path(b), acc)), Nat.add(T1.kcm(mb, M.nlen(ns), ns), C12.ln(acc)),
    Equal.cong(M.Rv, Nat, v => C12.ln(M.vroot(v, True{}, w, M.root_path(b), acc)), M.res(w, c, b, False{}), F1.rv_lk(M.lk_find(mb, ns), c, b), F1.RES(w, c, b, hc)),
    T1.VRK(mb, w, c, b, M.root_path(b), acc))

def NOCR.i(e: Bool, +w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va, +i: Nat,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, b <> rt, mfs, va), +hc: {M.cname_ok(b) == True{} : Bool},
    +hm: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b) == Some{i} : Maybe<&2, Nat>}, +he: {Nat.is_eq(i, Fs.cwd(w)) == e : Bool}) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      match cw:
        case (+eq, +hb):
          +ns = Fs.nodes(w)
          +c = Fs.cwd(w)
          +N = M.nlen(ns)
          +K = T1.kk(w)
          +ei = C10.EQN(i, c, he)
          +V = C4.vks(mfs, w, va)
          +X = C12.ln(V)
          +R = M.vroot(M.res(w, c, b, False{}), True{}, w, M.root_path(b), V)
          +Q = C12.ln(R)
          +RR = C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []}))
          +Ki = T1.cnt(N, M.subkids(M.nget(ns, i)), ns)
          +eK = Equal.cong(Nat, Nat, z => T1.cnt(N, M.subkids(M.nget(ns, z)), ns), i, c, ei)
          +hdi = Equal.trans(Bool, M.is_dir(M.nget(ns, i)), M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Nat, Bool, z => M.is_dir(M.nget(ns, z)), i, c, ei), T1.HD(w, roots0, hrt))
          +eF = T1.NF1(M.nget(ns, i), hdi)
          +q1 = Equal.trans(Nat, Q, Nat.add(T1.kcm(M.kfind(M.kids_of(M.nget(ns, c)), b), N, ns), X), Nat.add(T1.kcm(Some{i}, N, ns), X),
            VR1(w, b, V, hc), Equal.cong(Maybe<&2, Nat>, Nat, z => Nat.add(T1.kcm(z, N, ns), X), M.kfind(M.kids_of(M.nget(ns, c)), b), Some{i}, hm))
          +q2 = Equal.trans(Nat, Nat.add(Nat.add(Ki, T1.nfr(M.nget(ns, i))), X), Nat.add(Nat.add(K, T1.nfr(M.nget(ns, i))), X), Nat.add(Nat.add(K, 1n), X),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, T1.nfr(M.nget(ns, i))), X), Ki, K, eK),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(K, z), X), T1.nfr(M.nget(ns, i)), 1n, eF))
          +q3 = Equal.trans(Nat, Q, Nat.add(Nat.add(K, 1n), X), Nat.add(K, 1n+X), Equal.trans(Nat, Q, Nat.add(T1.kcm(Some{i}, N, ns), X), Nat.add(Nat.add(K, 1n), X), q1, q2), Arr.C4.Nat.add_assoc(K, 1n, X))
          +hKQ = Equal.trans(Bool, Nat.is_lt(K, Q), Nat.is_lt(K, Nat.add(K, 1n+X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), Q, Nat.add(K, 1n+X), q3), T1.LTA(K, X))
          +hRK = Nt.le.rw(C12.ln(M.vroots(rt, True{}, w, R)), RR, K, Equal.cong(M.Va, Nat, v => C12.ln(v), M.vroots(rt, True{}, w, R), M.vroots(roots0, True{}, w, M.Va{[], []}), eq), T1.RH(w, roots0, hrt))
          +hQK = Nt.le.trans(Q, C12.ln(M.vroots(rt, True{}, w, R)), K, C12.VRS_LE(rt, True{}, w, R), hRK)
          +hKK = Nt.LTLE(K, Q, K, hKQ, hQK)
          Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(K, K), True{}, Equal.sym(Bool, Nat.is_lt(K, K), False{}, T1.LTI(K)), hKK))

def NOCR.m(m: Maybe<&2, Nat>, +w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, b <> rt, mfs, va), +hc: {M.cname_ok(b) == True{} : Bool},
    +hm: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b) == m : Maybe<&2, Nat>}) -> {mne(m, Fs.cwd(w)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      %Equal.sym(Bool, Nat.is_eq(i, Fs.cwd(w)), False{}, NOCR.i(Nat.is_eq(i, Fs.cwd(w)), w, roots0, B40, b, rt, mfs, va, i, hrt, cw, hc, hm, {==})) : {Bool.not(_) == True{} : Bool}
      {==}

# the head root's kid is not c (J's CW, rt_ok)
def NOCR(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, b <> rt, mfs, va), +hc: {M.cname_ok(b) == True{} : Bool})
    -> {mne(M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b), Fs.cwd(w)) == True{} : Bool}:
  NOCR.m(M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b), w, roots0, B40, b, rt, mfs, va, hrt, cw, hc, {==})

# ROOTF: sc_root's request QStatAt{-1, b, 0} has its facts. hro: the
# scan's roots are good kids of c, distinct (the run invariant rs);
# hF: the archive's name is fresh in c (tar_cli's arch_ok)
def ROOTF(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, b <> rt, mfs, va),
    +hro: {M.roots_ok(b <> rt, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool},
    +hF: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool})
    -> {tf(Tar.QStatAt{4294967295, b, 0}, w, fds, F) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +c = Fs.cwd(w)
  +ks = M.kids_of(M.nget(ns, c))
  +A = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
  +B = Bool.and(M.sfresh(rt, b), M.roots_ok(rt, ks))
  +ha = F1.andl(A, B, hro)
  +hc = F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha)
  +hs = F1.andr(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha)
  TFS(4294967295, b, w, fds, F, TNI(4294967295, b, w, fds, F, hc, DNOK(ns, c, c, F, b, hF, hs), HNR(w, c, b, hc, NOCR(w, roots0, B40, b, rt, mfs, va, hrt, cw, hc))))
