# bridge-real, layer 18: the stack of held parents and its descriptor words.
# The words of a valid stack (rl4 stk_d) are strictly decreasing from the
# top down and the top one is below a bound B (RL4.sdec(stk, B)): every word
# was the model's next descriptor (flen) when it was pushed, so with B =
# flen(fds) they are distinct and all below flen(fds). The model's
# descriptors only grow (fadd) or are closed in place (fset), so:
#   STK_FR_ADD: a new descriptor leaves stk_d unchanged (words < flen),
#   STK_FR_SET: closing a descriptor at or above sdec's bound likewise,
#   STK_PUSH / SDEC_PUSH: pushing the next descriptor n = flen(fds), open
#     on the kid directory i, keeps stk_d (now i) and sdec (bound 1+n),
#   STK_DRES: the top word (ktop; AT_FDCWD when empty) resolves to the
#     stack's directory,
#   STK_T: a valid stack's tail is valid (with the head's single step).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm3.bend as F3
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./cr5.bend as C5
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl17.bend as RL17
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# Definitions
# -----------

# the top word (AT_FDCWD when nothing is held)
def ktop(stk: List<&2, Tar.Pd>) -> U32:
  match stk:
    case Nil{}:
      4294967295
    case Con{Tar.Pd{n, fd}, t}:
      fd

def XTOP(stk: List<&2, Tar.Pd>, +on: Bool, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>)
    -> {Tar.xs_top(RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)) == ktop(stk) : U32}:
  match stk:
    case Nil{}:
      {==}
    case Con{h, t}:
      match h:
        case Tar.Pd{n, fd}:
          {==}

# Small facts
# -----------

def LT_ASYM(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  Nt.le.nlt(a, b, Nt.lt.succ(a, b, h))

def LT_TRANS(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Nt.ltB(a, b, c, Nt.lt.succ(a, b, h1), h2)

def PK_T(b: Bool, +j: Nat, +d: Nat, +h: {Bool.pick(Maybe<&2, Nat>, b, Some{j}, None{}) == Some{d} : Maybe<&2, Nat>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      F11.MCL({False{} == True{} : Bool}, d, h)

def PK_S(b: Bool, +j: Nat, +d: Nat, +h: {Bool.pick(Maybe<&2, Nat>, b, Some{j}, None{}) == Some{d} : Maybe<&2, Nat>}) -> {j == d : Nat}:
  match b:
    case True{}:
      F16.SOME_INJ(j, d, h)
    case False{}:
      F11.MCL({j == d : Nat}, d, h)

# fd_at says Some d: its directory argument was Some d
def FA_SOME(m: Maybe<&2, Nat>, +fd: U32, +fds: List<&2, M.Fd>, +d: Nat, +h: {RL4.fd_at(m, fd, fds) == Some{d} : Maybe<&2, Nat>}) -> {m == Some{d} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      F11.MCL({None{} == Some{d} : Maybe<&2, Nat>}, d, h)
    case Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, j, d, PK_S(Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(M.fget(fds, U32.to_nat(fd)), j)), j, d, h))

# fd_at(Some d, ..) says Some d: the word is not AT_FDCWD and is open on d
def FA_W(+fd: U32, +fds: List<&2, M.Fd>, +d: Nat, +h: {RL4.fd_at(Some{d}, fd, fds) == Some{d} : Maybe<&2, Nat>}) -> {Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(M.fget(fds, U32.to_nat(fd)), d)) == True{} : Bool}:
  PK_T(Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(M.fget(fds, U32.to_nat(fd)), d)), d, d, h)

# one component resolved: a directory
def TD1.c(C: Bool, +A: Bool, +X: Nat, +ns: List<&2, Fs.Node>, +d: Nat, +hc: {Bool.and(A, M.is_dir(M.nget(ns, X))) == C : Bool}, +h: {Bool.pick(Maybe<&2, Nat>, C, Some{X}, None{}) == Some{d} : Maybe<&2, Nat>}) -> {M.is_dir(M.nget(ns, d)) == True{} : Bool}:
  match C:
    case True{}:
      Equal.trans(Bool, M.is_dir(M.nget(ns, d)), M.is_dir(M.nget(ns, X)), True{},
        Equal.cong(Nat, Bool, z => M.is_dir(M.nget(ns, z)), d, X, Equal.sym(Nat, X, d, F16.SOME_INJ(X, d, h))),
        RL17.AND_R(A, M.is_dir(M.nget(ns, X)), hc))
    case False{}:
      F11.MCL({M.is_dir(M.nget(ns, d)) == True{} : Bool}, d, h)

def TRES1_DIR(+c: String, +ns: List<&2, Fs.Node>, +d2: Nat, +d: Nat, +h: {F16.tres([c], ns, d2) == Some{d} : Maybe<&2, Nat>}) -> {M.is_dir(M.nget(ns, d)) == True{} : Bool}:
  +K = M.kfind(M.kids_of(M.nget(ns, d2)), c)
  +A = Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c))
  +X = M.mdef(K, 0n)
  TD1.c(Bool.and(A, M.is_dir(M.nget(ns, X))), A, X, ns, d, {==}, h)

# a kid directory found: one component resolves to it
def TRES1(+c: String, +ns: List<&2, Fs.Node>, +d: Nat, +i: Nat, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +hk: {M.kfind(M.kids_of(M.nget(ns, d)), c) == Some{i} : Maybe<&2, Nat>}, +hnd: {M.nget(ns, i) == Fs.NDir{mm, ks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {F16.tres([c], ns, d) == Some{i} : Maybe<&2, Nat>}:
  +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
  -P = Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(True{}, True{}), M.is_dir(M.nget(ns, i))), Some{i}, None{})
  +e1 = Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(Maybe.is_some(&2, Nat, z), M.cname_ok(c)), M.is_dir(M.nget(ns, M.mdef(z, 0n)))), F16.tres([], ns, M.mdef(z, 0n)), None{}), K, Some{i}, hk)
  +e2 = Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(True{}, z), M.is_dir(M.nget(ns, i))), Some{i}, None{}), M.cname_ok(c), True{}, hc)
  +e3 = Equal.cong(Fs.Node, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(True{}, True{}), M.is_dir(z)), Some{i}, None{}), M.nget(ns, i), Fs.NDir{mm, ks}, hnd)
  Equal.trans(Maybe<&2, Nat>, F16.tres([c], ns, d), Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(True{}, M.cname_ok(c)), M.is_dir(M.nget(ns, i))), Some{i}, None{}), Some{i}, e1,
    Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(True{}, M.cname_ok(c)), M.is_dir(M.nget(ns, i))), Some{i}, None{}), P, Some{i}, e2, e3))

# an open descriptor on directory d resolves to d
def DFD_IS(f: M.Fd, +ns: List<&2, Fs.Node>, +d: Nat, +h1: {RL4.fd_is(f, d) == True{} : Bool}, +h2: {M.is_dir(M.nget(ns, d)) == True{} : Bool}) -> {M.dfd(f, ns) == M.DOk{d} : M.Dr}:
  match f:
    case M.FdNone{}:
      Arr.C1.Bool.clash.ft({M.DBad{M.EOther{}} == M.DOk{d} : M.Dr}, h1)
    case M.FdOpen{+i, wr, off}:
      +e = F11.NEQ_S(i, d, h1)
      Equal.trans(M.Dr, Bool.pick(M.Dr, M.is_dir(M.nget(ns, i)), M.DOk{i}, M.DBad{M.ENotDir{}}), Bool.pick(M.Dr, M.is_dir(M.nget(ns, d)), M.DOk{d}, M.DBad{M.ENotDir{}}), M.DOk{d},
        Equal.cong(Nat, M.Dr, z => Bool.pick(M.Dr, M.is_dir(M.nget(ns, z)), M.DOk{z}, M.DBad{M.ENotDir{}}), i, d, e),
        Equal.cong(Bool, M.Dr, z => Bool.pick(M.Dr, z, M.DOk{d}, M.DBad{M.ENotDir{}}), M.is_dir(M.nget(ns, d)), True{}, h2))

# A valid stack's tail
# --------------------

def ST(+t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat) -> Type:
  Sigma<&1, &1, Nat, d2 => Sigma<&1, &1, {RL4.stk_d(t, fds, ns, cwd) == Some{d2} : Maybe<&2, Nat>}, e => {RL4.fd_at(F16.tres([n], ns, d2), fd, fds) == Some{d} : Maybe<&2, Nat>}>>

def STK_T.c(m: Maybe<&2, Nat>, +t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    +em: {RL4.stk_d(t, fds, ns, cwd) == m : Maybe<&2, Nat>}, +h: {RL4.pd_d(m, n, fd, fds, ns) == Some{d} : Maybe<&2, Nat>}) -> ST(t, n, fd, fds, ns, cwd, d):
  match m:
    case None{}:
      F11.MCL(ST(t, n, fd, fds, ns, cwd, d), d, h)
    case Some{+d2}:
      (d2, (em, h))

def STK_T(+t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    +h: {RL4.stk_d(Con{Tar.Pd{n, fd}, t}, fds, ns, cwd) == Some{d} : Maybe<&2, Nat>}) -> ST(t, n, fd, fds, ns, cwd, d):
  STK_T.c(RL4.stk_d(t, fds, ns, cwd), t, n, fd, fds, ns, cwd, d, {==}, h)

# The top word resolves to the stack's directory
# ----------------------------------------------

def STK_DRES.c(+t: List<&2, Tar.Pd>, +n: String, +fd: U32, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, r: ST(t, n, fd, fds, Fs.nodes(w), Fs.cwd(w), d))
    -> {M.dres(M.Ps{w, fds}, Tar.m_dir(fd)) == M.DOk{d} : M.Dr}:
  match r:
    case (+d2, r1):
      match r1:
        case (em, +h):
          +ns = Fs.nodes(w)
          +T1 = F16.tres([n], ns, d2)
          +eT = FA_SOME(T1, fd, fds, d, h)
          +h2 = Equal.trans(Maybe<&2, Nat>, RL4.fd_at(Some{d}, fd, fds), RL4.fd_at(T1, fd, fds), Some{d}, Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.fd_at(z, fd, fds), Some{d}, T1, Equal.sym(Maybe<&2, Nat>, T1, Some{d}, eT)), h)
          +hw = FA_W(fd, fds, d, h2)
          +hne = RL17.NOT_T(U32.is_eq(fd, 4294967295), RL17.AND_L(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(M.fget(fds, U32.to_nat(fd)), d), hw))
          +hfi = RL17.AND_R(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(M.fget(fds, U32.to_nat(fd)), d), hw)
          +hdir = TRES1_DIR(n, ns, d2, d, eT)
          Equal.trans(M.Dr, M.dres(M.Ps{w, fds}, Tar.m_dir(fd)), M.dres(M.Ps{w, fds}, M.DFd{U32.to_nat(fd)}), M.DOk{d},
            Equal.cong(Bool, M.Dr, z => M.dres(M.Ps{w, fds}, Bool.pick(M.Dir, z, M.DCwd{}, M.DFd{U32.to_nat(fd)})), U32.is_eq(fd, 4294967295), False{}, hne),
            DFD_IS(M.fget(fds, U32.to_nat(fd)), ns, d, hfi, hdir))

def STK_DRES(stk: List<&2, Tar.Pd>, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +h: {RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)) == Some{d} : Maybe<&2, Nat>})
    -> {M.dres(M.Ps{w, fds}, Tar.m_dir(ktop(stk))) == M.DOk{d} : M.Dr}:
  match stk:
    case Nil{}:
      Equal.cong(Nat, M.Dr, z => M.DOk{z}, Fs.cwd(w), d, F16.SOME_INJ(Fs.cwd(w), d, h))
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          STK_DRES.c(t, n, fd, w, fds, d, STK_T(t, n, fd, fds, Fs.nodes(w), Fs.cwd(w), d, h))

# Descriptors changed elsewhere keep the stack
# --------------------------------------------

def FA_EQ(m: Maybe<&2, Nat>, +fd: U32, +fds: List<&2, M.Fd>, +fds2: List<&2, M.Fd>, +h: {M.fget(fds2, U32.to_nat(fd)) == M.fget(fds, U32.to_nat(fd)) : M.Fd})
    -> {RL4.fd_at(m, fd, fds2) == RL4.fd_at(m, fd, fds) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      Equal.cong(M.Fd, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), RL4.fd_is(z, j)), Some{j}, None{}), M.fget(fds2, U32.to_nat(fd)), M.fget(fds, U32.to_nat(fd)), h)

def PD_EQ(m: Maybe<&2, Nat>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +fds2: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +h: {M.fget(fds2, U32.to_nat(fd)) == M.fget(fds, U32.to_nat(fd)) : M.Fd})
    -> {RL4.pd_d(m, n, fd, fds2, ns) == RL4.pd_d(m, n, fd, fds, ns) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{+d}:
      FA_EQ(F16.tres([n], ns, d), fd, fds, fds2, h)

# one step of the stack, its tail's directory rewritten
def PD_STEP(+m1: Maybe<&2, Nat>, +m2: Maybe<&2, Nat>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +fds2: List<&2, M.Fd>, +ns: List<&2, Fs.Node>,
    +e: {m2 == m1 : Maybe<&2, Nat>}, +h: {M.fget(fds2, U32.to_nat(fd)) == M.fget(fds, U32.to_nat(fd)) : M.Fd})
    -> {RL4.pd_d(m2, n, fd, fds2, ns) == RL4.pd_d(m1, n, fd, fds, ns) : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, RL4.pd_d(m2, n, fd, fds2, ns), RL4.pd_d(m1, n, fd, fds2, ns), RL4.pd_d(m1, n, fd, fds, ns),
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.pd_d(z, n, fd, fds2, ns), m2, m1, e),
    PD_EQ(m1, n, fd, fds, fds2, ns, h))

# a descriptor added (all stack words are below flen(fds))
def STK_FR_ADD(stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +X: M.Fd, +ns: List<&2, Fs.Node>, +cwd: Nat, +B: Nat,
    +h: {RL4.sdec(stk, B) == True{} : Bool}, +hB: {Nat.is_lt(M.flen(fds), B) == False{} : Bool})
    -> {RL4.stk_d(stk, M.fadd(fds, X), ns, cwd) == RL4.stk_d(stk, fds, ns, cwd) : Maybe<&2, Nat>}:
  match stk:
    case Nil{}:
      {==}
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          +k = U32.to_nat(fd)
          +h1 = RL17.AND_L(Nat.is_lt(k, B), RL4.sdec(t, k), h)
          +h2 = RL17.AND_R(Nat.is_lt(k, B), RL4.sdec(t, k), h)
          +hk = F3.LT_TR(k, B, M.flen(fds), h1, hB)
          +ih = STK_FR_ADD(t, fds, X, ns, cwd, k, h2, LT_ASYM(k, M.flen(fds), hk))
          PD_STEP(RL4.stk_d(t, fds, ns, cwd), RL4.stk_d(t, M.fadd(fds, X), ns, cwd), n, fd, fds, M.fadd(fds, X), ns, ih, F3.FGA_LT(fds, k, X, hk))

# a descriptor at or above sdec's bound set (closed)
def STK_FR_SET(stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +a: Nat, +X: M.Fd, +ns: List<&2, Fs.Node>, +cwd: Nat, +B: Nat,
    +h: {RL4.sdec(stk, B) == True{} : Bool}, +hB: {Nat.is_lt(a, B) == False{} : Bool})
    -> {RL4.stk_d(stk, M.fset(fds, a, X), ns, cwd) == RL4.stk_d(stk, fds, ns, cwd) : Maybe<&2, Nat>}:
  match stk:
    case Nil{}:
      {==}
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          +k = U32.to_nat(fd)
          +h1 = RL17.AND_L(Nat.is_lt(k, B), RL4.sdec(t, k), h)
          +h2 = RL17.AND_R(Nat.is_lt(k, B), RL4.sdec(t, k), h)
          +hk = F3.LT_TR(k, B, a, h1, hB)
          +ih = STK_FR_SET(t, fds, a, X, ns, cwd, k, h2, LT_ASYM(k, a, hk))
          PD_STEP(RL4.stk_d(t, fds, ns, cwd), RL4.stk_d(t, M.fset(fds, a, X), ns, cwd), n, fd, fds, M.fset(fds, a, X), ns, ih, F3.FGS_NE(fds, a, k, X, F3.LT_NE2(k, a, hk)))

# a weaker bound
def SDEC_MONO(s: List<&2, Tar.Pd>, +b: Nat, +B: Nat, +h: {RL4.sdec(s, b) == True{} : Bool}, +hb: {Nat.is_lt(B, b) == False{} : Bool}) -> {RL4.sdec(s, B) == True{} : Bool}:
  match s:
    case Nil{}:
      {==}
    case Con{p, +t}:
      match p:
        case Tar.Pd{n, +fd}:
          +k = U32.to_nat(fd)
          +h1 = RL17.AND_L(Nat.is_lt(k, b), RL4.sdec(t, k), h)
          +h2 = RL17.AND_R(Nat.is_lt(k, b), RL4.sdec(t, k), h)
          F11.ANDT(Nat.is_lt(k, B), RL4.sdec(t, k), F3.LT_TR(k, b, B, h1, hb), h2)

# Pushing the next descriptor
# ---------------------------

def SDEC_PUSH(+stk: List<&2, Tar.Pd>, +c: String, +n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(1n+n, U) == True{} : Bool}, +h: {RL4.sdec(stk, n) == True{} : Bool})
    -> {RL4.sdec(Con{Tar.Pd{c, U32.from_nat(n)}, stk}, 1n+n) == True{} : Bool}:
  +e = C5.TN(n, U, eU, hb)
  +W = U32.to_nat(U32.from_nat(n))
  Equal.trans(Bool, Bool.and(Nat.is_lt(W, 1n+n), RL4.sdec(stk, W)), Bool.and(Nat.is_lt(n, 1n+n), RL4.sdec(stk, n)), True{},
    Equal.cong(Nat, Bool, z => Bool.and(Nat.is_lt(z, 1n+n), RL4.sdec(stk, z)), W, n, e),
    F11.ANDT(Nat.is_lt(n, 1n+n), RL4.sdec(stk, n), Nt.lt.self2(n), h))

def STK_PUSH(+stk: List<&2, Tar.Pd>, +c: String, +n: Nat, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat, +i: Nat, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(1n+n, U) == True{} : Bool}, +hn: {M.flen(fds) == n : Nat},
    +hS: {RL4.stk_d(stk, fds, ns, cwd) == Some{d} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, n) == True{} : Bool},
    +hk: {M.kfind(M.kids_of(M.nget(ns, d)), c) == Some{i} : Maybe<&2, Nat>}, +hnd: {M.nget(ns, i) == Fs.NDir{mm, ks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL4.stk_d(Con{Tar.Pd{c, U32.from_nat(n)}, stk}, M.fadd(fds, M.FdOpen{i, False{}, 0n}), ns, cwd) == Some{i} : Maybe<&2, Nat>}:
  +X = {M.FdOpen{i, False{}, 0n} : M.Fd}
  +fds1 = M.fadd(fds, X)
  +W = U32.from_nat(n)
  +hB = Equal.trans(Bool, Nat.is_lt(M.flen(fds), n), Nat.is_lt(n, n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, n), M.flen(fds), n, hn), F3.NLT_REFL(n))
  +e1 = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(stk, fds1, ns, cwd), RL4.stk_d(stk, fds, ns, cwd), Some{d}, STK_FR_ADD(stk, fds, X, ns, cwd, n, hQ, hB), hS)
  +eT = TRES1(c, ns, d, i, mm, ks, hk, hnd, hc)
  +eN = C5.TN(n, U, eU, hb)
  +hf = Equal.trans(M.Fd, M.fget(fds1, U32.to_nat(W)), M.fget(fds1, M.flen(fds)), X,
    Equal.cong(Nat, M.Fd, z => M.fget(fds1, z), U32.to_nat(W), M.flen(fds), Equal.trans(Nat, U32.to_nat(W), n, M.flen(fds), eN, Equal.sym(Nat, M.flen(fds), n, hn))),
    F3.FGA_EQ(fds, X))
  +hne = C5.NE_CWD(n, U, eU, hb)
  -A0 = RL4.pd_d(RL4.stk_d(stk, fds1, ns, cwd), c, W, fds1, ns)
  -A1 = RL4.fd_at(F16.tres([c], ns, d), W, fds1)
  -A2 = Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(U32.is_eq(W, 4294967295)), RL4.fd_is(M.fget(fds1, U32.to_nat(W)), i)), Some{i}, None{})
  -A3 = Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(False{}), RL4.fd_is(X, i)), Some{i}, None{})
  Equal.trans(Maybe<&2, Nat>, A0, A1, Some{i},
    Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.pd_d(z, c, W, fds1, ns), RL4.stk_d(stk, fds1, ns, cwd), Some{d}, e1),
    Equal.trans(Maybe<&2, Nat>, A1, A2, Some{i},
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.fd_at(z, W, fds1), F16.tres([c], ns, d), Some{i}, eT),
      Equal.trans(Maybe<&2, Nat>, A2, Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(False{}), RL4.fd_is(M.fget(fds1, U32.to_nat(W)), i)), Some{i}, None{}), Some{i},
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(z), RL4.fd_is(M.fget(fds1, U32.to_nat(W)), i)), Some{i}, None{}), U32.is_eq(W, 4294967295), False{}, hne),
        Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(False{}), RL4.fd_is(M.fget(fds1, U32.to_nat(W)), i)), Some{i}, None{}), A3, Some{i},
          Equal.cong(M.Fd, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(False{}), RL4.fd_is(z, i)), Some{i}, None{}), M.fget(fds1, U32.to_nat(W)), X, hf),
          Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(False{}), z), Some{i}, None{}), Nat.is_eq(i, i), True{}, F11.NEQ_R(i))))))
