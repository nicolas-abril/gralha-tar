# fsm.bend's extraction steps over existing directories: descriptors
# (fadd/fset frames), reaching a directory through existing directories
# (CHAIN: chain only opens and closes descriptors, ends at the last
# directory, keeps every descriptor below a bound).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Nat order
# ---------

def LT_NE(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n, 1n+q:
      {==}
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      LT_NE(p, q, h)

def LT_NE2(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n, 1n+q:
      {==}
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      LT_NE2(p, q, h)

def NLT_REFL(a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      NLT_REFL(p)

def NLT_S(a: Nat, N: Nat, +h: {Nat.is_lt(a, N) == False{} : Bool}) -> {Nat.is_lt(1n+a, N) == False{} : Bool}:
  match a, N:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n, 1n+q) == False{} : Bool}, h)
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      NLT_S(p, q, h)

# j < N <= F: j < F
def LT_TR(j: Nat, N: Nat, F: Nat, +h1: {Nat.is_lt(j, N) == True{} : Bool}, +h2: {Nat.is_lt(F, N) == False{} : Bool}) -> {Nat.is_lt(j, F) == True{} : Bool}:
  match j, N, F:
    case j, 0n, F:
      Nt.clash.lt0({Nat.is_lt(j, F) == True{} : Bool}, j, h1)
    case 0n, 1n+n, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n, 1n+n, 1n+f:
      {==}
    case 1n+p, 1n+n, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p, 1n+n, 1n+f:
      LT_TR(p, n, f, h1, h2)

def NLT_RW(+F: Nat, +G: Nat, +N: Nat, +e: {F == G : Nat}, +h: {Nat.is_lt(G, N) == False{} : Bool}) -> {Nat.is_lt(F, N) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(F, N), Nat.is_lt(G, N), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), F, G, e), h)

# Descriptors
# -----------

def FLA(fds: List<&2, M.Fd>, +x: M.Fd) -> {M.flen(M.fadd(fds, x)) == 1n+M.flen(fds) : Nat}:
  match fds:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, M.flen(M.fadd(t, x)), 1n+M.flen(t), FLA(t, x))

def FLS(fds: List<&2, M.Fd>, a: Nat, +x: M.Fd) -> {M.flen(M.fset(fds, a, x)) == M.flen(fds) : Nat}:
  match fds, a:
    case Nil{}, a:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, M.flen(M.fset(t, p, x)), M.flen(t), FLS(t, p, x))

def FGA_EQ(fds: List<&2, M.Fd>, +x: M.Fd) -> {M.fget(M.fadd(fds, x), M.flen(fds)) == x : M.Fd}:
  match fds:
    case Nil{}:
      {==}
    case Con{h, t}:
      FGA_EQ(t, x)

def FGA_LT(fds: List<&2, M.Fd>, j: Nat, +x: M.Fd, +h: {Nat.is_lt(j, M.flen(fds)) == True{} : Bool}) -> {M.fget(M.fadd(fds, x), j) == M.fget(fds, j) : M.Fd}:
  match fds, j:
    case Nil{}, j:
      Nt.clash.lt0({M.fget([x], j) == M.FdNone{} : M.Fd}, j, h)
    case Con{a, t}, 0n:
      {==}
    case Con{a, t}, 1n+q:
      FGA_LT(t, q, x, h)

def FGS_NE(fds: List<&2, M.Fd>, a: Nat, b: Nat, +x: M.Fd, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {M.fget(M.fset(fds, a, x), b) == M.fget(fds, b) : M.Fd}:
  match fds, a, b:
    case Nil{}, a, b:
      {==}
    case Con{y, t}, 0n, 0n:
      Arr.C1.Bool.clash.tf({M.fget(M.fset(Con{y, t}, 0n, x), 0n) == M.fget(Con{y, t}, 0n) : M.Fd}, h)
    case Con{y, t}, 0n, 1n+q:
      {==}
    case Con{y, t}, 1n+p, 0n:
      {==}
    case Con{y, t}, 1n+p, 1n+q:
      FGS_NE(t, p, q, x, h)

def dr_ok(r: M.Dr) -> Bool:
  match r:
    case M.DOk{d}:
      True{}
    case M.DBad{e}:
      False{}

def FD_LT(fds: List<&2, M.Fd>, a: Nat, +ns: List<&2, Fs.Node>, +d: Nat, +h: {M.dfd(M.fget(fds, a), ns) == M.DOk{d} : M.Dr}) -> {Nat.is_lt(a, M.flen(fds)) == True{} : Bool}:
  match fds, a:
    case Nil{}, a:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, 0n) == True{} : Bool}, Equal.cong(M.Dr, Bool, r => dr_ok(r), M.DBad{M.EOther{}}, M.DOk{d}, h))
    case Con{y, t}, 0n:
      {==}
    case Con{y, t}, 1n+q:
      FD_LT(t, q, ns, d, h)

def cl_fds(+fds: List<&2, M.Fd>, d: M.Dir) -> List<&2, M.Fd>:
  match d:
    case M.DCwd{}:
      fds
    case M.DFd{+a}:
      M.fset(fds, a, M.FdNone{})

def CLD(+w: Fs.World, +fds: List<&2, M.Fd>, d: M.Dir) -> {M.close_dir(M.Ps{w, fds}, d) == M.Ps{w, cl_fds(fds, d)} : M.Ps}:
  match d:
    case M.DCwd{}:
      {==}
    case M.DFd{+a}:
      {==}

# a directory argument at or past N (the cwd always)
def dnb(d: M.Dir, +N: Nat) -> Bool:
  match d:
    case M.DCwd{}:
      True{}
    case M.DFd{+a}:
      Bool.not(Nat.is_lt(a, N))

# the descriptors below N kept
def FR(+a: List<&2, M.Fd>, +b: List<&2, M.Fd>, +N: Nat) -> Type:
  @+j: Nat -> @+hj: {Nat.is_lt(j, N) == True{} : Bool} -> {M.fget(b, j) == M.fget(a, j) : M.Fd}

# closing the old directory after opening a new one keeps those below N
def FR1(+fds: List<&2, M.Fd>, d: M.Dir, +x: M.Fd, +N: Nat, +j: Nat, +hN: {Nat.is_lt(M.flen(fds), N) == False{} : Bool}, +hB: {dnb(d, N) == True{} : Bool}, +hj: {Nat.is_lt(j, N) == True{} : Bool}) -> {M.fget(cl_fds(M.fadd(fds, x), d), j) == M.fget(fds, j) : M.Fd}:
  match d:
    case M.DCwd{}:
      FGA_LT(fds, j, x, LT_TR(j, N, M.flen(fds), hj, hN))
    case M.DFd{+a}:
      +hjf = LT_TR(j, N, M.flen(fds), hj, hN)
      +ha = F1.nott(Nat.is_lt(a, N), hB)
      Equal.trans(M.Fd, M.fget(M.fset(M.fadd(fds, x), a, M.FdNone{}), j), M.fget(M.fadd(fds, x), j), M.fget(fds, j),
        FGS_NE(M.fadd(fds, x), a, j, M.FdNone{}, LT_NE2(j, a, LT_TR(j, N, a, hj, ha))),
        FGA_LT(fds, j, x, hjf))

# the new descriptor (at flen(fds)) survives closing the old directory
def FR0(+w: Fs.World, +fds: List<&2, M.Fd>, d: M.Dir, +e: Nat, +x: M.Fd, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{e} : M.Dr}) -> {M.fget(cl_fds(M.fadd(fds, x), d), M.flen(fds)) == x : M.Fd}:
  match d:
    case M.DCwd{}:
      FGA_EQ(fds, x)
    case M.DFd{+a}:
      Equal.trans(M.Fd, M.fget(M.fset(M.fadd(fds, x), a, M.FdNone{}), M.flen(fds)), M.fget(M.fadd(fds, x), M.flen(fds)), x,
        FGS_NE(M.fadd(fds, x), a, M.flen(fds), M.FdNone{}, LT_NE(a, M.flen(fds), FD_LT(fds, a, Fs.nodes(w), e, hD))),
        FGA_EQ(fds, x))

def FLC(+fds: List<&2, M.Fd>, d: M.Dir, +x: M.Fd) -> {M.flen(cl_fds(M.fadd(fds, x), d)) == 1n+M.flen(fds) : Nat}:
  match d:
    case M.DCwd{}:
      FLA(fds, x)
    case M.DFd{+a}:
      Equal.trans(Nat, M.flen(M.fset(M.fadd(fds, x), a, M.FdNone{})), M.flen(M.fadd(fds, x)), 1n+M.flen(fds), FLS(M.fadd(fds, x), a, M.FdNone{}), FLA(fds, x))

# Reaching a directory
# --------------------

# cs leads from directory d to directory e through existing directories
# (good names)
def CP(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat) -> Type:
  match cs:
    case Nil{}:
      {d == e : Nat}
    case Con{c, t}:
      Sigma<&1, &1, Nat, i => Sigma<&1, &1, {M.kfind(M.kids_of(M.nget(ns, d)), c) == Some{i} : Maybe<&2, Nat>}, hk => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks => Sigma<&1, &1, {M.nget(ns, i) == Fs.NDir{m, ks} : Fs.Node}, hn => Sigma<&1, &1, {M.cname_ok(c) == True{} : Bool}, hc => CP(t, ns, i, e)>>>>>>

# what chain ends in: the same world, a directory argument for e, the
# descriptors below N kept
def CR(+ch: M.Ch, +w: Fs.World, +fds: List<&2, M.Fd>, +e: Nat, +N: Nat) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, M.Dir, d2 => Sigma<&1, &1, {ch == M.ChOk{M.Ps{w, fds2}, d2} : M.Ch}, he => Sigma<&1, &1, {M.dres(M.Ps{w, fds2}, d2) == M.DOk{e} : M.Dr}, hd => FR(fds, fds2, N)>>>>

# a step that keeps the descriptors below N, then the rest
def CR_STEP(-ch0: M.Ch, -ch1: M.Ch, +w: Fs.World, +fds: List<&2, M.Fd>, +fds1: List<&2, M.Fd>, +e: Nat, +N: Nat, +E: {ch0 == ch1 : M.Ch}, fr1: FR(fds, fds1, N), r: CR(ch1, w, fds1, e, N)) -> CR(ch0, w, fds, e, N):
  match r:
    case (+fds2, r1):
      match r1:
        case (+d2, r2):
          match r2:
            case (+he, r3):
              match r3:
                case (+hd, fr):
                  (fds2, (d2, (Equal.trans(M.Ch, ch0, ch1, M.ChOk{M.Ps{w, fds2}, d2}, E, he), (hd,
                    +j => +hj => Equal.trans(M.Fd, M.fget(fds2, j), M.fget(fds1, j), M.fget(fds, j), fr(j, hj), fr1(j, hj))))))

def CHAIN.s(+c: String, +t: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: Nat, +e: Nat, +mk: Bool, +N: Nat, +i: Nat, +m: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{p} : M.Dr}, +hN: {Nat.is_lt(M.flen(fds), N) == False{} : Bool}, +hB: {dnb(d, N) == True{} : Bool},
    +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), p)), c) == Some{i} : Maybe<&2, Nat>}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool},
    ih: @+fds1: List<&2, M.Fd> -> @+hD1: {M.dres(M.Ps{w, fds1}, M.DFd{M.flen(fds)}) == M.DOk{i} : M.Dr} -> @+hN1: {Nat.is_lt(M.flen(fds1), N) == False{} : Bool} -> @+hB1: {dnb(M.DFd{M.flen(fds)}, N) == True{} : Bool} -> CR(M.chain(t, M.ChOk{M.Ps{w, fds1}, M.DFd{M.flen(fds)}}, mk), w, fds1, e, N))
    -> CR(M.chain(Con{c, t}, M.ChOk{M.Ps{w, fds}, d}, mk), w, fds, e, N):
  +X = {M.FdOpen{i, False{}, 0n} : M.Fd}
  +fds1 = cl_fds(M.fadd(fds, X), d)
  +ps = {M.Ps{w, fds} : M.Ps}
  # the open: a new descriptor; the old directory closed
  +eo = F2.OPEN_DIR(ps, d, p, c, i, m, ks, hc, hD, hk, hn)
  +e1 = Equal.cong(M.Pr, M.Ch, r => M.chain(t, M.ch_open(r, mk, d, c), mk), M.openat(ps, d, c, M.fl_dir(), 0), M.fd_new(ps, i, False{}), eo)
  +e2 = Equal.cong(M.Ps, M.Ch, q => M.chain(t, M.ChOk{q, M.DFd{M.flen(fds)}}, mk), M.close_dir(M.Ps{w, M.fadd(fds, X)}, d), M.Ps{w, fds1}, CLD(w, M.fadd(fds, X), d))
  +E = Equal.trans(M.Ch, M.chain(Con{c, t}, M.ChOk{ps, d}, mk), M.chain(t, M.ChOk{M.close_dir(M.Ps{w, M.fadd(fds, X)}, d), M.DFd{M.flen(fds)}}, mk), M.chain(t, M.ChOk{M.Ps{w, fds1}, M.DFd{M.flen(fds)}}, mk), e1, e2)
  # the new descriptor names i
  +hf = FR0(w, fds, d, p, X, hD)
  +hi = Equal.cong(Fs.Node, Bool, n => M.is_dir(n), M.nget(Fs.nodes(w), i), Fs.NDir{m, ks}, hn)
  +hD1 = F2.DFD(w, fds1, M.flen(fds), i, False{}, 0n, hf, hi)
  +hl = FLC(fds, d, X)
  +hN1 = NLT_RW(M.flen(fds1), 1n+M.flen(fds), N, hl, NLT_S(M.flen(fds), N, hN))
  +hB1 = Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(M.flen(fds), N), False{}, hN)
  CR_STEP(M.chain(Con{c, t}, M.ChOk{ps, d}, mk), M.chain(t, M.ChOk{M.Ps{w, fds1}, M.DFd{M.flen(fds)}}, mk), w, fds, fds1, e, N, E,
    +j => +hj => FR1(fds, d, X, N, j, hN, hB, hj), ih(fds1, hD1, hN1, hB1))

# CHAIN: from a directory argument for d, cs leading to e: chain opens and
# closes descriptors only, ends at a directory argument for e, and keeps
# the descriptors below N (N at most flen(fds), d at or past N)
def CHAIN(cs: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: Nat, +e: Nat, +mk: Bool, +N: Nat,
    +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{p} : M.Dr}, +hN: {Nat.is_lt(M.flen(fds), N) == False{} : Bool}, +hB: {dnb(d, N) == True{} : Bool}, h: CP(cs, Fs.nodes(w), p, e))
    -> CR(M.chain(cs, M.ChOk{M.Ps{w, fds}, d}, mk), w, fds, e, N):
  match cs:
    case Nil{}:
      (fds, (d, ({==}, (Equal.trans(M.Dr, M.dres(M.Ps{w, fds}, d), M.DOk{p}, M.DOk{e}, hD, Equal.cong(Nat, M.Dr, z => M.DOk{z}, p, e, h)), +j => +hj => {==}))))
    case Con{+c, +t}:
      match h:
        case (+i, h1):
          match h1:
            case (+hk, h2):
              match h2:
                case (+m, h3):
                  match h3:
                    case (+ks, h4):
                      match h4:
                        case (+hn, h5):
                          match h5:
                            case (+hc, hr):
                              CHAIN.s(c, t, w, fds, d, p, e, mk, N, i, m, ks, hD, hN, hB, hk, hn, hc,
                                +fds1 => +hD1 => +hN1 => +hB1 => CHAIN(t, w, fds1, M.DFd{M.flen(fds)}, i, e, mk, N, hD1, hN1, hB1, hr))
