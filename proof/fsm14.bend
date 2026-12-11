# Frames for the simulation: the first L nodes (ntake) survive a change
# at an index >= L and an append (NT_SET, NT_APP, NT_MK, NT_ADD), and
# give back every node below L (NTG); ksort keeps a directory's names
# distinct (KSORT_KD), so the walk meets each name of a directory once.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm11.bend as F11
import ./fsm12.bend as F12
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# The first L nodes
# -----------------

def ntake(L: Nat, xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match L, xs:
    case 0n, xs:
      []
    case 1n+p, Nil{}:
      []
    case 1n+p, Con{h, t}:
      h <> ntake(p, t)

def NTK(L: Nat, xs: List<&2, Fs.Node>, i: Nat, +h: {Nat.is_lt(i, L) == True{} : Bool}) -> {M.nget(ntake(L, xs), i) == M.nget(xs, i) : Fs.Node}:
  match L, xs, i:
    case 0n, xs, i:
      Nt.clash.lt0({M.nget(ntake(0n, xs), i) == M.nget(xs, i) : Fs.Node}, i, h)
    case 1n+p, Nil{}, i:
      {==}
    case 1n+p, Con{x, t}, 0n:
      {==}
    case 1n+p, Con{x, t}, 1n+q:
      NTK(p, t, q, h)

# NTG: lists with the same first L nodes have the same node below L
def NTG(+a: List<&2, Fs.Node>, +b: List<&2, Fs.Node>, +i: Nat, +L: Nat, +e: {ntake(L, a) == ntake(L, b) : List<&2, Fs.Node>}, +h: {Nat.is_lt(i, L) == True{} : Bool}) -> {M.nget(a, i) == M.nget(b, i) : Fs.Node}:
  Equal.trans(Fs.Node, M.nget(a, i), M.nget(ntake(L, a), i), M.nget(b, i), Equal.sym(Fs.Node, M.nget(ntake(L, a), i), M.nget(a, i), NTK(L, a, i, h)),
    Equal.trans(Fs.Node, M.nget(ntake(L, a), i), M.nget(ntake(L, b), i), M.nget(b, i), Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, i), ntake(L, a), ntake(L, b), e), NTK(L, b, i, h)))

def NT_SET(L: Nat, xs: List<&2, Fs.Node>, d: Nat, +x: Fs.Node, +h: {Nat.is_lt(d, L) == False{} : Bool}) -> {ntake(L, M.nset(xs, d, x)) == ntake(L, xs) : List<&2, Fs.Node>}:
  match L, xs, d:
    case 0n, xs, d:
      {==}
    case 1n+p, Nil{}, d:
      {==}
    case 1n+p, Con{y, t}, 0n:
      Arr.C1.Bool.clash.tf({ntake(1n+p, M.nset(Con{y, t}, 0n, x)) == ntake(1n+p, Con{y, t}) : List<&2, Fs.Node>}, h)
    case 1n+p, Con{+y, t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => y <> z, ntake(p, M.nset(t, q, x)), ntake(p, t), NT_SET(p, t, q, x, h))

def NT_APP(L: Nat, xs: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>, +h: {Nat.is_lt(M.nlen(xs), L) == False{} : Bool}) -> {ntake(L, M.napp(xs, ys)) == ntake(L, xs) : List<&2, Fs.Node>}:
  match L, xs:
    case 0n, xs:
      {==}
    case 1n+p, Nil{}:
      Arr.C1.Bool.clash.tf({ntake(1n+p, M.napp(Nil{}, ys)) == ntake(1n+p, Nil{}) : List<&2, Fs.Node>}, h)
    case 1n+p, Con{+y, t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => y <> z, ntake(p, M.napp(t, ys)), ntake(p, t), NT_APP(p, t, ys, h))

# a new node named in a directory at or past L
def NT_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node, +L: Nat, +hd: {Nat.is_lt(d, L) == False{} : Bool}, +hl: {Nat.is_lt(M.nlen(Fs.nodes(w)), L) == False{} : Bool})
    -> {ntake(L, Fs.nodes(F4.mk(w, d, c, n))) == ntake(L, Fs.nodes(w)) : List<&2, Fs.Node>}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +X = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, M.nlen(ns)})
      Equal.trans(List<&2, Fs.Node>, ntake(L, M.nset(M.napp(ns, [n]), d, X)), ntake(L, M.napp(ns, [n])), ntake(L, ns), NT_SET(L, M.napp(ns, [n]), d, X, hd), NT_APP(L, ns, [n], hl))

# a name added in a directory at or past L
def NT_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat, +L: Nat, +hd: {Nat.is_lt(d, L) == False{} : Bool})
    -> {ntake(L, Fs.nodes(M.addkid(w, d, c, i))) == ntake(L, Fs.nodes(w)) : List<&2, Fs.Node>}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      NT_SET(L, ns, d, M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, i}), hd)

# Distinct names stay distinct when sorted
# ----------------------------------------

def SEQ_SYM.c(c: Bool, +a: String, +b: String, +hc: {String.eq(b, a) == c : Bool}, +h: {String.eq(a, b) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +e = F1.seqs(b, a, hc)
      Equal.trans(Bool, True{}, String.eq(a, b), False{},
        Equal.trans(Bool, True{}, String.eq(a, a), String.eq(a, b), Equal.sym(Bool, String.eq(a, a), True{}, F1.seq(a)),
          Equal.cong(String, Bool, z => String.eq(a, z), a, b, Equal.sym(String, b, a, e))), h)
    case False{}:
      {==}

def SEQ_SYM(+a: String, +b: String, +h: {String.eq(a, b) == False{} : Bool}) -> {String.eq(b, a) == False{} : Bool}:
  SEQ_SYM.c(String.eq(b, a), a, b, {==}, h)

def NOTF(+b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), b, False{}, h)

def KFR.c(c: Bool, +m: String, +i: Nat, +ma: String, +ia: Nat, +r: List<&2, Fs.Kid>, +n: String, +hk: {String.eq(m, n) == False{} : Bool},
    +h: {M.kfresh(Fs.Kid{ma, ia} <> r, n) == True{} : Bool},
    ih: @+e: {M.kfresh(r, n) == True{} : Bool} -> {M.kfresh(M.kins(Fs.Kid{m, i}, r), n) == True{} : Bool})
    -> {M.kfresh(Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{m, i} <> (Fs.Kid{ma, ia} <> r), Fs.Kid{ma, ia} <> M.kins(Fs.Kid{m, i}, r)), n) == True{} : Bool}:
  match c:
    case True{}:
      F11.ANDT(Bool.not(String.eq(m, n)), M.kfresh(Fs.Kid{ma, ia} <> r, n), NOTF(String.eq(m, n), hk), h)
    case False{}:
      F11.ANDT(Bool.not(String.eq(ma, n)), M.kfresh(M.kins(Fs.Kid{m, i}, r), n),
        F1.andl(Bool.not(String.eq(ma, n)), M.kfresh(r, n), h), ih(F1.andr(Bool.not(String.eq(ma, n)), M.kfresh(r, n), h)))

def KFR_KINS(k: Fs.Kid, xs: List<&2, Fs.Kid>, +n: String, +hk: {String.eq(M.kname(k), n) == False{} : Bool}, +h: {M.kfresh(xs, n) == True{} : Bool}) -> {M.kfresh(M.kins(k, xs), n) == True{} : Bool}:
  match k:
    case Fs.Kid{+m, +i}:
      match xs:
        case Nil{}:
          F11.ANDT(Bool.not(String.eq(m, n)), True{}, NOTF(String.eq(m, n), hk), {==})
        case Con{Fs.Kid{+ma, +ia}, +r}:
          KFR.c(M.sle(m, ma), m, i, ma, ia, r, n, hk, h, +e => KFR_KINS(Fs.Kid{m, i}, r, n, hk, e))

def KFR_KSORT(xs: List<&2, Fs.Kid>, +n: String, +h: {M.kfresh(xs, n) == True{} : Bool}) -> {M.kfresh(M.ksort(xs), n) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      +hm = F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(t, n), h))
      KFR_KINS(Fs.Kid{m, i}, M.ksort(t), n, hm, KFR_KSORT(t, n, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(t, n), h)))

def KDK.c(c: Bool, +m: String, +i: Nat, +ma: String, +ia: Nat, +r: List<&2, Fs.Kid>,
    +h: {F12.kdist(Fs.Kid{ma, ia} <> r) == True{} : Bool}, +hf: {M.kfresh(Fs.Kid{ma, ia} <> r, m) == True{} : Bool},
    ih: @+e1: {F12.kdist(r) == True{} : Bool} -> @+e2: {M.kfresh(r, m) == True{} : Bool} -> {F12.kdist(M.kins(Fs.Kid{m, i}, r)) == True{} : Bool})
    -> {F12.kdist(Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{m, i} <> (Fs.Kid{ma, ia} <> r), Fs.Kid{ma, ia} <> M.kins(Fs.Kid{m, i}, r))) == True{} : Bool}:
  match c:
    case True{}:
      F11.ANDT(M.kfresh(Fs.Kid{ma, ia} <> r, m), F12.kdist(Fs.Kid{ma, ia} <> r), hf, h)
    case False{}:
      +hma = F1.nott(String.eq(ma, m), F1.andl(Bool.not(String.eq(ma, m)), M.kfresh(r, m), hf))
      +hrm = F1.andr(Bool.not(String.eq(ma, m)), M.kfresh(r, m), hf)
      +hr1 = F1.andl(M.kfresh(r, ma), F12.kdist(r), h)
      +hr2 = F1.andr(M.kfresh(r, ma), F12.kdist(r), h)
      F11.ANDT(M.kfresh(M.kins(Fs.Kid{m, i}, r), ma), F12.kdist(M.kins(Fs.Kid{m, i}, r)),
        KFR_KINS(Fs.Kid{m, i}, r, ma, SEQ_SYM(ma, m, hma), hr1), ih(hr2, hrm))

def KD_KINS(k: Fs.Kid, xs: List<&2, Fs.Kid>, +h: {F12.kdist(xs) == True{} : Bool}, +hf: {M.kfresh(xs, M.kname(k)) == True{} : Bool}) -> {F12.kdist(M.kins(k, xs)) == True{} : Bool}:
  match k:
    case Fs.Kid{+m, +i}:
      match xs:
        case Nil{}:
          {==}
        case Con{Fs.Kid{+ma, +ia}, +r}:
          KDK.c(M.sle(m, ma), m, i, ma, ia, r, h, hf, +e1 => +e2 => KD_KINS(Fs.Kid{m, i}, r, e1, e2))

# KSORT_KD: a directory's sorted names are distinct when its names are
def KSORT_KD(xs: List<&2, Fs.Kid>, +h: {F12.kdist(xs) == True{} : Bool}) -> {F12.kdist(M.ksort(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KD_KINS(Fs.Kid{m, i}, M.ksort(t), KSORT_KD(t, F1.andr(M.kfresh(t, m), F12.kdist(t), h)), KFR_KSORT(t, m, F1.andl(M.kfresh(t, m), F12.kdist(t), h)))
