# bridge-cli L10, part 3: cl9's av from rt_ok. The roots' walk (over
# rk(roots, cwd's kids), any fuel) never meets the current directory c and
# only meets nodes below nlen. Kids below nlen: every kid names a node that
# is not free (kids_ok, through nodes_ok's node_ok), and nget past the end
# is free. Never meets c (NOMEET): if the walk below subkids(c) met c at
# depth j, vfull(N, subkids(c)) would give vfull(N - j - 1, subkids(c))
# (DESC, Bool form), and again, down to fuel 0 (AL: no fuel below N
# completes it, by induction on N); fs_ok
# gives vfull(nlen, subkids(c)). The roots' kids are kids of c (MRK), and
# subkids is a sort of the kids (MT_KSORT).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm23.bend as F23
import ./cl9.bend as C9
import ./cl10h.bend as H

# the walk over ks (fuel f) meets c
def meets(+f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat) -> Bool:
  match f, ks:
    case g, Nil{}:
      False{}
    case 0n, Con{k, r}:
      False{}
    case 1n+g, Con{Fs.Kid{n, +i}, r}:
      Bool.or(Bool.or(Nat.is_eq(i, c), meets(g, M.subkids(M.nget(ns, i)), ns, c)), meets(1n+g, r, ns, c))

# every kid names a node that is not free
def nf(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Fs.Kid{n, +i}, t}:
      Bool.and(Bool.not(M.is_free(M.nget(ns, i))), nf(t, ns))

# Bool and Nat
# ------------

def ORF1(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def ORF2(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

def ORFF(+a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  Equal.trans(Bool, Bool.or(a, b), Bool.or(False{}, b), False{}, Equal.cong(Bool, Bool, z => Bool.or(z, b), a, False{}, ha), hb)

def SWAPO(x: Bool, y: Bool, +z: Bool) -> {Bool.or(x, Bool.or(y, z)) == Bool.or(y, Bool.or(x, z)) : Bool}:
  match x, y:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

def EQN(i: Nat, c: Nat, +h: {Nat.is_eq(i, c) == True{} : Bool}) -> {i == c : Nat}:
  match i c:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, EQN(p, q, h))

def SOMEI(+a: Nat, +b: Nat, +h: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, z => M.mdef(z, 0n), Some{a}, Some{b}, h)

# NOMEET
# ------

# some fuel below N completes the walk below c's kids
def ex(N: Nat, +ns: List<&2, Fs.Node>, +c: Nat) -> Bool:
  match N:
    case 0n:
      False{}
    case 1n+(+m):
      Bool.or(M.vfull(m, M.subkids(M.nget(ns, c)), ns), ex(m, ns, c))

# no fuel below N both completes it and has q
def al(+q: Bool, N: Nat, +ns: List<&2, Fs.Node>, +c: Nat) -> Bool:
  match N:
    case 0n:
      True{}
    case 1n+(+m):
      Bool.and(Bool.not(Bool.and(q, M.vfull(m, M.subkids(M.nget(ns, c)), ns))), al(q, m, ns, c))

# DESC: a complete walk over ks (fuel N) that meets c gives a complete walk
# below c's kids with less fuel
def DESC(f: Nat, ks: List<&2, Fs.Kid>, N: Nat, +ns: List<&2, Fs.Node>, +c: Nat)
    -> {Bool.or(Bool.not(Bool.and(meets(f, ks, ns, c), M.vfull(N, ks, ns))), ex(N, ns, c)) == True{} : Bool}:
  match f ks N:
    case g Nil{} N2:
      {==}
    case 0n Con{x, r} N2:
      {==}
    case 1n+(+g) Con{Fs.Kid{n, +i}, +r} 0n:
      H.H0(Bool.or(Bool.or(Nat.is_eq(i, c), meets(g, M.subkids(M.nget(ns, i)), ns, c)), meets(1n+g, r, ns, c)))
    case 1n+(+g) Con{Fs.Kid{n, +i}, +r} 1n+(+m):
      +sk = M.subkids(M.nget(ns, i))
      H.H1(Nat.is_eq(i, c), meets(g, sk, ns, c), meets(1n+g, r, ns, c), M.vfull(m, sk, ns), M.vfull(1n+m, r, ns), M.vfull(m, M.subkids(M.nget(ns, c)), ns), ex(m, ns, c),
        +hx => Equal.cong(Nat, Bool, z => M.vfull(m, M.subkids(M.nget(ns, z)), ns), i, c, EQN(i, c, hx)),
        DESC(g, sk, m, ns, c), DESC(1n+g, r, 1n+m, ns, c))

def XA(+q: Bool, N: Nat, +ns: List<&2, Fs.Node>, +c: Nat) -> {Bool.or(Bool.not(Bool.and(q, ex(N, ns, c))), Bool.not(al(q, N, ns, c))) == True{} : Bool}:
  match N:
    case 0n:
      H.H2b(q)
    case 1n+(+m):
      H.H2(q, M.vfull(m, M.subkids(M.nget(ns, c)), ns), ex(m, ns, c), al(q, m, ns, c), XA(q, m, ns, c))

def AL(+f: Nat, N: Nat, +ns: List<&2, Fs.Node>, +c: Nat) -> {al(meets(f, M.subkids(M.nget(ns, c)), ns, c), N, ns, c) == True{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n+(+m):
      +q = meets(f, M.subkids(M.nget(ns, c)), ns, c)
      H.H3(q, M.vfull(m, M.subkids(M.nget(ns, c)), ns), ex(m, ns, c), al(q, m, ns, c), DESC(f, M.subkids(M.nget(ns, c)), m, ns, c), XA(q, m, ns, c), AL(f, m, ns, c))

# NOMEET: a complete walk below c's kids never meets c
def NOMEET(+f: Nat, +N: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +hv: {M.vfull(N, M.subkids(M.nget(ns, c)), ns) == True{} : Bool})
    -> {meets(f, M.subkids(M.nget(ns, c)), ns, c) == False{} : Bool}:
  +q = meets(f, M.subkids(M.nget(ns, c)), ns, c)
  H.H4(q, M.vfull(N, M.subkids(M.nget(ns, c)), ns), al(q, N, ns, c), hv, AL(f, 1n+N, ns, c))

# meets over sorted kids and over the roots' kids
# ----------------------------------------------

def MK.c(c: Bool, +g: Nat, +n: String, +i: Nat, +hn: String, +hi: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat,
    +ih: {meets(1n+g, M.kins(Fs.Kid{n, i}, t), ns, cd) == Bool.or(Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)), meets(1n+g, t, ns, cd)) : Bool})
    -> {meets(1n+g, Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{n, i} <> (Fs.Kid{hn, hi} <> t), Fs.Kid{hn, hi} <> M.kins(Fs.Kid{n, i}, t)), ns, cd) == Bool.or(Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)), meets(1n+g, Fs.Kid{hn, hi} <> t, ns, cd)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +A = Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd))
      +H = Bool.or(Nat.is_eq(hi, cd), meets(g, M.subkids(M.nget(ns, hi)), ns, cd))
      Equal.trans(Bool, Bool.or(H, meets(1n+g, M.kins(Fs.Kid{n, i}, t), ns, cd)), Bool.or(H, Bool.or(A, meets(1n+g, t, ns, cd))), Bool.or(A, Bool.or(H, meets(1n+g, t, ns, cd))),
        Equal.cong(Bool, Bool, z => Bool.or(H, z), meets(1n+g, M.kins(Fs.Kid{n, i}, t), ns, cd), Bool.or(A, meets(1n+g, t, ns, cd)), ih),
        SWAPO(H, A, meets(1n+g, t, ns, cd)))

def MT_KINS(+g: Nat, +n: String, +i: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat)
    -> {meets(1n+g, M.kins(Fs.Kid{n, i}, xs), ns, cd) == Bool.or(Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)), meets(1n+g, xs, ns, cd)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+hn, +hi}, +t}:
      MK.c(M.sle(n, hn), g, n, i, hn, hi, t, ns, cd, MT_KINS(g, n, i, t, ns, cd))

def MT_KSORT(+g: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat) -> {meets(1n+g, M.ksort(xs), ns, cd) == meets(1n+g, xs, ns, cd) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +A = Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd))
      Equal.trans(Bool, meets(1n+g, M.kins(Fs.Kid{n, i}, M.ksort(t)), ns, cd), Bool.or(A, meets(1n+g, M.ksort(t), ns, cd)), meets(1n+g, Con{Fs.Kid{n, i}, t}, ns, cd),
        MT_KINS(g, n, i, M.ksort(t), ns, cd),
        Equal.cong(Bool, Bool, z => Bool.or(A, z), meets(1n+g, M.ksort(t), ns, cd), meets(1n+g, t, ns, cd), MT_KSORT(g, t, ns, cd)))

def MKF.c(c: Bool, +j: Nat, +t: List<&2, Fs.Kid>, +b: String, +i: Nat, +g: Nat, +ns: List<&2, Fs.Node>, +cd: Nat,
    +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{j}, M.kfind(t, b)) == Some{i} : Maybe<&2, Nat>},
    +hj: {Bool.or(Nat.is_eq(j, cd), meets(g, M.subkids(M.nget(ns, j)), ns, cd)) == False{} : Bool},
    ih: @+h2: {M.kfind(t, b) == Some{i} : Maybe<&2, Nat>} -> {Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)) == False{} : Bool})
    -> {Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)) == False{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)), Bool.or(Nat.is_eq(j, cd), meets(g, M.subkids(M.nget(ns, j)), ns, cd)), False{},
        Equal.cong(Nat, Bool, z => Bool.or(Nat.is_eq(z, cd), meets(g, M.subkids(M.nget(ns, z)), ns, cd)), i, j, Equal.sym(Nat, j, i, SOMEI(j, i, hf))), hj)
    case False{}:
      ih(hf)

# a kid found in a list the walk does not meet c through
def MK(+g: Nat, ks: List<&2, Fs.Kid>, +b: String, +i: Nat, +ns: List<&2, Fs.Node>, +cd: Nat, +h: {meets(1n+g, ks, ns, cd) == False{} : Bool},
    +hf: {M.kfind(ks, b) == Some{i} : Maybe<&2, Nat>}) -> {Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)) == False{} : Bool}:
  match ks:
    case Nil{}:
      F11.MCL({Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)) == False{} : Bool}, i, hf)
    case Con{Fs.Kid{+m, +j}, +t}:
      +A = Bool.or(Nat.is_eq(j, cd), meets(g, M.subkids(M.nget(ns, j)), ns, cd))
      MKF.c(String.eq(m, b), j, t, b, i, g, ns, cd, hf, ORF1(A, meets(1n+g, t, ns, cd), h), +h2 => MK(g, t, b, i, ns, cd, ORF2(A, meets(1n+g, t, ns, cd), h), h2))

def MR.c(m: Maybe<&2, Nat>, +g: Nat, +b: String, +ks: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat, +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>},
    +h: {meets(1n+g, ks, ns, cd) == False{} : Bool}, +hr: {meets(1n+g, r, ns, cd) == False{} : Bool}) -> {meets(1n+g, F23.rk_c(m, b, r), ns, cd) == False{} : Bool}:
  match m:
    case None{}:
      hr
    case Some{+i}:
      ORFF(Bool.or(Nat.is_eq(i, cd), meets(g, M.subkids(M.nget(ns, i)), ns, cd)), meets(1n+g, r, ns, cd), MK(g, ks, b, i, ns, cd, h, hm), hr)

def MRK(+g: Nat, roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat, +h: {meets(1n+g, ks, ns, cd) == False{} : Bool})
    -> {meets(1n+g, F23.rk(roots, ks), ns, cd) == False{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      MR.c(M.kfind(ks, b), g, b, ks, F23.rk(t, ks), ns, cd, {==}, h, MRK(g, t, ks, ns, cd, h))

def M0(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +cd: Nat) -> {meets(0n, ks, ns, cd) == False{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{k, r}:
      {==}

# the roots' walk, any fuel, never meets the current directory c
def MROOTS(f: Nat, +roots: List<&2, String>, +ns: List<&2, Fs.Node>, +cd: Nat, +N: Nat, +hv: {M.vfull(N, M.subkids(M.nget(ns, cd)), ns) == True{} : Bool})
    -> {meets(f, F23.rk(roots, M.kids_of(M.nget(ns, cd))), ns, cd) == False{} : Bool}:
  match f:
    case 0n:
      +ks = M.kids_of(M.nget(ns, cd))
      M0(F23.rk(roots, ks), ns, cd)
    case 1n+(+g):
      +ks = M.kids_of(M.nget(ns, cd))
      MRK(g, roots, ks, ns, cd, Equal.trans(Bool, meets(1n+g, ks, ns, cd), meets(1n+g, M.ksort(ks), ns, cd), False{},
        Equal.sym(Bool, meets(1n+g, M.ksort(ks), ns, cd), meets(1n+g, ks, ns, cd), MT_KSORT(g, ks, ns, cd)), NOMEET(1n+g, N, ns, cd, hv)))

# kids below nlen
# ---------------

def NF_LT(xs: List<&2, Fs.Node>, j: Nat, +h: {M.is_free(M.nget(xs, j)) == False{} : Bool}) -> {Nat.is_lt(j, M.nlen(xs)) == True{} : Bool}:
  match xs, j:
    case Nil{}, j:
      Arr.C1.Bool.clash.tf({Nat.is_lt(j, 0n) == True{} : Bool}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+q:
      NF_LT(t, q, h)

def NOK(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +k: Nat, +rt: Nat, i: Nat, +h: {M.nodes_ok(xs, ns, k, rt) == True{} : Bool}) -> {M.node_ok(M.nget(xs, i), ns) == True{} : Bool}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{+x, +t}, 0n:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      F1.andl(M.node_ok(x, ns), o, F1.andl(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))
    case Con{+x, +t}, 1n+p:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      NOK(t, ns, 1n+k, rt, p, F1.andr(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))

def NOK_KIDS(n: Fs.Node, +ns: List<&2, Fs.Node>, +h: {M.node_ok(n, ns) == True{} : Bool}) -> {M.kids_ok(M.kids_of(n), ns) == True{} : Bool}:
  match n:
    case Fs.NDir{+m, +ks}:
      F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

def KN(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.kids_ok(ks, ns) == True{} : Bool}) -> {nf(ks, ns) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +P = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +Q = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), nf(t, ns), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), F1.andl(P, Q, h)),
        KN(t, ns, F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), F1.andr(P, Q, h))))

def SWAPA(x: Bool, y: Bool, +z: Bool) -> {Bool.and(x, Bool.and(y, z)) == Bool.and(y, Bool.and(x, z)) : Bool}:
  match x, y:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

def NK.c(c: Bool, +n: String, +i: Nat, +hn: String, +hi: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +ih: {nf(M.kins(Fs.Kid{n, i}, t), ns) == Bool.and(Bool.not(M.is_free(M.nget(ns, i))), nf(t, ns)) : Bool})
    -> {nf(Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{n, i} <> (Fs.Kid{hn, hi} <> t), Fs.Kid{hn, hi} <> M.kins(Fs.Kid{n, i}, t)), ns) == Bool.and(Bool.not(M.is_free(M.nget(ns, i))), nf(Fs.Kid{hn, hi} <> t, ns)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +A = Bool.not(M.is_free(M.nget(ns, i)))
      +H = Bool.not(M.is_free(M.nget(ns, hi)))
      Equal.trans(Bool, Bool.and(H, nf(M.kins(Fs.Kid{n, i}, t), ns)), Bool.and(H, Bool.and(A, nf(t, ns))), Bool.and(A, Bool.and(H, nf(t, ns))),
        Equal.cong(Bool, Bool, z => Bool.and(H, z), nf(M.kins(Fs.Kid{n, i}, t), ns), Bool.and(A, nf(t, ns)), ih),
        SWAPA(H, A, nf(t, ns)))

def NF_KINS(+n: String, +i: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>)
    -> {nf(M.kins(Fs.Kid{n, i}, xs), ns) == Bool.and(Bool.not(M.is_free(M.nget(ns, i))), nf(xs, ns)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+hn, +hi}, +t}:
      NK.c(M.sle(n, hn), n, i, hn, hi, t, ns, NF_KINS(n, i, t, ns))

def NF_KSORT(xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> {nf(M.ksort(xs), ns) == nf(xs, ns) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +A = Bool.not(M.is_free(M.nget(ns, i)))
      Equal.trans(Bool, nf(M.kins(Fs.Kid{n, i}, M.ksort(t)), ns), Bool.and(A, nf(M.ksort(t), ns)), nf(Con{Fs.Kid{n, i}, t}, ns),
        NF_KINS(n, i, M.ksort(t), ns),
        Equal.cong(Bool, Bool, z => Bool.and(A, z), nf(M.ksort(t), ns), nf(t, ns), NF_KSORT(t, ns)))

# a node's sorted kids name nodes that are not free
def NF_SUB(+ns: List<&2, Fs.Node>, +rt: Nat, +i: Nat, +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool}) -> {nf(M.subkids(M.nget(ns, i)), ns) == True{} : Bool}:
  +ks = M.kids_of(M.nget(ns, i))
  Equal.trans(Bool, nf(M.ksort(ks), ns), nf(ks, ns), True{}, NF_KSORT(ks, ns), KN(ks, ns, NOK_KIDS(M.nget(ns, i), ns, NOK(ns, ns, 0n, rt, i, hno))))

def NFK.c(c: Bool, +j: Nat, +t: List<&2, Fs.Kid>, +b: String, +i: Nat, +ns: List<&2, Fs.Node>,
    +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{j}, M.kfind(t, b)) == Some{i} : Maybe<&2, Nat>}, +hj: {Bool.not(M.is_free(M.nget(ns, j))) == True{} : Bool},
    ih: @+h2: {M.kfind(t, b) == Some{i} : Maybe<&2, Nat>} -> {Bool.not(M.is_free(M.nget(ns, i))) == True{} : Bool})
    -> {Bool.not(M.is_free(M.nget(ns, i))) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, Bool.not(M.is_free(M.nget(ns, i))), Bool.not(M.is_free(M.nget(ns, j))), True{},
        Equal.cong(Nat, Bool, z => Bool.not(M.is_free(M.nget(ns, z))), i, j, Equal.sym(Nat, j, i, SOMEI(j, i, hf))), hj)
    case False{}:
      ih(hf)

def NFK(ks: List<&2, Fs.Kid>, +b: String, +i: Nat, +ns: List<&2, Fs.Node>, +h: {nf(ks, ns) == True{} : Bool}, +hf: {M.kfind(ks, b) == Some{i} : Maybe<&2, Nat>})
    -> {Bool.not(M.is_free(M.nget(ns, i))) == True{} : Bool}:
  match ks:
    case Nil{}:
      F11.MCL({Bool.not(M.is_free(M.nget(ns, i))) == True{} : Bool}, i, hf)
    case Con{Fs.Kid{+m, +j}, +t}:
      +A = Bool.not(M.is_free(M.nget(ns, j)))
      NFK.c(String.eq(m, b), j, t, b, i, ns, hf, F1.andl(A, nf(t, ns), h), +h2 => NFK(t, b, i, ns, F1.andr(A, nf(t, ns), h), h2))

def NR.c(m: Maybe<&2, Nat>, +b: String, +rest: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>},
    +h: {nf(ks, ns) == True{} : Bool}, +ih: {nf(rest, ns) == True{} : Bool}) -> {nf(F23.rk_c(m, b, rest), ns) == True{} : Bool}:
  match m:
    case None{}:
      ih
    case Some{+i}:
      F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), nf(rest, ns), NFK(ks, b, i, ns, h, hm), ih)

def NF_RK(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {nf(ks, ns) == True{} : Bool}) -> {nf(F23.rk(roots, ks), ns) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      NR.c(M.kfind(ks, b), b, F23.rk(t, ks), ks, ns, {==}, h, NF_RK(t, ks, ns, h))

# av
# --

# a walk whose kids name nodes and which does not meet c avoids c below nlen
def AVM(f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +rt: Nat, +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool},
    +hk: {nf(ks, ns) == True{} : Bool}, +hm: {meets(f, ks, ns, c) == False{} : Bool}) -> {C9.av(f, ks, ns, c, M.nlen(ns)) == True{} : Bool}:
  match f ks:
    case g Nil{}:
      {==}
    case 0n Con{x, r}:
      {==}
    case 1n+(+g) Con{Fs.Kid{n, +i}, +r}:
      +sk = M.subkids(M.nget(ns, i))
      +E = Nat.is_eq(i, c)
      +S = meets(g, sk, ns, c)
      +R = meets(1n+g, r, ns, c)
      +hne = ORF1(E, S, ORF1(Bool.or(E, S), R, hm))
      +hs = ORF2(E, S, ORF1(Bool.or(E, S), R, hm))
      +hr = ORF2(Bool.or(E, S), R, hm)
      +NFI = Bool.not(M.is_free(M.nget(ns, i)))
      +hfi = F1.andl(NFI, nf(r, ns), hk)
      +hkr = F1.andr(NFI, nf(r, ns), hk)
      +hlt = NF_LT(ns, i, C9.NOTT(M.is_free(M.nget(ns, i)), hfi))
      +hn = Equal.cong(Bool, Bool, z => Bool.not(z), E, False{}, hne)
      F11.ANDT(Bool.and(Bool.not(E), Nat.is_lt(i, M.nlen(ns))), Bool.and(C9.av(g, sk, ns, c, M.nlen(ns)), C9.av(1n+g, r, ns, c, M.nlen(ns))),
        F11.ANDT(Bool.not(E), Nat.is_lt(i, M.nlen(ns)), hn, hlt),
        F11.ANDT(C9.av(g, sk, ns, c, M.nlen(ns)), C9.av(1n+g, r, ns, c, M.nlen(ns)), AVM(g, sk, ns, c, rt, hno, NF_SUB(ns, rt, i, hno), hs), AVM(1n+g, r, ns, c, rt, hno, hkr, hr)))

# AVW: in a round-trip world the roots' walk (any fuel) avoids the current
# directory and stays below nlen
def AVW(+f: Nat, +w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {C9.av(f, F23.rk(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), Fs.nodes(w), Fs.cwd(w), M.nlen(Fs.nodes(w))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +cw = Fs.cwd(w)
  +rt = Fs.root(w)
  +nr = M.nget(ns, rt)
  +nc = M.nget(ns, cw)
  +ks = M.kids_of(nc)
  +A = Bool.and(M.is_dir(nr), M.is_dir(nc))
  +V = Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, rt), V)
  +RO = M.roots_ok(roots, ks)
  +hfs = F1.andl(M.fs_ok(w), M.ids_ok(w), F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), RO, h))
  +hB = F1.andr(A, B, hfs)
  +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), V, hB)
  +hvc = F1.andr(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns), F1.andr(M.nodes_ok(ns, ns, 0n, rt), V, hB))
  +hk = NF_RK(roots, ks, ns, KN(ks, ns, NOK_KIDS(nc, ns, NOK(ns, ns, 0n, rt, cw, hno))))
  AVM(f, F23.rk(roots, ks), ns, cw, rt, hno, hk, MROOTS(f, roots, ns, cw, M.nlen(ns), hvc))
