# Paths as a computable predicate and worlds that grow.
# cpb(cs, ns, d, e): cs leads from d to e through existing directories
# (good names), as a Bool; CPB_CP: it gives fsm3's CP. grows(ns, ns2): a
# Bool relation between node lists: every directory stays a directory
# whose names are a prefix of its new names, every other non-free node
# stays a non-free non-directory, the list may get longer. The
# extraction's world changes grow (GROWS_MK, GROWS_ADD, GROWS_DSET), grows
# is transitive (GROWS_TR), and paths (CPB_GROW), names found (NG_KF) and
# kinds (NG_DIR, NG_NF) survive it. Being Bool facts, they can be used at
# every step of an induction (a Pi-typed frame hypothesis cannot).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# Basics
# ------

def NEQ_R(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      NEQ_R(p)

def NEQ_S(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, h)
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({1n+p == 0n : Nat}, h)
    case 1n+p, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, NEQ_S(p, q, h))

def ANDT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, b), a, True{}, ha), hb)

def MCL(-A: Type, +k: Nat, +h: {None{} == Some{k} : Maybe<&2, Nat>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, Nat>, Bool, x => Maybe.is_some(&2, Nat, x), None{}, Some{k}, h))

# a directory node, destructured
def ISD(n: Fs.Node) -> Type:
  Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {n == Fs.NDir{m, ks} : Fs.Node}>>

def DIRV(n: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}) -> ISD(n):
  match n:
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft(ISD(Fs.NReg{m, d}), h)
    case Fs.NDir{+m, +ks}:
      (m, (ks, {==}))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft(ISD(Fs.NSym{m, t}), h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft(ISD(Fs.NFifo{m}), h)
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft(ISD(Fs.NDev{m, b, x, y}), h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(ISD(Fs.NFree{}), h)

# Paths
# -----

# cs leads from d to e through existing directories, good names
def cpb(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat) -> Bool:
  match cs:
    case Nil{}:
      Nat.is_eq(d, e)
    case Con{+c, t}:
      Bool.and(Bool.and(Maybe.is_some(&2, Nat, M.kfind(M.kids_of(M.nget(ns, d)), c)), M.cname_ok(c)), Bool.and(M.is_dir(M.nget(ns, M.mdef(M.kfind(M.kids_of(M.nget(ns, d)), c), 0n))), cpb(t, ns, M.mdef(M.kfind(M.kids_of(M.nget(ns, d)), c), 0n), e)))

def CPB.s(+c: String, +t: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat, +i: Nat,
    +hk: {M.kfind(M.kids_of(M.nget(ns, d)), c) == Some{i} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    dv: ISD(M.nget(ns, i)), r: F3.CP(t, ns, i, e)) -> F3.CP(Con{c, t}, ns, d, e):
  match dv:
    case (+m, dv1):
      match dv1:
        case (+ks, +hn):
          (i, (hk, (m, (ks, (hn, (hc, r))))))

def CPB.k(mb: Maybe<&2, Nat>, +c: String, +t: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat,
    +hm: {M.kfind(M.kids_of(M.nget(ns, d)), c) == mb : Maybe<&2, Nat>},
    +h1: {Maybe.is_some(&2, Nat, mb) == True{} : Bool}, +hc: {M.cname_ok(c) == True{} : Bool},
    +h2: {M.is_dir(M.nget(ns, M.mdef(mb, 0n))) == True{} : Bool}, +h3: {cpb(t, ns, M.mdef(mb, 0n), e) == True{} : Bool},
    ih: @+i: Nat -> @+hi: {cpb(t, ns, i, e) == True{} : Bool} -> F3.CP(t, ns, i, e)) -> F3.CP(Con{c, t}, ns, d, e):
  match mb:
    case None{}:
      Arr.C1.Bool.clash.ft(F3.CP(Con{c, t}, ns, d, e), h1)
    case Some{+i}:
      CPB.s(c, t, ns, d, e, i, hm, hc, DIRV(M.nget(ns, i), h2), ih(i, h3))

# CPB_CP: the Bool path gives CP
def CPB_CP(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat, +h: {cpb(cs, ns, d, e) == True{} : Bool}) -> F3.CP(cs, ns, d, e):
  match cs:
    case Nil{}:
      NEQ_S(d, e, h)
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +I = M.mdef(K, 0n)
      +A = Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c))
      +B = Bool.and(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e))
      +ha = F1.andl(A, B, h)
      +hb = F1.andr(A, B, h)
      CPB.k(K, c, t, ns, d, e, {==}, F1.andl(Maybe.is_some(&2, Nat, K), M.cname_ok(c), ha), F1.andr(Maybe.is_some(&2, Nat, K), M.cname_ok(c), ha),
        F1.andl(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e), hb), F1.andr(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e), hb),
        +i => +hi => CPB_CP(t, ns, i, e, hi))

# Name lists that grow at the end
# -------------------------------

def keq(x: Fs.Kid, y: Fs.Kid) -> Bool:
  match x, y:
    case Fs.Kid{+n, +i}, Fs.Kid{+m, +j}:
      Bool.and(String.eq(n, m), Nat.is_eq(i, j))

# a is a prefix of b
def kpre(a: List<&2, Fs.Kid>, b: List<&2, Fs.Kid>) -> Bool:
  match a, b:
    case Nil{}, y:
      True{}
    case Con{x, t}, Nil{}:
      False{}
    case Con{x, t}, Con{y, u}:
      Bool.and(keq(x, y), kpre(t, u))

def KEQ_R(x: Fs.Kid) -> {keq(x, x) == True{} : Bool}:
  match x:
    case Fs.Kid{+n, +i}:
      ANDT(String.eq(n, n), Nat.is_eq(i, i), F1.seq(n), NEQ_R(i))

def KEQ_TR(x: Fs.Kid, y: Fs.Kid, z: Fs.Kid, +h1: {keq(x, y) == True{} : Bool}, +h2: {keq(y, z) == True{} : Bool}) -> {keq(x, z) == True{} : Bool}:
  match x, y, z:
    case Fs.Kid{+n, +i}, Fs.Kid{+m, +j}, Fs.Kid{+o, +l}:
      +enm = F1.seqs(n, m, F1.andl(String.eq(n, m), Nat.is_eq(i, j), h1))
      +eij = NEQ_S(i, j, F1.andr(String.eq(n, m), Nat.is_eq(i, j), h1))
      +hs = Equal.trans(Bool, String.eq(n, o), String.eq(m, o), True{}, Equal.cong(String, Bool, q => String.eq(q, o), n, m, enm), F1.andl(String.eq(m, o), Nat.is_eq(j, l), h2))
      +hn = Equal.trans(Bool, Nat.is_eq(i, l), Nat.is_eq(j, l), True{}, Equal.cong(Nat, Bool, q => Nat.is_eq(q, l), i, j, eij), F1.andr(String.eq(m, o), Nat.is_eq(j, l), h2))
      ANDT(String.eq(n, o), Nat.is_eq(i, l), hs, hn)

def KPRE_REFL(ks: List<&2, Fs.Kid>) -> {kpre(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ANDT(keq(x, x), kpre(t, t), KEQ_R(x), KPRE_REFL(t))

def KPRE_APP(ks: List<&2, Fs.Kid>, +k: Fs.Kid) -> {kpre(ks, M.kapp(ks, k)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      ANDT(keq(x, x), kpre(t, M.kapp(t, k)), KEQ_R(x), KPRE_APP(t, k))

def KPRE_TR(a: List<&2, Fs.Kid>, b: List<&2, Fs.Kid>, c: List<&2, Fs.Kid>, +h1: {kpre(a, b) == True{} : Bool}, +h2: {kpre(b, c) == True{} : Bool}) -> {kpre(a, c) == True{} : Bool}:
  match a, b, c:
    case Nil{}, y, z:
      {==}
    case Con{x, t}, Nil{}, z:
      Arr.C1.Bool.clash.ft({kpre(Con{x, t}, z) == True{} : Bool}, h1)
    case Con{x, t}, Con{y, u}, Nil{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h2)
    case Con{+x, +t}, Con{+y, +u}, Con{+z, +v}:
      ANDT(keq(x, z), kpre(t, v), KEQ_TR(x, y, z, F1.andl(keq(x, y), kpre(t, u), h1), F1.andl(keq(y, z), kpre(u, v), h2)),
        KPRE_TR(t, u, v, F1.andr(keq(x, y), kpre(t, u), h1), F1.andr(keq(y, z), kpre(u, v), h2)))

def KPK(b: Bool, +i: Nat, +j: Nat, +k: Nat, +A: Maybe<&2, Nat>, +B: Maybe<&2, Nat>, +hij: {i == j : Nat}, +h: {Bool.pick(Maybe<&2, Nat>, b, Some{i}, A) == Some{k} : Maybe<&2, Nat>},
    ih: @+hA: {A == Some{k} : Maybe<&2, Nat>} -> {B == Some{k} : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, b, Some{j}, B) == Some{k} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Equal.trans(Maybe<&2, Nat>, Some{j}, Some{i}, Some{k}, Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, j, i, Equal.sym(Nat, i, j, hij)), h)
    case False{}:
      ih(h)

def KPRE_KF.c(p: Fs.Kid, q: Fs.Kid, +t: List<&2, Fs.Kid>, +u: List<&2, Fs.Kid>, +x: String, +k: Nat,
    +h: {keq(p, q) == True{} : Bool}, +hf: {M.kfind(Con{p, t}, x) == Some{k} : Maybe<&2, Nat>},
    ih: @+hA: {M.kfind(t, x) == Some{k} : Maybe<&2, Nat>} -> {M.kfind(u, x) == Some{k} : Maybe<&2, Nat>}) -> {M.kfind(Con{q, u}, x) == Some{k} : Maybe<&2, Nat>}:
  match p, q:
    case Fs.Kid{+n, +i}, Fs.Kid{+m, +j}:
      +enm = F1.seqs(n, m, F1.andl(String.eq(n, m), Nat.is_eq(i, j), h))
      +eij = NEQ_S(i, j, F1.andr(String.eq(n, m), Nat.is_eq(i, j), h))
      +e1 = Equal.cong(String, Bool, z => String.eq(z, x), m, n, Equal.sym(String, n, m, enm))
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, x), Some{j}, M.kfind(u, x)), Bool.pick(Maybe<&2, Nat>, String.eq(n, x), Some{j}, M.kfind(u, x)), Some{k},
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{j}, M.kfind(u, x)), String.eq(m, x), String.eq(n, x), e1),
        KPK(String.eq(n, x), i, j, k, M.kfind(t, x), M.kfind(u, x), eij, hf, ih))

# a name found in a is found the same in any b that a is a prefix of
def KPRE_KF(a: List<&2, Fs.Kid>, b: List<&2, Fs.Kid>, +x: String, +k: Nat, +h: {kpre(a, b) == True{} : Bool}, +hf: {M.kfind(a, x) == Some{k} : Maybe<&2, Nat>}) -> {M.kfind(b, x) == Some{k} : Maybe<&2, Nat>}:
  match a, b:
    case Nil{}, y:
      MCL({M.kfind(y, x) == Some{k} : Maybe<&2, Nat>}, k, hf)
    case Con{p, t}, Nil{}:
      Arr.C1.Bool.clash.ft({None{} == Some{k} : Maybe<&2, Nat>}, h)
    case Con{+p, +t}, Con{+q, +u}:
      KPRE_KF.c(p, q, t, u, x, k, F1.andl(keq(p, q), kpre(t, u), h), hf, +hA => KPRE_KF(t, u, x, k, F1.andr(keq(p, q), kpre(t, u), h), hA))

# Worlds that grow
# ----------------

def ngrow(a: Fs.Node, +b: Fs.Node) -> Bool:
  match a:
    case Fs.NDir{m, ks}:
      Bool.and(M.is_dir(b), kpre(ks, M.kids_of(b)))
    case Fs.NFree{}:
      True{}
    case _:
      Bool.and(Bool.not(M.is_dir(b)), Bool.not(M.is_free(b)))

def grows(xs: List<&2, Fs.Node>, ys: List<&2, Fs.Node>) -> Bool:
  match xs, ys:
    case Nil{}, y:
      True{}
    case Con{a, t}, Nil{}:
      False{}
    case Con{a, t}, Con{b, u}:
      Bool.and(ngrow(a, b), grows(t, u))

def NGROW_REFL(a: Fs.Node) -> {ngrow(a, a) == True{} : Bool}:
  match a:
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, +ks}:
      ANDT(True{}, kpre(ks, ks), {==}, KPRE_REFL(ks))
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

def NGROW_ADD(a: Fs.Node, +t: U64.U64, +k: Fs.Kid) -> {ngrow(a, M.n_addkid(a, t, k)) == True{} : Bool}:
  match a:
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, +ks}:
      ANDT(True{}, kpre(ks, M.kapp(ks, k)), {==}, KPRE_APP(ks, k))
    case Fs.NSym{m, s}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

def GROWS_REFL(xs: List<&2, Fs.Node>) -> {grows(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      ANDT(ngrow(a, a), grows(t, t), NGROW_REFL(a), GROWS_REFL(t))

def GROWS_APP(xs: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>) -> {grows(xs, M.napp(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      ANDT(ngrow(a, a), grows(t, M.napp(t, ys)), NGROW_REFL(a), GROWS_APP(t, ys))

# one node replaced by one it grows to
def GROWS_SET(xs: List<&2, Fs.Node>, d: Nat, +P: Fs.Node, +h: {ngrow(M.nget(xs, d), P) == True{} : Bool}) -> {grows(xs, M.nset(xs, d, P)) == True{} : Bool}:
  match xs, d:
    case Nil{}, d:
      {==}
    case Con{+a, +t}, 0n:
      ANDT(ngrow(a, P), grows(t, t), h, GROWS_REFL(t))
    case Con{+a, +t}, 1n+(+p):
      ANDT(ngrow(a, a), grows(t, M.nset(t, p, P)), NGROW_REFL(a), GROWS_SET(t, p, P, h))

def GROWS_MKN(ns: List<&2, Fs.Node>, d: Nat, +n: Fs.Node, +t: U64.U64, +k: Fs.Kid) -> {grows(ns, M.nset(M.napp(ns, [n]), d, M.n_addkid(M.nget(ns, d), t, k))) == True{} : Bool}:
  match ns, d:
    case Nil{}, d:
      {==}
    case Con{+a, +r}, 0n:
      ANDT(ngrow(a, M.n_addkid(a, t, k)), grows(r, M.napp(r, [n])), NGROW_ADD(a, t, k), GROWS_APP(r, [n]))
    case Con{+a, +r}, 1n+(+p):
      ANDT(ngrow(a, a), grows(r, M.nset(M.napp(r, [n]), p, M.n_addkid(M.nget(r, p), t, k))), NGROW_REFL(a), GROWS_MKN(r, p, n, t, k))

# the extraction's world changes grow
def GROWS_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {grows(Fs.nodes(w), Fs.nodes(F4.mk(w, d, c, n))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      GROWS_MKN(ns, d, n, t, Fs.Kid{c, M.nlen(ns)})

def GROWS_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {grows(Fs.nodes(w), Fs.nodes(M.addkid(w, d, c, i))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      GROWS_SET(ns, d, M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, i}), NGROW_ADD(M.nget(ns, d), t, Fs.Kid{c, i}))

def GROWS_DSET(w: Fs.World, +i: Nat, +m: Fs.Meta, +m2: Fs.Meta, +ks: List<&2, Fs.Kid>, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node})
    -> {grows(Fs.nodes(w), Fs.nodes(F6.dset(w, i, Fs.NDir{m2, ks}))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +P = {Fs.NDir{m2, ks} : Fs.Node}
      GROWS_SET(ns, i, P, Equal.trans(Bool, ngrow(M.nget(ns, i), P), ngrow(Fs.NDir{m, ks}, P), True{},
        Equal.cong(Fs.Node, Bool, z => ngrow(z, P), M.nget(ns, i), Fs.NDir{m, ks}, hn), ANDT(True{}, kpre(ks, ks), {==}, KPRE_REFL(ks))))

# pointwise
def GROWS_NG(xs: List<&2, Fs.Node>, ys: List<&2, Fs.Node>, j: Nat, +h: {grows(xs, ys) == True{} : Bool}) -> {ngrow(M.nget(xs, j), M.nget(ys, j)) == True{} : Bool}:
  match xs, ys, j:
    case Nil{}, y, j:
      {==}
    case Con{a, t}, Nil{}, j:
      Arr.C1.Bool.clash.ft({ngrow(M.nget(Con{a, t}, j), Fs.NFree{}) == True{} : Bool}, h)
    case Con{+a, +t}, Con{+b, +u}, 0n:
      F1.andl(ngrow(a, b), grows(t, u), h)
    case Con{+a, +t}, Con{+b, +u}, 1n+p:
      GROWS_NG(t, u, p, F1.andr(ngrow(a, b), grows(t, u), h))

def NGT.d(b: Fs.Node, +c: Fs.Node, +ks: List<&2, Fs.Kid>, +h1: {Bool.and(M.is_dir(b), kpre(ks, M.kids_of(b))) == True{} : Bool}, +h2: {ngrow(b, c) == True{} : Bool})
    -> {Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}:
  match b:
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}, h1)
    case Fs.NDir{m, +ks2}:
      ANDT(M.is_dir(c), kpre(ks, M.kids_of(c)), F1.andl(M.is_dir(c), kpre(ks2, M.kids_of(c)), h2),
        KPRE_TR(ks, ks2, M.kids_of(c), F1.andr(True{}, kpre(ks, ks2), h1), F1.andr(M.is_dir(c), kpre(ks2, M.kids_of(c)), h2)))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}, h1)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}, h1)
    case Fs.NDev{m, x, y, z}:
      Arr.C1.Bool.clash.ft({Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}, h1)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Bool.and(M.is_dir(c), kpre(ks, M.kids_of(c))) == True{} : Bool}, h1)

def NGT.n(b: Fs.Node, +c: Fs.Node, +h1: {Bool.and(Bool.not(M.is_dir(b)), Bool.not(M.is_free(b))) == True{} : Bool}, +h2: {ngrow(b, c) == True{} : Bool})
    -> {Bool.and(Bool.not(M.is_dir(c)), Bool.not(M.is_free(c))) == True{} : Bool}:
  match b:
    case Fs.NReg{m, d}:
      h2
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(c)), Bool.not(M.is_free(c))) == True{} : Bool}, h1)
    case Fs.NSym{m, t}:
      h2
    case Fs.NFifo{m}:
      h2
    case Fs.NDev{m, x, y, z}:
      h2
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(c)), Bool.not(M.is_free(c))) == True{} : Bool}, h1)

def NGROW_TR(a: Fs.Node, +b: Fs.Node, +c: Fs.Node, +h1: {ngrow(a, b) == True{} : Bool}, +h2: {ngrow(b, c) == True{} : Bool}) -> {ngrow(a, c) == True{} : Bool}:
  match a:
    case Fs.NReg{m, d}:
      NGT.n(b, c, h1, h2)
    case Fs.NDir{m, +ks}:
      NGT.d(b, c, ks, h1, h2)
    case Fs.NSym{m, t}:
      NGT.n(b, c, h1, h2)
    case Fs.NFifo{m}:
      NGT.n(b, c, h1, h2)
    case Fs.NDev{m, x, y, z}:
      NGT.n(b, c, h1, h2)
    case Fs.NFree{}:
      {==}

def GROWS_TR(xs: List<&2, Fs.Node>, ys: List<&2, Fs.Node>, zs: List<&2, Fs.Node>, +h1: {grows(xs, ys) == True{} : Bool}, +h2: {grows(ys, zs) == True{} : Bool}) -> {grows(xs, zs) == True{} : Bool}:
  match xs, ys, zs:
    case Nil{}, y, z:
      {==}
    case Con{a, t}, Nil{}, z:
      Arr.C1.Bool.clash.ft({grows(Con{a, t}, z) == True{} : Bool}, h1)
    case Con{a, t}, Con{b, u}, Nil{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h2)
    case Con{+a, +t}, Con{+b, +u}, Con{+c, +v}:
      ANDT(ngrow(a, c), grows(t, v), NGROW_TR(a, b, c, F1.andl(ngrow(a, b), grows(t, u), h1), F1.andl(ngrow(b, c), grows(u, v), h2)),
        GROWS_TR(t, u, v, F1.andr(ngrow(a, b), grows(t, u), h1), F1.andr(ngrow(b, c), grows(u, v), h2)))

# What survives growing
# ---------------------

# a name found in a directory is found the same
def NG_KF(a: Fs.Node, +b: Fs.Node, +x: String, +k: Nat, +h: {ngrow(a, b) == True{} : Bool}, +hf: {M.kfind(M.kids_of(a), x) == Some{k} : Maybe<&2, Nat>}) -> {M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}:
  match a:
    case Fs.NReg{m, d}:
      MCL({M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}, k, hf)
    case Fs.NDir{m, +ks}:
      KPRE_KF(ks, M.kids_of(b), x, k, F1.andr(M.is_dir(b), kpre(ks, M.kids_of(b)), h), hf)
    case Fs.NSym{m, t}:
      MCL({M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}, k, hf)
    case Fs.NFifo{m}:
      MCL({M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}, k, hf)
    case Fs.NDev{m, y, z, q}:
      MCL({M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}, k, hf)
    case Fs.NFree{}:
      MCL({M.kfind(M.kids_of(b), x) == Some{k} : Maybe<&2, Nat>}, k, hf)

# a directory stays one
def NG_DIR(a: Fs.Node, +b: Fs.Node, +h: {ngrow(a, b) == True{} : Bool}, +hd: {M.is_dir(a) == True{} : Bool}) -> {M.is_dir(b) == True{} : Bool}:
  match a:
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.is_dir(b) == True{} : Bool}, hd)
    case Fs.NDir{m, +ks}:
      F1.andl(M.is_dir(b), kpre(ks, M.kids_of(b)), h)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.is_dir(b) == True{} : Bool}, hd)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.is_dir(b) == True{} : Bool}, hd)
    case Fs.NDev{m, y, z, q}:
      Arr.C1.Bool.clash.ft({M.is_dir(b) == True{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.is_dir(b) == True{} : Bool}, hd)

# a non-free non-directory stays one
def NG_NF(a: Fs.Node, +b: Fs.Node, +h: {ngrow(a, b) == True{} : Bool}, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool})
    -> {Bool.and(Bool.not(M.is_dir(b)), Bool.not(M.is_free(b))) == True{} : Bool}:
  match a:
    case Fs.NReg{m, d}:
      h
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({Bool.and(Bool.not(M.is_dir(b)), Bool.not(M.is_free(b))) == True{} : Bool}, hd)
    case Fs.NSym{m, t}:
      h
    case Fs.NFifo{m}:
      h
    case Fs.NDev{m, y, z, q}:
      h
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({Bool.and(Bool.not(M.is_dir(b)), Bool.not(M.is_free(b))) == True{} : Bool}, hf)

def CPG.k(mb: Maybe<&2, Nat>, +c: String, +t: List<&2, String>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +d: Nat, +e: Nat,
    +hg: {grows(ns, ns2) == True{} : Bool}, +hm: {M.kfind(M.kids_of(M.nget(ns, d)), c) == mb : Maybe<&2, Nat>},
    +h1: {Maybe.is_some(&2, Nat, mb) == True{} : Bool}, +hc: {M.cname_ok(c) == True{} : Bool},
    +h2: {M.is_dir(M.nget(ns, M.mdef(mb, 0n))) == True{} : Bool}, +h3: {cpb(t, ns, M.mdef(mb, 0n), e) == True{} : Bool},
    ih: @+i: Nat -> @+hi: {cpb(t, ns, i, e) == True{} : Bool} -> {cpb(t, ns2, i, e) == True{} : Bool}) -> {cpb(Con{c, t}, ns2, d, e) == True{} : Bool}:
  match mb:
    case None{}:
      Arr.C1.Bool.clash.ft({cpb(Con{c, t}, ns2, d, e) == True{} : Bool}, h1)
    case Some{+i}:
      +K2 = M.kfind(M.kids_of(M.nget(ns2, d)), c)
      +hk2 = NG_KF(M.nget(ns, d), M.nget(ns2, d), c, i, GROWS_NG(ns, ns2, d, hg), hm)
      +hd2 = NG_DIR(M.nget(ns, i), M.nget(ns2, i), GROWS_NG(ns, ns2, i, hg), h2)
      Equal.trans(Bool, cpb(Con{c, t}, ns2, d, e), Bool.and(Bool.and(True{}, M.cname_ok(c)), Bool.and(M.is_dir(M.nget(ns2, i)), cpb(t, ns2, i, e))), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => Bool.and(Bool.and(Maybe.is_some(&2, Nat, z), M.cname_ok(c)), Bool.and(M.is_dir(M.nget(ns2, M.mdef(z, 0n))), cpb(t, ns2, M.mdef(z, 0n), e))), K2, Some{i}, hk2),
        ANDT(Bool.and(True{}, M.cname_ok(c)), Bool.and(M.is_dir(M.nget(ns2, i)), cpb(t, ns2, i, e)), hc, ANDT(M.is_dir(M.nget(ns2, i)), cpb(t, ns2, i, e), hd2, ih(i, h3))))

# CPB_GROW: a path survives growing
def CPB_GROW(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +d: Nat, +e: Nat, +hg: {grows(ns, ns2) == True{} : Bool}, +h: {cpb(cs, ns, d, e) == True{} : Bool}) -> {cpb(cs, ns2, d, e) == True{} : Bool}:
  match cs:
    case Nil{}:
      h
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +I = M.mdef(K, 0n)
      +A = Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c))
      +B = Bool.and(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e))
      +ha = F1.andl(A, B, h)
      +hb = F1.andr(A, B, h)
      CPG.k(K, c, t, ns, ns2, d, e, hg, {==}, F1.andl(Maybe.is_some(&2, Nat, K), M.cname_ok(c), ha), F1.andr(Maybe.is_some(&2, Nat, K), M.cname_ok(c), ha),
        F1.andl(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e), hb), F1.andr(M.is_dir(M.nget(ns, I)), cpb(t, ns, I, e), hb),
        +i => +hi => CPB_GROW(t, ns, ns2, i, e, hg, hi))
