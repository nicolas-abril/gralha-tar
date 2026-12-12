# bridge-cli L10, part 5: tar c's world with its archive F is a round-trip
# world: rt_ok(W1(w, F, m0, d0), roots) from rt_ok(w, roots), F a good
# name missing from the current directory c, meta_ok(m0) and data_ok(d0)
# (the archive's bytes). ns1 = cl9's node list (F's file appended at
# L = nlen ns, c's names gained Kid{F, L}, c's mtime now).
# - nodes_ok(ns1): NS/NA walk the list: an old node stays good (NODE1: a
#   kid not free in ns is not free in ns1, NFREE1) with the same link count
#   (NL1E: only index L gains a name); c's new node is good (NOKX: m_time
#   keeps meta_ok; KOKA: F is fresh, its node is the file); F's file is
#   good and not a directory.
# - vfull: VF1, a complete walk in ns is complete in ns1 with one level
#   more (at c the extra kid F is a leaf); root and c through a one-kid
#   list.
# - roots_ok: the roots are found before the appended kid (cl11 KFA).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./fsm1.bend as F1
import ./fsm8.bend as F8
import ./fsm11.bend as F11
import ./fsm14.bend as F14
import ./fsm23.bend as F23
import ./cl9.bend as C9
import ./cl10.bend as C10
import ./cl11.bend as C11

# abbreviations: the appended list, the new name, c's new node
def xs(+ns: List<&2, Fs.Node>, +m0: Fs.Meta, +d0: List<&2, U32>) -> List<&2, Fs.Node>:
  M.napp(ns, [Fs.NReg{m0, d0}])

def xn(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>) -> Fs.Node:
  M.n_addkid(M.nget(xs(ns, m0, d0), c), t, Fs.Kid{F, M.nlen(ns)})

# Nat
# ---

def ADDS(a: Nat, +k: Nat) -> {Nat.add(a, 1n+k) == 1n+Nat.add(a, k) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+k), 1n+Nat.add(p, k), ADDS(p, k))

def ADD0(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, ADD0(p))

def NEA(+a: Nat, k: Nat) -> {Nat.is_eq(1n+Nat.add(a, k), k) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_eq(1n+Nat.add(a, 1n+q), 1n+q), Nat.is_eq(1n+Nat.add(a, q), q), False{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(1n+z, 1n+q), Nat.add(a, 1n+q), 1n+Nat.add(a, q), ADDS(a, q)), NEA(a, q))

# k is not L when k + (1 + a) = L
def KNL(+a: Nat, +k: Nat, +L: Nat, +hk: {Nat.add(1n+a, k) == L : Nat}) -> {Nat.is_eq(L, k) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(L, k), Nat.is_eq(1n+Nat.add(a, k), k), False{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, k), L, 1n+Nat.add(a, k), Equal.sym(Nat, Nat.add(1n+a, k), L, hk)), NEA(a, k))

def LTNE2(i: Nat, L: Nat, +h: {Nat.is_lt(i, L) == True{} : Bool}) -> {Nat.is_eq(i, L) == False{} : Bool}:
  match i L:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      LTNE2(p, q, h)

def ISN(m: Maybe<&2, Nat>, +h: {Maybe.is_none(&2, Nat, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{i}:
      Arr.C1.Bool.clash.ft({Some{i} == None{} : Maybe<&2, Nat>}, h)

# Nodes of ns1
# ------------

def DIRX(y: Fs.Node, +t: U64.U64, +k: Fs.Kid) -> {M.is_dir(M.n_addkid(y, t, k)) == M.is_dir(y) : Bool}:
  match y:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, s}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, z}:
      {==}
    case Fs.NFree{}:
      {==}

def CLT(+ns: List<&2, Fs.Node>, +c: Nat, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool}) -> {Nat.is_lt(c, M.nlen(ns)) == True{} : Bool}:
  C10.NF_LT(ns, c, C11.DNF(M.nget(ns, c), hd))

# c's node in the appended list
def EG(+ns: List<&2, Fs.Node>, +c: Nat, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool}) -> {M.nget(xs(ns, m0, d0), c) == M.nget(ns, c) : Fs.Node}:
  F1.ngapp_lt(ns, [Fs.NReg{m0, d0}], c, CLT(ns, c, hd))

def XD(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool})
    -> {M.is_dir(xn(ns, c, F, t, m0, d0)) == M.is_dir(M.nget(ns, c)) : Bool}:
  Equal.trans(Bool, M.is_dir(M.n_addkid(M.nget(xs(ns, m0, d0), c), t, Fs.Kid{F, M.nlen(ns)})), M.is_dir(M.nget(xs(ns, m0, d0), c)), M.is_dir(M.nget(ns, c)),
    DIRX(M.nget(xs(ns, m0, d0), c), t, Fs.Kid{F, M.nlen(ns)}), Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(xs(ns, m0, d0), c), M.nget(ns, c), EG(ns, c, m0, d0, hd)))

# ns1 at c
def NGC(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool})
    -> {M.nget(C9.ns1(ns, c, F, t, m0, d0), c) == xn(ns, c, F, t, m0, d0) : Fs.Node}:
  +hd2 = Equal.trans(Bool, M.is_dir(M.nget(xs(ns, m0, d0), c)), M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(xs(ns, m0, d0), c), M.nget(ns, c), EG(ns, c, m0, d0, hd)), hd)
  C11.NGS(xs(ns, m0, d0), c, xn(ns, c, F, t, m0, d0), hd2)

# ns1 at L: F's file
def NGL(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool})
    -> {M.nget(C9.ns1(ns, c, F, t, m0, d0), M.nlen(ns)) == Fs.NReg{m0, d0} : Fs.Node}:
  Equal.trans(Fs.Node, M.nget(C9.ns1(ns, c, F, t, m0, d0), M.nlen(ns)), M.nget(xs(ns, m0, d0), M.nlen(ns)), Fs.NReg{m0, d0},
    F1.ngs_ne(xs(ns, m0, d0), c, M.nlen(ns), xn(ns, c, F, t, m0, d0), LTNE2(c, M.nlen(ns), CLT(ns, c, hd))), F1.ngapp_len(ns, Fs.NReg{m0, d0}))

# the appended list past L is the old one
def NGA(ns: List<&2, Fs.Node>, +n: Fs.Node, j: Nat, +h: {Nat.is_eq(j, M.nlen(ns)) == False{} : Bool}) -> {M.nget(M.napp(ns, [n]), j) == M.nget(ns, j) : Fs.Node}:
  match ns j:
    case Nil{} 0n:
      Arr.C1.Bool.clash.tf({M.nget(M.napp(Nil{}, [n]), 0n) == M.nget(Nil{}, 0n) : Fs.Node}, h)
    case Nil{} 1n+q:
      {==}
    case Con{x, t} 0n:
      {==}
    case Con{x, +t} 1n+q:
      NGA(t, n, q, h)

def NF1.c(x: Bool, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +j: Nat, +hx: {Nat.is_eq(c, j) == x : Bool}, +h: {M.is_free(M.nget(ns, j)) == False{} : Bool}) -> {M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)) == False{} : Bool}:
  match x:
    case True{}:
      +e = C10.EQN(c, j, hx)
      +X = xn(ns, c, F, t, m0, d0)
      +hX = Equal.trans(Bool, M.is_dir(X), M.is_dir(M.nget(ns, c)), True{}, XD(ns, c, F, t, m0, d0, hd), hd)
      Equal.trans(Bool, M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)), M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), c)), False{},
        Equal.cong(Nat, Bool, z => M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), z)), j, c, Equal.sym(Nat, c, j, e)),
        Equal.trans(Bool, M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), c)), M.is_free(X), False{},
          Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(C9.ns1(ns, c, F, t, m0, d0), c), X, NGC(ns, c, F, t, m0, d0, hd)), C11.DNF(X, hX)))
    case False{}:
      +e = Equal.trans(Fs.Node, M.nget(C9.ns1(ns, c, F, t, m0, d0), j), M.nget(xs(ns, m0, d0), j), M.nget(ns, j),
        F1.ngs_ne(xs(ns, m0, d0), c, j, xn(ns, c, F, t, m0, d0), hx), F1.ngapp_lt(ns, [Fs.NReg{m0, d0}], j, C10.NF_LT(ns, j, h)))
      Equal.trans(Bool, M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)), M.is_free(M.nget(ns, j)), False{},
        Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(C9.ns1(ns, c, F, t, m0, d0), j), M.nget(ns, j), e), h)

# a node not free in ns is not free in ns1
def NFREE1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +j: Nat, +h: {M.is_free(M.nget(ns, j)) == False{} : Bool}) -> {M.is_free(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)) == False{} : Bool}:
  NF1.c(Nat.is_eq(c, j), ns, c, F, t, m0, d0, hd, j, {==}, h)

def DR.c(x: Bool, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +j: Nat, +hx: {Nat.is_eq(c, j) == x : Bool}, +h: {M.is_dir(M.nget(ns, j)) == True{} : Bool}) -> {M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)) == True{} : Bool}:
  match x:
    case True{}:
      +e = C10.EQN(c, j, hx)
      +X = xn(ns, c, F, t, m0, d0)
      Equal.trans(Bool, M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)), M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), c)), True{},
        Equal.cong(Nat, Bool, z => M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), z)), j, c, Equal.sym(Nat, c, j, e)),
        Equal.trans(Bool, M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), c)), M.is_dir(X), True{},
          Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(C9.ns1(ns, c, F, t, m0, d0), c), X, NGC(ns, c, F, t, m0, d0, hd)),
          Equal.trans(Bool, M.is_dir(X), M.is_dir(M.nget(ns, c)), True{}, XD(ns, c, F, t, m0, d0, hd), hd)))
    case False{}:
      +e = Equal.trans(Fs.Node, M.nget(C9.ns1(ns, c, F, t, m0, d0), j), M.nget(xs(ns, m0, d0), j), M.nget(ns, j),
        F1.ngs_ne(xs(ns, m0, d0), c, j, xn(ns, c, F, t, m0, d0), hx), F1.ngapp_lt(ns, [Fs.NReg{m0, d0}], j, CLT(ns, j, h)))
      Equal.trans(Bool, M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)), M.is_dir(M.nget(ns, j)), True{},
        Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(C9.ns1(ns, c, F, t, m0, d0), j), M.nget(ns, j), e), h)

def DIR1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +j: Nat, +h: {M.is_dir(M.nget(ns, j)) == True{} : Bool}) -> {M.is_dir(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)) == True{} : Bool}:
  DR.c(Nat.is_eq(c, j), ns, c, F, t, m0, d0, hd, j, {==}, h)

# Good nodes
# ----------

def KOK1(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +h: {M.kids_ok(ks, ns) == True{} : Bool}) -> {M.kids_ok(ks, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +r}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +P = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +Q = Bool.and(M.kfresh(r, n), M.kids_ok(r, ns))
      +hP = F1.andl(P, Q, h)
      +hQ = F1.andr(P, Q, h)
      +hf = NFREE1(ns, c, F, t, m0, d0, hd, i, F1.nott(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), hP)))
      F11.ANDT(Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(N1, i)))), Bool.and(M.kfresh(r, n), M.kids_ok(r, N1)),
        F11.ANDT(M.cname_ok(n), Bool.not(M.is_free(M.nget(N1, i))), F1.andl(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), hP), F14.NOTF(M.is_free(M.nget(N1, i)), hf)),
        F11.ANDT(M.kfresh(r, n), M.kids_ok(r, N1), F1.andl(M.kfresh(r, n), M.kids_ok(r, ns), hQ), KOK1(r, ns, c, F, t, m0, d0, hd, F1.andr(M.kfresh(r, n), M.kids_ok(r, ns), hQ))))

def NODE1(n: Fs.Node, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +h: {M.node_ok(n, ns) == True{} : Bool}) -> {M.node_ok(n, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match n:
    case Fs.NDir{+m, +ks}:
      F11.ANDT(M.meta_ok(m), M.kids_ok(ks, C9.ns1(ns, c, F, t, m0, d0)), F1.andl(M.meta_ok(m), M.kids_ok(ks, ns), h),
        KOK1(ks, ns, c, F, t, m0, d0, hd, F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), h)))
    case Fs.NReg{m, d}:
      h
    case Fs.NSym{m, s}:
      h
    case Fs.NFifo{m}:
      h
    case Fs.NDev{m, b, x, z}:
      h
    case Fs.NFree{}:
      h

def META(m: Fs.Meta, +t: U64.U64, +h: {M.meta_ok(m) == True{} : Bool}) -> {M.meta_ok(M.m_time(m, t)) == True{} : Bool}:
  match m:
    case Fs.Meta{+md, o, x, u, g}:
      F11.ANDT(U32.is_eq(U32.and(md, 4095), md), U32.is_lt(0, 1000000000), F1.andl(U32.is_eq(U32.and(md, 4095), md), U32.is_lt(x, 1000000000), h), {==})

def KFRA(r: List<&2, Fs.Kid>, +n: String, +F: String, +L: Nat, +h: {M.kfresh(r, n) == True{} : Bool}, +hne: {String.eq(F, n) == False{} : Bool})
    -> {M.kfresh(M.kapp(r, Fs.Kid{F, L}), n) == True{} : Bool}:
  match r:
    case Nil{}:
      F11.ANDT(Bool.not(String.eq(F, n)), True{}, F14.NOTF(String.eq(F, n), hne), {==})
    case Con{Fs.Kid{+m, +i}, +r2}:
      F11.ANDT(Bool.not(String.eq(m, n)), M.kfresh(M.kapp(r2, Fs.Kid{F, L}), n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(r2, n), h),
        KFRA(r2, n, F, L, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(r2, n), h), hne))

def KFN1(c: Bool, +i: Nat, +t: List<&2, Fs.Kid>, +F: String, +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, F)) == None{} : Maybe<&2, Nat>}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      F11.MCL({True{} == False{} : Bool}, i, Equal.sym(Maybe<&2, Nat>, Some{i}, None{}, hf))
    case False{}:
      {==}

def KFN2(c: Bool, +i: Nat, +t: List<&2, Fs.Kid>, +F: String, +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, F)) == None{} : Maybe<&2, Nat>}) -> {M.kfind(t, F) == None{} : Maybe<&2, Nat>}:
  match c:
    case True{}:
      F11.MCL({M.kfind(t, F) == None{} : Maybe<&2, Nat>}, i, Equal.sym(Maybe<&2, Nat>, Some{i}, None{}, hf))
    case False{}:
      hf

# c's names with F appended are good kids in ns1
def KOKA(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +h: {M.kids_ok(ks, ns) == True{} : Bool}, +hf: {M.kfind(ks, F) == None{} : Maybe<&2, Nat>}, +hcF: {M.cname_ok(F) == True{} : Bool})
    -> {M.kids_ok(M.kapp(ks, Fs.Kid{F, M.nlen(ns)}), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match ks:
    case Nil{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +NF = Bool.not(M.is_free(M.nget(N1, M.nlen(ns))))
      F11.ANDT(Bool.and(M.cname_ok(F), NF), Bool.and(True{}, True{}),
        F11.ANDT(M.cname_ok(F), NF, hcF, Equal.cong(Fs.Node, Bool, z => Bool.not(M.is_free(z)), M.nget(N1, M.nlen(ns)), Fs.NReg{m0, d0}, NGL(ns, c, F, t, m0, d0, hd))), {==})
    case Con{Fs.Kid{+n, +i}, +r}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +P = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +Q = Bool.and(M.kfresh(r, n), M.kids_ok(r, ns))
      +hP = F1.andl(P, Q, h)
      +hQ = F1.andr(P, Q, h)
      +hne = F14.SEQ_SYM(n, F, KFN1(String.eq(n, F), i, r, F, hf))
      +hf2 = NFREE1(ns, c, F, t, m0, d0, hd, i, F1.nott(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), hP)))
      +K : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
      F11.ANDT(Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(N1, i)))), Bool.and(M.kfresh(M.kapp(r, K), n), M.kids_ok(M.kapp(r, K), N1)),
        F11.ANDT(M.cname_ok(n), Bool.not(M.is_free(M.nget(N1, i))), F1.andl(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), hP), F14.NOTF(M.is_free(M.nget(N1, i)), hf2)),
        F11.ANDT(M.kfresh(M.kapp(r, K), n), M.kids_ok(M.kapp(r, K), N1), KFRA(r, n, F, M.nlen(ns), F1.andl(M.kfresh(r, n), M.kids_ok(r, ns), hQ), hne),
          KOKA(r, ns, c, F, t, m0, d0, hd, F1.andr(M.kfresh(r, n), M.kids_ok(r, ns), hQ), KFN2(String.eq(n, F), i, r, F, hf), hcF)))

# c's new node is good
def NOKX(y: Fs.Node, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +hy: {M.node_ok(y, ns) == True{} : Bool}, +hdy: {M.is_dir(y) == True{} : Bool}, +hf: {M.kfind(M.kids_of(y), F) == None{} : Maybe<&2, Nat>}, +hcF: {M.cname_ok(F) == True{} : Bool})
    -> {M.node_ok(M.n_addkid(y, t, Fs.Kid{F, M.nlen(ns)}), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match y:
    case Fs.NDir{+m, +ks}:
      F11.ANDT(M.meta_ok(M.m_time(m, t)), M.kids_ok(M.kapp(ks, Fs.Kid{F, M.nlen(ns)}), C9.ns1(ns, c, F, t, m0, d0)), META(m, t, F1.andl(M.meta_ok(m), M.kids_ok(ks, ns), hy)),
        KOKA(ks, ns, c, F, t, m0, d0, hd, F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), hy), hf, hcF))
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.node_ok(Fs.NReg{m, d}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, hdy)
    case Fs.NSym{m, s}:
      Arr.C1.Bool.clash.ft({M.node_ok(Fs.NSym{m, s}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, hdy)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.node_ok(Fs.NFifo{m}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, hdy)
    case Fs.NDev{m, b, x, z}:
      Arr.C1.Bool.clash.ft({M.node_ok(Fs.NDev{m, b, x, z}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, hdy)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.node_ok(Fs.NFree{}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, hdy)

# link counts: only L gains a name
def NL1E(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +k: Nat, +hk: {Nat.is_eq(M.nlen(ns), k) == False{} : Bool})
    -> {M.nlink(C9.ns1(ns, c, F, t, m0, d0), k) == M.nlink(ns, k) : Nat}:
  Equal.trans(Nat, M.nlink(C9.ns1(ns, c, F, t, m0, d0), k), M.nlink(xs(ns, m0, d0), k), M.nlink(ns, k),
    C9.NLS(xs(ns, m0, d0), c, xn(ns, c, F, t, m0, d0), k, C9.KX(M.nget(xs(ns, m0, d0), c), t, F, M.nlen(ns), k, hk)), C9.NLA(ns, m0, d0, k))

# one old node at index k (not L) in ns1: (node_ok, link bound) kept; dx: the node's directory flag as y's
def HEAD(+y: Fs.Node, +h0: Fs.Node, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +k: Nat, +rt: Nat,
    +hk: {Nat.is_eq(M.nlen(ns), k) == False{} : Bool}, +hyo: {M.node_ok(y, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, +dx: {M.is_dir(y) == M.is_dir(h0) : Bool},
    +h: {Bool.and(M.node_ok(h0, ns), Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))) == True{} : Bool})
    -> {Bool.and(M.node_ok(y, C9.ns1(ns, c, F, t, m0, d0)), Bool.or(Bool.not(M.is_dir(y)), Nat.is_lt(M.nlink(C9.ns1(ns, c, F, t, m0, d0), k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))) == True{} : Bool}:
  +N1 = C9.ns1(ns, c, F, t, m0, d0)
  +lim = Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)
  +O = Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(ns, k), lim))
  +hO = F1.andr(M.node_ok(h0, ns), O, h)
  +e1 = Equal.cong(Bool, Bool, z => Bool.or(Bool.not(z), Nat.is_lt(M.nlink(N1, k), lim)), M.is_dir(y), M.is_dir(h0), dx)
  +e2 = Equal.cong(Nat, Bool, z => Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(z, lim)), M.nlink(N1, k), M.nlink(ns, k), NL1E(ns, c, F, t, m0, d0, k, hk))
  F11.ANDT(M.node_ok(y, N1), Bool.or(Bool.not(M.is_dir(y)), Nat.is_lt(M.nlink(N1, k), lim)), hyo,
    Equal.trans(Bool, Bool.or(Bool.not(M.is_dir(y)), Nat.is_lt(M.nlink(N1, k), lim)), Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(N1, k), lim)), True{}, e1,
      Equal.trans(Bool, Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(N1, k), lim)), O, True{}, e2, hO)))

# the list after c: old nodes, then F's file
def NA(ys: List<&2, Fs.Node>, +k: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +rt: Nat, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +hk: {Nat.add(M.nlen(ys), k) == M.nlen(ns) : Nat}, +h: {M.nodes_ok(ys, ns, k, rt) == True{} : Bool}, +hn: {M.node_ok(Fs.NReg{m0, d0}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool})
    -> {M.nodes_ok(M.napp(ys, [Fs.NReg{m0, d0}]), C9.ns1(ns, c, F, t, m0, d0), k, rt) == True{} : Bool}:
  match ys:
    case Nil{}:
      +A = M.node_ok(Fs.NReg{m0, d0}, C9.ns1(ns, c, F, t, m0, d0))
      F11.ANDT(Bool.and(A, True{}), True{}, F11.ANDT(A, True{}, hn, {==}), {==})
    case Con{+h0, +r}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +O = Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      +hk2 = Equal.trans(Nat, Nat.add(M.nlen(r), 1n+k), 1n+Nat.add(M.nlen(r), k), M.nlen(ns), ADDS(M.nlen(r), k), hk)
      +hh = F1.andl(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h)
      +H = HEAD(h0, h0, ns, c, F, t, m0, d0, k, rt, KNL(M.nlen(r), k, M.nlen(ns), hk), NODE1(h0, ns, c, F, t, m0, d0, hd, F1.andl(M.node_ok(h0, ns), O, hh)), {==}, hh)
      F11.ANDT(Bool.and(M.node_ok(h0, N1), Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(N1, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))), M.nodes_ok(M.napp(r, [Fs.NReg{m0, d0}]), N1, 1n+k, rt),
        H, NA(r, 1n+k, ns, c, F, t, m0, d0, rt, hd, hk2, F1.andr(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h), hn))

# the whole list: old nodes, c's new node at c, the rest
def NS(ys: List<&2, Fs.Node>, cc: Nat, +k: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +rt: Nat, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +x: Fs.Node, +hdy: {M.is_dir(M.nget(ys, cc)) == True{} : Bool}, +hxo: {M.node_ok(x, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, +hxd: {M.is_dir(x) == M.is_dir(M.nget(ys, cc)) : Bool},
    +hk: {Nat.add(M.nlen(ys), k) == M.nlen(ns) : Nat}, +h: {M.nodes_ok(ys, ns, k, rt) == True{} : Bool}, +hn: {M.node_ok(Fs.NReg{m0, d0}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool})
    -> {M.nodes_ok(M.nset(M.napp(ys, [Fs.NReg{m0, d0}]), cc, x), C9.ns1(ns, c, F, t, m0, d0), k, rt) == True{} : Bool}:
  match ys cc:
    case Nil{} cc2:
      Arr.C1.Bool.clash.ft({M.nodes_ok(M.nset(M.napp(Nil{}, [Fs.NReg{m0, d0}]), cc2, x), C9.ns1(ns, c, F, t, m0, d0), k, rt) == True{} : Bool}, hdy)
    case Con{+h0, +r} 0n:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +O = Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      +hk2 = Equal.trans(Nat, Nat.add(M.nlen(r), 1n+k), 1n+Nat.add(M.nlen(r), k), M.nlen(ns), ADDS(M.nlen(r), k), hk)
      +hh = F1.andl(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h)
      +H = HEAD(x, h0, ns, c, F, t, m0, d0, k, rt, KNL(M.nlen(r), k, M.nlen(ns), hk), hxo, hxd, hh)
      F11.ANDT(Bool.and(M.node_ok(x, N1), Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(N1, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))), M.nodes_ok(M.napp(r, [Fs.NReg{m0, d0}]), N1, 1n+k, rt),
        H, NA(r, 1n+k, ns, c, F, t, m0, d0, rt, hd, hk2, F1.andr(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h), hn))
    case Con{+h0, +r} 1n+(+q):
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +O = Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      +hk2 = Equal.trans(Nat, Nat.add(M.nlen(r), 1n+k), 1n+Nat.add(M.nlen(r), k), M.nlen(ns), ADDS(M.nlen(r), k), hk)
      +hh = F1.andl(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h)
      +H = HEAD(h0, h0, ns, c, F, t, m0, d0, k, rt, KNL(M.nlen(r), k, M.nlen(ns), hk), NODE1(h0, ns, c, F, t, m0, d0, hd, F1.andl(M.node_ok(h0, ns), O, hh)), {==}, hh)
      F11.ANDT(Bool.and(M.node_ok(h0, N1), Bool.or(Bool.not(M.is_dir(h0)), Nat.is_lt(M.nlink(N1, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))), M.nodes_ok(M.nset(M.napp(r, [Fs.NReg{m0, d0}]), q, x), N1, 1n+k, rt),
        H, NS(r, q, 1n+k, ns, c, F, t, m0, d0, rt, hd, x, hdy, hxo, hxd, hk2, F1.andr(Bool.and(M.node_ok(h0, ns), O), M.nodes_ok(r, ns, 1n+k, rt), h), hn))

def NODES1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +rt: Nat, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool}, +hf: {M.kfind(M.kids_of(M.nget(ns, c)), F) == None{} : Maybe<&2, Nat>}, +hcF: {M.cname_ok(F) == True{} : Bool},
    +hm0: {M.meta_ok(m0) == True{} : Bool}, +hd0: {M.data_ok(d0) == True{} : Bool}) -> {M.nodes_ok(C9.ns1(ns, c, F, t, m0, d0), C9.ns1(ns, c, F, t, m0, d0), 0n, rt) == True{} : Bool}:
  +X = xn(ns, c, F, t, m0, d0)
  +K : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
  +N1 = C9.ns1(ns, c, F, t, m0, d0)
  +eg = EG(ns, c, m0, d0, hd)
  +hxo0 = NOKX(M.nget(ns, c), ns, c, F, t, m0, d0, hd, C10.NOK(ns, ns, 0n, rt, c, hno), hd, hf, hcF)
  +hxo = Equal.trans(Bool, M.node_ok(X, N1), M.node_ok(M.n_addkid(M.nget(ns, c), t, K), N1), True{},
    Equal.cong(Fs.Node, Bool, z => M.node_ok(M.n_addkid(z, t, K), N1), M.nget(xs(ns, m0, d0), c), M.nget(ns, c), eg), hxo0)
  NS(ns, c, 0n, ns, c, F, t, m0, d0, rt, hd, X, hd, hxo, XD(ns, c, F, t, m0, d0, hd), ADD0(M.nlen(ns)), hno, F11.ANDT(M.meta_ok(m0), M.data_ok(d0), hm0, hd0))

# Complete walks
# --------------

def VFA(ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +h1: {M.vfull(1n+g, ks, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}) -> {M.vfull(1n+g, M.kapp(ks, Fs.Kid{F, M.nlen(ns)}), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match ks:
    case Nil{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +h2 = Equal.trans(Bool, M.vfull(g, M.subkids(M.nget(N1, M.nlen(ns))), N1), M.vfull(g, M.subkids(Fs.NReg{m0, d0}), N1), True{},
        Equal.cong(Fs.Node, Bool, z => M.vfull(g, M.subkids(z), N1), M.nget(N1, M.nlen(ns)), Fs.NReg{m0, d0}, NGL(ns, c, F, t, m0, d0, hd)), F8.VF_NIL(g, N1))
      F11.ANDT(M.vfull(g, M.subkids(M.nget(N1, M.nlen(ns))), N1), True{}, h2, {==})
    case Con{Fs.Kid{n, +i}, +r}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +A = M.vfull(g, M.subkids(M.nget(N1, i)), N1)
      F11.ANDT(A, M.vfull(1n+g, M.kapp(r, Fs.Kid{F, M.nlen(ns)}), N1), F1.andl(A, M.vfull(1n+g, r, N1), h1), VFA(r, g, ns, c, F, t, m0, d0, hd, F1.andr(A, M.vfull(1n+g, r, N1), h1)))

def VD.c(y: Bool, +g: Nat, +i: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hy: {Nat.is_eq(i, M.nlen(ns)) == y : Bool},
    +ih1: {M.vfull(1n+g, M.subkids(M.nget(ns, i)), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}) -> {M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), i)), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match y:
    case True{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +e = C10.EQN(i, M.nlen(ns), hy)
      Equal.trans(Bool, M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), i)), N1), M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), M.nlen(ns))), N1), True{},
        Equal.cong(Nat, Bool, z => M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), z)), N1), i, M.nlen(ns), e),
        Equal.trans(Bool, M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), M.nlen(ns))), N1), M.vfull(1n+g, M.subkids(Fs.NReg{m0, d0}), N1), True{},
          Equal.cong(Fs.Node, Bool, z => M.vfull(1n+g, M.subkids(z), N1), M.nget(xs(ns, m0, d0), M.nlen(ns)), Fs.NReg{m0, d0}, F1.ngapp_len(ns, Fs.NReg{m0, d0})), {==}))
    case False{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      Equal.trans(Bool, M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), i)), N1), M.vfull(1n+g, M.subkids(M.nget(ns, i)), N1), True{},
        Equal.cong(Fs.Node, Bool, z => M.vfull(1n+g, M.subkids(z), N1), M.nget(xs(ns, m0, d0), i), M.nget(ns, i), NGA(ns, Fs.NReg{m0, d0}, i, hy)), ih1)

def VS.c(x: Bool, +g: Nat, +i: Nat, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +hx: {Nat.is_eq(c, i) == x : Bool}, +ih1: {M.vfull(1n+g, M.subkids(M.nget(ns, i)), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool})
    -> {M.vfull(1n+g, M.subkids(M.nget(C9.ns1(ns, c, F, t, m0, d0), i)), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match x:
    case True{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +e = C10.EQN(c, i, hx)
      +ks = M.kids_of(M.nget(ns, c))
      +K : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
      +ihc = Equal.trans(Bool, M.vfull(1n+g, M.ksort(ks), N1), M.vfull(1n+g, M.subkids(M.nget(ns, i)), N1), True{},
        Equal.cong(Nat, Bool, z => M.vfull(1n+g, M.subkids(M.nget(ns, z)), N1), c, i, e), ih1)
      +h1 = Equal.trans(Bool, M.vfull(1n+g, ks, N1), M.vfull(1n+g, M.ksort(ks), N1), True{}, Equal.sym(Bool, M.vfull(1n+g, M.ksort(ks), N1), M.vfull(1n+g, ks, N1), F23.VF_KSORT(g, ks, N1)), ihc)
      +hA = VFA(ks, g, ns, c, F, t, m0, d0, hd, h1)
      +hc = Equal.trans(Bool, M.vfull(1n+g, M.ksort(M.kids_of(M.nget(N1, c))), N1), M.vfull(1n+g, M.ksort(M.kapp(ks, K)), N1), True{},
        Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+g, M.ksort(z), N1), M.kids_of(M.nget(N1, c)), M.kapp(ks, K), C11.KID1(ns, c, F, t, m0, d0, hd)),
        Equal.trans(Bool, M.vfull(1n+g, M.ksort(M.kapp(ks, K)), N1), M.vfull(1n+g, M.kapp(ks, K), N1), True{}, F23.VF_KSORT(g, M.kapp(ks, K), N1), hA))
      Equal.trans(Bool, M.vfull(1n+g, M.subkids(M.nget(N1, i)), N1), M.vfull(1n+g, M.subkids(M.nget(N1, c)), N1), True{},
        Equal.cong(Nat, Bool, z => M.vfull(1n+g, M.subkids(M.nget(N1, z)), N1), i, c, Equal.sym(Nat, c, i, e)), hc)
    case False{}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      Equal.trans(Bool, M.vfull(1n+g, M.subkids(M.nget(N1, i)), N1), M.vfull(1n+g, M.subkids(M.nget(xs(ns, m0, d0), i)), N1), True{},
        Equal.cong(Fs.Node, Bool, z => M.vfull(1n+g, M.subkids(z), N1), M.nget(N1, i), M.nget(xs(ns, m0, d0), i), F1.ngs_ne(xs(ns, m0, d0), c, i, xn(ns, c, F, t, m0, d0), hx)),
        VD.c(Nat.is_eq(i, M.nlen(ns)), g, i, ns, c, F, t, m0, d0, {==}, ih1))

# VF1: complete in ns, complete in ns1 with one level more
def VF1(f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +h: {M.vfull(f, ks, ns) == True{} : Bool}) -> {M.vfull(1n+f, ks, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  match f ks:
    case g Nil{}:
      {==}
    case 0n Con{x, r}:
      Arr.C1.Bool.clash.ft({M.vfull(1n, Con{x, r}, C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}, h)
    case 1n+(+g) Con{Fs.Kid{n, +i}, +r}:
      +N1 = C9.ns1(ns, c, F, t, m0, d0)
      +S = M.subkids(M.nget(ns, i))
      +ih1 = VF1(g, S, ns, c, F, t, m0, d0, hd, F1.andl(M.vfull(g, S, ns), M.vfull(1n+g, r, ns), h))
      +ih2 = VF1(1n+g, r, ns, c, F, t, m0, d0, hd, F1.andr(M.vfull(g, S, ns), M.vfull(1n+g, r, ns), h))
      F11.ANDT(M.vfull(1n+g, M.subkids(M.nget(N1, i)), N1), M.vfull(1n+(1n+g), r, N1), VS.c(Nat.is_eq(c, i), g, i, ns, c, F, t, m0, d0, hd, {==}, ih1), ih2)

# a directory j's walk, complete within nlen in ns, is complete within nlen in ns1
def VFJ(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool},
    +j: Nat, +hv: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, j)), ns) == True{} : Bool})
    -> {M.vfull(M.nlen(C9.ns1(ns, c, F, t, m0, d0)), M.subkids(M.nget(C9.ns1(ns, c, F, t, m0, d0), j)), C9.ns1(ns, c, F, t, m0, d0)) == True{} : Bool}:
  +N1 = C9.ns1(ns, c, F, t, m0, d0)
  +L = M.nlen(ns)
  +one = VF1(1n+L, [Fs.Kid{"", j}], ns, c, F, t, m0, d0, hd, F11.ANDT(M.vfull(L, M.subkids(M.nget(ns, j)), ns), True{}, hv, {==}))
  +h = F1.andl(M.vfull(1n+L, M.subkids(M.nget(N1, j)), N1), True{}, one)
  Equal.trans(Bool, M.vfull(M.nlen(N1), M.subkids(M.nget(N1, j)), N1), M.vfull(1n+L, M.subkids(M.nget(N1, j)), N1), True{},
    Equal.cong(Nat, Bool, z => M.vfull(z, M.subkids(M.nget(N1, j)), N1), M.nlen(N1), 1n+L, C11.NL1(ns, c, F, t, m0, d0)), h)

# roots_ok past an appended kid
def ROA(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +k: Fs.Kid, +h: {M.roots_ok(roots, ks) == True{} : Bool}) -> {M.roots_ok(roots, M.kapp(ks, k)) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +S = Maybe.is_some(&2, Nat, M.kfind(ks, b))
      +S1 = Maybe.is_some(&2, Nat, M.kfind(M.kapp(ks, k), b))
      +A = Bool.and(M.cname_ok(b), S)
      +B = Bool.and(M.sfresh(r, b), M.roots_ok(r, ks))
      +hS = F1.andr(M.cname_ok(b), S, F1.andl(A, B, h))
      +hS1 = Equal.trans(Bool, S1, S, True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), M.kfind(M.kapp(ks, k), b), M.kfind(ks, b), C11.KFA(ks, b, k, hS)), hS)
      F11.ANDT(Bool.and(M.cname_ok(b), S1), Bool.and(M.sfresh(r, b), M.roots_ok(r, M.kapp(ks, k))),
        F11.ANDT(M.cname_ok(b), S1, F1.andl(M.cname_ok(b), S, F1.andl(A, B, h)), hS1),
        F11.ANDT(M.sfresh(r, b), M.roots_ok(r, M.kapp(ks, k)), F1.andl(M.sfresh(r, b), M.roots_ok(r, ks), F1.andr(A, B, h)), ROA(r, ks, k, F1.andr(M.sfresh(r, b), M.roots_ok(r, ks), F1.andr(A, B, h)))))

# RT: the world with the archive is a round-trip world
def RT.w(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>,
    +h: {M.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool},
    +hf: {M.kfind(M.kids_of(M.nget(ns, wc)), F) == None{} : Maybe<&2, Nat>}, +hcF: {M.cname_ok(F) == True{} : Bool},
    +hm0: {M.meta_ok(m0) == True{} : Bool}, +hd0: {M.data_ok(d0) == True{} : Bool})
    -> {M.rt_ok(Fs.World{C9.ns1(ns, wc, F, nw, m0, d0), wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool}:
  +W : Fs.World = Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}
  +N1 = C9.ns1(ns, wc, F, nw, m0, d0)
  +W1 : Fs.World = Fs.World{N1, wr, wc, us, gs, eu, eg, um, nw}
  +L = M.nlen(ns)
  +nr = M.nget(ns, wr)
  +nc = M.nget(ns, wc)
  +ks = M.kids_of(nc)
  +A = Bool.and(M.is_dir(nr), M.is_dir(nc))
  +V = Bool.and(M.vfull(L, M.subkids(nr), ns), M.vfull(L, M.subkids(nc), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, wr), V)
  +RO = M.roots_ok(roots, ks)
  +hfs = F1.andl(M.fs_ok(W), M.ids_ok(W), F1.andl(Bool.and(M.fs_ok(W), M.ids_ok(W)), RO, h))
  +hid = F1.andr(M.fs_ok(W), M.ids_ok(W), F1.andl(Bool.and(M.fs_ok(W), M.ids_ok(W)), RO, h))
  +hro = F1.andr(Bool.and(M.fs_ok(W), M.ids_ok(W)), RO, h)
  +hA = F1.andl(A, B, hfs)
  +hdr = F1.andl(M.is_dir(nr), M.is_dir(nc), hA)
  +hd = F1.andr(M.is_dir(nr), M.is_dir(nc), hA)
  +hB = F1.andr(A, B, hfs)
  +hno = F1.andl(M.nodes_ok(ns, ns, 0n, wr), V, hB)
  +hV = F1.andr(M.nodes_ok(ns, ns, 0n, wr), V, hB)
  +hvr = F1.andl(M.vfull(L, M.subkids(nr), ns), M.vfull(L, M.subkids(nc), ns), hV)
  +hvc = F1.andr(M.vfull(L, M.subkids(nr), ns), M.vfull(L, M.subkids(nc), ns), hV)
  +nr1 = M.nget(N1, wr)
  +nc1 = M.nget(N1, wc)
  +L1 = M.nlen(N1)
  +K : Fs.Kid = Fs.Kid{F, L}
  +hfs1 = F11.ANDT(Bool.and(M.is_dir(nr1), M.is_dir(nc1)), Bool.and(M.nodes_ok(N1, N1, 0n, wr), Bool.and(M.vfull(L1, M.subkids(nr1), N1), M.vfull(L1, M.subkids(nc1), N1))),
    F11.ANDT(M.is_dir(nr1), M.is_dir(nc1), DIR1(ns, wc, F, nw, m0, d0, hd, wr, hdr), DIR1(ns, wc, F, nw, m0, d0, hd, wc, hd)),
    F11.ANDT(M.nodes_ok(N1, N1, 0n, wr), Bool.and(M.vfull(L1, M.subkids(nr1), N1), M.vfull(L1, M.subkids(nc1), N1)),
      NODES1(ns, wc, F, nw, m0, d0, wr, hd, hno, hf, hcF, hm0, hd0),
      F11.ANDT(M.vfull(L1, M.subkids(nr1), N1), M.vfull(L1, M.subkids(nc1), N1), VFJ(ns, wc, F, nw, m0, d0, hd, wr, hvr), VFJ(ns, wc, F, nw, m0, d0, hd, wc, hvc))))
  +hro1 = Equal.trans(Bool, M.roots_ok(roots, M.kids_of(nc1)), M.roots_ok(roots, M.kapp(ks, K)), True{},
    Equal.cong(List<&2, Fs.Kid>, Bool, z => M.roots_ok(roots, z), M.kids_of(nc1), M.kapp(ks, K), C11.KID1(ns, wc, F, nw, m0, d0, hd)), ROA(roots, ks, K, hro))
  F11.ANDT(Bool.and(M.fs_ok(W1), M.ids_ok(W1)), M.roots_ok(roots, M.kids_of(nc1)), F11.ANDT(M.fs_ok(W1), M.ids_ok(W1), hfs1, hid), hro1)

def RT.m(w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool},
    +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool}, +hcF: {M.cname_ok(F) == True{} : Bool},
    +hm0: {M.meta_ok(m0) == True{} : Bool}, +hd0: {M.data_ok(d0) == True{} : Bool}) -> {M.rt_ok(C11.W1(w, F, m0, d0), roots) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      RT.w(ns, wr, wc, us, gs, eu, eg, um, nw, roots, F, m0, d0, h, ISN(M.kfind(M.kids_of(M.nget(ns, wc)), F), hf), hcF, hm0, hd0)

# RT: from rt_ok(w, roots), arch_ok's file-mode facts on F, and the archive file's metadata and bytes
def RT(+w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool},
    +hcF: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool},
    +hm0: {M.meta_ok(m0) == True{} : Bool}, +hd0: {M.data_ok(d0) == True{} : Bool}) -> {M.rt_ok(C11.W1(w, F, m0, d0), roots) == True{} : Bool}:
  RT.m(w, roots, F, m0, d0, h, hf, hcF, hm0, hd0)
