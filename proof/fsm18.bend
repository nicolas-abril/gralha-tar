# krel: the certificate the simulation builds and the final comparison
# walks. krel(f, ks, kt, ..) follows vw's recursion over a source
# directory's kids ks and a target directory's kids kt: names equal; a
# source directory i -> a target directory j in [A, B) paired in dp,
# its names sorted, the kids related one level deeper; a non-directory i
# (not free) -> ilook(im, i) == j. Contents are not compared here (the
# image list's kinds and the deferred metadata carry them), so KREL_TR
# moves krel to a world whose slice [A, B) is the same and to longer
# image and pair lists.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm17.bend as F17
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

def inr(+j: Nat, +A: Nat, +B: Nat) -> Bool:
  Bool.and(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B))

def pmem(dp: List<&2, F13.Ip>, +i: Nat, +j: Nat) -> Bool:
  match dp:
    case Nil{}:
      False{}
    case Con{+x, t}:
      Bool.or(F17.ipe(x, F13.Ip{i, j}), pmem(t, i, j))

def IPE_SYM(x: F13.Ip, y: F13.Ip, +h: {F17.ipe(x, y) == True{} : Bool}) -> {F17.ipe(y, x) == True{} : Bool}:
  match x, y:
    case F13.Ip{+a, +b}, F13.Ip{+c, +d}:
      +eac = F11.NEQ_S(a, c, F1.andl(Nat.is_eq(a, c), Nat.is_eq(b, d), h))
      +ebd = F11.NEQ_S(b, d, F1.andr(Nat.is_eq(a, c), Nat.is_eq(b, d), h))
      Equal.trans(Bool, Bool.and(Nat.is_eq(c, a), Nat.is_eq(d, b)), Bool.and(Nat.is_eq(a, a), Nat.is_eq(b, b)), True{},
        Equal.trans(Bool, Bool.and(Nat.is_eq(c, a), Nat.is_eq(d, b)), Bool.and(Nat.is_eq(a, a), Nat.is_eq(d, b)), Bool.and(Nat.is_eq(a, a), Nat.is_eq(b, b)),
          Equal.cong(Nat, Bool, z => Bool.and(Nat.is_eq(z, a), Nat.is_eq(d, b)), c, a, Equal.sym(Nat, a, c, eac)),
          Equal.cong(Nat, Bool, z => Bool.and(Nat.is_eq(a, a), Nat.is_eq(z, b)), d, b, Equal.sym(Nat, b, d, ebd))),
        F11.ANDT(Nat.is_eq(a, a), Nat.is_eq(b, b), F11.NEQ_R(a), F11.NEQ_R(b)))

def ORT(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(z, b), a, True{}, h)

def ORT2(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def PP.c(c: Bool, +x: F13.Ip, +y: F13.Ip, +t: List<&2, F13.Ip>, +u: List<&2, F13.Ip>, +i: Nat, +j: Nat,
    +hc: {F17.ipe(x, F13.Ip{i, j}) == c : Bool}, +hxy: {F17.ipe(x, y) == True{} : Bool}, +h: {Bool.or(c, pmem(t, i, j)) == True{} : Bool},
    ih: @+e: {pmem(t, i, j) == True{} : Bool} -> {pmem(u, i, j) == True{} : Bool})
    -> {Bool.or(F17.ipe(y, F13.Ip{i, j}), pmem(u, i, j)) == True{} : Bool}:
  match c:
    case True{}:
      ORT(F17.ipe(y, F13.Ip{i, j}), pmem(u, i, j), F17.IPE_TR(y, x, F13.Ip{i, j}, IPE_SYM(x, y, hxy), hc))
    case False{}:
      ORT2(F17.ipe(y, F13.Ip{i, j}), pmem(u, i, j), ih(h))

# a pair in a prefix is in the whole
def PMEM_PRE(a: List<&2, F13.Ip>, b: List<&2, F13.Ip>, +i: Nat, +j: Nat, +hp: {F17.ipre(a, b) == True{} : Bool}, +h: {pmem(a, i, j) == True{} : Bool}) -> {pmem(b, i, j) == True{} : Bool}:
  match a, b:
    case Nil{}, b:
      Arr.C1.Bool.clash.ft({pmem(b, i, j) == True{} : Bool}, h)
    case Con{x, t}, Nil{}:
      Arr.C1.Bool.clash.ft({pmem(Nil{}, i, j) == True{} : Bool}, hp)
    case Con{+x, +t}, Con{+y, +u}:
      PP.c(F17.ipe(x, F13.Ip{i, j}), x, y, t, u, i, j, {==}, F1.andl(F17.ipe(x, y), F17.ipre(t, u), hp), h,
        +e => PMEM_PRE(t, u, i, j, F1.andr(F17.ipe(x, y), F17.ipre(t, u), hp), e))

# The certificate
# ---------------

# a target directory's own facts
def kd0(+j: Nat, +NS: List<&2, Fs.Node>, +A: Nat, +B: Nat, +dp: List<&2, F13.Ip>, +i: Nat) -> Bool:
  Bool.and(Bool.and(M.is_dir(M.nget(NS, j)), inr(j, A, B)), Bool.and(pmem(dp, i, j), F9.ksorted(M.kids_of(M.nget(NS, j)))))

# a non-directory's
def knd(+i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +im: List<&2, F13.Ip>) -> Bool:
  Bool.and(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j))

def krel(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat) -> Bool:
  match f, ks, kt:
    case 0n, ks, kt:
      True{}
    case 1n+g, Nil{}, Nil{}:
      True{}
    case 1n+g, Nil{}, Con{y, r2}:
      False{}
    case 1n+g, Con{x, r}, Nil{}:
      False{}
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(kd0(j, NS, A, B, dp, i), krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), knd(i, j, ns, im))
      Bool.and(Bool.and(String.eq(n, n2), P), krel(1n+g, r, r2, ns, NS, im, dp, A, B))

# Moving it
# ---------

def KD0_TR(+j: Nat, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +A: Nat, +B: Nat, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +i: Nat,
    +e: {M.nget(NS2, j) == M.nget(NS, j) : Fs.Node}, +hp: {F17.ipre(dp, dp2) == True{} : Bool}, +h: {kd0(j, NS, A, B, dp, i) == True{} : Bool})
    -> {kd0(j, NS2, A, B, dp2, i) == True{} : Bool}:
  +X = M.nget(NS, j)
  +h1 = F1.andl(Bool.and(M.is_dir(X), inr(j, A, B)), Bool.and(pmem(dp, i, j), F9.ksorted(M.kids_of(X))), h)
  +h2 = F1.andr(Bool.and(M.is_dir(X), inr(j, A, B)), Bool.and(pmem(dp, i, j), F9.ksorted(M.kids_of(X))), h)
  Equal.trans(Bool, kd0(j, NS2, A, B, dp2, i), Bool.and(Bool.and(M.is_dir(X), inr(j, A, B)), Bool.and(pmem(dp2, i, j), F9.ksorted(M.kids_of(X)))), True{},
    Equal.cong(Fs.Node, Bool, z => Bool.and(Bool.and(M.is_dir(z), inr(j, A, B)), Bool.and(pmem(dp2, i, j), F9.ksorted(M.kids_of(z)))), M.nget(NS2, j), X, e),
    F11.ANDT(Bool.and(M.is_dir(X), inr(j, A, B)), Bool.and(pmem(dp2, i, j), F9.ksorted(M.kids_of(X))), h1,
      F11.ANDT(pmem(dp2, i, j), F9.ksorted(M.kids_of(X)), PMEM_PRE(dp, dp2, i, j, hp, F1.andl(pmem(dp, i, j), F9.ksorted(M.kids_of(X)), h2)), F1.andr(pmem(dp, i, j), F9.ksorted(M.kids_of(X)), h2))))

def KND_TR(+i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +hi: {F17.ipre(im, im2) == True{} : Bool}, +h: {knd(i, j, ns, im) == True{} : Bool})
    -> {knd(i, j, ns, im2) == True{} : Bool}:
  +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), h))
  F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im2, i), j), F1.andl(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), h),
    Equal.trans(Bool, F13.meq(F17.ilook(im2, i), j), F13.meq(Some{j}, j), True{},
      Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im2, i), Some{j}, F17.ILOOK_PRE(im, im2, i, j, hi, hm)), F11.NEQ_R(j)))

def INR_LO(+j: Nat, +A: Nat, +B: Nat, +h: {inr(j, A, B) == True{} : Bool}) -> {Nat.is_lt(j, A) == False{} : Bool}:
  F1.nott(Nat.is_lt(j, A), F1.andl(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B), h))

def INR_HI(+j: Nat, +A: Nat, +B: Nat, +h: {inr(j, A, B) == True{} : Bool}) -> {Nat.is_lt(j, B) == True{} : Bool}:
  F1.andr(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B), h)

def KT.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>,
    +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +hp: {F17.ipre(dp, dp2) == True{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(kd0(j, NS, A, B, dp, i), krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), knd(i, j, ns, im)) == True{} : Bool},
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {krel(g, M.subkids(M.nget(ns, i)), kt, ns, NS, im, dp, A, B) == True{} : Bool} -> {krel(g, M.subkids(M.nget(ns, i)), kt, ns, NS2, im2, dp2, A, B) == True{} : Bool})
    -> {Bool.pick(Bool, b, Bool.and(kd0(j, NS2, A, B, dp2, i), krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B)), knd(i, j, ns, im2)) == True{} : Bool}:
  match b:
    case True{}:
      +S = M.subkids(M.nget(ns, i))
      +h0 = F1.andl(kd0(j, NS, A, B, dp, i), krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), h)
      +hr = F1.andr(kd0(j, NS, A, B, dp, i), krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), h)
      +hin = F1.andr(M.is_dir(M.nget(NS, j)), inr(j, A, B), F1.andl(Bool.and(M.is_dir(M.nget(NS, j)), inr(j, A, B)), Bool.and(pmem(dp, i, j), F9.ksorted(M.kids_of(M.nget(NS, j)))), h0))
      +e = F17.SL_GET(A, B, NS2, NS, j, hs, INR_LO(j, A, B, hin), INR_HI(j, A, B, hin))
      +ek = Equal.cong(Fs.Node, Bool, z => krel(g, S, M.kids_of(z), ns, NS2, im2, dp2, A, B), M.nget(NS2, j), M.nget(NS, j), e)
      F11.ANDT(kd0(j, NS2, A, B, dp2, i), krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B),
        KD0_TR(j, NS, NS2, A, B, dp, dp2, i, e, hp, h0),
        Equal.trans(Bool, krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B), krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS2, im2, dp2, A, B), True{}, ek,
          ih(M.kids_of(M.nget(NS, j)), hr)))
    case False{}:
      KND_TR(i, j, ns, im, im2, hi, h)

# KREL_TR: krel holds in a world with the same slice [A, B), with longer
# image and pair lists
def KREL_TR(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +hp: {F17.ipre(dp, dp2) == True{} : Bool},
    +h: {krel(f, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {krel(f, ks, kt, ns, NS2, im2, dp2, A, B) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({krel(1n+g, Nil{}, Con{y, r2}, ns, NS2, im2, dp2, A, B) == True{} : Bool}, h)
    case 1n+g, Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({krel(1n+g, Con{x, r}, Nil{}, ns, NS2, im2, dp2, A, B) == True{} : Bool}, h)
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P1 = Bool.pick(Bool, D, Bool.and(kd0(j, NS, A, B, dp, i), krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), knd(i, j, ns, im))
      +P2 = Bool.pick(Bool, D, Bool.and(kd0(j, NS2, A, B, dp2, i), krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B)), knd(i, j, ns, im2))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P1), krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P1), krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      F11.ANDT(Bool.and(String.eq(n, n2), P2), krel(1n+g, r, r2, ns, NS2, im2, dp2, A, B),
        F11.ANDT(String.eq(n, n2), P2, F1.andl(String.eq(n, n2), P1, ha),
          KT.k(D, g, i, j, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, F1.andr(String.eq(n, n2), P1, ha),
            +kt => +hr => KREL_TR(g, S, kt, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, hr))),
        KREL_TR(1n+g, r, r2, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, hb))
