# The simulation's content invariant (root case): the target images of
# the hard-link memory's inodes show the source kinds as first shown,
# F21A.hkt(hl, im, NS) == F21A.hks(hl, ns, us, gs). It survives a step
# that only grows the target (HKT_GROW: the images are non-free nodes
# below nlen NS, whose nd is kept; the image list only grows at its end),
# and a first visit pushes its own head (HKT_PUSH).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm21a.bend as F21A
import ./fsm22.bend as F22
import ./fsm28.bend as F28
import ../../bend2-libs/proof-kit/array.bend as Arr

# a non-free node lies below the list's end
def NF_LT(ns: List<&2, Fs.Node>, j: Nat, +h: {M.is_free(M.nget(ns, j)) == False{} : Bool}) -> {Nat.is_lt(j, M.nlen(ns)) == True{} : Bool}:
  match ns, j:
    case Nil{}, j:
      Arr.C1.Bool.clash.tf({Nat.is_lt(j, 0n) == True{} : Bool}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+q:
      NF_LT(t, q, h)

# what hq says of the image: found and not free
def hnf(mj: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>) -> Bool:
  match mj:
    case None{}:
      False{}
    case Some{j}:
      Bool.not(M.is_free(M.nget(NS, j)))

def HQ2_NF(mt: Maybe<&2, Nat>, +n: String, +j: Nat, +NS: List<&2, Fs.Node>, +h: {F28.hq2(mt, n, j, NS) == True{} : Bool})
    -> {Bool.not(M.is_free(M.nget(NS, j))) == True{} : Bool}:
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft({Bool.not(M.is_free(M.nget(NS, j))) == True{} : Bool}, h)
    case Some{+tq}:
      +a1 = M.is_dir(M.nget(NS, tq))
      +a2 = F13.meq(M.kfind(M.kids_of(M.nget(NS, tq)), n), j)
      +a3 = Bool.not(M.is_dir(M.nget(NS, j)))
      +a4 = Bool.not(M.is_free(M.nget(NS, j)))
      F1.andr(a3, a4, F1.andr(a2, Bool.and(a3, a4), F1.andr(a1, Bool.and(a2, Bool.and(a3, a4)), h)))

def HQ_NF(mc: Maybe<&2, List<&2, String>>, mj: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>, +c0: Nat, +h: {F28.hq(mc, mj, NS, c0) == True{} : Bool})
    -> {hnf(mj, NS) == True{} : Bool}:
  match mc, mj:
    case Some{+tcs}, Some{+j}:
      +A = M.cname_ok(M.slast(tcs))
      +B = F28.hq2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), j, NS)
      HQ2_NF(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), j, NS, F1.andr(A, B, h))
    case Some{tcs}, None{}:
      Arr.C1.Bool.clash.ft({hnf(None{}, NS) == True{} : Bool}, h)
    case None{}, mj:
      Arr.C1.Bool.clash.ft({hnf(mj, NS) == True{} : Bool}, h)

def HK1_GROW(mj: Maybe<&2, Nat>, +mj2: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    hj: @+j: Nat -> @+e: {mj == Some{j} : Maybe<&2, Nat>} -> {mj2 == Some{j} : Maybe<&2, Nat>},
    +hn: {F14.ntake(M.nlen(NS), F17.ndl(NS2)) == F17.ndl(NS) : List<&2, Fs.Node>},
    +h: {hnf(mj, NS) == True{} : Bool}) -> {F21A.hk1(mj2, NS2) == F21A.hk1(mj, NS) : Fs.EKind}:
  match mj:
    case None{}:
      Arr.C1.Bool.clash.ft({F21A.hk1(mj2, NS2) == F21A.hk1(None{}, NS) : Fs.EKind}, h)
    case Some{+j}:
      +lt = NF_LT(NS, j, F1.nott(M.is_free(M.nget(NS, j)), h))
      Equal.trans(Fs.EKind, F21A.hk1(mj2, NS2), F21A.hk1(Some{j}, NS2), F21A.hk1(Some{j}, NS),
        Equal.cong(Maybe<&2, Nat>, Fs.EKind, z => F21A.hk1(z, NS2), mj2, Some{j}, hj(j, {==})),
        Equal.cong(Fs.Node, Fs.EKind, z => M.ekind(z), F17.nd(M.nget(NS2, j)), F17.nd(M.nget(NS, j)), F17.NDF_GET(NS, NS2, j, hn, lt)))

# the images' kinds survive a growing step
def HKT_GROW(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +c0: Nat,
    +hi: {F17.ipre(im, im2) == True{} : Bool},
    +hn: {F14.ntake(M.nlen(NS), F17.ndl(NS2)) == F17.ndl(NS) : List<&2, Fs.Node>},
    +h: {F28.hok(hl, im, NS, c0) == True{} : Bool}) -> {F21A.hkt(hl, im2, NS2) == F21A.hkt(hl, im, NS) : List<&2, Fs.EKind>}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+i, +q, +l}, +t}:
      -L = List<&2, Fs.EKind>
      +A = F28.hq(M.clean(q), F17.ilook(im, i), NS, c0)
      +eh = HK1_GROW(F17.ilook(im, i), F17.ilook(im2, i), NS, NS2, +j => +e => F17.ILOOK_PRE(im, im2, i, j, hi, e), hn,
        HQ_NF(M.clean(q), F17.ilook(im, i), NS, c0, F1.andl(A, F28.hok(t, im, NS, c0), h)))
      +et = HKT_GROW(t, im, im2, NS, NS2, c0, hi, hn, F1.andr(A, F28.hok(t, im, NS, c0), h))
      +a = F21A.hk1(F17.ilook(im2, i), NS2)
      +b = F21A.hk1(F17.ilook(im, i), NS)
      Equal.trans(L, a <> F21A.hkt(t, im2, NS2), b <> F21A.hkt(t, im2, NS2), b <> F21A.hkt(t, im, NS),
        Equal.cong(Fs.EKind, L, z => z <> F21A.hkt(t, im2, NS2), a, b, eh),
        Equal.cong(L, L, z => b <> z, F21A.hkt(t, im2, NS2), F21A.hkt(t, im, NS), et))

# a non-directory is its own nd
def NDN(n: Fs.Node, +h: {M.is_dir(n) == False{} : Bool}) -> {F17.nd(n) == n : Fs.Node}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({F17.nd(Fs.NDir{m, ks}) == Fs.NDir{m, ks} : Fs.Node}, h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

# a first visit's head: the new image (index L, appended to im) shows the entry's kind
def HKT_PUSH(+hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +i: Nat, +p: String, +l: Nat, +L: Nat, +N: Fs.Node,
    +hL: {F17.ilook(im2, i) == Some{L} : Maybe<&2, Nat>}, +hN: {M.nget(NS2, L) == N : Fs.Node},
    +hd: {M.is_dir(N) == False{} : Bool},
    +hk: {M.ekind(N) == F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.EKind},
    +ht: {F21A.hkt(hl, im2, NS2) == F21A.hkt(hl, im, NS) : List<&2, Fs.EKind>},
    +h: {F21A.hkt(hl, im, NS) == F21A.hks(hl, ns, us, gs) : List<&2, Fs.EKind>})
    -> {F21A.hkt(M.Hl{i, p, l} <> hl, im2, NS2) == F21A.hks(M.Hl{i, p, l} <> hl, ns, us, gs) : List<&2, Fs.EKind>}:
  -LK = List<&2, Fs.EKind>
  +a = F21A.hk1(F17.ilook(im2, i), NS2)
  +b = F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs)
  +e1 = Equal.trans(Fs.EKind, a, M.ekind(F17.nd(M.nget(NS2, L))), b,
    Equal.cong(Maybe<&2, Nat>, Fs.EKind, z => F21A.hk1(z, NS2), F17.ilook(im2, i), Some{L}, hL),
    Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS2, L))), M.ekind(F17.nd(N)), b,
      Equal.cong(Fs.Node, Fs.EKind, z => M.ekind(F17.nd(z)), M.nget(NS2, L), N, hN),
      Equal.trans(Fs.EKind, M.ekind(F17.nd(N)), M.ekind(N), b, Equal.cong(Fs.Node, Fs.EKind, z => M.ekind(z), F17.nd(N), N, NDN(N, hd)), hk)))
  Equal.trans(LK, a <> F21A.hkt(hl, im2, NS2), b <> F21A.hkt(hl, im2, NS2), b <> F21A.hks(hl, ns, us, gs),
    Equal.cong(Fs.EKind, LK, z => z <> F21A.hkt(hl, im2, NS2), a, b, e1),
    Equal.cong(LK, LK, z => b <> z, F21A.hkt(hl, im2, NS2), F21A.hks(hl, ns, us, gs), Equal.trans(LK, F21A.hkt(hl, im2, NS2), F21A.hkt(hl, im, NS), F21A.hks(hl, ns, us, gs), ht, h)))

# expect's ekx (fsm.bend, 2c9e30b) is fsm22's (LSU_VIEW's left side)
def EKX_EQ(es: List<&2, Fs.Ent>, +un: String, +gn: String) -> {M.ekx(es, un, gn) == F22.ekx(es, un, gn) : List<&2, Fs.Ent>}:
  match es:
    case Nil{}:
      {==}
    case Con{Fs.Ent{+p, +k}, t}:
      Equal.cong(List<&2, Fs.Ent>, List<&2, Fs.Ent>, z => Fs.Ent{p, M.kx(k, p, un, gn)} <> z, M.ekx(t, un, gn), F22.ekx(t, un, gn), EKX_EQ(t, un, gn))
