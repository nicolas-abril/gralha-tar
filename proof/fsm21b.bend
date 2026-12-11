# Moving 6D's directory-path certificate kdp (fsm21a) the way fsm18/24/26
# move krel. kdp reads the target only through kids_of(nget NS j) at
# directory pairs, and the pair lists (dp, dpp) only through ppm, so:
# - ppsub(dp, dpp, dp2, dpp2): every (pair, path) of the zipped lists is
#   a ppm of (dp2, dpp2); PPM_SUB, PPM_WK, PPSUB_WK/REFL/TR; PPM_HD and
#   PPSUB_PUSH for a pushed pair (Ip{s, t} <> dp, q <> dpp); PPM_PMEM
#   (a ppm is a pmem, for kd0); KDP_PS / KDP_PUSH: kdp moves to longer
#   (head-consed) pair lists;
# - KDP_NS: kdp moves to a world with the same slice [A, B) when krel
#   (any im/dp) holds at [A, B) for the same lists (krel says every
#   directory image lies in [A, B)); KDP_TR2 = both at once. kdp has no
#   index range of its own, so it needs no widening (widen the krel with
#   F24.KREL_WIDEN);
# - KDP_SH (Bool equation): equal shapes give equal kdp; KDP_FINW: the
#   deferred metadata pass keeps kdp (F24.SH_FINW).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm21a.bend as F21A
import ./fsm24.bend as F24
import ../../bend2-libs/proof-kit/array.bend as Arr

# Generic Bool.pick steps
# -----------------------

def PK1(b: Bool, +X: Bool, +Y: Bool, +Z: Bool, +W: Bool, +h: {Bool.pick(Bool, b, X, Y) == True{} : Bool},
    ix: @+e: {X == True{} : Bool} -> {Z == True{} : Bool}, iy: @+e: {Y == True{} : Bool} -> {W == True{} : Bool})
    -> {Bool.pick(Bool, b, Z, W) == True{} : Bool}:
  match b:
    case True{}:
      ix(h)
    case False{}:
      iy(h)

def PK2(b: Bool, +KX: Bool, +KY: Bool, +X: Bool, +Y: Bool, +Z: Bool, +W: Bool,
    +hk: {Bool.pick(Bool, b, KX, KY) == True{} : Bool}, +h: {Bool.pick(Bool, b, X, Y) == True{} : Bool},
    ix: @+k: {KX == True{} : Bool} -> @+e: {X == True{} : Bool} -> {Z == True{} : Bool},
    iy: @+k: {KY == True{} : Bool} -> @+e: {Y == True{} : Bool} -> {W == True{} : Bool})
    -> {Bool.pick(Bool, b, Z, W) == True{} : Bool}:
  match b:
    case True{}:
      ix(hk, h)
    case False{}:
      iy(hk, h)

# Pair lists with paths
# ---------------------

def ppsub(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>) -> Bool:
  match dp, dpp:
    case Con{F13.Ip{+i, +j}, r}, Con{+q, rq}:
      Bool.and(F21A.ppm(dp2, dpp2, i, j, q), ppsub(r, rq, dp2, dpp2))
    case Nil{}, ys:
      True{}
    case Con{x, r}, Nil{}:
      True{}

def PM.c(c: Bool, +s: Nat, +t: Nat, +q: String, +r: List<&2, F13.Ip>, +rq: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>,
    +i: Nat, +j: Nat, +p: String,
    +hc: {Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)) == c : Bool},
    +hm: {F21A.ppm(dp2, dpp2, s, t, q) == True{} : Bool},
    +h: {Bool.or(c, F21A.ppm(r, rq, i, j, p)) == True{} : Bool},
    ih: @+e: {F21A.ppm(r, rq, i, j, p) == True{} : Bool} -> {F21A.ppm(dp2, dpp2, i, j, p) == True{} : Bool})
    -> {F21A.ppm(dp2, dpp2, i, j, p) == True{} : Bool}:
  match c:
    case True{}:
      +h1 = F1.andl(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc)
      +esi = F11.NEQ_S(s, i, F1.andl(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +etj = F11.NEQ_S(t, j, F1.andr(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +eqp = F1.seqs(q, p, F1.andr(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc))
      Equal.trans(Bool, F21A.ppm(dp2, dpp2, i, j, p), F21A.ppm(dp2, dpp2, s, j, p), True{},
        Equal.cong(Nat, Bool, z => F21A.ppm(dp2, dpp2, z, j, p), i, s, Equal.sym(Nat, s, i, esi)),
        Equal.trans(Bool, F21A.ppm(dp2, dpp2, s, j, p), F21A.ppm(dp2, dpp2, s, t, p), True{},
          Equal.cong(Nat, Bool, z => F21A.ppm(dp2, dpp2, s, z, p), j, t, Equal.sym(Nat, t, j, etj)),
          Equal.trans(Bool, F21A.ppm(dp2, dpp2, s, t, p), F21A.ppm(dp2, dpp2, s, t, q), True{},
            Equal.cong(String, Bool, z => F21A.ppm(dp2, dpp2, s, t, z), p, q, Equal.sym(String, q, p, eqp)), hm)))
    case False{}:
      ih(h)

# a pair of the zipped lists is in the larger ones
def PPM_SUB(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>, +i: Nat, +j: Nat, +p: String,
    +hs: {ppsub(dp, dpp, dp2, dpp2) == True{} : Bool}, +h: {F21A.ppm(dp, dpp, i, j, p) == True{} : Bool})
    -> {F21A.ppm(dp2, dpp2, i, j, p) == True{} : Bool}:
  match dp, dpp:
    case Con{F13.Ip{+s, +t}, +r}, Con{+q, +rq}:
      PM.c(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)), s, t, q, r, rq, dp2, dpp2, i, j, p, {==},
        F1.andl(F21A.ppm(dp2, dpp2, s, t, q), ppsub(r, rq, dp2, dpp2), hs), h,
        +e => PPM_SUB(r, rq, dp2, dpp2, i, j, p, F1.andr(F21A.ppm(dp2, dpp2, s, t, q), ppsub(r, rq, dp2, dpp2), hs), e))
    case Nil{}, ys:
      Arr.C1.Bool.clash.ft({F21A.ppm(dp2, dpp2, i, j, p) == True{} : Bool}, h)
    case Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({F21A.ppm(dp2, dpp2, i, j, p) == True{} : Bool}, h)

# pushing a pair keeps every ppm
def PPM_WK(+dp: List<&2, F13.Ip>, +dpp: List<&2, String>, x: F13.Ip, +y: String, +i: Nat, +j: Nat, +p: String,
    +h: {F21A.ppm(dp, dpp, i, j, p) == True{} : Bool}) -> {F21A.ppm(x <> dp, y <> dpp, i, j, p) == True{} : Bool}:
  match x:
    case F13.Ip{+s, +t}:
      F18.ORT2(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(y, p)), F21A.ppm(dp, dpp, i, j, p), h)

# the pushed pair is there with its path
def PPM_HD(+dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +s: Nat, +t: Nat, +q: String)
    -> {F21A.ppm(F13.Ip{s, t} <> dp, q <> dpp, s, t, q) == True{} : Bool}:
  +a = Bool.and(Nat.is_eq(s, s), Nat.is_eq(t, t))
  F18.ORT(Bool.and(a, String.eq(q, q)), F21A.ppm(dp, dpp, s, t, q),
    F11.ANDT(a, String.eq(q, q), F11.ANDT(Nat.is_eq(s, s), Nat.is_eq(t, t), F11.NEQ_R(s), F11.NEQ_R(t)), F1.seq(q)))

def PPSUB_WK(a: List<&2, F13.Ip>, ap: List<&2, String>, +b: List<&2, F13.Ip>, +bp: List<&2, String>, +x: F13.Ip, +y: String,
    +h: {ppsub(a, ap, b, bp) == True{} : Bool}) -> {ppsub(a, ap, x <> b, y <> bp) == True{} : Bool}:
  match a, ap:
    case Con{F13.Ip{+i, +j}, +t}, Con{+q, +tq}:
      F11.ANDT(F21A.ppm(x <> b, y <> bp, i, j, q), ppsub(t, tq, x <> b, y <> bp),
        PPM_WK(b, bp, x, y, i, j, q, F1.andl(F21A.ppm(b, bp, i, j, q), ppsub(t, tq, b, bp), h)),
        PPSUB_WK(t, tq, b, bp, x, y, F1.andr(F21A.ppm(b, bp, i, j, q), ppsub(t, tq, b, bp), h)))
    case Nil{}, ys:
      {==}
    case Con{z, t}, Nil{}:
      {==}

def PPSUB_REFL(a: List<&2, F13.Ip>, ap: List<&2, String>) -> {ppsub(a, ap, a, ap) == True{} : Bool}:
  match a, ap:
    case Con{F13.Ip{+i, +j}, +t}, Con{+q, +tq}:
      +x = {F13.Ip{i, j} : F13.Ip}
      F11.ANDT(F21A.ppm(x <> t, q <> tq, i, j, q), ppsub(t, tq, x <> t, q <> tq), PPM_HD(t, tq, i, j, q),
        PPSUB_WK(t, tq, t, tq, x, q, PPSUB_REFL(t, tq)))
    case Nil{}, ys:
      {==}
    case Con{z, t}, Nil{}:
      {==}

def PPSUB_TR(a: List<&2, F13.Ip>, ap: List<&2, String>, +b: List<&2, F13.Ip>, +bp: List<&2, String>, +c: List<&2, F13.Ip>, +cp: List<&2, String>,
    +h1: {ppsub(a, ap, b, bp) == True{} : Bool}, +h2: {ppsub(b, bp, c, cp) == True{} : Bool}) -> {ppsub(a, ap, c, cp) == True{} : Bool}:
  match a, ap:
    case Con{F13.Ip{+i, +j}, +t}, Con{+q, +tq}:
      F11.ANDT(F21A.ppm(c, cp, i, j, q), ppsub(t, tq, c, cp),
        PPM_SUB(b, bp, c, cp, i, j, q, h2, F1.andl(F21A.ppm(b, bp, i, j, q), ppsub(t, tq, b, bp), h1)),
        PPSUB_TR(t, tq, b, bp, c, cp, F1.andr(F21A.ppm(b, bp, i, j, q), ppsub(t, tq, b, bp), h1), h2))
    case Nil{}, ys:
      {==}
    case Con{z, t}, Nil{}:
      {==}

# the lists grow by one pushed directory pair
def PPSUB_PUSH(+dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +x: F13.Ip, +q: String) -> {ppsub(dp, dpp, x <> dp, q <> dpp) == True{} : Bool}:
  PPSUB_WK(dp, dpp, dp, dpp, x, q, PPSUB_REFL(dp, dpp))

def PPP.c(c: Bool, +s: Nat, +t: Nat, +q: String, +r: List<&2, F13.Ip>, +rq: List<&2, String>, +i: Nat, +j: Nat, +p: String,
    +hc: {Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)) == c : Bool},
    +h: {Bool.or(c, F21A.ppm(r, rq, i, j, p)) == True{} : Bool},
    ih: @+e: {F21A.ppm(r, rq, i, j, p) == True{} : Bool} -> {F18.pmem(r, i, j) == True{} : Bool})
    -> {Bool.or(F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}), F18.pmem(r, i, j)) == True{} : Bool}:
  match c:
    case True{}:
      F18.ORT(F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}), F18.pmem(r, i, j),
        F1.andl(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc))
    case False{}:
      F18.ORT2(F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}), F18.pmem(r, i, j), ih(h))

# a pair with a path is a pair (kd0's pmem)
def PPM_PMEM(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +i: Nat, +j: Nat, +p: String, +h: {F21A.ppm(dp, dpp, i, j, p) == True{} : Bool})
    -> {F18.pmem(dp, i, j) == True{} : Bool}:
  match dp, dpp:
    case Con{F13.Ip{+s, +t}, +r}, Con{+q, +rq}:
      PPP.c(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)), s, t, q, r, rq, i, j, p, {==}, h,
        +e => PPM_PMEM(r, rq, i, j, p, e))
    case Nil{}, ys:
      Arr.C1.Bool.clash.ft({F18.pmem(Nil{}, i, j) == True{} : Bool}, h)
    case Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({F18.pmem(Con{x, r}, i, j) == True{} : Bool}, h)

# kdp to longer pair lists
# -----------------------

def KP.d(+g: Nat, +S: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +i: Nat, +j: Nat, +p: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>,
    +hs: {ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +h: {Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, String.append(p, "/"), ns, NS, dp, dpp)) == True{} : Bool},
    ih: @+hr: {F21A.kdp(g, S, K, String.append(p, "/"), ns, NS, dp, dpp) == True{} : Bool} -> {F21A.kdp(g, S, K, String.append(p, "/"), ns, NS, dp2, dpp2) == True{} : Bool})
    -> {Bool.and(F21A.ppm(dp2, dpp2, i, j, p), F21A.kdp(g, S, K, String.append(p, "/"), ns, NS, dp2, dpp2)) == True{} : Bool}:
  +P = String.append(p, "/")
  F11.ANDT(F21A.ppm(dp2, dpp2, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp2, dpp2),
    PPM_SUB(dp, dpp, dp2, dpp2, i, j, p, hs, F1.andl(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp, dpp), h)),
    ih(F1.andr(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp, dpp), h)))

# KDP_PS: kdp holds for any pair lists that contain the old ones' pairs with paths
def KDP_PS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>,
    +hs: {ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +h: {F21A.kdp(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F21A.kdp(f, ks, kt, pre, ns, NS, dp2, dpp2) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+g, Con{x, r}, Nil{}:
      {==}
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +X1 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp, dpp))
      +X2 = Bool.and(F21A.ppm(dp2, dpp2, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp2, dpp2))
      +R1 = F21A.kdp(1n+g, r, r2, pre, ns, NS, dp, dpp)
      F11.ANDT(Bool.pick(Bool, D, X2, True{}), F21A.kdp(1n+g, r, r2, pre, ns, NS, dp2, dpp2),
        PK1(D, X1, True{}, X2, True{}, F1.andl(Bool.pick(Bool, D, X1, True{}), R1, h),
          +e => KP.d(g, S, K, i, j, p, ns, NS, dp, dpp, dp2, dpp2, hs, e, +hr => KDP_PS(g, S, K, P, ns, NS, dp, dpp, dp2, dpp2, hs, hr)),
          +e => e),
        KDP_PS(1n+g, r, r2, pre, ns, NS, dp, dpp, dp2, dpp2, hs, F1.andr(Bool.pick(Bool, D, X1, True{}), R1, h)))

# the one-step push of a new directory pair (Ip{s, t}, path q)
def KDP_PUSH(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +s: Nat, +t: Nat, +q: String,
    +h: {F21A.kdp(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool})
    -> {F21A.kdp(f, ks, kt, pre, ns, NS, F13.Ip{s, t} <> dp, q <> dpp) == True{} : Bool}:
  KDP_PS(f, ks, kt, pre, ns, NS, dp, dpp, F13.Ip{s, t} <> dp, q <> dpp, PPSUB_PUSH(dp, dpp, F13.Ip{s, t}, q), h)

# kdp to a world with the same slice
# ---------------------------------

def KN.d(+g: Nat, +S: List<&2, Fs.Kid>, +i: Nat, +j: Nat, +p: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hk: {Bool.and(F18.kd0(j, NS, A, B, dp0, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im0, dp0, A, B)) == True{} : Bool},
    +h: {Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp)) == True{} : Bool},
    ih: @+hr: {F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im0, dp0, A, B) == True{} : Bool} -> @+hp: {F21A.kdp(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp) == True{} : Bool}
      -> {F21A.kdp(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS2, dp, dpp) == True{} : Bool})
    -> {Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, M.kids_of(M.nget(NS2, j)), String.append(p, "/"), ns, NS2, dp, dpp)) == True{} : Bool}:
  +P = String.append(p, "/")
  +K = M.kids_of(M.nget(NS, j))
  +h0 = F1.andl(F18.kd0(j, NS, A, B, dp0, i), F18.krel(g, S, K, ns, NS, im0, dp0, A, B), hk)
  +hr = F1.andr(F18.kd0(j, NS, A, B, dp0, i), F18.krel(g, S, K, ns, NS, im0, dp0, A, B), hk)
  +hin = F1.andr(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B), F1.andl(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp0, i, j), F9.ksorted(K)), h0))
  +e = F17.SL_GET(A, B, NS2, NS, j, hs, F18.INR_LO(j, A, B, hin), F18.INR_HI(j, A, B, hin))
  +ek = Equal.cong(Fs.Node, Bool, z => F21A.kdp(g, S, M.kids_of(z), P, ns, NS2, dp, dpp), M.nget(NS2, j), M.nget(NS, j), e)
  F11.ANDT(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, M.kids_of(M.nget(NS2, j)), P, ns, NS2, dp, dpp),
    F1.andl(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp, dpp), h),
    Equal.trans(Bool, F21A.kdp(g, S, M.kids_of(M.nget(NS2, j)), P, ns, NS2, dp, dpp), F21A.kdp(g, S, K, P, ns, NS2, dp, dpp), True{}, ek,
      ih(hr, F1.andr(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K, P, ns, NS, dp, dpp), h))))

# KDP_NS: with krel at [A, B) (any image/pair lists), kdp moves to a world
# with the same slice [A, B)
def KDP_NS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hk: {F18.krel(f, ks, kt, ns, NS, im0, dp0, A, B) == True{} : Bool},
    +h: {F21A.kdp(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F21A.kdp(f, ks, kt, pre, ns, NS2, dp, dpp) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+g, Con{x, r}, Nil{}:
      {==}
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K1 = M.kids_of(M.nget(NS, j))
      +K2 = M.kids_of(M.nget(NS2, j))
      +D = M.is_dir(M.nget(ns, i))
      +KX = Bool.and(F18.kd0(j, NS, A, B, dp0, i), F18.krel(g, S, K1, ns, NS, im0, dp0, A, B))
      +KN = F18.knd(i, j, ns, im0)
      +KP = Bool.pick(Bool, D, KX, KN)
      +KR = F18.krel(1n+g, r, r2, ns, NS, im0, dp0, A, B)
      +X1 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K1, P, ns, NS, dp, dpp))
      +X2 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, K2, P, ns, NS2, dp, dpp))
      +R1 = F21A.kdp(1n+g, r, r2, pre, ns, NS, dp, dpp)
      +hka = F1.andl(Bool.and(String.eq(n, n2), KP), KR, hk)
      F11.ANDT(Bool.pick(Bool, D, X2, True{}), F21A.kdp(1n+g, r, r2, pre, ns, NS2, dp, dpp),
        PK2(D, KX, KN, X1, True{}, X2, True{}, F1.andr(String.eq(n, n2), KP, hka), F1.andl(Bool.pick(Bool, D, X1, True{}), R1, h),
          +k => +e => KN.d(g, S, i, j, p, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, k, e,
            +hr => +hp => KDP_NS(g, S, K1, P, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, hr, hp)),
          +k => +e => e),
        KDP_NS(1n+g, r, r2, pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, F1.andr(Bool.and(String.eq(n, n2), KP), KR, hk),
          F1.andr(Bool.pick(Bool, D, X1, True{}), R1, h)))

# KDP_TR2: both moves (KREL_TR2's companion)
def KDP_TR2(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hp: {ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +hk: {F18.krel(f, ks, kt, ns, NS, im0, dp0, A, B) == True{} : Bool},
    +h: {F21A.kdp(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F21A.kdp(f, ks, kt, pre, ns, NS2, dp2, dpp2) == True{} : Bool}:
  KDP_PS(f, ks, kt, pre, ns, NS2, dp, dpp, dp2, dpp2, hp, KDP_NS(f, ks, kt, pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, hk, h))

# kdp sees only directory shapes
# ------------------------------

def KDP_SH(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +e: {F24.shl(NS2) == F24.shl(NS) : List<&2, Fs.Node>})
    -> {F21A.kdp(f, ks, kt, pre, ns, NS2, dp, dpp) == F21A.kdp(f, ks, kt, pre, ns, NS, dp, dpp) : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+g, Con{x, r}, Nil{}:
      {==}
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K2 = M.kids_of(M.nget(NS2, j))
      +K1 = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +Q = F21A.ppm(dp, dpp, i, j, p)
      +X2 = Bool.and(Q, F21A.kdp(g, S, K2, P, ns, NS2, dp, dpp))
      +X1 = Bool.and(Q, F21A.kdp(g, S, K1, P, ns, NS, dp, dpp))
      +R2 = F21A.kdp(1n+g, r, r2, pre, ns, NS2, dp, dpp)
      +R1 = F21A.kdp(1n+g, r, r2, pre, ns, NS, dp, dpp)
      +eX = Equal.trans(Bool, X2, Bool.and(Q, F21A.kdp(g, S, K2, P, ns, NS, dp, dpp)), X1,
        Equal.cong(Bool, Bool, z => Bool.and(Q, z), F21A.kdp(g, S, K2, P, ns, NS2, dp, dpp), F21A.kdp(g, S, K2, P, ns, NS, dp, dpp), KDP_SH(g, S, K2, P, ns, NS2, NS, dp, dpp, e)),
        Equal.cong(List<&2, Fs.Kid>, Bool, z => Bool.and(Q, F21A.kdp(g, S, z, P, ns, NS, dp, dpp)), K2, K1, F24.SHE_K(NS2, NS, j, e)))
      Equal.trans(Bool, Bool.and(Bool.pick(Bool, D, X2, True{}), R2), Bool.and(Bool.pick(Bool, D, X1, True{}), R2), Bool.and(Bool.pick(Bool, D, X1, True{}), R1),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, D, z, True{}), R2), X2, X1, eX),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, D, X1, True{}), z), R2, R1, KDP_SH(1n+g, r, r2, pre, ns, NS2, NS, dp, dpp, e)))

# the deferred metadata pass keeps kdp (annotated targets are directories)
def KDP_FINW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +w: Fs.World,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +h: {F24.adir(ans, Fs.nodes(w)) == True{} : Bool})
    -> {F21A.kdp(f, ks, kt, pre, ns, Fs.nodes(F13.finw(dfs, ans, w)), dp, dpp) == F21A.kdp(f, ks, kt, pre, ns, Fs.nodes(w), dp, dpp) : Bool}:
  KDP_SH(f, ks, kt, pre, ns, Fs.nodes(F13.finw(dfs, ans, w)), Fs.nodes(w), dp, dpp, F24.SH_FINW(dfs, ans, w, h))
