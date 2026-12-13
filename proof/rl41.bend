# bridge-real, layer 41: stdin's word move (core.bend sl_loop: words
# [q, q + K) of the window moved down to [k, k + K), in place, upwards) on
# a perfect word tree, and its bytes. Oracle-free.
#   WM:    the model (A.put at k of the word at q + k, then k + 1, ..).
#   SLGO:  sl_loop(K, toArr(t), q, k) == toArr(WM(K, d, t, Q, k)).
#   WMU:   words below the first written one are kept.
#   WMR:   word i in [k, k + K) is the old word Q + i.
#   MBW:   bytes [P0, P0 + k) of WM(K, d, t, Q, 0) are the old bytes from
#          4 Q + P0 (while they lie in the K moved words).
import Base
import ../core.bend as Tar
import ./rl40.bend as RL40
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt

def WM(K: Nat, +d: Nat, +t: Arr.D.BT, +Q: Nat, +k: Nat) -> Arr.D.BT:
  match K:
    case 0n:
      t
    case 1n+p:
      WM(p, d, Arr.AR.A.put(d, t, k, Arr.AR.A.at(d, t, Nat.add(Q, k))), Q, 1n+k)

def dd(x: Nat) -> Nat:
  Nat.double(Nat.double(x))

# Nats
# ----

def NE_SYM(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      NE_SYM(x, y)

# i >= k, i != k: i >= k + 1
def GE_S(i: Nat, k: Nat, h1: {Nat.is_lt(i, k) == False{} : Bool}, h2: {Nat.is_eq(i, k) == False{} : Bool}) -> {Nat.is_lt(i, 1n+k) == False{} : Bool}:
  match i k:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n) == False{} : Bool}, h2)
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 2n+y) == False{} : Bool}, h1)
    case 1n+x 0n:
      Pk.lt0(x)
    case 1n+x 1n+y:
      GE_S(x, y, h1, h2)

# k <= i: k < 1 + Q + i ... in the form k < Q + i when k < i
def LT_ADDQ(Q: Nat, +k: Nat, +i: Nat, h: {Nat.is_lt(k, i) == True{} : Bool}) -> {Nat.is_lt(k, Nat.add(Q, i)) == True{} : Bool}:
  match Q:
    case 0n:
      h
    case 1n+(+q):
      Arr.V.Lt.succ(k, Nat.add(q, i), LT_ADDQ(q, k, i, h))

# not (i < k) and i < k + 1: i == k
def EQ_OF(i: Nat, k: Nat, h1: {Nat.is_lt(i, k) == False{} : Bool}, h2: {Nat.is_lt(i, 1n+k) == True{} : Bool}) -> {Nat.is_eq(i, k) == True{} : Bool}:
  match i k:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({Nat.is_eq(0n, 1n+y) == True{} : Bool}, h1)
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(1n+x, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h2))
    case 1n+x 1n+y:
      EQ_OF(x, y, h1, h2)

# a + (1 + b) < c as 1 + (a + b) < c
def AS(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(Nat.add(a, 1n+b), c) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(a, b), c) == True{} : Bool}:
  RL40.SUCCL(a, b, c, h)

def AS2(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_lt(1n+Nat.add(a, b), c) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, 1n+b), c) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(a, 1n+b), c), Nat.is_lt(1n+Nat.add(a, b), c), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), Nat.add(a, 1n+b), 1n+Nat.add(a, b), Arr.C4.Nat.add_succ(a, b)), h)

# Words
# -----

# words below k are kept
def WMU(K: Nat, +d: Nat, +t: Arr.D.BT, +Q: Nat, +k: Nat, +i: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +hi: {Nat.is_lt(i, k) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(K, k), 1n+Arr.AR.P2(d)) == True{} : Bool})
    -> {Arr.AR.A.at(d, WM(K, d, t, Q, k), i) == Arr.AR.A.at(d, t, i) : U32}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      +v = Arr.AR.A.at(d, t, Nat.add(Q, k))
      +t1 = Arr.AR.A.put(d, t, k, v)
      +hk = RL40.LTR(p, k, Arr.AR.P2(d), hb)
      +hb1 = AS2(p, k, 1n+Arr.AR.P2(d), hb)
      +e1 = WMU(p, d, t1, Q, 1n+k, i, Arr.AR.perf.put(d, t, k, v, h), Arr.V.Lt.succ(i, k, hi), hb1)
      +e2 = Arr.AR.at.put.other(d, t, k, i, v, h, hk, Arr.BP.lt.trans(i, k, Arr.AR.P2(d), hi, hk), Lk.lt.ne(i, k, hi))
      Equal.trans(U32, Arr.AR.A.at(d, WM(p, d, t1, Q, 1n+k), i), Arr.AR.A.at(d, t1, i), Arr.AR.A.at(d, t, i), e1, e2)

# i >= k + 1: k < i
def LT_OF_GE(i: Nat, k: Nat, h: {Nat.is_lt(i, 1n+k) == False{} : Bool}) -> {Nat.is_lt(k, i) == True{} : Bool}:
  match i k:
    case 0n y:
      Arr.C1.Bool.clash.tf({Nat.is_lt(y, 0n) == True{} : Bool}, h)
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      LT_OF_GE(x, y, h)

# x < y, y < 1 + B: x < B
def LT_LE(x: Nat, y: Nat, B: Nat, h1: {Nat.is_lt(x, y) == True{} : Bool}, h2: {Nat.is_lt(y, 1n+B) == True{} : Bool}) -> {Nat.is_lt(x, B) == True{} : Bool}:
  match x y B:
    case x 0n B:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, B) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Pk.lt0(x)), h1))
    case 0n 1n+y2 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(y2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y2, 0n), False{}, Pk.lt0(y2)), h2))
    case 0n 1n+y2 1n+B2:
      {==}
    case 1n+x2 1n+y2 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+x2, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(y2, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y2, 0n), False{}, Pk.lt0(y2)), h2))
    case 1n+x2 1n+y2 1n+B2:
      LT_LE(x2, y2, B2, h1, h2)

# word i in [k, k + K) is the old word Q + i
def WMR(K: Nat, c: Bool, +d: Nat, +t: Arr.D.BT, +Q: Nat, +k: Nat, +i: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +ec: {Nat.is_eq(i, k) == c : Bool},
    +hki: {Nat.is_lt(i, k) == False{} : Bool}, +hik: {Nat.is_lt(i, Nat.add(K, k)) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(Q, Nat.add(K, k)), 1n+Arr.AR.P2(d)) == True{} : Bool})
    -> {Arr.AR.A.at(d, WM(K, d, t, Q, k), i) == Arr.AR.A.at(d, t, Nat.add(Q, i)) : U32}:
  match K c:
    case 0n c:
      Arr.C1.Bool.clash.ft({Arr.AR.A.at(d, t, i) == Arr.AR.A.at(d, t, Nat.add(Q, i)) : U32}, Equal.trans(Bool, False{}, Nat.is_lt(i, k), True{}, Equal.sym(Bool, Nat.is_lt(i, k), False{}, hki), hik))
    case 1n+(+p) True{}:
      +v = Arr.AR.A.at(d, t, Nat.add(Q, k))
      +t1 = Arr.AR.A.put(d, t, k, v)
      +hQk = RL40.LTR(Q, 1n+Nat.add(p, k), 1n+Arr.AR.P2(d), hb)
      +eik = Pk.eq.true(i, k, ec)
      +e1 = WMU(p, d, t1, Q, 1n+k, k, Arr.AR.perf.put(d, t, k, v, h), Lk.lt.self(k), AS2(p, k, 1n+Arr.AR.P2(d), hQk))
      +e2 = Arr.AR.at.put.same(d, t, k, v, h)
      +e3 = Equal.trans(U32, Arr.AR.A.at(d, WM(p, d, t1, Q, 1n+k), k), Arr.AR.A.at(d, t1, k), v, e1, e2)
      %Equal.sym(Nat, i, k, eik) : {Arr.AR.A.at(d, WM(p, d, t1, Q, 1n+k), _) == Arr.AR.A.at(d, t, Nat.add(Q, _)) : U32}
      e3
    case 1n+(+p) False{}:
      +v = Arr.AR.A.at(d, t, Nat.add(Q, k))
      +t1 = Arr.AR.A.put(d, t, k, v)
      +hQk = RL40.LTR(Q, 1n+Nat.add(p, k), 1n+Arr.AR.P2(d), hb)
      +hk = RL40.LTR(p, k, Arr.AR.P2(d), hQk)
      +ea = Arr.C4.Nat.add_succ(p, k)
      +hik1 = Equal.trans(Bool, Nat.is_lt(i, Nat.add(p, 1n+k)), Nat.is_lt(i, 1n+Nat.add(p, k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), Nat.add(p, 1n+k), 1n+Nat.add(p, k), ea), hik)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Nat.add(p, 1n+k)), 1n+Arr.AR.P2(d)), Nat.is_lt(Nat.add(Q, 1n+Nat.add(p, k)), 1n+Arr.AR.P2(d)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), 1n+Arr.AR.P2(d)), Nat.add(p, 1n+k), 1n+Nat.add(p, k), ea), hb)
      +e1 = WMR(p, Nat.is_eq(i, 1n+k), d, t1, Q, 1n+k, i, Arr.AR.perf.put(d, t, k, v, h), {==}, GE_S(i, k, hki, ec), hik1, hb2)
      +hlt = LT_ADDQ(Q, k, i, LT_OF_GE(i, k, GE_S(i, k, hki, ec)))
      +hsh = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, i), Nat.add(Q, 1n+Nat.add(p, k))), Nat.is_lt(i, 1n+Nat.add(p, k)), True{}, Arr.V.Lt.sh(Q, i, 1n+Nat.add(p, k)), hik)
      +hj = LT_LE(Nat.add(Q, i), Nat.add(Q, 1n+Nat.add(p, k)), Arr.AR.P2(d), hsh, hb)
      +e2 = Arr.AR.at.put.other(d, t, k, Nat.add(Q, i), v, h, hk, hj, Equal.trans(Bool, Nat.is_eq(Nat.add(Q, i), k), Nat.is_eq(k, Nat.add(Q, i)), False{}, NE_SYM(Nat.add(Q, i), k), Lk.lt.ne(k, Nat.add(Q, i), hlt)))
      Equal.trans(U32, Arr.AR.A.at(d, WM(p, d, t1, Q, 1n+k), i), Arr.AR.A.at(d, t1, Nat.add(Q, i)), Arr.AR.A.at(d, t, Nat.add(Q, i)), e1, e2)

# a < b < c: 1 + a < c
def SLT(a: Nat, b: Nat, c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(1n+a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+a, c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Pk.lt0(a)), h1))
    case 0n 1n+b2 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n, 0n) == True{} : Bool}, h2)
    case 0n 1n+b2 1n+c2:
      Arr.V.Lt.mono(0n, b2, c2, h2)
    case 1n+a2 1n+b2 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(2n+a2, 0n) == True{} : Bool}, h2)
    case 1n+a2 1n+b2 1n+c2:
      SLT(a2, b2, c2, h1, h2)

# p + 1 is 1 + n below 2^32
def SUCC32(+p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +h1: {Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+n : Nat}:
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(p), z), U32.to_nat(1), 1n, Nt.one())
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), U32.to_nat(1)), Nat.add(U32.to_nat(p), 1n), 1n+n, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(p), 1n), 1n+U32.to_nat(p), 1n+n, Arr.BP.add.one(U32.to_nat(p)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(p), n, hP)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(p), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, e1), h1)
  Equal.trans(Nat, U32.to_nat((p + 1 : U32)), Nat.add(U32.to_nat(p), U32.to_nat(1)), 1n+n, Arr.BP.U.add(p, 1, hs), e1)

# 2^d < 2^k for d < k (k a parameter: a closed 2^32 is never expanded)
def P2LT(+d: Nat, +k: Nat, +hd: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, hd)

# The loop
# --------

def SLGO(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, K: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +qU: U32, +kU: U32, +Q: Nat, +Kn: Nat, +hq: {U32.to_nat(qU) == Q : Nat}, +hk: {U32.to_nat(kU) == Kn : Nat},
    +hb: {Nat.is_lt(Nat.add(Q, Nat.add(K, Kn)), 1n+Arr.AR.P2(d)) == True{} : Bool})
    -> {Tar.sl_loop(K, Arr.AR.toArr(t), qU, kU) == Arr.AR.toArr(WM(K, d, t, Q, Kn)) : Array<U32>}:
  match K:
    case 0n:
      {==}
    case 1n+(+p):
      +P2 = Arr.AR.P2(d)
      +U = Arr.C4.Nat.up(32n, 1n)
      +hP = P2LT(d, 32n, hd)
      +es = Arr.C4.Nat.add_succ(p, Kn)
      +hkin = Equal.trans(Bool, Nat.is_lt(Kn, 1n+Nat.add(p, Kn)), Nat.is_lt(Kn, Nat.add(p, 1n+Kn)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Kn, z), 1n+Nat.add(p, Kn), Nat.add(p, 1n+Kn), Equal.sym(Nat, Nat.add(p, 1n+Kn), 1n+Nat.add(p, Kn), es)), LT_ADDQ(p, Kn, 1n+Kn, Lk.lt.self(Kn)))
      +hQK = LT_LE(Nat.add(Q, Kn), Nat.add(Q, 1n+Nat.add(p, Kn)), P2, Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Kn), Nat.add(Q, 1n+Nat.add(p, Kn))), Nat.is_lt(Kn, 1n+Nat.add(p, Kn)), True{}, Arr.V.Lt.sh(Q, Kn, 1n+Nat.add(p, Kn)), hkin), hb)
      +hKn = RL40.LTR(Q, Kn, P2, hQK)
      +ea = Equal.trans(Nat, Nat.add(U32.to_nat(qU), U32.to_nat(kU)), Nat.add(Q, U32.to_nat(kU)), Nat.add(Q, Kn), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(kU)), U32.to_nat(qU), Q, hq), Equal.cong(Nat, Nat, z => Nat.add(Q, z), U32.to_nat(kU), Kn, hk))
      +hsU = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(qU), U32.to_nat(kU)), U), Nat.is_lt(Nat.add(Q, Kn), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), Nat.add(U32.to_nat(qU), U32.to_nat(kU)), Nat.add(Q, Kn), ea), Arr.BP.lt.trans(Nat.add(Q, Kn), P2, U, hQK, hP))
      +eqk = Equal.trans(Nat, U32.to_nat((qU + kU : U32)), Nat.add(U32.to_nat(qU), U32.to_nat(kU)), Nat.add(Q, Kn), Arr.BP.U.add(qU, kU, hsU), ea)
      +hi1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((qU + kU : U32)), P2), Nat.is_lt(Nat.add(Q, Kn), P2), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P2), U32.to_nat((qU + kU : U32)), Nat.add(Q, Kn), eqk), hQK)
      +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(kU), P2), Nat.is_lt(Kn, P2), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P2), U32.to_nat(kU), Kn, hk), hKn)
      +W = Arr.AR.A.at(d, t, Nat.add(Q, Kn))
      +t1 = Arr.AR.A.put(d, t, Kn, W)
      +eg = Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, (qU + kU : U32), hi1)
      +eg2 = Equal.cong(Nat, Array<U32> & U32, z => (Arr.AR.toArr(t), Arr.AR.A.at(d, t, z)), U32.to_nat((qU + kU : U32)), Nat.add(Q, Kn), eqk)
      +e1 = Equal.cong(Array<U32> & U32, Array<U32>, r => Tar.sl_set(r, kU), Array.get(U32, Arr.AR.toArr(t), (qU + kU : U32)), (Arr.AR.toArr(t), W),
        Equal.trans(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(t), (qU + kU : U32)), (Arr.AR.toArr(t), Arr.AR.A.at(d, t, U32.to_nat((qU + kU : U32)))), (Arr.AR.toArr(t), W), eg, eg2))
      +e2 = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, kU, W, hi2)
      +e3 = Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(Arr.AR.A.put(d, t, z, W)), U32.to_nat(kU), Kn, hk)
      +hb1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Nat.add(p, 1n+Kn)), 1n+P2), Nat.is_lt(Nat.add(Q, 1n+Nat.add(p, Kn)), 1n+P2), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), 1n+P2), Nat.add(p, 1n+Kn), 1n+Nat.add(p, Kn), es), hb)
      +ih = SLGO(d, hd, p, t1, Arr.AR.perf.put(d, t, Kn, W, h), qU, (kU + 1 : U32), Q, 1n+Kn, hq, SUCC32(kU, Kn, hk, SLT(Kn, P2, U, hKn, hP)), hb1)
      +ea1 = Equal.trans(Array<U32>, Tar.sl_set(Array.get(U32, Arr.AR.toArr(t), (qU + kU : U32)), kU), Tar.sl_set((Arr.AR.toArr(t), W), kU), Arr.AR.toArr(t1), e1,
        Equal.trans(Array<U32>, Array.set(U32, Arr.AR.toArr(t), kU, W), Arr.AR.toArr(Arr.AR.A.put(d, t, U32.to_nat(kU), W)), Arr.AR.toArr(t1), e2, e3))
      Equal.trans(Array<U32>, Tar.sl_loop(p, Tar.sl_set(Array.get(U32, Arr.AR.toArr(t), (qU + kU : U32)), kU), qU, (kU + 1 : U32)), Tar.sl_loop(p, Arr.AR.toArr(t1), qU, (kU + 1 : U32)), Arr.AR.toArr(WM(p, d, t1, Q, 1n+Kn)),
        Equal.cong(Array<U32>, Array<U32>, z => Tar.sl_loop(p, z, qU, (kU + 1 : U32)), Tar.sl_set(Array.get(U32, Arr.AR.toArr(t), (qU + kU : U32)), kU), Arr.AR.toArr(t1), ea1), ih)

# Bytes
# -----

def Q4A(Q: Nat, +P: Nat) -> {Pk.q4(Nat.add(dd(Q), P)) == Nat.add(Q, Pk.q4(P)) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, Pk.q4(Nat.add(dd(q), P)), Nat.add(q, Pk.q4(P)), Q4A(q, P))

def R4A(Q: Nat, +P: Nat) -> {Pk.r4(Nat.add(dd(Q), P)) == Pk.r4(P) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+q):
      R4A(q, P)

# byte P0 of the moved words is the old byte 4 Q + P0
def BW(+K: Nat, +d: Nat, +t: Arr.D.BT, +Q: Nat, +P0: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(Q, Nat.add(K, 0n)), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hP: {Nat.is_lt(P0, dd(K)) == True{} : Bool})
    -> {Pk.M.byte(d, WM(K, d, t, Q, 0n), P0) == Pk.M.byte(d, t, Nat.add(dd(Q), P0)) : U32}:
  +i = Pk.q4(P0)
  +hik = Equal.trans(Bool, Nat.is_lt(i, Nat.add(K, 0n)), Nat.is_lt(i, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)), Pk.q4.lt(P0, K, hP))
  +ew = WMR(K, Nat.is_eq(i, 0n), d, t, Q, 0n, i, h, {==}, Pk.lt0(i), hik, hb)
  +SJ = U32.to_nat(U32.shln(Pk.c4(Pk.r4(P0)), 3n))
  +e1 = Equal.cong(U32, U32, x => U32.and(U32.shrn(x, SJ), 255), Arr.AR.A.at(d, WM(K, d, t, Q, 0n), i), Arr.AR.A.at(d, t, Nat.add(Q, i)), ew)
  +e2 = Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, z), SJ), 255), Nat.add(Q, i), Pk.q4(Nat.add(dd(Q), P0)), Equal.sym(Nat, Pk.q4(Nat.add(dd(Q), P0)), Nat.add(Q, i), Q4A(Q, P0)))
  +e3 = Equal.cong(Nat, U32, z => U32.and(U32.shrn(Arr.AR.A.at(d, t, Pk.q4(Nat.add(dd(Q), P0))), U32.to_nat(U32.shln(Pk.c4(z), 3n))), 255), Pk.r4(P0), Pk.r4(Nat.add(dd(Q), P0)), Equal.sym(Nat, Pk.r4(Nat.add(dd(Q), P0)), Pk.r4(P0), R4A(Q, P0)))
  Equal.trans(U32, Pk.M.byte(d, WM(K, d, t, Q, 0n), P0), U32.and(U32.shrn(Arr.AR.A.at(d, t, Nat.add(Q, i)), SJ), 255), Pk.M.byte(d, t, Nat.add(dd(Q), P0)), e1,
    Equal.trans(U32, U32.and(U32.shrn(Arr.AR.A.at(d, t, Nat.add(Q, i)), SJ), 255), U32.and(U32.shrn(Arr.AR.A.at(d, t, Pk.q4(Nat.add(dd(Q), P0))), SJ), 255), Pk.M.byte(d, t, Nat.add(dd(Q), P0)), e2, e3))

# bytes [P0, P0 + k) of the moved words
def MBW(+K: Nat, +d: Nat, +t: Arr.D.BT, +Q: Nat, k: Nat, +P0: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(Q, Nat.add(K, 0n)), 1n+Arr.AR.P2(d)) == True{} : Bool}, +hk: {Nat.is_lt(Nat.add(k, P0), 1n+dd(K)) == True{} : Bool})
    -> {RL40.MB(d, WM(K, d, t, Q, 0n), k, P0) == RL40.MB(d, t, k, Nat.add(dd(Q), P0)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hP = RL40.LTR(p, P0, dd(K), hk)
      +es = Arr.C4.Nat.add_succ(p, P0)
      +hk2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P0), 1n+dd(K)), Nat.is_lt(1n+Nat.add(p, P0), 1n+dd(K)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+dd(K)), Nat.add(p, 1n+P0), 1n+Nat.add(p, P0), es), hk)
      +er = MBW(K, d, t, Q, p, 1n+P0, h, hb, hk2)
      +ea = Equal.cong(Nat, List<&2, U32>, z => RL40.MB(d, t, p, z), Nat.add(dd(Q), 1n+P0), 1n+Nat.add(dd(Q), P0), Arr.C4.Nat.add_succ(dd(Q), P0))
      Equal.trans(List<&2, U32>, Con{Pk.M.byte(d, WM(K, d, t, Q, 0n), P0), RL40.MB(d, WM(K, d, t, Q, 0n), p, 1n+P0)}, Con{Pk.M.byte(d, t, Nat.add(dd(Q), P0)), RL40.MB(d, WM(K, d, t, Q, 0n), p, 1n+P0)}, Con{Pk.M.byte(d, t, Nat.add(dd(Q), P0)), RL40.MB(d, t, p, 1n+Nat.add(dd(Q), P0))},
        Equal.cong(U32, List<&2, U32>, z => Con{z, RL40.MB(d, WM(K, d, t, Q, 0n), p, 1n+P0)}, Pk.M.byte(d, WM(K, d, t, Q, 0n), P0), Pk.M.byte(d, t, Nat.add(dd(Q), P0)), BW(K, d, t, Q, P0, h, hb, hP)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pk.M.byte(d, t, Nat.add(dd(Q), P0)), z}, RL40.MB(d, WM(K, d, t, Q, 0n), p, 1n+P0), RL40.MB(d, t, p, 1n+Nat.add(dd(Q), P0)), Equal.trans(List<&2, U32>, RL40.MB(d, WM(K, d, t, Q, 0n), p, 1n+P0), RL40.MB(d, t, p, Nat.add(dd(Q), 1n+P0)), RL40.MB(d, t, p, 1n+Nat.add(dd(Q), P0)), er, ea)))
