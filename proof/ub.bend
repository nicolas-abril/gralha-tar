# U32 bounds kit: closed bounds stated over U32.to_nat of word literals and
# proved once over variables. A closed Nat bound (721600n, a window's
# 1048560) is a unary walk of its size each time a conversion meets it; a
# word comparison or sum is 32 bit steps. So a site states its constants as
# U32.to_nat(literal), passes the words' facts as {==} (U32 ops), and gets
# the Nat fact by instantiating a lemma below (rigid: no closed Nat is
# ever built).
#   ULT / BLW / ULE: x < k, x < 2^e, x <= k as Nats from the U32 facts.
#   ADD24: a + b as Nats when both are below 2^24 (no wrap).
#   AD: ADD24 the other way round (Nat sum -> word sum), for chains.
#   B2: 2^(2+e) is Bd(e), symbolically.
#   S4 / S3 / S2: the window bounds rp8 HFk, rp9 FQN, pz8 FQ0 take, from
#     the word sums (each partial sum below 2^24, the whole <= w).
#   W32: a word sum below 2^24 is below 2^32 as a Nat sum.
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt

# x < k as Nats
def ULT(+x: U32, +k: U32, +K: Nat, +ek: {U32.to_nat(k) == K : Nat}, +h: {U32.is_lt(x, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), K) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), U32.is_lt(x, k), True{}, Lk.u.lt(x, k), h)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), K), Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, ek)), h1)

# x < 2^e as Nats
def BLW(+x: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h: {U32.is_lt(x, Arr.AR.A.pow(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(e)) == True{} : Bool}:
  ULT(x, Arr.AR.A.pow(e), Arr.AR.P2(e), Arr.AR.pow.val(e, he), h)

# x <= k as Nats
def ULE(+x: U32, +k: U32, +h: {U32.is_le(x, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), 1n+U32.to_nat(k)) == True{} : Bool}:
  +h1 = Equal.trans(Bool, True{}, U32.is_le(x, k), Bool.not(Nat.is_lt(U32.to_nat(k), U32.to_nat(x))), Equal.sym(Bool, U32.is_le(x, k), True{}, h), Arr.BP.U.le(x, k))
  Nt.nlt.le(U32.to_nat(x), U32.to_nat(k), Nt.not.t(Nat.is_lt(U32.to_nat(k), U32.to_nat(x)), h1))

# a + b, both below 2^24, does not wrap
def ADD24(+a: U32, +b: U32, +A: Nat, +B: Nat, +ea: {U32.to_nat(a) == A : Nat}, +eb: {U32.to_nat(b) == B : Nat}, +ha: {U32.is_lt(a, Arr.AR.A.pow(24n)) == True{} : Bool}, +hb: {U32.is_lt(b, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +hA = Equal.trans(Bool, Nat.is_lt(A, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(a), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), A, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), A, ea)), BLW(a, 24n, {==}, ha))
  +hB = Equal.trans(Bool, Nat.is_lt(B, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(b), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), B, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), B, eb)), BLW(b, 24n, {==}, hb))
  +hA1 = Arr.BP.lt.trans(A, Arr.AR.P2(24n), 1n+Arr.AR.P2(24n), hA, Nt.lt.self(Arr.AR.P2(24n)))
  +hs = Nt.addlt(A, B, Arr.AR.P2(24n), hA1, hB)
  +hu = Arr.BP.lt.trans(Nat.add(A, B), Arr.AR.P2(1n+24n), Arr.C4.Nat.up(32n, 1n), Nt.dbl.p2(24n, Nat.add(A, B), hs), Nt.p2up(1n+24n, 32n, {==}))
  +eAB = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, U32.to_nat(b)), Nat.add(A, B), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)), U32.to_nat(a), A, ea), Equal.cong(Nat, Nat, z => Nat.add(A, z), U32.to_nat(b), B, eb))
  +hab = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), eAB), hu)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, hab), eAB)

# the Nat sum is the word sum's value
def AD(+a: U32, +b: U32, +A: Nat, +B: Nat, +ea: {U32.to_nat(a) == A : Nat}, +eb: {U32.to_nat(b) == B : Nat}, +ha: {U32.is_lt(a, Arr.AR.A.pow(24n)) == True{} : Bool}, +hb: {U32.is_lt(b, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {Nat.add(A, B) == U32.to_nat((a + b : U32)) : Nat}:
  Equal.sym(Nat, U32.to_nat((a + b : U32)), Nat.add(A, B), ADD24(a, b, A, B, ea, eb, ha, hb))

# 2^(2+e) is Bd(e), symbolically (no closed power is ever unfolded)
def B2(+e: Nat) -> {Arr.AR.P2(2n+e) == Lk.Bd(e) : Nat}:
  {==}

# the one closed 512 (a walk of 512)
def V512() -> {U32.to_nat(512) == 512n : Nat}:
  {==}

# 512 + w as Nats, below 2^32 (w + 512 below 2^24)
def W32(+w: U32, +hw: {U32.is_lt(w, Arr.AR.A.pow(24n)) == True{} : Bool}, +hs: {U32.is_lt((512 + w : U32), Arr.AR.A.pow(24n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(512n, U32.to_nat(w)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +e = AD(512, w, 512n, U32.to_nat(w), V512(), {==}, {==}, hw)
  +h = Arr.BP.lt.trans(U32.to_nat((512 + w : U32)), Arr.AR.P2(24n), Arr.C4.Nat.up(32n, 1n), BLW((512 + w : U32), 24n, {==}, hs), Nt.p2up(24n, 32n, {==}))
  Nt.lt.rw(Nat.add(512n, U32.to_nat(w)), U32.to_nat((512 + w : U32)), Arr.C4.Nat.up(32n, 1n), e, h)

# rp8 HFk's bound: k + 512 + r + 512 + 512 <= w
def S4(+k: U32, +r: U32, +w: U32, +hk: {U32.is_lt(k, Arr.AR.A.pow(24n)) == True{} : Bool}, +hr: {U32.is_lt(r, Arr.AR.A.pow(24n)) == True{} : Bool},
    +h1: {U32.is_lt((k + 512 : U32), Arr.AR.A.pow(24n)) == True{} : Bool}, +h2: {U32.is_lt(((k + 512 : U32) + r : U32), Arr.AR.A.pow(24n)) == True{} : Bool},
    +h3: {U32.is_lt((((k + 512 : U32) + r : U32) + 512 : U32), Arr.AR.A.pow(24n)) == True{} : Bool},
    +hw: {U32.is_le(((((k + 512 : U32) + r : U32) + 512 : U32) + 512 : U32), w) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), 512n), 512n), 1n+U32.to_nat(w)) == True{} : Bool}:
  +s1 = (k + 512 : U32)
  +s2 = (s1 + r : U32)
  +s3 = (s2 + 512 : U32)
  +e1 = AD(k, 512, U32.to_nat(k), 512n, {==}, V512(), hk, {==})
  +e2 = AD(s1, r, Nat.add(U32.to_nat(k), 512n), U32.to_nat(r), Equal.sym(Nat, Nat.add(U32.to_nat(k), 512n), U32.to_nat(s1), e1), {==}, h1, hr)
  +e3 = AD(s2, 512, Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), 512n, Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), U32.to_nat(s2), e2), V512(), h2, {==})
  +e4 = AD(s3, 512, Nat.add(Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), 512n), 512n, Equal.sym(Nat, Nat.add(Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), 512n), U32.to_nat(s3), e3), V512(), h3, {==})
  Nt.le.rw(Nat.add(Nat.add(Nat.add(Nat.add(U32.to_nat(k), 512n), U32.to_nat(r)), 512n), 512n), U32.to_nat((s3 + 512 : U32)), U32.to_nat(w), e4, ULE((s3 + 512 : U32), w, hw))

# pz8 FQ0's bound: 1024 + r + 512 <= w
def S2(+r: U32, +w: U32, +hr: {U32.is_lt(r, Arr.AR.A.pow(24n)) == True{} : Bool},
    +h1: {U32.is_lt((1024 + r : U32), Arr.AR.A.pow(24n)) == True{} : Bool},
    +hw: {U32.is_le(((1024 + r : U32) + 512 : U32), w) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n), 1n+U32.to_nat(w)) == True{} : Bool}:
  +s1 = (1024 + r : U32)
  +e1 = AD(1024, r, 1024n, U32.to_nat(r), {==}, {==}, {==}, hr)
  +e2 = AD(s1, 512, Nat.add(1024n, U32.to_nat(r)), 512n, Equal.sym(Nat, Nat.add(1024n, U32.to_nat(r)), U32.to_nat(s1), e1), V512(), h1, {==})
  Nt.le.rw(Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n), U32.to_nat((s1 + 512 : U32)), U32.to_nat(w), e2, ULE((s1 + 512 : U32), w, hw))

# rp9 FQN's bound: 516 + (1024 + r + 512) <= w
def S3(+r: U32, +w: U32, +hr: {U32.is_lt(r, Arr.AR.A.pow(24n)) == True{} : Bool},
    +h1: {U32.is_lt((1024 + r : U32), Arr.AR.A.pow(24n)) == True{} : Bool},
    +h2: {U32.is_lt(((1024 + r : U32) + 512 : U32), Arr.AR.A.pow(24n)) == True{} : Bool},
    +hw: {U32.is_le((516 + ((1024 + r : U32) + 512 : U32) : U32), w) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(516n, Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n)), 1n+U32.to_nat(w)) == True{} : Bool}:
  +s1 = (1024 + r : U32)
  +s2 = (s1 + 512 : U32)
  +e1 = AD(1024, r, 1024n, U32.to_nat(r), {==}, {==}, {==}, hr)
  +e2 = AD(s1, 512, Nat.add(1024n, U32.to_nat(r)), 512n, Equal.sym(Nat, Nat.add(1024n, U32.to_nat(r)), U32.to_nat(s1), e1), V512(), h1, {==})
  +e3 = AD(516, s2, 516n, Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n), {==}, Equal.sym(Nat, Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n), U32.to_nat(s2), e2), {==}, h2)
  Nt.le.rw(Nat.add(516n, Nat.add(Nat.add(1024n, U32.to_nat(r)), 512n)), U32.to_nat((516 + s2 : U32)), U32.to_nat(w), e3, ULE((516 + s2 : U32), w, hw))
