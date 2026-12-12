# bridge-xgz 3, layer 9: the gz window's base stays a multiple of 4.
# Rr.drop_for(n, s) = pick(s < h, s, h) & ~3 with h = pick(32768 < n,
# n - 32768, 0): 4 dq(n, s), at most n (DFLE); so after a refill the base
# add_u32(b, drop_for(n, s)) is dd(qb + dq(n, s)) when b = dd(qb) and
# b + n <= |D| < 2^64 (BASE, the twin of rl48 SJ_AL).
import Base
import ../core.bend as Tar
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

def hh(+n: U32) -> U32:
  Rr.pick(U32.is_lt(32768, n), (n - 32768 : U32), 0)

def pk(+n: U32, +s: U32) -> U32:
  Rr.pick(U32.is_lt(s, hh(n)), s, hh(n))

# Exported: drop_for's quarter
def dq(+n: U32, +s: U32) -> Nat:
  Pk.q4(U32.to_nat(pk(n, s)))

# pick(a < b, a, b) <= b
def PKR(c: Bool, +a: U32, +b: U32, +ec: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(b), U32.to_nat(Rr.pick(c, a, b))) == False{} : Bool}:
  match c:
    case True{}:
      +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), ec)
      Pk.ge.pred(U32.to_nat(b), U32.to_nat(a), Nt.lt.nsucc(U32.to_nat(a), U32.to_nat(b), hn))
    case False{}:
      Pk.lt.irrefl(U32.to_nat(b))

# h <= n
def HLE(c: Bool, +n: U32, +ec: {U32.is_lt(32768, n) == c : Bool}) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat(Rr.pick(c, (n - 32768 : U32), 0))) == False{} : Bool}:
  match c:
    case True{}:
      +N = U32.to_nat(n)
      +K = U32.to_nat(32768)
      +hn = Equal.trans(Bool, Nat.is_lt(K, N), U32.is_lt(32768, n), True{}, Equal.sym(Bool, U32.is_lt(32768, n), Nat.is_lt(K, N), Arr.AR.u32.lt(32768, n)), ec)
      +hge = Nt.le.flip(K, N, Nt.lt.le1(K, N, hn))
      +e = Arr.BP.U.sub(n, 32768, hge)
      Equal.trans(Bool, Nat.is_lt(N, U32.to_nat((n - 32768 : U32))), Nat.is_lt(N, Nat.sub(N, K)), False{},
        Equal.cong(Nat, Bool, y => Nat.is_lt(N, y), U32.to_nat((n - 32768 : U32)), Nat.sub(N, K), e),
        Nt.le.flip(Nat.sub(N, K), N, RL43.SUBLE(N, K)))
    case False{}:
      Nt.lt0(U32.to_nat(n))

# x & ~3 <= x
def MLE(+x: U32) -> {Nat.is_lt(U32.to_nat(x), U32.to_nat((x .&. 4294967292 : U32))) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat((x .&. 4294967292 : U32))), Nat.is_lt(U32.to_nat(x), RL41.dd(Pk.q4(U32.to_nat(x)))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), U32.to_nat((x .&. 4294967292 : U32)), RL41.dd(Pk.q4(U32.to_nat(x))), RL42.MASK(x)),
    RL42.DQ_LE(U32.to_nat(x)))

# Exported: drop_for(n, s) <= n
def DFLE(+n: U32, +s: U32) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat(Rr.drop_for(n, s))) == False{} : Bool}:
  Lk.ge.trans(U32.to_nat(n), U32.to_nat(hh(n)), U32.to_nat(Rr.drop_for(n, s)), HLE(U32.is_lt(32768, n), n, {==}),
    Lk.ge.trans(U32.to_nat(hh(n)), U32.to_nat(pk(n, s)), U32.to_nat(Rr.drop_for(n, s)), PKR(U32.is_lt(s, hh(n)), s, hh(n), {==}), MLE(pk(n, s))))

# Exported: drop_for(n, s) is 4 dq(n, s)
def DFQ(+n: U32, +s: U32) -> {U32.to_nat(Rr.drop_for(n, s)) == RL41.dd(dq(n, s)) : Nat}:
  RL42.MASK(pk(n, s))

# Exported: the base after a refill, as a Nat
def BADD(+D: List<&2, U32>, +b: U64.U64, +n: U32, +s: U32,
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(b), U32.to_nat(n)), 1n+List.length(&2, U32, D)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(b, Rr.drop_for(n, s))) == Nat.add(U64.to_nat(b), U32.to_nat(Rr.drop_for(n, s))) : Nat}:
  +B = U64.to_nat(b)
  +S = U32.to_nat(Rr.drop_for(n, s))
  +N = U32.to_nat(n)
  RL45.EB(D, b, Rr.drop_for(n, s), Nt.le.trans(Nat.add(B, S), Nat.add(B, N), List.length(&2, U32, D), Nt.add.le.r(B, S, N, Nt.nlt.le(S, N, DFLE(n, s))), hB), hI)

# Exported: the base after a refill stays 4-aligned
def BASE(+D: List<&2, U32>, +b: U64.U64, +n: U32, +s: U32, +qb: Nat, +eq: {U64.to_nat(b) == RL41.dd(qb) : Nat},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(b), U32.to_nat(n)), 1n+List.length(&2, U32, D)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(b, Rr.drop_for(n, s))) == RL41.dd(Nat.add(qb, dq(n, s))) : Nat}:
  +S = U32.to_nat(Rr.drop_for(n, s))
  +Q = dq(n, s)
  Equal.trans(Nat, U64.to_nat(U64.add_u32(b, Rr.drop_for(n, s))), Nat.add(U64.to_nat(b), S), RL41.dd(Nat.add(qb, Q)), BADD(D, b, n, s, hB, hI),
    Equal.trans(Nat, Nat.add(U64.to_nat(b), S), Nat.add(RL41.dd(qb), RL41.dd(Q)), RL41.dd(Nat.add(qb, Q)),
      Equal.trans(Nat, Nat.add(U64.to_nat(b), S), Nat.add(RL41.dd(qb), S), Nat.add(RL41.dd(qb), RL41.dd(Q)),
        Equal.cong(Nat, Nat, z => Nat.add(z, S), U64.to_nat(b), RL41.dd(qb), eq),
        Equal.cong(Nat, Nat, z => Nat.add(RL41.dd(qb), z), S, RL41.dd(Q), DFQ(n, s))),
      Equal.trans(Nat, Nat.add(RL41.dd(qb), RL41.dd(Q)), Nat.double(Nat.add(Nat.double(qb), Nat.double(Q))), RL41.dd(Nat.add(qb, Q)),
        Equal.sym(Nat, Nat.double(Nat.add(Nat.double(qb), Nat.double(Q))), Nat.add(RL41.dd(qb), RL41.dd(Q)), Arr.C4.Nat.double_add(Nat.double(qb), Nat.double(Q))),
        Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Nat.double(qb), Nat.double(Q)), Nat.double(Nat.add(qb, Q)), Equal.sym(Nat, Nat.double(Nat.add(qb, Q)), Nat.add(Nat.double(qb), Nat.double(Q)), Arr.C4.Nat.double_add(qb, Q))))))
