# bridge-real, layer 40: tar's wb_go (bytes written one by one from
# position j) on a perfect word tree, read back as a list. Oracle-free.
#   MS:     the model of wb_go (rl39 M.set at P, P + 1, ..).
#   WBGO:   wb_go(xs, toArr(t), j) == toArr(MS(xs, d, t, to_nat j)) while
#           j + |xs| < Bd(d) (4 * 2^d bytes).
#   MB:     bytes Q .. Q + k - 1 of the model (Pk.M.byte).
#   WBR:    MB(MS(xs, d, t, P), P + |xs|, 0) == MB(t, P, 0) ++ m8(xs):
#           the bytes before P are kept, then xs's low 8 bits.
#   LA_MB:  sk1's LA (what rw/wb read) is MB on a perfect tree.
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl3.bend as RL3
import ./rl39.bend as RL39
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/proof/word.bend as Wd

def m8(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      Con{U32.and(h, 255), m8(t)}

def MS(xs: List<&2, U32>, +d: Nat, +t: Arr.D.BT, +P: Nat) -> Arr.D.BT:
  match xs:
    case Nil{}:
      t
    case Con{h, r}:
      MS(r, d, RL39.M.set(d, t, P, h), 1n+P)

def MB(+d: Nat, +t: Arr.D.BT, k: Nat, +Q: Nat) -> List<&2, U32>:
  match k:
    case 0n:
      []
    case 1n+p:
      Con{Pk.M.byte(d, t, Q), MB(d, t, p, 1n+Q)}

# Arithmetic
# ----------

# a + (1 + b) < B: 1 + (a + b) < B, so a < B and a + 1 < B
def SUCCL(+a: Nat, +b: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(a, 1n+b), B) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.add(a, b), B) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(a, b), B), Nat.is_lt(Nat.add(a, 1n+b), B), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), 1n+Nat.add(a, b), Nat.add(a, 1n+b), Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), Arr.C4.Nat.add_succ(a, b))), h)

# p + Q < B: Q < B
def LTR(+p: Nat, +Q: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(p, Q), B) == True{} : Bool}) -> {Nat.is_lt(Q, B) == True{} : Bool}:
  Arr.V.Lt.mono(Q, p, B, Equal.trans(Bool, Nat.is_lt(Nat.add(Q, p), B), Nat.is_lt(Nat.add(p, Q), B), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(Q, p), Nat.add(p, Q), Arr.C4.Nat.add_comm(Q, p)), h))

# U64's and the proof kit's 2^k are the same function
def UPEQ(k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, v), Arr.C4.Nat.up(p, v), UPEQ(p, v))

# Writes
# ------

def WBGO(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, xs: List<&2, U32>, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +j: U32, +P: Nat, +hj: {U32.to_nat(j) == P : Nat}, +hb: {Nat.is_lt(Nat.add(P, List.length(&2, U32, xs)), Lk.Bd(d)) == True{} : Bool})
    -> {Tar.wb_go(xs, Arr.AR.toArr(t), j) == Arr.AR.toArr(MS(xs, d, t, P)) : Array<U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +L = List.length(&2, U32, r)
      +hP = Arr.V.Lt.mono(P, 1n+L, Lk.Bd(d), hb)
      +hi = Lk.hi.of(d, j, P, hj, hP)
      +e0 = RL39.SET_OK(d, t, h, hd, j, x, hi)
      +e1 = Equal.cong(Nat, Array<U32>, z => Arr.AR.toArr(RL39.M.set(d, t, z, x)), U32.to_nat(j), P, hj)
      +hb1 = SUCCL(P, L, Lk.Bd(d), hb)
      +hs = Lk.succ.ok(d, h2, j, P, hj, Arr.V.Lt.mono(1n+P, L, Lk.Bd(d), hb1))
      +ih = WBGO(d, hd, h2, r, RL39.M.set(d, t, P, x), RL39.SET_PERF(d, t, P, x, h), (j + 1 : U32), 1n+P, hs, hb1)
      Equal.trans(Array<U32>, Tar.wb_go(r, Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(j, 2n)), U32.shrn(j, 2n), U32.shln(U32.and(j, 3), 3n), x), (j + 1 : U32)), Tar.wb_go(r, Arr.AR.toArr(RL39.M.set(d, t, P, x)), (j + 1 : U32)), Arr.AR.toArr(MS(r, d, RL39.M.set(d, t, P, x), 1n+P)),
        Equal.cong(Array<U32>, Array<U32>, z => Tar.wb_go(r, z, (j + 1 : U32)), Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(j, 2n)), U32.shrn(j, 2n), U32.shln(U32.and(j, 3), 3n), x), Arr.AR.toArr(RL39.M.set(d, t, P, x)),
          Equal.trans(Array<U32>, Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(j, 2n)), U32.shrn(j, 2n), U32.shln(U32.and(j, 3), 3n), x), Arr.AR.toArr(RL39.M.set(d, t, U32.to_nat(j), x)), Arr.AR.toArr(RL39.M.set(d, t, P, x)), e0, e1)),
        ih)

# Reads
# -----

def MB_SNOC(+d: Nat, +t: Arr.D.BT, k: Nat, +Q: Nat) -> {MB(d, t, 1n+k, Q) == List.append(&2, U32, MB(d, t, k, Q), [Pk.M.byte(d, t, Nat.add(k, Q))]) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +e1 = MB_SNOC(d, t, p, 1n+Q)
      +e2 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, MB(d, t, p, 1n+Q), [Pk.M.byte(d, t, z)]), Nat.add(p, 1n+Q), 1n+Nat.add(p, Q), Arr.C4.Nat.add_succ(p, Q))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pk.M.byte(d, t, Q), z}, MB(d, t, 1n+p, 1n+Q), List.append(&2, U32, MB(d, t, p, 1n+Q), [Pk.M.byte(d, t, 1n+Nat.add(p, Q))]),
        Equal.trans(List<&2, U32>, MB(d, t, 1n+p, 1n+Q), List.append(&2, U32, MB(d, t, p, 1n+Q), [Pk.M.byte(d, t, Nat.add(p, 1n+Q))]), List.append(&2, U32, MB(d, t, p, 1n+Q), [Pk.M.byte(d, t, 1n+Nat.add(p, Q))]), e1, e2))

# a set at P keeps the bytes Q .. Q + k - 1 below it
def MB_EQ(+d: Nat, +t: Arr.D.BT, +P: Nat, +x: U32, k: Nat, +Q: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +hPB: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}, +hq: {Nat.is_lt(Nat.add(k, Q), 1n+P) == True{} : Bool})
    -> {MB(d, RL39.M.set(d, t, P, x), k, Q) == MB(d, t, k, Q) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hQ = LTR(p, Q, P, hq)
      +hq2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+Q), 1n+P), Nat.is_lt(1n+Nat.add(p, Q), 1n+P), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), Nat.add(p, 1n+Q), 1n+Nat.add(p, Q), Arr.C4.Nat.add_succ(p, Q)), hq)
      +hk = Pk.q4.lt(P, Arr.AR.P2(d), hPB)
      +hj = Pk.q4.lt(Q, Arr.AR.P2(d), Arr.BP.lt.trans(Q, P, Lk.Bd(d), hQ, hPB))
      +e1 = RL39.RS(d, t, P, Q, x, h, hk, hj)
      +e2 = Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(x, 255), Pk.M.byte(d, t, Q)), Nat.is_eq(Q, P), False{}, Lk.lt.ne(Q, P, hQ))
      +eb = Equal.trans(U32, Pk.M.byte(d, RL39.M.set(d, t, P, x), Q), Bool.pick(U32, Nat.is_eq(Q, P), U32.and(x, 255), Pk.M.byte(d, t, Q)), Pk.M.byte(d, t, Q), e1, e2)
      +er = MB_EQ(d, t, P, x, p, 1n+Q, h, hPB, hq2)
      Equal.trans(List<&2, U32>, Con{Pk.M.byte(d, RL39.M.set(d, t, P, x), Q), MB(d, RL39.M.set(d, t, P, x), p, 1n+Q)}, Con{Pk.M.byte(d, t, Q), MB(d, RL39.M.set(d, t, P, x), p, 1n+Q)}, Con{Pk.M.byte(d, t, Q), MB(d, t, p, 1n+Q)},
        Equal.cong(U32, List<&2, U32>, z => Con{z, MB(d, RL39.M.set(d, t, P, x), p, 1n+Q)}, Pk.M.byte(d, RL39.M.set(d, t, P, x), Q), Pk.M.byte(d, t, Q), eb),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pk.M.byte(d, t, Q), z}, MB(d, RL39.M.set(d, t, P, x), p, 1n+Q), MB(d, t, p, 1n+Q), er))

# bytes 0 .. P of t set at P: bytes 0 .. P - 1 of t, then x's low 8 bits
def SNOC_SET(+d: Nat, +t: Arr.D.BT, +P: Nat, +x: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hPB: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool})
    -> {MB(d, RL39.M.set(d, t, P, x), 1n+P, 0n) == List.append(&2, U32, MB(d, t, P, 0n), [U32.and(x, 255)]) : List<&2, U32>}:
  +t1 = RL39.M.set(d, t, P, x)
  +hk = Pk.q4.lt(P, Arr.AR.P2(d), hPB)
  +e1 = MB_SNOC(d, t1, P, 0n)
  +hq = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 0n), 1n+P), Nat.is_lt(P, 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P)), Lk.lt.self(P))
  +e2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, [Pk.M.byte(d, t1, Nat.add(P, 0n))]), MB(d, t1, P, 0n), MB(d, t, P, 0n), MB_EQ(d, t, P, x, P, 0n, h, hPB, hq))
  +eb = Equal.trans(U32, Pk.M.byte(d, t1, Nat.add(P, 0n)), Pk.M.byte(d, t1, P), U32.and(x, 255),
    Equal.cong(Nat, U32, z => Pk.M.byte(d, t1, z), Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P)),
    Equal.trans(U32, Pk.M.byte(d, t1, P), Bool.pick(U32, Nat.is_eq(P, P), U32.and(x, 255), Pk.M.byte(d, t, P)), U32.and(x, 255), RL39.RS(d, t, P, P, x, h, hk, hk),
      Equal.cong(Bool, U32, c => Bool.pick(U32, c, U32.and(x, 255), Pk.M.byte(d, t, P)), Nat.is_eq(P, P), True{}, Pk.eq.refl(P))))
  +e3 = Equal.cong(U32, List<&2, U32>, z => List.append(&2, U32, MB(d, t, P, 0n), [z]), Pk.M.byte(d, t1, Nat.add(P, 0n)), U32.and(x, 255), eb)
  Equal.trans(List<&2, U32>, MB(d, t1, 1n+P, 0n), List.append(&2, U32, MB(d, t1, P, 0n), [Pk.M.byte(d, t1, Nat.add(P, 0n))]), List.append(&2, U32, MB(d, t, P, 0n), [U32.and(x, 255)]), e1,
    Equal.trans(List<&2, U32>, List.append(&2, U32, MB(d, t1, P, 0n), [Pk.M.byte(d, t1, Nat.add(P, 0n))]), List.append(&2, U32, MB(d, t, P, 0n), [Pk.M.byte(d, t1, Nat.add(P, 0n))]), List.append(&2, U32, MB(d, t, P, 0n), [U32.and(x, 255)]), e2, e3))

# what wb_go's model reads back
def WBR(+d: Nat, xs: List<&2, U32>, +t: Arr.D.BT, +P: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +hb: {Nat.is_lt(Nat.add(P, List.length(&2, U32, xs)), Lk.Bd(d)) == True{} : Bool})
    -> {MB(d, MS(xs, d, t, P), Nat.add(P, List.length(&2, U32, xs)), 0n) == List.append(&2, U32, MB(d, t, P, 0n), m8(xs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      Equal.trans(List<&2, U32>, MB(d, t, Nat.add(P, 0n), 0n), MB(d, t, P, 0n), List.append(&2, U32, MB(d, t, P, 0n), []),
        Equal.cong(Nat, List<&2, U32>, z => MB(d, t, z, 0n), Nat.add(P, 0n), P, Arr.C4.Nat.add_zero(P)),
        Equal.sym(List<&2, U32>, List.append(&2, U32, MB(d, t, P, 0n), []), MB(d, t, P, 0n), RL3.AN(MB(d, t, P, 0n))))
    case Con{+x, +r}:
      +L = List.length(&2, U32, r)
      +t1 = RL39.M.set(d, t, P, x)
      +T2 = MS(r, d, t1, 1n+P)
      +hPB = Arr.V.Lt.mono(P, 1n+L, Lk.Bd(d), hb)
      +hb1 = SUCCL(P, L, Lk.Bd(d), hb)
      +s1 = Equal.cong(Nat, List<&2, U32>, z => MB(d, T2, z, 0n), Nat.add(P, 1n+L), 1n+Nat.add(P, L), Arr.C4.Nat.add_succ(P, L))
      +s2 = WBR(d, r, t1, 1n+P, RL39.SET_PERF(d, t, P, x, h), hb1)
      +s3 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, m8(r)), MB(d, t1, 1n+P, 0n), List.append(&2, U32, MB(d, t, P, 0n), [U32.and(x, 255)]), SNOC_SET(d, t, P, x, h, hPB))
      +s4 = RL3.AA(MB(d, t, P, 0n), [U32.and(x, 255)], m8(r))
      Equal.trans(List<&2, U32>, MB(d, T2, Nat.add(P, 1n+L), 0n), MB(d, T2, 1n+Nat.add(P, L), 0n), List.append(&2, U32, MB(d, t, P, 0n), Con{U32.and(x, 255), m8(r)}), s1,
        Equal.trans(List<&2, U32>, MB(d, T2, 1n+Nat.add(P, L), 0n), List.append(&2, U32, MB(d, t1, 1n+P, 0n), m8(r)), List.append(&2, U32, MB(d, t, P, 0n), Con{U32.and(x, 255), m8(r)}), s2,
          Equal.trans(List<&2, U32>, List.append(&2, U32, MB(d, t1, 1n+P, 0n), m8(r)), List.append(&2, U32, List.append(&2, U32, MB(d, t, P, 0n), [U32.and(x, 255)]), m8(r)), List.append(&2, U32, MB(d, t, P, 0n), Con{U32.and(x, 255), m8(r)}), s3, s4)))

# sk1's reads are the model's
def snd(r: Array<U32> & U32) -> U32:
  match r:
    case (a, x):
      x

def BNM(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +P: Nat, +hP: {Nat.is_lt(P, Lk.Bd(d)) == True{} : Bool}) -> {SK1.BN(t, P) == Pk.M.byte(d, t, P) : U32}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +j = U32.from_nat(P)
  +hj = Wd.TNFN(P, U, UPEQ(32n, 1n), Arr.BP.lt.trans(P, Lk.Bd(d), U, hP, Lk.Bd.lt(d, h2)))
  +e1 = SK1.BA(t, j)
  +e2 = Lk.bt(d, hd, t, h, j, P, hj, hP)
  Equal.cong(Array<U32> & U32, U32, z => snd(z), (Arr.AR.toArr(t), SK1.BV(t, j)), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)),
    Equal.trans(Array<U32> & U32, (Arr.AR.toArr(t), SK1.BV(t, j)), Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), Pk.M.byte(d, t, P)),
      Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(t), j), (Arr.AR.toArr(t), SK1.BV(t, j)), e1), e2))

def LA_MB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    k: Nat, +P: Nat, +hb: {Nat.is_lt(Nat.add(k, P), 1n+Lk.Bd(d)) == True{} : Bool}) -> {SK1.LA(t, k, P) == MB(d, t, k, P) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +hP = LTR(p, P, Lk.Bd(d), hb)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+P), 1n+Lk.Bd(d)), Nat.is_lt(1n+Nat.add(p, P), 1n+Lk.Bd(d)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Lk.Bd(d)), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P)), hb)
      Equal.trans(List<&2, U32>, Con{SK1.BN(t, P), SK1.LA(t, p, 1n+P)}, Con{Pk.M.byte(d, t, P), SK1.LA(t, p, 1n+P)}, Con{Pk.M.byte(d, t, P), MB(d, t, p, 1n+P)},
        Equal.cong(U32, List<&2, U32>, z => Con{z, SK1.LA(t, p, 1n+P)}, SK1.BN(t, P), Pk.M.byte(d, t, P), BNM(d, hd, h2, t, h, P, hP)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{Pk.M.byte(d, t, P), z}, SK1.LA(t, p, 1n+P), MB(d, t, p, 1n+P), LA_MB(d, hd, h2, t, h, p, 1n+P, hb2)))
