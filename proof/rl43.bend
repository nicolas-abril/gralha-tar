# bridge-real, layer 43: the standard input's refill at Go level. The walk
# asks QFillIn for the input's next bytes (core.bend refill, CIn); the
# model answers from its input list (m_other); SOIn2 resumes in in_more.
# ss = ssv(s, n), keep = kv(s, n), want = wv(c, s, n) (c the cap, wcap()),
# bs = bsr(c, ..) the model's bytes, g = gv(c, ..) = llen(bs, 0).
#   GO_IN:   one model step from the refill to the walk's next look, at the
#            window wb_go(bs, sl_loop(..), keep), CIn{keep + g, base + ss,
#            g < want, path} (definitional, per f).
#   STEP_IN: the same at the model window toArr(ntv(d, c, T, ..)) (rl42 ARR),
#            d a parameter; STEP18 at tar's window (d = 18, c = wcap()).
#   INV_IN:  rw(new, t - ss, keep + g) ++ bin(inp, base + ss, keep + g) ==
#            rw(T, t, n) ++ bin(inp, base, n) for ss <= t <= n, the input
#            bytes (m8(inp) == inp), base + n and base + ss not wrapping.
#   EOF_IN:  g < want: bin(inp, base + ss, keep + g) == [].
#   NW:      keep + g <= c (the window stays within the cap).
# Oracle-free: the model's input is a parameter.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl3.bend as RL3
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./ub.bend as UB
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# the words dropped, and the bytes the model reads
def ssv(+s: U32, +n: U32) -> U32:
  (Tar.umin(s, n) .&. 4294967292 : U32)

# Lists
# -----

# a take, then the rest from its length, is the list
def TDL(xs: List<&2, U32>, k: Nat) -> {List.append(&2, U32, List.take(&2, U32, xs, k), List.drop(&2, U32, xs, List.length(&2, U32, List.take(&2, U32, xs, k)))) == xs : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{+h, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, List.append(&2, U32, List.take(&2, U32, t, p), List.drop(&2, U32, t, List.length(&2, U32, List.take(&2, U32, t, p)))), t, TDL(t, p))

def DD(xs: List<&2, U32>, a: Nat, +b: Nat) -> {List.drop(&2, U32, List.drop(&2, U32, xs, a), b) == List.drop(&2, U32, xs, Nat.add(a, b)) : List<&2, U32>}:
  match xs a:
    case Nil{} a:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      DD(t, p, b)

# a short take took all: nothing is left after it
def TKS(xs: List<&2, U32>, k: Nat, h: {Nat.is_lt(List.length(&2, U32, List.take(&2, U32, xs, k)), k) == True{} : Bool})
    -> {List.drop(&2, U32, xs, List.length(&2, U32, List.take(&2, U32, xs, k))) == [] : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{x, t} 0n:
      Arr.C1.Bool.clash.ft({List.drop(&2, U32, Con{x, t}, 0n) == [] : List<&2, U32>}, h)
    case Con{x, t} 1n+p:
      TKS(t, p, h)

def TKLE(xs: List<&2, U32>, k: Nat) -> {Nat.is_lt(List.length(&2, U32, List.take(&2, U32, xs, k)), 1n+k) == True{} : Bool}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      TKLE(t, p)

def M8T(xs: List<&2, U32>, k: Nat) -> {RL40.m8(List.take(&2, U32, xs, k)) == List.take(&2, U32, RL40.m8(xs), k) : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{x, t} 0n:
      {==}
    case Con{+x, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{U32.and(x, 255), z}, RL40.m8(List.take(&2, U32, t, p)), List.take(&2, U32, RL40.m8(t), p), M8T(t, p))

def M8D(xs: List<&2, U32>, k: Nat) -> {RL40.m8(List.drop(&2, U32, xs, k)) == List.drop(&2, U32, RL40.m8(xs), k) : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      M8D(t, p)

# the bytes read are bytes when the input is
def M8B(+inp: List<&2, U32>, +B: Nat, +W: Nat, +h8: {RL40.m8(inp) == inp : List<&2, U32>})
    -> {RL40.m8(List.take(&2, U32, List.drop(&2, U32, inp, B), W)) == List.take(&2, U32, List.drop(&2, U32, inp, B), W) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, RL40.m8(List.take(&2, U32, List.drop(&2, U32, inp, B), W)), List.take(&2, U32, RL40.m8(List.drop(&2, U32, inp, B)), W), List.take(&2, U32, List.drop(&2, U32, inp, B), W), M8T(List.drop(&2, U32, inp, B), W),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, W), RL40.m8(List.drop(&2, U32, inp, B)), List.drop(&2, U32, inp, B),
      Equal.trans(List<&2, U32>, RL40.m8(List.drop(&2, U32, inp, B)), List.drop(&2, U32, RL40.m8(inp), B), List.drop(&2, U32, inp, B), M8D(inp, B),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, B), RL40.m8(inp), inp, h8))))

# llen counts from a without wrapping (cr23's LLV on List.length)
def LLV(xs: List<&2, U32>, +a: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(a), List.length(&2, U32, xs)), U) == True{} : Bool})
    -> {U32.to_nat(Tar.llen(xs, a)) == Nat.add(U32.to_nat(a), List.length(&2, U32, xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), Arr.C4.Nat.add_zero(U32.to_nat(a)))
    case Con{x, +t}:
      +n = U32.to_nat(a)
      +m = List.length(&2, U32, t)
      +es = Arr.C4.Nat.add_succ(n, m)
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(n, m), U), Nat.is_lt(Nat.add(n, 1n+m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)), hb)
      +h0 = Nt.lt.sub2(n, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es, Nt.le.addr(n, m))
      +hU = Equal.trans(Bool, Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+n, z), Arr.C4.Nat.up(32n, 1n), U, eU), Nt.lt.st(n, Nat.add(n, 1n+m), U, h0, hb))
      +e1 = Nt.succ.gen(a, n, {==}, hU)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((a + 1 : U32)), m), U), Nat.is_lt(1n+Nat.add(n, m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), U), U32.to_nat((a + 1 : U32)), 1n+n, e1), hb2)
      Equal.trans(Nat, U32.to_nat(Tar.llen(t, (a + 1 : U32))), Nat.add(U32.to_nat((a + 1 : U32)), m), Nat.add(n, 1n+m), LLV(t, (a + 1 : U32), U, eU, hb3),
        Equal.trans(Nat, Nat.add(U32.to_nat((a + 1 : U32)), m), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.cong(Nat, Nat, z => Nat.add(z, m), U32.to_nat((a + 1 : U32)), 1n+n, e1), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)))

# Numbers
# -------

def UNTm(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), h)

# W < 4 2^d (mgw's BDG)
def BDG(+W: U32, +d: Nat, +hd: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h: {U32.is_lt(W, Arr.AR.A.pow(2n+d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(W), Lk.Bd(d)) == True{} : Bool}:
  +E = Arr.AR.pow.val(2n+d, hd)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(W), Lk.Bd(d)), Nat.is_lt(U32.to_nat(W), U32.to_nat(Arr.AR.A.pow(2n+d))), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(W), y), Lk.Bd(d), U32.to_nat(Arr.AR.A.pow(2n+d)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(2n+d)), Lk.Bd(d), E)), UNTm(W, Arr.AR.A.pow(2n+d), h))

def WB18() -> {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(18n)) == True{} : Bool}:
  BDG(Tar.wcap(), 18n, {==}, {==})

# Bd grows with its exponent (symbolic d, f: no number is built)
def BDM(+d: Nat, +f: Nat, +h: {Nat.is_lt(d, f) == True{} : Bool}) -> {Nat.is_lt(Lk.Bd(d), Lk.Bd(f)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(Nat.double(Arr.AR.P2(d))), Nat.double(Nat.double(Arr.AR.P2(f)))), Nat.is_lt(Nat.double(Arr.AR.P2(d)), Nat.double(Arr.AR.P2(f))), True{},
    Arr.BP.dbl.lt(Nat.double(Arr.AR.P2(d)), Nat.double(Arr.AR.P2(f))),
    Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.AR.P2(d)), Nat.double(Arr.AR.P2(f))), Nat.is_lt(Arr.AR.P2(d), Arr.AR.P2(f)), True{}, Arr.BP.dbl.lt(Arr.AR.P2(d), Arr.AR.P2(f)), Arr.AR.p2.lt(d, f, h)))

# Bd(1 + d) is Bd(d) doubled (symbolic d)
def BDS(+d: Nat) -> {Lk.Bd(1n+d) == Nat.double(Lk.Bd(d)) : Nat}:
  {==}

# B + K < 2B when K < B
def KB(+B: Nat, +K: Nat, +h: {Nat.is_lt(K, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(B, K), Nat.double(B)) == True{} : Bool}:
  Nt.addlt(B, K, B, Nt.le.refl(B), h)

# 512 + (B + 511) < 2B and 512 + (512 + (B + 511)) < 2B when 1535 < B
# (B symbolic: the sums are rearranged by computation on 1023 / 1535 steps)
def KB1(+B: Nat, +h: {Nat.is_lt(1535n, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(512n, Nat.add(B, 511n)), Nat.double(B)) == True{} : Bool}:
  +e1 = Equal.cong(Nat, Nat, y => Nat.add(512n, y), Nat.add(B, 511n), Nat.add(511n, B), Nt.add.comm(B, 511n))
  +e2 = Equal.trans(Nat, Nat.add(512n, Nat.add(B, 511n)), Nat.add(1023n, B), Nat.add(B, 1023n), e1, Nt.add.comm(1023n, B))
  +h1 = Arr.BP.lt.trans(1023n, 1535n, B, {==}, h)
  Equal.trans(Bool, Nat.is_lt(Nat.add(512n, Nat.add(B, 511n)), Nat.double(B)), Nat.is_lt(Nat.add(B, 1023n), Nat.double(B)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, Nat.double(B)), Nat.add(512n, Nat.add(B, 511n)), Nat.add(B, 1023n), e2), KB(B, 1023n, h1))

def KB2(+B: Nat, +h: {Nat.is_lt(1535n, B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(512n, Nat.add(512n, Nat.add(B, 511n))), Nat.double(B)) == True{} : Bool}:
  +e1 = Equal.cong(Nat, Nat, y => Nat.add(512n, Nat.add(512n, y)), Nat.add(B, 511n), Nat.add(511n, B), Nt.add.comm(B, 511n))
  +e2 = Equal.trans(Nat, Nat.add(512n, Nat.add(512n, Nat.add(B, 511n))), Nat.add(1535n, B), Nat.add(B, 1535n), e1, Nt.add.comm(1535n, B))
  Equal.trans(Bool, Nat.is_lt(Nat.add(512n, Nat.add(512n, Nat.add(B, 511n))), Nat.double(B)), Nat.is_lt(Nat.add(B, 1535n), Nat.double(B)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, Nat.double(B)), Nat.add(512n, Nat.add(512n, Nat.add(B, 511n))), Nat.add(B, 1535n), e2), KB(B, 1535n, h))

# T + 512 + C + P + 512 < 8B when T, C <= B, P < 512 < B (B symbolic)
def SB4G(+B: Nat, +T: Nat, +C: Nat, +P: Nat, +hT: {Nat.is_lt(T, 1n+B) == True{} : Bool}, +hC: {Nat.is_lt(C, 1n+B) == True{} : Bool}, +hP: {Nat.is_lt(P, 512n) == True{} : Bool}, +h5: {Nat.is_lt(512n, B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n), Nat.double(Nat.double(Nat.double(B)))) == True{} : Bool}:
  +h512 = Nt.lt.le1(512n, B, h5)
  +m1 = Nt.add.le(T, 512n, B, B, hT, h512)
  +m2 = Nt.add.le(Nat.add(T, 512n), C, Nat.add(B, B), B, m1, hC)
  +m3 = Nt.add.le(Nat.add(Nat.add(T, 512n), C), P, Nat.add(Nat.add(B, B), B), B, m2, Nt.le.trans(P, 512n, B, Nt.lt.le1(P, 512n, hP), h512))
  +m4 = Nt.add.le(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n, Nat.add(Nat.add(Nat.add(B, B), B), B), 512n, m3, Nt.le.refl(512n))
  +eQ = Equal.trans(Nat, Nat.add(Nat.add(Nat.add(B, B), B), B), Nat.add(Nat.add(B, B), Nat.add(B, B)), Nat.double(Nat.double(B)), Arr.C4.Nat.add_assoc(Nat.add(B, B), B, B),
    Equal.sym(Nat, Nat.double(Nat.double(B)), Nat.add(Nat.add(B, B), Nat.add(B, B)), Equal.trans(Nat, Nat.double(Nat.double(B)), Nat.add(Nat.double(B), Nat.double(B)), Nat.add(Nat.add(B, B), Nat.add(B, B)), Nt.dbl.add(Nat.double(B)),
      Equal.cong(Nat, Nat, y => Nat.add(y, y), Nat.double(B), Nat.add(B, B), Nt.dbl.add(B)))))
  +m5 = Nt.le.rwb(Nat.add(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n), Nat.add(Nat.add(Nat.add(Nat.add(B, B), B), B), 512n), Nat.add(Nat.double(Nat.double(B)), 512n), Equal.cong(Nat, Nat, y => Nat.add(y, 512n), Nat.add(Nat.add(Nat.add(B, B), B), B), Nat.double(Nat.double(B)), eQ), m4)
  +hBQ = Nt.le.trans(B, Nat.double(B), Nat.double(Nat.double(B)), Nt.LE2(B), Nt.LE2(Nat.double(B)))
  +h5Q = Nt.lt.le(B, 512n, Nat.double(Nat.double(B)), h5, hBQ)
  Nt.le.lt(Nat.add(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n), Nat.add(Nat.double(Nat.double(B)), 512n), Nat.double(Nat.double(Nat.double(B))), m5, KB(Nat.double(Nat.double(B)), 512n, h5Q))

# Bd(3 + d) is Bd(d) doubled three times (symbolic d)
def BD3(+d: Nat) -> {Lk.Bd(3n+d) == Nat.double(Nat.double(Nat.double(Lk.Bd(d)))) : Nat}:
  {==}

# SB4G at B = Bd(d): the sum is below Bd(3 + d)
def SB4D(+d: Nat, +T: Nat, +C: Nat, +P: Nat, +hT: {Nat.is_lt(T, 1n+Lk.Bd(d)) == True{} : Bool}, +hC: {Nat.is_lt(C, 1n+Lk.Bd(d)) == True{} : Bool}, +hP: {Nat.is_lt(P, 512n) == True{} : Bool}, +h5: {Nat.is_lt(512n, Lk.Bd(d)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n), Lk.Bd(3n+d)) == True{} : Bool}:
  Nt.lt.sub2(Nat.add(Nat.add(Nat.add(Nat.add(T, 512n), C), P), 512n), Lk.Bd(3n+d), Nat.double(Nat.double(Nat.double(Lk.Bd(d)))), BD3(d), SB4G(Lk.Bd(d), T, C, P, hT, hC, hP, h5))

# 1535 < Bd(18) (a short walk: the small side stops it)
def B1535() -> {Nat.is_lt(1535n, Lk.Bd(18n)) == True{} : Bool}:
  {==}

# 512 + (Bd(18) + 511) < Bd(19), 512 + (512 + (Bd(18) + 511)) < Bd(19)
def KB1B() -> {Nat.is_lt(Nat.add(512n, Nat.add(Lk.Bd(18n), 511n)), Lk.Bd(19n)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Bd(19n), Nat.double(Lk.Bd(18n)), BDS(18n)) : {Nat.is_lt(Nat.add(512n, Nat.add(Lk.Bd(18n), 511n)), _) == True{} : Bool}
  KB1(Lk.Bd(18n), B1535())

def KB2B() -> {Nat.is_lt(Nat.add(512n, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))), Lk.Bd(19n)) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Bd(19n), Nat.double(Lk.Bd(18n)), BDS(18n)) : {Nat.is_lt(Nat.add(512n, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))), _) == True{} : Bool}
  KB2(Lk.Bd(18n), B1535())

# t + 512 + wcap fits a U32 (the one closed bound EA needs: ub W32 from the
# words' sum, no closed 2^32 walk)
def WC512() -> {Nat.is_lt(Nat.add(512n, U32.to_nat(Tar.wcap())), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  UB.W32(Tar.wcap(), {==}, {==})

# no wrap past the data: t + pad, t inside a window (t <= n <= wcap), pad < 512
# (the one copy: ls17, rl56, rl58 and rp7a had it, each re-deriving 2^20 bounds)
def EA(+t: U32, +n: U32, +pad: U32, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool})
    -> {U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}:
  +hw = Nt.le.trans(U32.to_nat(t), U32.to_nat(n), U32.to_nat(Tar.wcap()), Nt.nlt.le(U32.to_nat(t), U32.to_nat(n), htn), hN)
  +h4 = Nt.lt.add2(U32.to_nat(pad), 512n, U32.to_nat(t), U32.to_nat(Tar.wcap()), hp, hw)
  +h5 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(pad)), Nat.add(512n, U32.to_nat(Tar.wcap()))), Nat.is_lt(Nat.add(U32.to_nat(pad), U32.to_nat(t)), Nat.add(512n, U32.to_nat(Tar.wcap()))), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(y, Nat.add(512n, U32.to_nat(Tar.wcap()))), Nat.add(U32.to_nat(t), U32.to_nat(pad)), Nat.add(U32.to_nat(pad), U32.to_nat(t)), Nt.add.comm(U32.to_nat(t), U32.to_nat(pad))), h4)
  Arr.BP.U.add(t, pad, Nt.lt.le(Nat.add(512n, U32.to_nat(Tar.wcap())), Nat.add(U32.to_nat(t), U32.to_nat(pad)), Arr.C4.Nat.up(32n, 1n), h5, Nt.lt.le1(Nat.add(512n, U32.to_nat(Tar.wcap())), Arr.C4.Nat.up(32n, 1n), WC512())))

# a - b <= a
def SUBLE(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+x 0n:
      Lk.lt.self(1n+x)
    case 1n+(+x) 1n+(+y):
      Arr.V.Lt.succ(Nat.sub(x, y), 1n+x, SUBLE(x, y))

# The refill at a window of 2^d words (d = 18 for tar's)
# ------------------------------------------------------

def kv(+s: U32, +n: U32) -> U32:
  (n - ssv(s, n) : U32)

def wv(+c: U32, +s: U32, +n: U32) -> U32:
  (c - kv(s, n) : U32)

def bs0(+inp: List<&2, U32>, +base: U64.U64, +n: U32) -> List<&2, U32>:
  List.drop(&2, U32, inp, U64.to_nat(U64.add_u32(base, n)))

def bsr(+c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32) -> List<&2, U32>:
  List.take(&2, U32, bs0(inp, base, n), U32.to_nat(wv(c, s, n)))

def gv(+c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32) -> U32:
  Tar.llen(bsr(c, inp, base, s, n), 0)

def qv(+s: U32, +n: U32) -> Nat:
  Pk.q4(U32.to_nat(Tar.umin(s, n)))

def kp(+s: U32, +n: U32) -> Nat:
  Nat.sub(U32.to_nat(n), U32.to_nat(ssv(s, n)))

def ntv(+d: Nat, +c: U32, +T: Arr.D.BT, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32) -> Arr.D.BT:
  RL42.NT(d, T, qv(s, n), kp(s, n), bsr(c, inp, base, s, n))

# the source's bytes past a window
def bin(+inp: List<&2, U32>, +base: U64.U64, +n: U32) -> List<&2, U32>:
  List.drop(&2, U32, inp, Nat.add(U64.to_nat(base), U32.to_nat(n)))

# kept + read bytes fit the window
def KGB(+c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))), 1n+U32.to_nat(c)) == True{} : Bool}:
  +N = U32.to_nat(n)
  +Wc = U32.to_nat(c)
  +KP = kp(s, n)
  +Wn = U32.to_nat(wv(c, s, n))
  +G = List.length(&2, U32, bsr(c, inp, base, s, n))
  +hKW = Nt.le.trans(KP, N, Wc, SUBLE(N, U32.to_nat(ssv(s, n))), hN)
  +eK = RL42.KEEP(n, ssv(s, n), RL42.SS_N(s, n))
  +hf = RL42.RWR(Wc, KP, U32.to_nat(kv(s, n)), False{}, Equal.sym(Nat, U32.to_nat(kv(s, n)), KP, eK), Nt.le.flip(KP, Wc, hKW))
  +eW = Equal.trans(Nat, Wn, Nat.sub(Wc, U32.to_nat(kv(s, n))), Nat.sub(Wc, KP), Arr.BP.U.sub(c, kv(s, n), hf), Equal.cong(Nat, Nat, z => Nat.sub(Wc, z), U32.to_nat(kv(s, n)), KP, eK))
  +h1 = Nt.add.le.r(KP, G, Wn, TKLE(bs0(inp, base, n), Wn))
  +eA = Equal.trans(Nat, Nat.add(KP, Wn), Nat.add(KP, Nat.sub(Wc, KP)), Wc, Equal.cong(Nat, Nat, z => Nat.add(KP, z), Wn, Nat.sub(Wc, KP), eW), RL36.ADDSUB(KP, Wc, Nt.le.flip(KP, Wc, hKW)))
  RL42.RWR(Nat.add(KP, G), 1n+Nat.add(KP, Wn), 1n+Wc, True{}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(KP, Wn), Wc, eA), h1)

def KGBd(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))), Lk.Bd(d)) == True{} : Bool}:
  Nt.lelt(Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))), U32.to_nat(c), Lk.Bd(d), KGB(c, inp, base, s, n, hN), hc)

def NBd(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(n), 1n+Lk.Bd(d)) == True{} : Bool}:
  Arr.V.Lt.succ(U32.to_nat(n), Lk.Bd(d), Nt.lelt(U32.to_nat(n), U32.to_nat(c), Lk.Bd(d), hN, hc))

# g counts the bytes read
def GV(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat(gv(c, inp, base, s, n)) == List.length(&2, U32, bsr(c, inp, base, s, n)) : Nat}:
  +G = List.length(&2, U32, bsr(c, inp, base, s, n))
  +U = Arr.C4.Nat.up(32n, 1n)
  +hG = Nt.lt.addr(kp(s, n), G, Lk.Bd(d), KGBd(d, h2, c, inp, base, s, n, hN, hc))
  +hb = RL42.RWL(G, Nat.add(U32.to_nat(0), G), U, True{}, {==}, Arr.BP.lt.trans(G, Lk.Bd(d), U, hG, Lk.Bd.lt(d, h2)))
  LLV(bsr(c, inp, base, s, n), 0, U, {==}, hb)

# keep + g as a Nat
def NV(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)) == Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))) : Nat}:
  +KP = kp(s, n)
  +G = List.length(&2, U32, bsr(c, inp, base, s, n))
  +eK = RL42.KEEP(n, ssv(s, n), RL42.SS_N(s, n))
  +eg = GV(d, h2, c, inp, base, s, n, hN, hc)
  +eu = Equal.trans(Nat, Nat.add(KP, G), Nat.add(U32.to_nat(kv(s, n)), G), Nat.add(U32.to_nat(kv(s, n)), U32.to_nat(gv(c, inp, base, s, n))),
    Equal.cong(Nat, Nat, z => Nat.add(z, G), KP, U32.to_nat(kv(s, n)), Equal.sym(Nat, U32.to_nat(kv(s, n)), KP, eK)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(kv(s, n)), z), G, U32.to_nat(gv(c, inp, base, s, n)), Equal.sym(Nat, U32.to_nat(gv(c, inp, base, s, n)), G, eg)))
  +hU = RL42.RWL(Nat.add(KP, G), Nat.add(U32.to_nat(kv(s, n)), U32.to_nat(gv(c, inp, base, s, n))), Arr.C4.Nat.up(32n, 1n), True{}, eu,
    Arr.BP.lt.trans(Nat.add(KP, G), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), KGBd(d, h2, c, inp, base, s, n, hN, hc), Lk.Bd.lt(d, h2)))
  Equal.trans(Nat, U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)), Nat.add(U32.to_nat(kv(s, n)), U32.to_nat(gv(c, inp, base, s, n))), Nat.add(KP, G),
    Arr.BP.U.add(kv(s, n), gv(c, inp, base, s, n), hU), Equal.sym(Nat, Nat.add(KP, G), Nat.add(U32.to_nat(kv(s, n)), U32.to_nat(gv(c, inp, base, s, n))), eu))

# the new window's size stays within the cap
def NW(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)), 1n+U32.to_nat(c)) == True{} : Bool}:
  RL42.RWL(Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)), 1n+U32.to_nat(c), True{},
    Equal.sym(Nat, U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)), Nat.add(kp(s, n), List.length(&2, U32, bsr(c, inp, base, s, n))), NV(d, h2, c, inp, base, s, n, hN, hc)), KGB(c, inp, base, s, n, hN))

# the refill, answered
def GO_IN(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, -a: Array<U32>, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, a, Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)),
               Tar.wb_go(bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((kv(s, n) + 3 : U32) >> 2n : U32)), a, (ssv(s, n) >> 2n : U32), 0), kv(s, n)),
               Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the step: the walk looks at the model window ntv
def STEP_IN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h3: {Nat.is_lt(3n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)), Arr.AR.toArr(ntv(d, Tar.wcap(), T, inp, base, s, n)),
               Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +ea = RL42.ARR(d, hd, h2, h3, bsr(Tar.wcap(), inp, base, s, n), T, h, n, ssv(s, n), qv(s, n), RL42.SS_Q(s, n), RL42.SS_N(s, n), NBd(d, h2, Tar.wcap(), n, hN, hc), KGBd(d, h2, Tar.wcap(), inp, base, s, n, hN, hc))
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)), Tar.wb_go(bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((kv(s, n) + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (ssv(s, n) >> 2n : U32), 0), kv(s, n)),
      Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)), Arr.AR.toArr(ntv(d, Tar.wcap(), T, inp, base, s, n)),
      Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
    GO_IN(f, o, w, s, Arr.AR.toArr(T), n, base, eof, path, x, v, ps, inp, out, th, tr, ms, log),
    Equal.cong(Array<U32>, Tar.Mt, z => Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)), z,
      Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
      Tar.wb_go(bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((kv(s, n) + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (ssv(s, n) >> 2n : U32), 0), kv(s, n)), Arr.AR.toArr(ntv(d, Tar.wcap(), T, inp, base, s, n)), ea))

# The source after the refill
# ---------------------------

# the bytes past the new window are those past the old one, less the read
def BIN2(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +eB: {U64.to_nat(U64.add_u32(base, n)) == Nat.add(U64.to_nat(base), U32.to_nat(n)) : Nat},
    +eB2: {U64.to_nat(U64.add_u32(base, ssv(s, n))) == Nat.add(U64.to_nat(base), U32.to_nat(ssv(s, n))) : Nat})
    -> {bin(inp, U64.add_u32(base, ssv(s, n)), (kv(s, n) + gv(c, inp, base, s, n) : U32)) == List.drop(&2, U32, bs0(inp, base, n), List.length(&2, U32, bsr(c, inp, base, s, n))) : List<&2, U32>}:
  +b = U64.to_nat(base)
  +S = U32.to_nat(ssv(s, n))
  +N = U32.to_nat(n)
  +KP = kp(s, n)
  +G = List.length(&2, U32, bsr(c, inp, base, s, n))
  +e1 = Equal.trans(Nat, Nat.add(U64.to_nat(U64.add_u32(base, ssv(s, n))), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32))), Nat.add(Nat.add(b, S), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32))), Nat.add(Nat.add(b, S), Nat.add(KP, G)),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32))), U64.to_nat(U64.add_u32(base, ssv(s, n))), Nat.add(b, S), eB2),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(b, S), z), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)), Nat.add(KP, G), NV(d, h2, c, inp, base, s, n, hN, hc)))
  +eSK = RL36.ADDSUB(S, N, RL42.SS_N(s, n))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(b, S), Nat.add(KP, G)), Nat.add(b, Nat.add(S, Nat.add(KP, G))), Nat.add(Nat.add(b, N), G), Arr.C4.Nat.add_assoc(b, S, Nat.add(KP, G)),
    Equal.trans(Nat, Nat.add(b, Nat.add(S, Nat.add(KP, G))), Nat.add(b, Nat.add(N, G)), Nat.add(Nat.add(b, N), G),
      Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(S, Nat.add(KP, G)), Nat.add(N, G),
        Equal.trans(Nat, Nat.add(S, Nat.add(KP, G)), Nat.add(Nat.add(S, KP), G), Nat.add(N, G), Equal.sym(Nat, Nat.add(Nat.add(S, KP), G), Nat.add(S, Nat.add(KP, G)), Arr.C4.Nat.add_assoc(S, KP, G)),
          Equal.cong(Nat, Nat, z => Nat.add(z, G), Nat.add(S, KP), N, eSK))),
      Equal.sym(Nat, Nat.add(Nat.add(b, N), G), Nat.add(b, Nat.add(N, G)), Arr.C4.Nat.add_assoc(b, N, G))))
  +e12 = Equal.trans(Nat, Nat.add(U64.to_nat(U64.add_u32(base, ssv(s, n))), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32))), Nat.add(Nat.add(b, S), Nat.add(KP, G)), Nat.add(Nat.add(b, N), G), e1, e2)
  +e4 = Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.drop(&2, U32, inp, z), G), Nat.add(b, N), U64.to_nat(U64.add_u32(base, n)), Equal.sym(Nat, U64.to_nat(U64.add_u32(base, n)), Nat.add(b, N), eB))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, inp, Nat.add(U64.to_nat(U64.add_u32(base, ssv(s, n))), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32)))), List.drop(&2, U32, inp, Nat.add(Nat.add(b, N), G)), List.drop(&2, U32, bs0(inp, base, n), G),
    Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, inp, z), Nat.add(U64.to_nat(U64.add_u32(base, ssv(s, n))), U32.to_nat((kv(s, n) + gv(c, inp, base, s, n) : U32))), Nat.add(Nat.add(b, N), G), e12),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, inp, Nat.add(Nat.add(b, N), G)), List.drop(&2, U32, List.drop(&2, U32, inp, Nat.add(b, N)), G), List.drop(&2, U32, bs0(inp, base, n), G),
      Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, inp, Nat.add(b, N)), G), List.drop(&2, U32, inp, Nat.add(Nat.add(b, N), G)), DD(inp, Nat.add(b, N), G)), e4))

# the window invariant carries over: what is left of the window from t, then
# the source's bytes past it, is unchanged (ss <= t <= n, the input bytes)
def INV_IN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +inp: List<&2, U32>, +t: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +eB: {U64.to_nat(U64.add_u32(base, n)) == Nat.add(U64.to_nat(base), U32.to_nat(n)) : Nat},
    +eB2: {U64.to_nat(U64.add_u32(base, ssv(s, n))) == Nat.add(U64.to_nat(base), U32.to_nat(ssv(s, n))) : Nat},
    +hst: {Nat.is_lt(U32.to_nat(t), U32.to_nat(ssv(s, n))) == False{} : Bool}, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool})
    -> {List.append(&2, U32, RL37.rw(ntv(d, c, T, inp, base, s, n), (t - ssv(s, n) : U32), (kv(s, n) + gv(c, inp, base, s, n) : U32)), bin(inp, U64.add_u32(base, ssv(s, n)), (kv(s, n) + gv(c, inp, base, s, n) : U32)))
        == List.append(&2, U32, RL37.rw(T, t, n), bin(inp, base, n)) : List<&2, U32>}:
  +BS = bsr(c, inp, base, s, n)
  +G = List.length(&2, U32, BS)
  +R = RL37.rw(T, t, n)
  +B2 = bin(inp, U64.add_u32(base, ssv(s, n)), (kv(s, n) + gv(c, inp, base, s, n) : U32))
  +RW2 = RL37.rw(ntv(d, c, T, inp, base, s, n), (t - ssv(s, n) : U32), (kv(s, n) + gv(c, inp, base, s, n) : U32))
  +r1 = RL42.RW_IN(d, hd, h2, BS, T, h, n, ssv(s, n), t, gv(c, inp, base, s, n), qv(s, n), RL42.SS_Q(s, n), hst, htn, NBd(d, h2, c, n, hN, hc), GV(d, h2, c, inp, base, s, n, hN, hc), KGBd(d, h2, c, inp, base, s, n, hN, hc))
  +r2 = M8B(inp, U64.to_nat(U64.add_u32(base, n)), U32.to_nat(wv(c, s, n)), h8)
  +r12 = Equal.trans(List<&2, U32>, RW2, List.append(&2, U32, R, RL40.m8(BS)), List.append(&2, U32, R, BS), r1,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, R, z), RL40.m8(BS), BS, r2))
  +eb = BIN2(d, h2, c, inp, base, s, n, hN, hc, eB, eB2)
  +et = TDL(bs0(inp, base, n), U32.to_nat(wv(c, s, n)))
  +e0 = Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, inp, z), U64.to_nat(U64.add_u32(base, n)), Nat.add(U64.to_nat(base), U32.to_nat(n)), eB)
  +eBS = Equal.trans(List<&2, U32>, List.append(&2, U32, BS, B2), List.append(&2, U32, BS, List.drop(&2, U32, bs0(inp, base, n), G)), bin(inp, base, n),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, BS, z), B2, List.drop(&2, U32, bs0(inp, base, n), G), eb),
    Equal.trans(List<&2, U32>, List.append(&2, U32, BS, List.drop(&2, U32, bs0(inp, base, n), G)), bs0(inp, base, n), bin(inp, base, n), et, e0))
  Equal.trans(List<&2, U32>, List.append(&2, U32, RW2, B2), List.append(&2, U32, List.append(&2, U32, R, BS), B2), List.append(&2, U32, R, bin(inp, base, n)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, B2), RW2, List.append(&2, U32, R, BS), r12),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, R, BS), B2), List.append(&2, U32, R, List.append(&2, U32, BS, B2)), List.append(&2, U32, R, bin(inp, base, n)),
      RL3.AA(R, BS, B2),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, R, z), List.append(&2, U32, BS, B2), bin(inp, base, n), eBS)))

# a short read: the input is exhausted
def EOF_IN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +inp: List<&2, U32>, +base: U64.U64, +s: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +eB: {U64.to_nat(U64.add_u32(base, n)) == Nat.add(U64.to_nat(base), U32.to_nat(n)) : Nat},
    +eB2: {U64.to_nat(U64.add_u32(base, ssv(s, n))) == Nat.add(U64.to_nat(base), U32.to_nat(ssv(s, n))) : Nat},
    +he: {U32.is_lt(gv(c, inp, base, s, n), wv(c, s, n)) == True{} : Bool})
    -> {bin(inp, U64.add_u32(base, ssv(s, n)), (kv(s, n) + gv(c, inp, base, s, n) : U32)) == [] : List<&2, U32>}:
  +G = List.length(&2, U32, bsr(c, inp, base, s, n))
  +hG = RL42.RWL(U32.to_nat(gv(c, inp, base, s, n)), G, U32.to_nat(wv(c, s, n)), True{}, GV(d, h2, c, inp, base, s, n, hN, hc), UNTm(gv(c, inp, base, s, n), wv(c, s, n), he))
  Equal.trans(List<&2, U32>, bin(inp, U64.add_u32(base, ssv(s, n)), (kv(s, n) + gv(c, inp, base, s, n) : U32)), List.drop(&2, U32, bs0(inp, base, n), G), [],
    BIN2(d, h2, c, inp, base, s, n, hN, hc, eB, eB2), TKS(bs0(inp, base, n), U32.to_nat(wv(c, s, n)), hG))

# at tar's window
def STEP18(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssv(s, n)), Arr.AR.toArr(ntv(18n, Tar.wcap(), T, inp, base, s, n)),
               Tar.CIn{(kv(s, n) + gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, ssv(s, n)), U32.is_lt(gv(Tar.wcap(), inp, base, s, n), wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  STEP_IN(18n, {==}, {==}, {==}, WB18(), f, o, w, s, T, h, n, base, eof, path, x, v, ps, inp, out, th, tr, ms, log, hN)
