# bridge-real, layer 42: the standard input's window after a refill, at
# array level (core.bend refill's CIn case). Oracle-free.
#   ss = umin(s, n) & ~3 drops whole words, at most s and n (SSF); keep =
#   n - ss bytes are moved down by sl_loop ((keep + 3) >> 2 words from word
#   ss >> 2), then the bytes read, bs, written from keep on by wb_go.
#   ARR:   that array is toArr(NT(d, T, Q, keep, bs)), a perfect tree.
#   BYTES: NT's first keep + |bs| bytes are the old window's bytes from
#          ss (rl37 rw), then m8(bs).
#   RW_IN: for ss <= t <= n, the new window from t - ss up to keep + g is
#          the old one from t up to n, then m8(bs).
# d is a parameter (3 + d < 32; 18 for tar's window).
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl3.bend as RL3
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl39.bend as RL39
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt

# the model window after the refill
def NT(+d: Nat, +T: Arr.D.BT, +Q: Nat, +KP: Nat, bs: List<&2, U32>) -> Arr.D.BT:
  RL40.MS(bs, d, RL41.WM(Pk.q4(3n+KP), d, T, Q, 0n), KP)

# Rewrites
# --------

def RWL(+a: Nat, +b: Nat, +c: Nat, +X: Bool, e: {a == b : Nat}, h: {Nat.is_lt(a, c) == X : Bool}) -> {Nat.is_lt(b, c) == X : Bool}:
  Equal.trans(Bool, Nat.is_lt(b, c), Nat.is_lt(a, c), X, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), b, a, Equal.sym(Nat, a, b, e)), h)

def RWR(+a: Nat, +b: Nat, +c: Nat, +X: Bool, e: {b == c : Nat}, h: {Nat.is_lt(a, b) == X : Bool}) -> {Nat.is_lt(a, c) == X : Bool}:
  Equal.trans(Bool, Nat.is_lt(a, c), Nat.is_lt(a, b), X, Equal.cong(Nat, Bool, z => Nat.is_lt(a, z), c, b, Equal.sym(Nat, b, c, e)), h)

# Nats
# ----

# 4 (N / 4) <= N
def DQ_LE(N: Nat) -> {Nat.is_lt(N, RL41.dd(Pk.q4(N))) == False{} : Bool}:
  match N:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+x:
      DQ_LE(x)

# k <= 4 ((k + 3) / 4)
def CEIL(k: Nat) -> {Nat.is_lt(RL41.dd(Pk.q4(3n+k)), k) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+x:
      CEIL(x)

# q4 is monotone
def Q4LE(a: Nat, b: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Pk.q4(b), Pk.q4(a)) == False{} : Bool}:
  match a:
    case 0n:
      Pk.lt0(Pk.q4(b))
    case 1n:
      Pk.lt0(Pk.q4(b))
    case 2n:
      Pk.lt0(Pk.q4(b))
    case 3n:
      Pk.lt0(Pk.q4(b))
    case 4n+x:
      match b:
        case 0n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(0n), Pk.q4(4n+x)) == False{} : Bool}, h)
        case 1n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(1n), Pk.q4(4n+x)) == False{} : Bool}, h)
        case 2n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(2n), Pk.q4(4n+x)) == False{} : Bool}, h)
        case 3n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.q4(3n), Pk.q4(4n+x)) == False{} : Bool}, h)
        case 4n+y:
          Q4LE(x, y, h)

# 3 < 4 x for x > 0
def POS3(x: Nat, h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(3n, RL41.dd(x)) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(3n, RL41.dd(0n)) == True{} : Bool}, h)
    case 1n+y:
      {==}

# KP + 3 < 2^32 for KP < 4 2^d, 3 + d < 32
def KP3(+d: Nat, +h3: {Nat.is_lt(3n+d, 32n) == True{} : Bool}, +KP: Nat, +hK: {Nat.is_lt(KP, Lk.Bd(d)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(KP, 3n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +h1 = Arr.V.Lt.succ(KP, Lk.Bd(d), hK)
  +h2 = POS3(Arr.AR.P2(d), Arr.AR.p2.pos(d))
  +e = Nt.addlt(KP, 3n, Lk.Bd(d), h1, h2)
  Arr.BP.lt.trans(Nat.add(KP, 3n), Arr.AR.P2(3n+d), Arr.C4.Nat.up(32n, 1n), e, RL41.P2LT(3n+d, 32n, h3))

# (S + X) - S == X
def SUBADD(S: Nat, +X: Nat) -> {Nat.sub(Nat.add(S, X), S) == X : Nat}:
  match S:
    case 0n:
      Lk.sub0(X)
    case 1n+(+s):
      SUBADD(s, X)

# Lists
# -----

def tl(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def LA_LEN(+T: Arr.D.BT, k: Nat, +P: Nat) -> {List.length(&2, U32, SK1.LA(T, k, P)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, SK1.LA(T, p, 1n+P)), p, LA_LEN(T, p, 1n+P))

# equal prefixes of equal length cancel
def CANCEL(X: List<&2, U32>, Z: List<&2, U32>, +Y: List<&2, U32>, +W: List<&2, U32>,
    hl: {List.length(&2, U32, X) == List.length(&2, U32, Z) : Nat}, e: {List.append(&2, U32, X, Y) == List.append(&2, U32, Z, W) : List<&2, U32>})
    -> {Y == W : List<&2, U32>}:
  match X Z:
    case Nil{} Nil{}:
      e
    case Nil{} Con{z, zs}:
      Nt.clash0({Y == W : List<&2, U32>}, List.length(&2, U32, zs), hl)
    case Con{x, xs} Nil{}:
      Nt.clash0({Y == W : List<&2, U32>}, List.length(&2, U32, xs), Equal.sym(Nat, 1n+List.length(&2, U32, xs), 0n, hl))
    case Con{x, xs} Con{z, zs}:
      CANCEL(xs, zs, Y, W, Equal.cong(Nat, Nat, n => pr(n), 1n+List.length(&2, U32, xs), 1n+List.length(&2, U32, zs), hl),
        Equal.cong(List<&2, U32>, List<&2, U32>, l => tl(l), Con{x, List.append(&2, U32, xs, Y)}, Con{z, List.append(&2, U32, zs, W)}, e))

# The drop
# --------

def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def ANDO(n: Nat, +r: Word(n)) -> {Word.and(n, r, ones(n)) == r : Word(n)}:
  match n:
    case 0n:
      match r:
        case WNil{}:
          {==}
    case 1n+(+p):
      match r:
        case WCon{+bb, +bt}:
          match bb:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.and(p, bt, ones(p)), bt, ANDO(p, bt))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.and(p, bt, ones(p)), bt, ANDO(p, bt))

# x & ~3 is 4 (x / 4)
def MASK.k(b0: Bool, b1: Bool, +r: Word(30n))
    -> {U32.to_nat((U32{WCon{b0, WCon{b1, r}}} .&. 4294967292 : U32)) == RL41.dd(Pk.q4(U32.to_nat(U32{WCon{b0, WCon{b1, r}}}))) : Nat}:
  match b0, b1:
    case False{}, False{}:
      +R = Word.to_nat(30n, r)
      Equal.trans(Nat, RL41.dd(Word.to_nat(30n, Word.and(30n, r, ones(30n)))), RL41.dd(R), RL41.dd(Pk.q4(RL41.dd(R))),
        Equal.cong(Word(30n), Nat, z => RL41.dd(Word.to_nat(30n, z)), Word.and(30n, r, ones(30n)), r, ANDO(30n, r)),
        Equal.cong(Nat, Nat, z => RL41.dd(z), R, Pk.q4(RL41.dd(R)), Equal.sym(Nat, Pk.q4(RL41.dd(R)), R, Pk.q4.c0(R))))
    case True{}, False{}:
      +R = Word.to_nat(30n, r)
      Equal.trans(Nat, RL41.dd(Word.to_nat(30n, Word.and(30n, r, ones(30n)))), RL41.dd(R), RL41.dd(Pk.q4(1n+RL41.dd(R))),
        Equal.cong(Word(30n), Nat, z => RL41.dd(Word.to_nat(30n, z)), Word.and(30n, r, ones(30n)), r, ANDO(30n, r)),
        Equal.cong(Nat, Nat, z => RL41.dd(z), R, Pk.q4(1n+RL41.dd(R)), Equal.sym(Nat, Pk.q4(1n+RL41.dd(R)), R, Pk.q4.c1(R))))
    case False{}, True{}:
      +R = Word.to_nat(30n, r)
      Equal.trans(Nat, RL41.dd(Word.to_nat(30n, Word.and(30n, r, ones(30n)))), RL41.dd(R), RL41.dd(Pk.q4(2n+RL41.dd(R))),
        Equal.cong(Word(30n), Nat, z => RL41.dd(Word.to_nat(30n, z)), Word.and(30n, r, ones(30n)), r, ANDO(30n, r)),
        Equal.cong(Nat, Nat, z => RL41.dd(z), R, Pk.q4(2n+RL41.dd(R)), Equal.sym(Nat, Pk.q4(2n+RL41.dd(R)), R, Pk.q4.c2(R))))
    case True{}, True{}:
      +R = Word.to_nat(30n, r)
      Equal.trans(Nat, RL41.dd(Word.to_nat(30n, Word.and(30n, r, ones(30n)))), RL41.dd(R), RL41.dd(Pk.q4(3n+RL41.dd(R))),
        Equal.cong(Word(30n), Nat, z => RL41.dd(Word.to_nat(30n, z)), Word.and(30n, r, ones(30n)), r, ANDO(30n, r)),
        Equal.cong(Nat, Nat, z => RL41.dd(z), R, Pk.q4(3n+RL41.dd(R)), Equal.sym(Nat, Pk.q4(3n+RL41.dd(R)), R, Pk.q4.c3(R))))

def MASK(+x: U32) -> {U32.to_nat((x .&. 4294967292 : U32)) == RL41.dd(Pk.q4(U32.to_nat(x))) : Nat}:
  match x:
    case U32{WCon{+b0, WCon{+b1, +r}}}:
      MASK.k(b0, b1, r)

# umin(a, b) is at most a and at most b
def UMR(c: Bool, +a: U32, +b: U32, +ec: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(b), U32.to_nat(Tar.pick(c, a, b))) == False{} : Bool}:
  match c:
    case True{}:
      +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), ec)
      Pk.ge.pred(U32.to_nat(b), U32.to_nat(a), Nt.lt.nsucc(U32.to_nat(a), U32.to_nat(b), hn))
    case False{}:
      Pk.lt.irrefl(U32.to_nat(b))

def UML(c: Bool, +a: U32, +b: U32, +ec: {U32.is_lt(a, b) == c : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(Tar.pick(c, a, b))) == False{} : Bool}:
  match c:
    case True{}:
      Pk.lt.irrefl(U32.to_nat(a))
    case False{}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Arr.AR.u32.lt(a, b)), ec)

# ss = umin(s, n) & ~3: 4q, at most n, at most s
def SS_Q(+s: U32, +n: U32) -> {U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32)) == RL41.dd(Pk.q4(U32.to_nat(Tar.umin(s, n)))) : Nat}:
  MASK(Tar.umin(s, n))

def SS_LE(+s: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(Tar.umin(s, n)), U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32))) == False{} : Bool}:
  +m = Tar.umin(s, n)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(m), U32.to_nat((m .&. 4294967292 : U32))), Nat.is_lt(U32.to_nat(m), RL41.dd(Pk.q4(U32.to_nat(m)))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(m), z), U32.to_nat((m .&. 4294967292 : U32)), RL41.dd(Pk.q4(U32.to_nat(m))), MASK(m)),
    DQ_LE(U32.to_nat(m)))

def SS_N(+s: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(n), U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32))) == False{} : Bool}:
  Lk.ge.trans(U32.to_nat(n), U32.to_nat(Tar.umin(s, n)), U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32)), UMR(U32.is_lt(s, n), s, n, {==}), SS_LE(s, n))

def SS_S(+s: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(s), U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32))) == False{} : Bool}:
  Lk.ge.trans(U32.to_nat(s), U32.to_nat(Tar.umin(s, n)), U32.to_nat((Tar.umin(s, n) .&. 4294967292 : U32)), UML(U32.is_lt(s, n), s, n, {==}), SS_LE(s, n))

# Perfect trees
# -------------

def WM_PERF(K: Nat, +d: Nat, +t: Arr.D.BT, +Q: Nat, +k: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, RL41.WM(K, d, t, Q, k)) == True{} : Bool}:
  match K:
    case 0n:
      h
    case 1n+(+p):
      WM_PERF(p, d, Arr.AR.A.put(d, t, k, Arr.AR.A.at(d, t, Nat.add(Q, k))), Q, 1n+k, Arr.AR.perf.put(d, t, k, Arr.AR.A.at(d, t, Nat.add(Q, k)), h))

def MS_PERF(xs: List<&2, U32>, +d: Nat, +t: Arr.D.BT, +P: Nat, +h: {Arr.AR.perf(d, t) == True{} : Bool}) -> {Arr.AR.perf(d, RL40.MS(xs, d, t, P)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +r}:
      MS_PERF(r, d, RL39.M.set(d, t, P, x), 1n+P, RL39.SET_PERF(d, t, P, x, h))

def NT_PERF(+d: Nat, +T: Arr.D.BT, +Q: Nat, +KP: Nat, bs: List<&2, U32>, +h: {Arr.AR.perf(d, T) == True{} : Bool}) -> {Arr.AR.perf(d, NT(d, T, Q, KP, bs)) == True{} : Bool}:
  MS_PERF(bs, d, RL41.WM(Pk.q4(3n+KP), d, T, Q, 0n), KP, WM_PERF(Pk.q4(3n+KP), d, T, Q, 0n, h))

# Bounds
# ------

# keep = n - ss
def KEEP(+nU: U32, +sU: U32, +hsn: {Nat.is_lt(U32.to_nat(nU), U32.to_nat(sU)) == False{} : Bool})
    -> {U32.to_nat((nU - sU : U32)) == Nat.sub(U32.to_nat(nU), U32.to_nat(sU)) : Nat}:
  Arr.BP.U.sub(nU, sU, hsn)

# (keep + 3) >> 2 is the model's word count
def KW(+d: Nat, +h3: {Nat.is_lt(3n+d, 32n) == True{} : Bool}, +kU: U32, +KP: Nat, +eKP: {U32.to_nat(kU) == KP : Nat}, +hK: {Nat.is_lt(KP, Lk.Bd(d)) == True{} : Bool})
    -> {U32.to_nat(((kU + 3 : U32) >> 2n : U32)) == Pk.q4(3n+KP) : Nat}:
  +U = Arr.C4.Nat.up(32n, 1n)
  +ea = Equal.trans(Nat, Nat.add(KP, 3n), Nat.add(U32.to_nat(kU), 3n), Nat.add(U32.to_nat(kU), U32.to_nat(3)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), KP, U32.to_nat(kU), Equal.sym(Nat, U32.to_nat(kU), KP, eKP)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(kU), z), 3n, U32.to_nat(3), {==}))
  +hb = RWL(Nat.add(KP, 3n), Nat.add(U32.to_nat(kU), U32.to_nat(3)), U, True{}, ea, KP3(d, h3, KP, hK))
  +e3 = Equal.trans(Nat, U32.to_nat((kU + 3 : U32)), Nat.add(U32.to_nat(kU), U32.to_nat(3)), Nat.add(KP, 3n), Arr.BP.U.add(kU, 3, hb), Equal.sym(Nat, Nat.add(KP, 3n), Nat.add(U32.to_nat(kU), U32.to_nat(3)), ea))
  +e4 = Equal.trans(Nat, U32.to_nat((kU + 3 : U32)), Nat.add(KP, 3n), 3n+KP, e3, Arr.C4.Nat.add_comm(KP, 3n))
  Equal.trans(Nat, U32.to_nat(U32.shrn((kU + 3 : U32), 2n)), Pk.q4(U32.to_nat((kU + 3 : U32))), Pk.q4(3n+KP), Pk.idx.q((kU + 3 : U32)),
    Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((kU + 3 : U32)), 3n+KP, e4))

# words [Q, Q + K) lie in the tree: Q + K <= 2^d
def QK(+d: Nat, +Q: Nat, +KP: Nat, +N: Nat, +eN: {Nat.add(RL41.dd(Q), KP) == N : Nat}, +hN: {Nat.is_lt(N, 1n+Lk.Bd(d)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Q, Nat.add(Pk.q4(3n+KP), 0n)), 1n+Arr.AR.P2(d)) == True{} : Bool}:
  +K = Pk.q4(3n+KP)
  +P2 = Arr.AR.P2(d)
  +ea = Equal.trans(Nat, Nat.add(RL41.dd(Q), 3n+KP), Nat.add(3n+KP, RL41.dd(Q)), 3n+N, Arr.C4.Nat.add_comm(RL41.dd(Q), 3n+KP),
    Equal.cong(Nat, Nat, z => 3n+z, Nat.add(KP, RL41.dd(Q)), N, Equal.trans(Nat, Nat.add(KP, RL41.dd(Q)), Nat.add(RL41.dd(Q), KP), N, Arr.C4.Nat.add_comm(KP, RL41.dd(Q)), eN)))
  +eq = Equal.trans(Nat, Pk.q4(3n+N), Pk.q4(Nat.add(RL41.dd(Q), 3n+KP)), Nat.add(Q, K),
    Equal.cong(Nat, Nat, z => Pk.q4(z), 3n+N, Nat.add(RL41.dd(Q), 3n+KP), Equal.sym(Nat, Nat.add(RL41.dd(Q), 3n+KP), 3n+N, ea)), RL41.Q4A(Q, 3n+KP))
  +h1 = Q4LE(3n+N, 3n+Lk.Bd(d), Nt.le.flip(N, Lk.Bd(d), hN))
  +h2 = RWL(Pk.q4(3n+Lk.Bd(d)), P2, Pk.q4(3n+N), False{}, Pk.q4.c3(P2), h1)
  +h3 = RWR(P2, Pk.q4(3n+N), Nat.add(Q, K), False{}, eq, h2)
  +h4 = Nt.nlt.le(Nat.add(Q, K), P2, h3)
  RWL(Nat.add(Q, K), Nat.add(Q, Nat.add(K, 0n)), 1n+P2, True{}, Equal.cong(Nat, Nat, z => Nat.add(Q, z), K, Nat.add(K, 0n), Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K))), h4)

# ss >> 2 is Q
def SQ(+sU: U32, +Q: Nat, +hS: {U32.to_nat(sU) == RL41.dd(Q) : Nat}) -> {U32.to_nat((sU >> 2n : U32)) == Q : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shrn(sU, 2n)), Pk.q4(U32.to_nat(sU)), Q, Pk.idx.q(sU),
    Equal.trans(Nat, Pk.q4(U32.to_nat(sU)), Pk.q4(RL41.dd(Q)), Q, Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(sU), RL41.dd(Q), hS), Pk.q4.c0(Q)))

# The array
# ---------

def ARR(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h3: {Nat.is_lt(3n+d, 32n) == True{} : Bool},
    +bs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +nU: U32, +sU: U32, +Q: Nat,
    +hS: {U32.to_nat(sU) == RL41.dd(Q) : Nat}, +hsn: {Nat.is_lt(U32.to_nat(nU), U32.to_nat(sU)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(nU), 1n+Lk.Bd(d)) == True{} : Bool},
    +hg: {Nat.is_lt(Nat.add(Nat.sub(U32.to_nat(nU), U32.to_nat(sU)), List.length(&2, U32, bs)), Lk.Bd(d)) == True{} : Bool})
    -> {Tar.wb_go(bs, Tar.sl_loop(U32.to_nat((((nU - sU : U32) + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (sU >> 2n : U32), 0), (nU - sU : U32))
        == Arr.AR.toArr(NT(d, T, Q, Nat.sub(U32.to_nat(nU), U32.to_nat(sU)), bs)) : Array<U32>}:
  +N = U32.to_nat(nU)
  +KP = Nat.sub(N, U32.to_nat(sU))
  +kU = (nU - sU : U32)
  +K = Pk.q4(3n+KP)
  +eKP = KEEP(nU, sU, hsn)
  +hK = Arr.V.Lt.mono(KP, List.length(&2, U32, bs), Lk.Bd(d), hg)
  +eK = KW(d, h3, kU, KP, eKP, hK)
  +eN = Equal.trans(Nat, Nat.add(RL41.dd(Q), KP), Nat.add(U32.to_nat(sU), KP), N,
    Equal.cong(Nat, Nat, z => Nat.add(z, KP), RL41.dd(Q), U32.to_nat(sU), Equal.sym(Nat, U32.to_nat(sU), RL41.dd(Q), hS)), RL36.ADDSUB(U32.to_nat(sU), N, hsn))
  +hb = QK(d, Q, KP, N, eN, hN)
  +T1 = RL41.WM(K, d, T, Q, 0n)
  +e1 = Equal.cong(Nat, Array<U32>, z => Tar.sl_loop(z, Arr.AR.toArr(T), (sU >> 2n : U32), 0), U32.to_nat(((kU + 3 : U32) >> 2n : U32)), K, eK)
  +e2 = RL41.SLGO(d, hd, K, T, h, (sU >> 2n : U32), 0, Q, 0n, SQ(sU, Q, hS), {==}, hb)
  +e12 = Equal.trans(Array<U32>, Tar.sl_loop(U32.to_nat(((kU + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (sU >> 2n : U32), 0), Tar.sl_loop(K, Arr.AR.toArr(T), (sU >> 2n : U32), 0), Arr.AR.toArr(T1), e1, e2)
  +e3 = RL40.WBGO(d, hd, h2, bs, T1, WM_PERF(K, d, T, Q, 0n, h), kU, KP, eKP, hg)
  Equal.trans(Array<U32>, Tar.wb_go(bs, Tar.sl_loop(U32.to_nat(((kU + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (sU >> 2n : U32), 0), kU), Tar.wb_go(bs, Arr.AR.toArr(T1), kU), Arr.AR.toArr(RL40.MS(bs, d, T1, KP)),
    Equal.cong(Array<U32>, Array<U32>, z => Tar.wb_go(bs, z, kU), Tar.sl_loop(U32.to_nat(((kU + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (sU >> 2n : U32), 0), Arr.AR.toArr(T1), e12),
    e3)

# The bytes
# ---------

def BYTES(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +bs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +N: Nat, +S: Nat, +Q: Nat,
    +hS: {S == RL41.dd(Q) : Nat}, +hsn: {Nat.is_lt(N, S) == False{} : Bool},
    +hN: {Nat.is_lt(N, 1n+Lk.Bd(d)) == True{} : Bool},
    +hg: {Nat.is_lt(Nat.add(Nat.sub(N, S), List.length(&2, U32, bs)), Lk.Bd(d)) == True{} : Bool})
    -> {SK1.LA(NT(d, T, Q, Nat.sub(N, S), bs), Nat.add(Nat.sub(N, S), List.length(&2, U32, bs)), 0n) == List.append(&2, U32, SK1.LA(T, Nat.sub(N, S), S), RL40.m8(bs)) : List<&2, U32>}:
  +KP = Nat.sub(N, S)
  +G = List.length(&2, U32, bs)
  +K = Pk.q4(3n+KP)
  +T1 = RL41.WM(K, d, T, Q, 0n)
  +NTT = RL40.MS(bs, d, T1, KP)
  +eS = RL36.ADDSUB(S, N, hsn)
  +eN = Equal.trans(Nat, Nat.add(RL41.dd(Q), KP), Nat.add(S, KP), N,
    Equal.cong(Nat, Nat, z => Nat.add(z, KP), RL41.dd(Q), S, Equal.sym(Nat, S, RL41.dd(Q), hS)), eS)
  +hb = QK(d, Q, KP, N, eN, hN)
  +h1 = Arr.V.Lt.succ(Nat.add(KP, G), Lk.Bd(d), hg)
  +hb1 = RWL(Nat.add(KP, G), Nat.add(Nat.add(KP, G), 0n), 1n+Lk.Bd(d), True{}, Equal.sym(Nat, Nat.add(Nat.add(KP, G), 0n), Nat.add(KP, G), Arr.C4.Nat.add_zero(Nat.add(KP, G))), h1)
  +b1 = RL40.LA_MB(d, hd, h2, NTT, MS_PERF(bs, d, T1, KP, WM_PERF(K, d, T, Q, 0n, h)), Nat.add(KP, G), 0n, hb1)
  +b2 = RL40.WBR(d, bs, T1, KP, WM_PERF(K, d, T, Q, 0n, h), hg)
  +hk0 = Nt.nlt.le(KP, RL41.dd(K), CEIL(KP))
  +hk = RWL(KP, Nat.add(KP, 0n), 1n+RL41.dd(K), True{}, Equal.sym(Nat, Nat.add(KP, 0n), KP, Arr.C4.Nat.add_zero(KP)), hk0)
  +b3 = RL41.MBW(K, d, T, Q, KP, 0n, h, hb, hk)
  +b4 = Equal.cong(Nat, List<&2, U32>, z => RL40.MB(d, T, KP, z), Nat.add(RL41.dd(Q), 0n), S,
    Equal.trans(Nat, Nat.add(RL41.dd(Q), 0n), RL41.dd(Q), S, Arr.C4.Nat.add_zero(RL41.dd(Q)), Equal.sym(Nat, S, RL41.dd(Q), hS)))
  +hb5 = RWL(N, Nat.add(KP, S), 1n+Lk.Bd(d), True{}, Equal.sym(Nat, Nat.add(KP, S), N, Equal.trans(Nat, Nat.add(KP, S), Nat.add(S, KP), N, Arr.C4.Nat.add_comm(KP, S), eS)), hN)
  +b5 = RL40.LA_MB(d, hd, h2, T, h, KP, S, hb5)
  +b34 = Equal.trans(List<&2, U32>, RL40.MB(d, T1, KP, 0n), RL40.MB(d, T, KP, Nat.add(RL41.dd(Q), 0n)), RL40.MB(d, T, KP, S), b3, b4)
  +b345 = Equal.trans(List<&2, U32>, RL40.MB(d, T1, KP, 0n), RL40.MB(d, T, KP, S), SK1.LA(T, KP, S), b34, Equal.sym(List<&2, U32>, SK1.LA(T, KP, S), RL40.MB(d, T, KP, S), b5))
  Equal.trans(List<&2, U32>, SK1.LA(NTT, Nat.add(KP, G), 0n), RL40.MB(d, NTT, Nat.add(KP, G), 0n), List.append(&2, U32, SK1.LA(T, KP, S), RL40.m8(bs)), b1,
    Equal.trans(List<&2, U32>, RL40.MB(d, NTT, Nat.add(KP, G), 0n), List.append(&2, U32, RL40.MB(d, T1, KP, 0n), RL40.m8(bs)), List.append(&2, U32, SK1.LA(T, KP, S), RL40.m8(bs)), b2,
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, RL40.m8(bs)), RL40.MB(d, T1, KP, 0n), SK1.LA(T, KP, S), b345)))

# The window from t
# -----------------

def LAEQ(+T: Arr.D.BT, +k1: Nat, +k2: Nat, +P1: Nat, +P2: Nat, ek: {k1 == k2 : Nat}, eP: {P1 == P2 : Nat}) -> {SK1.LA(T, k1, P1) == SK1.LA(T, k2, P2) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, SK1.LA(T, k1, P1), SK1.LA(T, k2, P1), SK1.LA(T, k2, P2),
    Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, P1), k1, k2, ek),
    Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, k2, z), P1, P2, eP))

def RW_IN(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +bs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +nU: U32, +sU: U32, +tU: U32, +gU: U32, +Q: Nat,
    +hS: {U32.to_nat(sU) == RL41.dd(Q) : Nat},
    +hst: {Nat.is_lt(U32.to_nat(tU), U32.to_nat(sU)) == False{} : Bool}, +htn: {Nat.is_lt(U32.to_nat(nU), U32.to_nat(tU)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(nU), 1n+Lk.Bd(d)) == True{} : Bool}, +eg: {U32.to_nat(gU) == List.length(&2, U32, bs) : Nat},
    +hg: {Nat.is_lt(Nat.add(Nat.sub(U32.to_nat(nU), U32.to_nat(sU)), List.length(&2, U32, bs)), Lk.Bd(d)) == True{} : Bool})
    -> {RL37.rw(NT(d, T, Q, Nat.sub(U32.to_nat(nU), U32.to_nat(sU)), bs), (tU - sU : U32), ((nU - sU : U32) + gU : U32))
        == List.append(&2, U32, RL37.rw(T, tU, nU), RL40.m8(bs)) : List<&2, U32>}:
  +N = U32.to_nat(nU)
  +S = U32.to_nat(sU)
  +TN = U32.to_nat(tU)
  +KP = Nat.sub(N, S)
  +G = List.length(&2, U32, bs)
  +A = Nat.sub(TN, S)
  +C = Nat.sub(N, TN)
  +kU = (nU - sU : U32)
  +NTT = NT(d, T, Q, KP, bs)
  +M = RL40.m8(bs)
  +hsn = Lk.ge.trans(N, TN, S, htn, hst)
  +eA = Arr.BP.U.sub(tU, sU, hst)
  +eKP = Arr.BP.U.sub(nU, sU, hsn)
  +eu = Equal.trans(Nat, Nat.add(KP, G), Nat.add(U32.to_nat(kU), G), Nat.add(U32.to_nat(kU), U32.to_nat(gU)),
    Equal.cong(Nat, Nat, z => Nat.add(z, G), KP, U32.to_nat(kU), Equal.sym(Nat, U32.to_nat(kU), KP, eKP)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(kU), z), G, U32.to_nat(gU), Equal.sym(Nat, U32.to_nat(gU), G, eg)))
  +hU = RWL(Nat.add(KP, G), Nat.add(U32.to_nat(kU), U32.to_nat(gU)), Arr.C4.Nat.up(32n, 1n), True{}, eu,
    Arr.BP.lt.trans(Nat.add(KP, G), Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hg, Lk.Bd.lt(d, h2)))
  +eKG = Equal.trans(Nat, U32.to_nat((kU + gU : U32)), Nat.add(U32.to_nat(kU), U32.to_nat(gU)), Nat.add(KP, G), Arr.BP.U.add(kU, gU, hU), Equal.sym(Nat, Nat.add(KP, G), Nat.add(U32.to_nat(kU), U32.to_nat(gU)), eu))
  +eSA = RL36.ADDSUB(S, TN, hst)
  +eTC = RL36.ADDSUB(TN, N, htn)
  +eN = Equal.trans(Nat, N, Nat.add(Nat.add(S, A), C), Nat.add(S, Nat.add(A, C)),
    Equal.sym(Nat, Nat.add(Nat.add(S, A), C), N, Equal.trans(Nat, Nat.add(Nat.add(S, A), C), Nat.add(TN, C), N, Equal.cong(Nat, Nat, z => Nat.add(z, C), Nat.add(S, A), TN, eSA), eTC)),
    Arr.C4.Nat.add_assoc(S, A, C))
  +eKAC = Equal.trans(Nat, KP, Nat.sub(Nat.add(S, Nat.add(A, C)), S), Nat.add(A, C), Equal.cong(Nat, Nat, z => Nat.sub(z, S), N, Nat.add(S, Nat.add(A, C)), eN), SUBADD(S, Nat.add(A, C)))
  +eL = Equal.trans(Nat, Nat.add(KP, G), Nat.add(Nat.add(A, C), G), Nat.add(A, Nat.add(C, G)), Equal.cong(Nat, Nat, z => Nat.add(z, G), KP, Nat.add(A, C), eKAC), Arr.C4.Nat.add_assoc(A, C, G))
  +eCG = Equal.trans(Nat, Nat.sub(U32.to_nat((kU + gU : U32)), U32.to_nat((tU - sU : U32))), Nat.sub(Nat.add(A, Nat.add(C, G)), A), Nat.add(C, G),
    Equal.trans(Nat, Nat.sub(U32.to_nat((kU + gU : U32)), U32.to_nat((tU - sU : U32))), Nat.sub(Nat.add(A, Nat.add(C, G)), U32.to_nat((tU - sU : U32))), Nat.sub(Nat.add(A, Nat.add(C, G)), A),
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat((tU - sU : U32))), U32.to_nat((kU + gU : U32)), Nat.add(A, Nat.add(C, G)), Equal.trans(Nat, U32.to_nat((kU + gU : U32)), Nat.add(KP, G), Nat.add(A, Nat.add(C, G)), eKG, eL)),
      Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(A, Nat.add(C, G)), z), U32.to_nat((tU - sU : U32)), A, eA)),
    SUBADD(A, Nat.add(C, G)))
  +by = BYTES(d, hd, h2, bs, T, h, N, S, Q, hS, hsn, hN, hg)
  +l1 = Equal.trans(List<&2, U32>, SK1.LA(NTT, Nat.add(KP, G), 0n), SK1.LA(NTT, Nat.add(A, Nat.add(C, G)), 0n), List.append(&2, U32, SK1.LA(NTT, A, 0n), SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n))),
    Equal.cong(Nat, List<&2, U32>, z => SK1.LA(NTT, z, 0n), Nat.add(KP, G), Nat.add(A, Nat.add(C, G)), eL), RL37.LA_SPLIT(NTT, A, Nat.add(C, G), 0n))
  +r1 = Equal.trans(List<&2, U32>, SK1.LA(T, KP, S), SK1.LA(T, Nat.add(A, C), S), List.append(&2, U32, SK1.LA(T, A, S), SK1.LA(T, C, Nat.add(A, S))),
    Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, S), KP, Nat.add(A, C), eKAC), RL37.LA_SPLIT(T, A, C, S))
  +r2 = Equal.trans(List<&2, U32>, List.append(&2, U32, SK1.LA(T, KP, S), M), List.append(&2, U32, List.append(&2, U32, SK1.LA(T, A, S), SK1.LA(T, C, Nat.add(A, S))), M), List.append(&2, U32, SK1.LA(T, A, S), List.append(&2, U32, SK1.LA(T, C, Nat.add(A, S)), M)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, M), SK1.LA(T, KP, S), List.append(&2, U32, SK1.LA(T, A, S), SK1.LA(T, C, Nat.add(A, S))), r1),
    RL3.AA(SK1.LA(T, A, S), SK1.LA(T, C, Nat.add(A, S)), M))
  +ee = Equal.trans(List<&2, U32>, List.append(&2, U32, SK1.LA(NTT, A, 0n), SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n))), SK1.LA(NTT, Nat.add(KP, G), 0n), List.append(&2, U32, SK1.LA(T, A, S), List.append(&2, U32, SK1.LA(T, C, Nat.add(A, S)), M)),
    Equal.sym(List<&2, U32>, SK1.LA(NTT, Nat.add(KP, G), 0n), List.append(&2, U32, SK1.LA(NTT, A, 0n), SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n))), l1),
    Equal.trans(List<&2, U32>, SK1.LA(NTT, Nat.add(KP, G), 0n), List.append(&2, U32, SK1.LA(T, KP, S), M), List.append(&2, U32, SK1.LA(T, A, S), List.append(&2, U32, SK1.LA(T, C, Nat.add(A, S)), M)), by, r2))
  +hl = Equal.trans(Nat, List.length(&2, U32, SK1.LA(NTT, A, 0n)), A, List.length(&2, U32, SK1.LA(T, A, S)), LA_LEN(NTT, A, 0n), Equal.sym(Nat, List.length(&2, U32, SK1.LA(T, A, S)), A, LA_LEN(T, A, S)))
  +ec = CANCEL(SK1.LA(NTT, A, 0n), SK1.LA(T, A, S), SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n)), List.append(&2, U32, SK1.LA(T, C, Nat.add(A, S)), M), hl, ee)
  +eAS = Equal.trans(Nat, Nat.add(A, S), Nat.add(S, A), TN, Arr.C4.Nat.add_comm(A, S), eSA)
  +eL2 = LAEQ(NTT, Nat.sub(U32.to_nat((kU + gU : U32)), U32.to_nat((tU - sU : U32))), Nat.add(C, G), U32.to_nat((tU - sU : U32)), Nat.add(A, 0n), eCG,
    Equal.trans(Nat, U32.to_nat((tU - sU : U32)), A, Nat.add(A, 0n), eA, Equal.sym(Nat, Nat.add(A, 0n), A, Arr.C4.Nat.add_zero(A))))
  +eR2 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, SK1.LA(T, C, z), M), Nat.add(A, S), TN, eAS)
  Equal.trans(List<&2, U32>, SK1.LA(NTT, Nat.sub(U32.to_nat((kU + gU : U32)), U32.to_nat((tU - sU : U32))), U32.to_nat((tU - sU : U32))), SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n)), List.append(&2, U32, SK1.LA(T, C, TN), M), eL2,
    Equal.trans(List<&2, U32>, SK1.LA(NTT, Nat.add(C, G), Nat.add(A, 0n)), List.append(&2, U32, SK1.LA(T, C, Nat.add(A, S)), M), List.append(&2, U32, SK1.LA(T, C, TN), M), ec, eR2))
