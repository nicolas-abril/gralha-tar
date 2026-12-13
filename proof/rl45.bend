# bridge-real, layer 45: the stdin window invariant WJ and its refill step,
# for the member data loop (rl46) and the header step. Oracle-free.
#   WJ(T, t, n, base, eof, inp, S): a look's window toArr(T) of n bytes over
#      the input inp, read from base: T perfect (18), rw(T, t, n) ++
#      bin(inp, base, n) == S (what is left of the stream from t), t <= n,
#      n <= wcap, base + n <= |inp|, and at the input's end (eof) nothing
#      is past the window.
#   WJ_IN: the refill at s = t (rl43's look, rl44's PART_IN / EMPTY_IN
#      targets) keeps WJ, for an input below 2^64 bytes of bytes (m8).
#   TT_NT: the new window starts at t - ss and holds kp + g bytes.
#   POS_IN: at a full window (t >= n) the refill leaves room unless the
#      input ended: kp(t, n) < 4 < wcap.
import Base
import ../core.bend as Tar
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# The invariant
# -------------

def eofok(e: Bool, +B: List<&2, U32>) -> Type:
  match e:
    case True{}:
      {B == [] : List<&2, U32>}
    case False{}:
      Unit

def WJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, {Arr.AR.perf(18n, T) == True{} : Bool}, hp =>
  Sigma<&1, &1, {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : List<&2, U32>}, hJ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, htn =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, hN =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool}, hB =>
  eofok(eof, RL43.bin(inp, base, n))>>>>>

# WJ from its parts
def MKWJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    he: eofok(eof, RL43.bin(inp, base, n))) -> WJ(T, t, n, base, eof, inp, S):
  (hp, (hJ, (htn, (hN, (hB, he)))))

# Nats and lists
# --------------

def SUBZ(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# t <= n: t - s <= n - s
def NSUB(t: Nat, s: Nat, n: Nat, h: {Nat.is_lt(n, t) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(n, s), Nat.sub(t, s)) == False{} : Bool}:
  match t s:
    case 0n _:
      Arr.V.Lt.no0(Nat.sub(n, s))
    case 1n+tp 0n:
      Equal.trans(Bool, Nat.is_lt(Nat.sub(n, 0n), 1n+tp), Nat.is_lt(n, 1n+tp), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+tp), Nat.sub(n, 0n), n, SUBZ(n)), h)
    case 1n+tp 1n+sp:
      match n:
        case 0n:
          Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+sp), Nat.sub(1n+tp, 1n+sp)) == False{} : Bool}, h)
        case 1n+np:
          NSUB(tp, sp, np, h)

# N < 4 + Q: N - Q < 4
def SUBLT4(N: Nat, Q: Nat, h: {Nat.is_lt(N, 4n+Q) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, Q), 4n) == True{} : Bool}:
  match N Q:
    case 0n _:
      {==}
    case 1n+a 0n:
      h
    case 1n+a 1n+b:
      SUBLT4(a, b, h)

# N < 4 + 4 q4(N)
def Q4UP(N: Nat) -> {Nat.is_lt(N, 4n+RL41.dd(Pk.q4(N))) == True{} : Bool}:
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
      Q4UP(x)

# x <= a: a + g < x is false
def NLTADD(+a: Nat, +g: Nat, +X: Nat, h: {Nat.is_lt(a, X) == False{} : Bool}) -> {Nat.is_lt(Nat.add(a, g), X) == False{} : Bool}:
  Nt.le.flip(X, Nat.add(a, g), Nt.le.trans(X, a, Nat.add(a, g), Nt.nlt.le(X, a, h), Nt.le.addr(a, g)))

def TKLEN(xs: List<&2, U32>, k: Nat) -> {Nat.is_lt(List.length(&2, U32, List.take(&2, U32, xs, k)), 1n+List.length(&2, U32, xs)) == True{} : Bool}:
  match xs k:
    case Nil{} _:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      TKLEN(t, p)

# a + |take(drop(inp, a), W)| <= |inp| for a <= |inp|
def BTK(inp: List<&2, U32>, a: Nat, +W: Nat, h: {Nat.is_lt(a, 1n+List.length(&2, U32, inp)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(a, List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, inp, a), W))), 1n+List.length(&2, U32, inp)) == True{} : Bool}:
  match inp a:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Nt.lt0.no({Nat.is_lt(Nat.add(1n+p, List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, [], 1n+p), W))), 1n) == True{} : Bool}, p, h)
    case Con{x, t} 0n:
      TKLEN(x <> t, W)
    case Con{x, t} 1n+p:
      BTK(t, p, W, h)

def DROPLEN(R: List<&2, U32>, k: Nat) -> {List.length(&2, U32, List.drop(&2, U32, R, k)) == Nat.sub(List.length(&2, U32, R), k) : Nat}:
  match R k:
    case Nil{} _:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      DROPLEN(t, p)

# a list of length L with L == 0 is empty
def LEN0(R: List<&2, U32>, +L: Nat, +hR: {List.length(&2, U32, R) == L : Nat}, +hz: {Nat.is_eq(L, 0n) == True{} : Bool}) -> {R == [] : List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{h, t}:
      Arr.C1.Bool.clash.ft({Con{h, t} == [] : List<&2, U32>},
        Equal.trans(Bool, Nat.is_eq(1n+List.length(&2, U32, t), 0n), Nat.is_eq(L, 0n), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+List.length(&2, U32, t), L, hR), hz))

# is_zero read back as the value
def ZINV(+x: U64.U64, +b: Bool, +hz: {U64.is_zero(x) == b : Bool}) -> {Nat.is_eq(U64.to_nat(x), 0n) == b : Bool}:
  Equal.trans(Bool, Nat.is_eq(U64.to_nat(x), 0n), U64.is_zero(x), b,
    Equal.sym(Bool, U64.is_zero(x), Nat.is_eq(U64.to_nat(x), 0n), RL35.ZV(x, Nat.is_eq(U64.to_nat(x), 0n), {==})), hz)

# 0 < L is false: L is 0
def Z0(L: Nat, h: {Nat.is_lt(0n, L) == False{} : Bool}) -> {Nat.is_eq(L, 0n) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+p:
      Arr.C1.Bool.clash.tf({Nat.is_eq(1n+p, 0n) == True{} : Bool}, h)

# the room of a window with t < n
def ROOMN(+t: U32, +n: U32, +hr: {U32.is_lt(t, n) == True{} : Bool}) -> {U32.to_nat(Tar.room_at(t, n)) == Nat.sub(U32.to_nat(n), U32.to_nat(t)) : Nat}:
  +hge = Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat(n)), U32.is_lt(t, n), True{}, RL38.LTU(t, n), hr))
  Equal.trans(Nat, U32.to_nat(Tar.room_at(t, n)), U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.room_at(t, n), (n - t : U32), RL36.ROOM_T(t, n, hr)), Arr.BP.U.sub(n, t, hge))

# 3 < c as Nats, from the words
def W3(+c: U32, +h: {U32.is_lt(3, c) == True{} : Bool}) -> {Nat.is_lt(3n, U32.to_nat(c)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(3), U32.to_nat(c)), U32.is_lt(3, c), True{}, RL38.LTU(3, c), h)
  Equal.trans(Bool, Nat.is_lt(3n, U32.to_nat(c)), Nat.is_lt(U32.to_nat(3), U32.to_nat(c)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(c)), 3n, U32.to_nat(3), {==}), e1)

# The refill keeps WJ
# -------------------

def EOFOK(b: Bool, +inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +eB: {U64.to_nat(U64.add_u32(base, n)) == Nat.add(U64.to_nat(base), U32.to_nat(n)) : Nat},
    +eB2: {U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))) == Nat.add(U64.to_nat(base), U32.to_nat(RL43.ssv(t, n))) : Nat},
    +hb: {U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)) == b : Bool}) -> eofok(b, RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))):
  match b:
    case True{}:
      RL43.EOF_IN(18n, {==}, Tar.wcap(), RL43.WB18(), inp, base, t, n, hN, eB, eB2, hb)
    case False{}:
      Unit{}

# no wrap at base + n and base + ss
def EB(+inp: List<&2, U32>, +base: U64.U64, +n: U32,
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(base, n)) == Nat.add(U64.to_nat(base), U32.to_nat(n)) : Nat}:
  UP.ADDU32FIT(base, n, Nt.lelt(Nat.add(U64.to_nat(base), U32.to_nat(n)), List.length(&2, U32, inp), U64.up(64n, 1n), hB, hI))

def EB2(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))) == Nat.add(U64.to_nat(base), U32.to_nat(RL43.ssv(t, n))) : Nat}:
  +b = U64.to_nat(base)
  +S = U32.to_nat(RL43.ssv(t, n))
  +N = U32.to_nat(n)
  +hss = Nt.nlt.le(S, N, RL42.SS_N(t, n))
  EB(inp, base, RL43.ssv(t, n), Nt.le.trans(Nat.add(b, S), Nat.add(b, N), List.length(&2, U32, inp), Nt.add.le.r(b, S, N, hss), hB), hI)

# the new window from t - ss holds kp + g bytes
def TT_NT(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> Sigma<&1, &1, {U32.to_nat((t - RL43.ssv(t, n) : U32)) == Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n))) : Nat},
         e => {U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)) == Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))) : Nat}>:
  (Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n)), RL43.NV(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18()))

# base + ss + (kp + g) <= |inp|
def HB_IN(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), 1n+List.length(&2, U32, inp)) == True{} : Bool}:
  +b = U64.to_nat(base)
  +S = U32.to_nat(RL43.ssv(t, n))
  +N = U32.to_nat(n)
  +KP = RL43.kp(t, n)
  +G = List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))
  +LI = List.length(&2, U32, inp)
  +A = U64.to_nat(U64.add_u32(base, n))
  +eB = EB(inp, base, n, hB, hI)
  +eB2 = EB2(inp, base, t, n, hB, hI)
  +en = RL43.NV(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
  +hA = Nt.le.rw(A, Nat.add(b, N), LI, eB, hB)
  +h1 = BTK(inp, A, U32.to_nat(RL43.wv(Tar.wcap(), t, n)), hA)
  +eSK = RL36.ADDSUB(S, N, RL42.SS_N(t, n))
  +e1 = Equal.trans(Nat, Nat.add(U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), Nat.add(Nat.add(b, S), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), Nat.add(Nat.add(b, S), Nat.add(KP, G)),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), Nat.add(b, S), eB2),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.add(b, S), z), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), Nat.add(KP, G), en))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(b, S), Nat.add(KP, G)), Nat.add(b, Nat.add(S, Nat.add(KP, G))), Nat.add(A, G), Arr.C4.Nat.add_assoc(b, S, Nat.add(KP, G)),
    Equal.trans(Nat, Nat.add(b, Nat.add(S, Nat.add(KP, G))), Nat.add(b, Nat.add(N, G)), Nat.add(A, G),
      Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(S, Nat.add(KP, G)), Nat.add(N, G),
        Equal.trans(Nat, Nat.add(S, Nat.add(KP, G)), Nat.add(Nat.add(S, KP), G), Nat.add(N, G), Equal.sym(Nat, Nat.add(Nat.add(S, KP), G), Nat.add(S, Nat.add(KP, G)), Arr.C4.Nat.add_assoc(S, KP, G)),
          Equal.cong(Nat, Nat, z => Nat.add(z, G), Nat.add(S, KP), N, eSK))),
      Equal.trans(Nat, Nat.add(b, Nat.add(N, G)), Nat.add(Nat.add(b, N), G), Nat.add(A, G),
        Equal.sym(Nat, Nat.add(Nat.add(b, N), G), Nat.add(b, Nat.add(N, G)), Arr.C4.Nat.add_assoc(b, N, G)),
        Equal.cong(Nat, Nat, z => Nat.add(z, G), Nat.add(b, N), A, Equal.sym(Nat, A, Nat.add(b, N), eB)))))
  Nt.le.rw(Nat.add(U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), Nat.add(A, G), LI, Equal.trans(Nat, Nat.add(U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))), Nat.add(Nat.add(b, S), Nat.add(KP, G)), Nat.add(A, G), e1, e2), h1)

# the new window still ends where it started: n' >= t'
def HTN_IN(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), U32.to_nat((t - RL43.ssv(t, n) : U32))) == False{} : Bool}:
  +S = U32.to_nat(RL43.ssv(t, n))
  +KP = RL43.kp(t, n)
  +G = List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))
  +X = Nat.sub(U32.to_nat(t), S)
  +et = Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n))
  +en = RL43.NV(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
  +h1 = NLTADD(KP, G, X, NSUB(U32.to_nat(t), S, U32.to_nat(n), htn))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), U32.to_nat((t - RL43.ssv(t, n) : U32))), Nat.is_lt(Nat.add(KP, G), X), False{},
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), U32.to_nat((t - RL43.ssv(t, n) : U32))), Nat.is_lt(Nat.add(KP, G), U32.to_nat((t - RL43.ssv(t, n) : U32))), Nat.is_lt(Nat.add(KP, G), X),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat((t - RL43.ssv(t, n) : U32))), U32.to_nat((RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), Nat.add(KP, G), en),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(KP, G), z), U32.to_nat((t - RL43.ssv(t, n) : U32)), X, et)), h1)

def WJ_IN.a(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool})
    -> WJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S):
  +eB = EB(inp, base, n, hB, hI)
  +eB2 = EB2(inp, base, t, n, hB, hI)
  +E = RL43.INV_IN(18n, {==}, {==}, Tar.wcap(), RL43.WB18(), t, T, hp, n, base, inp, t, hN, h8, eB, eB2, RL42.SS_S(t, n), htn)
  +hJ2 = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32))),
    List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)), S, E, hJ)
  MKWJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S,
   RL42.NT_PERF(18n, T, RL43.qv(t, n), RL43.kp(t, n), RL43.bsr(Tar.wcap(), inp, base, t, n), hp),
   hJ2,
   HTN_IN(inp, base, t, n, hN, htn),
   RL43.NW(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18()),
   HB_IN(inp, base, t, n, hN, hB, hI),
   EOFOK(U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, base, t, n, hN, eB, eB2, {==}))

def WJ_IN(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    w: WJ(T, t, n, base, eof, inp, S))
    -> WJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      WJ_IN.a(T, t, n, base, eof, inp, S, hI, h8, hp, hJ, htn, hN, hB)

# A full window (t >= n) refilled: kp < 4, so room unless the input ended
# ------------------------------------------------------------------------

def KP4(+t: U32, +n: U32, +hr: {U32.is_lt(t, n) == False{} : Bool}) -> {Nat.is_lt(RL43.kp(t, n), 4n) == True{} : Bool}:
  +N = U32.to_nat(n)
  +eU = Equal.cong(Bool, U32, z => Tar.pick(z, t, n), U32.is_lt(t, n), False{}, hr)
  +eS = Equal.trans(Nat, U32.to_nat(RL43.ssv(t, n)), RL41.dd(Pk.q4(U32.to_nat(Tar.umin(t, n)))), RL41.dd(Pk.q4(N)), RL42.SS_Q(t, n),
    Equal.cong(U32, Nat, z => RL41.dd(Pk.q4(U32.to_nat(z))), Tar.umin(t, n), n, eU))
  Equal.trans(Bool, Nat.is_lt(RL43.kp(t, n), 4n), Nat.is_lt(Nat.sub(N, RL41.dd(Pk.q4(N))), 4n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub(N, z), 4n), U32.to_nat(RL43.ssv(t, n)), RL41.dd(Pk.q4(N)), eS),
    SUBLT4(N, RL41.dd(Pk.q4(N)), Q4UP(N)))

# a < b: 0 < b - a
def SPOS(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(b, a)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.sub(0n, 0n)) == True{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.sub(0n, 1n+x)) == True{} : Bool}, h)
    case 1n+x 1n+y:
      SPOS(x, y, h)

# the refill read something (t >= n, not at the input's end); c the cap
def POS_C(+c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(18n)) == True{} : Bool}, +h3: {Nat.is_lt(3n, U32.to_nat(c)) == True{} : Bool},
    +inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +hr: {U32.is_lt(t, n) == False{} : Bool},
    +he: {U32.is_lt(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)) == False{} : Bool})
    -> {Nat.is_lt(0n, List.length(&2, U32, RL43.bsr(c, inp, base, t, n))) == True{} : Bool}:
  +KP = RL43.kp(t, n)
  +Wc = U32.to_nat(c)
  +G = List.length(&2, U32, RL43.bsr(c, inp, base, t, n))
  +WV = U32.to_nat(RL43.wv(c, t, n))
  +hK = Nt.le.lt(KP, 3n, Wc, KP4(t, n, hr), h3)
  +eK = RL42.KEEP(n, RL43.ssv(t, n), RL42.SS_N(t, n))
  +hKV = Equal.trans(Bool, Nat.is_lt(Wc, U32.to_nat(RL43.kv(t, n))), Nat.is_lt(Wc, KP), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Wc, z), U32.to_nat(RL43.kv(t, n)), KP, eK), Arr.V.Lt.asym(KP, Wc, hK))
  +eW = Equal.trans(Nat, WV, Nat.sub(Wc, U32.to_nat(RL43.kv(t, n))), Nat.sub(Wc, KP), Arr.BP.U.sub(c, RL43.kv(t, n), hKV),
    Equal.cong(Nat, Nat, z => Nat.sub(Wc, z), U32.to_nat(RL43.kv(t, n)), KP, eK))
  +hW = Equal.trans(Bool, Nat.is_lt(0n, WV), Nat.is_lt(0n, Nat.sub(Wc, KP)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), WV, Nat.sub(Wc, KP), eW), SPOS(KP, Wc, hK))
  +eG = RL43.GV(18n, {==}, c, inp, base, t, n, hN, hc)
  +hGW = Equal.trans(Bool, Nat.is_lt(G, WV), Nat.is_lt(U32.to_nat(RL43.gv(c, inp, base, t, n)), WV), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, WV), G, U32.to_nat(RL43.gv(c, inp, base, t, n)), Equal.sym(Nat, U32.to_nat(RL43.gv(c, inp, base, t, n)), G, eG)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(RL43.gv(c, inp, base, t, n)), WV), U32.is_lt(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)), False{}, RL38.LTU(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)), he))
  Nt.lt.le(WV, 0n, G, hW, Nt.nlt.le(WV, G, hGW))

def POS_IN(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hr: {U32.is_lt(t, n) == False{} : Bool},
    +he: {U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)) == False{} : Bool})
    -> {Nat.is_lt(0n, List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))) == True{} : Bool}:
  POS_C(Tar.wcap(), RL43.WB18(), W3(Tar.wcap(), {==}), inp, base, t, n, hN, hr, he)
