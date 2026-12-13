# bridge-xfile, layer 3: the file window across a refill (xf2's ssf/b2f/kf/
# ntf). Oracle-free; the file's bytes B, its size sz (to_nat(sz) == |B|) and
# base <= sz are parameters. With SZ, BS, SS, B2, K, N, TT the values of sz,
# base, ss, b2, k, n, t:
#   SSV/B2V/KV: SS == min(SZ - BS, s), B2 == BS + SS (no wrap: <= SZ < 2^64),
#               K == min(SZ - B2, c).
#   FW_FILE:  the new window is faithful (xf1 fw) for K bytes from B2.
#   INV_FILE: old window faithful for N bytes from BS, N <= SZ - BS, N <= c,
#             SS <= TT <= N: rw(new, t - ss, k) ++ bin(B, b2, k) ==
#             rw(T, t, n) ++ bin(B, base, n) (rl43 INV_IN's twin: both are
#             the file from BS + TT).
#   EOF_FILE: the window's eof flag (src_win: size - base <= n) means the
#             file has nothing past the window: bin(B, base, n) == [].
#   NXT_L/B2LE/KLE: the next window again has K <= SZ - B2, B2 <= SZ, K <= c.
#   NEOF/SSN/KPOS: eof flag False: N < SZ - BS, so a refill at s = n skips
#             the whole window (SS == N) and reads K > 0 bytes (c > 0).
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./xf1.bend as XF1
import ./xf2.bend as XF2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/nat.bend as UN

# Nats
# ----

def MINL(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINL(x, y)

# x <= a, x <= b: x <= min(a, b)
def MINGE(x: Nat, a: Nat, b: Nat, h1: {Nat.is_lt(a, x) == False{} : Bool}, h2: {Nat.is_lt(b, x) == False{} : Bool}) -> {Nat.is_lt(Nat.min(a, b), x) == False{} : Bool}:
  match x a b:
    case 0n a b:
      Nt.lt0(Nat.min(a, b))
    case 1n+p 0n b:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.min(0n, b), 1n+p) == False{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.min(1n+q, 0n), 1n+p) == False{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      MINGE(p, q, r, h1, h2)

# 0 < a, 0 < b: 0 < min(a, b)
def MINPOS(a: Nat, b: Nat, h1: {Nat.is_lt(0n, a) == True{} : Bool}, h2: {Nat.is_lt(0n, b) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.min(a, b)) == True{} : Bool}:
  match a b:
    case 0n b:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.min(0n, b)) == True{} : Bool}, h1)
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, Nat.min(1n+p, 0n)) == True{} : Bool}, h2)
    case 1n+p 1n+q:
      {==}

# a <= b: a - c <= b - c
def SUBM(a: Nat, b: Nat, c: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(b, c), Nat.sub(a, c)) == False{} : Bool}:
  match a b c:
    case 0n b c:
      Nt.lt0(Nat.sub(b, c))
    case 1n+p 0n c:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, c), Nat.sub(1n+p, c)) == False{} : Bool}, h)
    case 1n+p 1n+q 0n:
      h
    case 1n+p 1n+q 1n+r:
      SUBM(p, q, r, h)

# z - b <= n: z <= b + n
def SUBLE2(z: Nat, b: Nat, +n: Nat, h: {Nat.is_lt(n, Nat.sub(z, b)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(b, n), z) == False{} : Bool}:
  match z b:
    case 0n b:
      Nt.lt0(Nat.add(b, n))
    case 1n+y 0n:
      h
    case 1n+y 1n+q:
      SUBLE2(y, q, n, h)

# b < a: 0 < a - b
def SUBPOS(a: Nat, b: Nat, h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(a, b)) == True{} : Bool}:
  match a b:
    case 0n b:
      Nt.clash.lt0({Nat.is_lt(0n, Nat.sub(0n, b)) == True{} : Bool}, b, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      SUBPOS(p, q, h)

# is_le as is_lt
def LEB(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n b:
      Nt.lt0(b)
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q:
      LEB(p, q, h)

def LEBF(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      Arr.C1.Bool.clash.tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      LEBF(p, q, h)

# The refill's numbers
# --------------------

def SSV(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {U32.to_nat(XF2.ssf(sz, base, s)) == Nat.min(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(s)) : Nat}:
  Equal.trans(Nat, U32.to_nat(XF2.ssf(sz, base, s)), Nat.min(U64.to_nat(U64.sub(sz, base)), U32.to_nat(s)), Nat.min(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(s)),
    XF2.CLAMP(U64.sub(sz, base), s),
    Equal.cong(Nat, Nat, z => Nat.min(z, U32.to_nat(s)), U64.to_nat(U64.sub(sz, base)), Nat.sub(U64.to_nat(sz), U64.to_nat(base)), UP.SUB(sz, base, hbs)))

# ss <= sz - base
def SS1(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(XF2.ssf(sz, base, s)), 1n+Nat.sub(U64.to_nat(sz), U64.to_nat(base))) == True{} : Bool}:
  Nt.le.rw(U32.to_nat(XF2.ssf(sz, base, s)), Nat.min(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(s)), Nat.sub(U64.to_nat(sz), U64.to_nat(base)),
    SSV(sz, base, s, hbs), MINL(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(s)))

# base + ss <= sz
def BSLE(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(XF2.ssf(sz, base, s))), 1n+U64.to_nat(sz)) == True{} : Bool}:
  +BS = U64.to_nat(base)
  +SZ = U64.to_nat(sz)
  +SS = U32.to_nat(XF2.ssf(sz, base, s))
  Nt.le.rwb(Nat.add(BS, SS), Nat.add(BS, Nat.sub(SZ, BS)), SZ, RL36.ADDSUB(BS, SZ, hbs), Nt.add.le.r(BS, SS, Nat.sub(SZ, BS), SS1(sz, base, s, hbs)))

def B2V(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {U64.to_nat(XF2.b2f(sz, base, s)) == Nat.add(U64.to_nat(base), U32.to_nat(XF2.ssf(sz, base, s))) : Nat}:
  +X = Nat.add(U64.to_nat(base), U32.to_nat(XF2.ssf(sz, base, s)))
  UP.ADDU32FIT(base, XF2.ssf(sz, base, s), Nt.lelt(X, U64.to_nat(sz), U64.up(64n, 1n), BSLE(sz, base, s, hbs), UP.VAL(sz)))

# b2 <= sz
def B2LE(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s))) == False{} : Bool}:
  +B2 = U64.to_nat(XF2.b2f(sz, base, s))
  Nt.le.flip(B2, U64.to_nat(sz), Nt.le.rw(B2, Nat.add(U64.to_nat(base), U32.to_nat(XF2.ssf(sz, base, s))), U64.to_nat(sz), B2V(sz, base, s, hbs), BSLE(sz, base, s, hbs)))

def KV(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {U32.to_nat(XF2.kf(c, sz, base, s)) == Nat.min(Nat.sub(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s))), U32.to_nat(c)) : Nat}:
  +b2 = XF2.b2f(sz, base, s)
  Equal.trans(Nat, U32.to_nat(XF2.kf(c, sz, base, s)), Nat.min(U64.to_nat(U64.sub(sz, b2)), U32.to_nat(c)), Nat.min(Nat.sub(U64.to_nat(sz), U64.to_nat(b2)), U32.to_nat(c)),
    XF2.CLAMP(U64.sub(sz, b2), c),
    Equal.cong(Nat, Nat, z => Nat.min(z, U32.to_nat(c)), U64.to_nat(U64.sub(sz, b2)), Nat.sub(U64.to_nat(sz), U64.to_nat(b2)), UP.SUB(sz, b2, B2LE(sz, base, s, hbs))))

# k <= sz - b2: the next window's bound
def K1(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(XF2.kf(c, sz, base, s)), 1n+Nat.sub(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s)))) == True{} : Bool}:
  +R = Nat.sub(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s)))
  Nt.le.rw(U32.to_nat(XF2.kf(c, sz, base, s)), Nat.min(R, U32.to_nat(c)), R, KV(c, sz, base, s, hbs), MINL(R, U32.to_nat(c)))

def NXT_L(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s))), U32.to_nat(XF2.kf(c, sz, base, s))) == False{} : Bool}:
  Nt.le.flip(U32.to_nat(XF2.kf(c, sz, base, s)), Nat.sub(U64.to_nat(sz), U64.to_nat(XF2.b2f(sz, base, s))), K1(c, sz, base, s, hbs))

# The new window
# --------------

def FW_FILE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> {SK1.LA(XF2.ntf(d, c, T, B, sz, base, s), U32.to_nat(XF2.kf(c, sz, base, s)), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(XF2.b2f(sz, base, s))), U32.to_nat(XF2.kf(c, sz, base, s))) : List<&2, U32>}:
  +B2 = U64.to_nat(XF2.b2f(sz, base, s))
  +K = U32.to_nat(XF2.kf(c, sz, base, s))
  +eD = Equal.trans(Nat, Nat.sub(U64.to_nat(sz), B2), Nat.sub(List.length(&2, U32, B), B2), List.length(&2, U32, List.drop(&2, U32, B, B2)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, B2), U64.to_nat(sz), List.length(&2, U32, B), hS),
    Equal.sym(Nat, List.length(&2, U32, List.drop(&2, U32, B, B2)), Nat.sub(List.length(&2, U32, B), B2), XF1.LDR(B, B2)))
  +hK = RL42.RWL(Nat.sub(U64.to_nat(sz), B2), List.length(&2, U32, List.drop(&2, U32, B, B2)), K, False{}, eD, NXT_L(c, sz, base, s, hbs))
  XF1.FW_NEW(d, hd, h2, T, h, B, B2, K, hK, h8, Nt.lelt(K, U32.to_nat(c), Lk.Bd(d), XF2.KLE(c, sz, base, s), hc))

# The stream across the refill
# ----------------------------

def INV_FILE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32, +n: U32, +t: U32,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +hst: {Nat.is_lt(U32.to_nat(t), U32.to_nat(XF2.ssf(sz, base, s))) == False{} : Bool}, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool})
    -> {List.append(&2, U32, RL37.rw(XF2.ntf(d, c, T, B, sz, base, s), (t - XF2.ssf(sz, base, s) : U32), XF2.kf(c, sz, base, s)), RL43.bin(B, XF2.b2f(sz, base, s), XF2.kf(c, sz, base, s)))
        == List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) : List<&2, U32>}:
  +SZ = U64.to_nat(sz)
  +BS = U64.to_nat(base)
  +N = U32.to_nat(n)
  +TT = U32.to_nat(t)
  +C = U32.to_nat(c)
  +SS = U32.to_nat(XF2.ssf(sz, base, s))
  +B2 = U64.to_nat(XF2.b2f(sz, base, s))
  +K = U32.to_nat(XF2.kf(c, sz, base, s))
  +TP = U32.to_nat((t - XF2.ssf(sz, base, s) : U32))
  +eTP = Arr.BP.U.sub(t, XF2.ssf(sz, base, s), hst)
  +old = XF1.FW_RW(T, N, TT, BS, B, hfw, htn)
  +a1 = SUBM(TT, N, SS, htn)
  +a2 = SUBM(N, Nat.sub(SZ, BS), SS, hl)
  +e34 = Equal.trans(Nat, Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(SZ, Nat.add(BS, SS)), Nat.sub(SZ, B2), RL37.SUBSUB(SZ, BS, SS),
    Equal.cong(Nat, Nat, z => Nat.sub(SZ, z), Nat.add(BS, SS), B2, Equal.sym(Nat, B2, Nat.add(BS, SS), B2V(sz, base, s, hbs))))
  +x1 = Lk.ge.trans(Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(N, SS), Nat.sub(TT, SS), a2, a1)
  +x2 = RL42.RWL(Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(SZ, B2), Nat.sub(TT, SS), False{}, e34, x1)
  +g1 = RL42.RWR(Nat.sub(SZ, B2), Nat.sub(TT, SS), TP, False{}, Equal.sym(Nat, TP, Nat.sub(TT, SS), eTP), x2)
  +y1 = Lk.ge.trans(C, N, Nat.sub(N, SS), Nt.le.flip(N, C, hN), Nt.le.flip(Nat.sub(N, SS), N, RL43.SUBLE(N, SS)))
  +y2 = Lk.ge.trans(C, Nat.sub(N, SS), Nat.sub(TT, SS), y1, a1)
  +g2 = RL42.RWR(C, Nat.sub(TT, SS), TP, False{}, Equal.sym(Nat, TP, Nat.sub(TT, SS), eTP), y2)
  +hk = RL42.RWL(Nat.min(Nat.sub(SZ, B2), C), K, TP, False{}, Equal.sym(Nat, K, Nat.min(Nat.sub(SZ, B2), C), KV(c, sz, base, s, hbs)), MINGE(TP, Nat.sub(SZ, B2), C, g1, g2))
  +new = XF1.FW_RW(XF2.ntf(d, c, T, B, sz, base, s), K, TP, B2, B, FW_FILE(d, hd, h2, c, hc, T, h, B, sz, base, s, hS, hbs, h8), hk)
  +ePos = Equal.trans(Nat, Nat.add(B2, TP), Nat.add(Nat.add(BS, SS), Nat.sub(TT, SS)), Nat.add(BS, TT),
    Equal.trans(Nat, Nat.add(B2, TP), Nat.add(Nat.add(BS, SS), TP), Nat.add(Nat.add(BS, SS), Nat.sub(TT, SS)),
      Equal.cong(Nat, Nat, z => Nat.add(z, TP), B2, Nat.add(BS, SS), B2V(sz, base, s, hbs)),
      Equal.cong(Nat, Nat, z => Nat.add(Nat.add(BS, SS), z), TP, Nat.sub(TT, SS), eTP)),
    Equal.trans(Nat, Nat.add(Nat.add(BS, SS), Nat.sub(TT, SS)), Nat.add(BS, Nat.add(SS, Nat.sub(TT, SS))), Nat.add(BS, TT),
      Arr.C4.Nat.add_assoc(BS, SS, Nat.sub(TT, SS)),
      Equal.cong(Nat, Nat, z => Nat.add(BS, z), Nat.add(SS, Nat.sub(TT, SS)), TT, RL36.ADDSUB(SS, TT, hst))))
  Equal.trans(List<&2, U32>, List.append(&2, U32, SK1.LA(XF2.ntf(d, c, T, B, sz, base, s), Nat.sub(K, TP), TP), List.drop(&2, U32, B, Nat.add(B2, K))), List.drop(&2, U32, B, Nat.add(BS, TT)),
    List.append(&2, U32, SK1.LA(T, Nat.sub(N, TT), TT), List.drop(&2, U32, B, Nat.add(BS, N))),
    Equal.trans(List<&2, U32>, List.append(&2, U32, SK1.LA(XF2.ntf(d, c, T, B, sz, base, s), Nat.sub(K, TP), TP), List.drop(&2, U32, B, Nat.add(B2, K))), List.drop(&2, U32, B, Nat.add(B2, TP)), List.drop(&2, U32, B, Nat.add(BS, TT)),
      new, Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, B, z), Nat.add(B2, TP), Nat.add(BS, TT), ePos)),
    Equal.sym(List<&2, U32>, List.append(&2, U32, SK1.LA(T, Nat.sub(N, TT), TT), List.drop(&2, U32, B, Nat.add(BS, N))), List.drop(&2, U32, B, Nat.add(BS, TT)), old))

# The end of the file
# -------------------

def EOF_FILE(+sz: U64.U64, +base: U64.U64, +n: U32, +B: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +he: {U64.le(U64.sub(sz, base), U64.from_u32(n)) == True{} : Bool})
    -> {RL43.bin(B, base, n) == [] : List<&2, U32>}:
  +SZ = U64.to_nat(sz)
  +BS = U64.to_nat(base)
  +N = U32.to_nat(n)
  +e1 = Equal.trans(Bool, Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), U64.le(U64.sub(sz, base), U64.from_u32(n)), True{},
    Equal.sym(Bool, U64.le(U64.sub(sz, base), U64.from_u32(n)), Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), UP.LE(U64.sub(sz, base), U64.from_u32(n))), he)
  +e2 = Equal.trans(Bool, Nat.is_le(Nat.sub(SZ, BS), N), Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, N), Nat.sub(SZ, BS), U64.to_nat(U64.sub(sz, base)), Equal.sym(Nat, U64.to_nat(U64.sub(sz, base)), Nat.sub(SZ, BS), UP.SUB(sz, base, hbs))), e1)
  +h3 = SUBLE2(SZ, BS, N, LEB(Nat.sub(SZ, BS), N, e2))
  +h4 = RL42.RWR(Nat.add(BS, N), SZ, List.length(&2, U32, B), False{}, hS, h3)
  XF1.DNIL(B, Nat.add(BS, N), h4)

# Not at the end: the window is followed by more of the file
# ----------------------------------------------------------

def NEOF(+sz: U64.U64, +base: U64.U64, +n: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +he: {U64.le(U64.sub(sz, base), U64.from_u32(n)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(n), Nat.sub(U64.to_nat(sz), U64.to_nat(base))) == True{} : Bool}:
  +SZ = U64.to_nat(sz)
  +BS = U64.to_nat(base)
  +N = U32.to_nat(n)
  +e1 = Equal.trans(Bool, Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), U64.le(U64.sub(sz, base), U64.from_u32(n)), False{},
    Equal.sym(Bool, U64.le(U64.sub(sz, base), U64.from_u32(n)), Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), UP.LE(U64.sub(sz, base), U64.from_u32(n))), he)
  +e2 = Equal.trans(Bool, Nat.is_le(Nat.sub(SZ, BS), N), Nat.is_le(U64.to_nat(U64.sub(sz, base)), U64.to_nat(U64.from_u32(n))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, N), Nat.sub(SZ, BS), U64.to_nat(U64.sub(sz, base)), Equal.sym(Nat, U64.to_nat(U64.sub(sz, base)), Nat.sub(SZ, BS), UP.SUB(sz, base, hbs))), e1)
  LEBF(Nat.sub(SZ, BS), N, e2)

# a refill at s = n skips the whole window
def SSN(+sz: U64.U64, +base: U64.U64, +n: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +he: {U64.le(U64.sub(sz, base), U64.from_u32(n)) == False{} : Bool})
    -> {U32.to_nat(XF2.ssf(sz, base, n)) == U32.to_nat(n) : Nat}:
  +R = Nat.sub(U64.to_nat(sz), U64.to_nat(base))
  Equal.trans(Nat, U32.to_nat(XF2.ssf(sz, base, n)), Nat.min(R, U32.to_nat(n)), U32.to_nat(n), SSV(sz, base, n, hbs),
    UN.NMIN2(R, U32.to_nat(n), Arr.V.Lt.asym(U32.to_nat(n), R, NEOF(sz, base, n, hbs, he))))

# and reads at least one byte
def KPOS(+c: U32, +hc0: {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool}, +sz: U64.U64, +base: U64.U64, +n: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +he: {U64.le(U64.sub(sz, base), U64.from_u32(n)) == False{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(XF2.kf(c, sz, base, n))) == True{} : Bool}:
  +SZ = U64.to_nat(sz)
  +BS = U64.to_nat(base)
  +N = U32.to_nat(n)
  +B2 = U64.to_nat(XF2.b2f(sz, base, n))
  +eB2 = Equal.trans(Nat, B2, Nat.add(BS, U32.to_nat(XF2.ssf(sz, base, n))), Nat.add(BS, N), B2V(sz, base, n, hbs),
    Equal.cong(Nat, Nat, z => Nat.add(BS, z), U32.to_nat(XF2.ssf(sz, base, n)), N, SSN(sz, base, n, hbs, he)))
  +p1 = SUBPOS(Nat.sub(SZ, BS), N, NEOF(sz, base, n, hbs, he))
  +e3 = Equal.trans(Nat, Nat.sub(Nat.sub(SZ, BS), N), Nat.sub(SZ, Nat.add(BS, N)), Nat.sub(SZ, B2), RL37.SUBSUB(SZ, BS, N),
    Equal.cong(Nat, Nat, z => Nat.sub(SZ, z), Nat.add(BS, N), B2, Equal.sym(Nat, B2, Nat.add(BS, N), eB2)))
  +p2 = Equal.trans(Bool, Nat.is_lt(0n, Nat.sub(SZ, B2)), Nat.is_lt(0n, Nat.sub(Nat.sub(SZ, BS), N)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Nat.sub(SZ, B2), Nat.sub(Nat.sub(SZ, BS), N), Equal.sym(Nat, Nat.sub(Nat.sub(SZ, BS), N), Nat.sub(SZ, B2), e3)), p1)
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(XF2.kf(c, sz, base, n))), Nat.is_lt(0n, Nat.min(Nat.sub(SZ, B2), U32.to_nat(c))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(XF2.kf(c, sz, base, n)), Nat.min(Nat.sub(SZ, B2), U32.to_nat(c)), KV(c, sz, base, n, hbs)),
    MINPOS(Nat.sub(SZ, B2), U32.to_nat(c), p2, hc0))
