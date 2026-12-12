# bridge-xfile, layer 6: the file loop's refill facts at the walk's refill
# points (s = t: WIN_PART leaves t = n and refills at n; WIN_EMPTY refills
# at t, and the loop has t <= n, so t = n). Oracle-free.
#   SS_S:    ss <= s.
#   TPK:     t - ss <= k (the new look's t stays within the new window).
#   INV_T:   xf3 INV_FILE at s = t (no ss <= t hypothesis).
#   PERF_F:  the model window is a perfect tree.
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

def SS_S(+sz: U64.U64, +base: U64.U64, +s: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(s), U32.to_nat(XF2.ssf(sz, base, s))) == False{} : Bool}:
  +R = Nat.sub(U64.to_nat(sz), U64.to_nat(base))
  Nt.le.flip(U32.to_nat(XF2.ssf(sz, base, s)), U32.to_nat(s),
    Nt.le.rw(U32.to_nat(XF2.ssf(sz, base, s)), Nat.min(R, U32.to_nat(s)), U32.to_nat(s), XF3.SSV(sz, base, s, hbs), RL36.MINLE(R, U32.to_nat(s))))

def PERF_F(+d: Nat, +c: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32)
    -> {Arr.AR.perf(d, XF2.ntf(d, c, T, B, sz, base, s)) == True{} : Bool}:
  RL42.MS_PERF(XF2.bsf(c, B, sz, base, s), d, T, 0n, h)

def TPK(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32, +n: U32, +t: U32,
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +hst: {Nat.is_lt(U32.to_nat(t), U32.to_nat(XF2.ssf(sz, base, s))) == False{} : Bool}, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool})
    -> {Nat.is_lt(U32.to_nat(XF2.kf(c, sz, base, s)), U32.to_nat((t - XF2.ssf(sz, base, s) : U32))) == False{} : Bool}:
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
  +a1 = XF3.SUBM(TT, N, SS, htn)
  +a2 = XF3.SUBM(N, Nat.sub(SZ, BS), SS, hl)
  +e34 = Equal.trans(Nat, Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(SZ, Nat.add(BS, SS)), Nat.sub(SZ, B2), RL37.SUBSUB(SZ, BS, SS),
    Equal.cong(Nat, Nat, z => Nat.sub(SZ, z), Nat.add(BS, SS), B2, Equal.sym(Nat, B2, Nat.add(BS, SS), XF3.B2V(sz, base, s, hbs))))
  +x1 = Lk.ge.trans(Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(N, SS), Nat.sub(TT, SS), a2, a1)
  +x2 = RL42.RWL(Nat.sub(Nat.sub(SZ, BS), SS), Nat.sub(SZ, B2), Nat.sub(TT, SS), False{}, e34, x1)
  +g1 = RL42.RWR(Nat.sub(SZ, B2), Nat.sub(TT, SS), TP, False{}, Equal.sym(Nat, TP, Nat.sub(TT, SS), eTP), x2)
  +y1 = Lk.ge.trans(C, N, Nat.sub(N, SS), Nt.le.flip(N, C, hN), Nt.le.flip(Nat.sub(N, SS), N, RL43.SUBLE(N, SS)))
  +y2 = Lk.ge.trans(C, Nat.sub(N, SS), Nat.sub(TT, SS), y1, a1)
  +g2 = RL42.RWR(C, Nat.sub(TT, SS), TP, False{}, Equal.sym(Nat, TP, Nat.sub(TT, SS), eTP), y2)
  RL42.RWL(Nat.min(Nat.sub(SZ, B2), C), K, TP, False{}, Equal.sym(Nat, K, Nat.min(Nat.sub(SZ, B2), C), XF3.KV(c, sz, base, s, hbs)), XF3.MINGE(TP, Nat.sub(SZ, B2), C, g1, g2))

def INV_T(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +n: U32, +t: U32,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool})
    -> {List.append(&2, U32, RL37.rw(XF2.ntf(d, c, T, B, sz, base, t), (t - XF2.ssf(sz, base, t) : U32), XF2.kf(c, sz, base, t)), RL43.bin(B, XF2.b2f(sz, base, t), XF2.kf(c, sz, base, t)))
        == List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) : List<&2, U32>}:
  XF3.INV_FILE(d, hd, h2, c, hc, T, h, B, sz, base, t, n, t, hS, hbs, h8, hfw, hl, hN, SS_S(sz, base, t, hbs), htn)
