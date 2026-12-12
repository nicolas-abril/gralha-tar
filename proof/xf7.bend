# bridge-xfile, layer 7: the file window invariant WJF and its refill step
# (rl45 WJ / WJ_IN's twin for tar x's CFile source). Oracle-free.
#   WJF(T, t, n, base, sz, B, S): a look's window toArr(T) of n bytes of the
#      file B read from base: T perfect (18), rw(T, t, n) ++ bin(B, base, n)
#      == S (what is left of the stream from t), t <= n, n <= wcap, the
#      window holds the file's bytes (xf1 fw), n <= sz - base, base <= sz.
#      No eof field: src_win's flag eof(sz, base, n) gives bin == [] (EOFF).
#   WJF_IN: the refill at s = t (xf4's PART_FILE / EMPTY_FILE targets) keeps
#      WJF (to_nat(sz) == |B|, m8(B) == B).
#   POSF: not at the file's end, the refill at s = n leaves k > 0 bytes.
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl43.bend as RL43
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ./xf4.bend as XF4
import ./xf6.bend as XF6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

def WJF(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, {Arr.AR.perf(18n, T) == True{} : Bool}, hp =>
  Sigma<&1, &1, {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) == S : List<&2, U32>}, hJ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, htn =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, hN =>
  Sigma<&1, &1, {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>}, hfw =>
  Sigma<&1, &1, {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool}, hl =>
  {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}>>>>>>

def MKWJF(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}) -> WJF(T, t, n, base, sz, B, S):
  (hp, (hJ, (htn, (hN, (hfw, (hl, hbs))))))

# the window's eof flag: nothing of the file past the window
def EOFF(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +he: {XF4.eof(sz, base, n) == True{} : Bool}, w: WJF(T, t, n, base, sz, B, S))
    -> {RL43.bin(B, base, n) == [] : List<&2, U32>}:
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hfw, w5):
                      match w5:
                        case (+hl, +hbs):
                          XF3.EOF_FILE(sz, base, n, B, hS, hbs, he)

def WJF_IN.a(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> WJF(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t), (t - XF2.ssf(sz, base, t) : U32), XF2.kf(Tar.wcap(), sz, base, t), XF2.b2f(sz, base, t), sz, B, S):
  +E = XF6.INV_T(18n, {==}, {==}, Tar.wcap(), RL43.WB18(), T, hp, B, sz, base, n, t, hS, hbs, h8, hfw, hl, hN, htn)
  +hJ2 = Equal.trans(List<&2, U32>,
    List.append(&2, U32, RL37.rw(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t), (t - XF2.ssf(sz, base, t) : U32), XF2.kf(Tar.wcap(), sz, base, t)), RL43.bin(B, XF2.b2f(sz, base, t), XF2.kf(Tar.wcap(), sz, base, t))),
    List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)), S, E, hJ)
  MKWJF(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t), (t - XF2.ssf(sz, base, t) : U32), XF2.kf(Tar.wcap(), sz, base, t), XF2.b2f(sz, base, t), sz, B, S,
    XF6.PERF_F(18n, Tar.wcap(), T, hp, B, sz, base, t),
    hJ2,
    XF6.TPK(Tar.wcap(), sz, base, t, n, t, hbs, hl, hN, XF6.SS_S(sz, base, t, hbs), htn),
    XF2.KLE(Tar.wcap(), sz, base, t),
    XF3.FW_FILE(18n, {==}, {==}, Tar.wcap(), RL43.WB18(), T, hp, B, sz, base, t, hS, hbs, h8),
    XF3.NXT_L(Tar.wcap(), sz, base, t, hbs),
    XF3.B2LE(sz, base, t, hbs))

def WJF_IN(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    w: WJF(T, t, n, base, sz, B, S))
    -> WJF(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t), (t - XF2.ssf(sz, base, t) : U32), XF2.kf(Tar.wcap(), sz, base, t), XF2.b2f(sz, base, t), sz, B, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hfw, w5):
                      match w5:
                        case (+hl, +hbs):
                          WJF_IN.a(T, t, n, base, sz, B, S, hS, h8, hp, hJ, htn, hN, hfw, hl, hbs)

# 0 < c from the word compare (no closed to_nat(c) unfolded)
def POSc(+c: U32, +h: {U32.is_lt(0, c) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(c)) == True{} : Bool}:
  Nt.u.lt(0, c, h)

# not at the end: the refill at n reads at least one byte
def POSF(+sz: U64.U64, +base: U64.U64, +n: U32, +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +he: {XF4.eof(sz, base, n) == False{} : Bool})
    -> {Nat.is_lt(0n, U32.to_nat(XF2.kf(Tar.wcap(), sz, base, n))) == True{} : Bool}:
  XF3.KPOS(Tar.wcap(), POSc(Tar.wcap(), {==}), sz, base, n, hbs, he)
