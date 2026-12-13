# bridge-ext, layer 69 (hand): RL66.HMWT's body, the gzip magic of the
# archive file's first window (the file twin of ls2 MGF).
#   The file's first window is A(B) = toArr(XF5.t1(B, K)), K = clamp(fsize B,
#   wcap()); it is ls2's T0(B, K) window (EQA: xf5 WIN1 + ls2 WINk).
#   HM0(B, K): is_gzip(toArr T0(B, K)) == (toArr T0(B, K), mg) for some mg
#   with not(mgz B) && mg == False:
#     B shorter than 2 bytes: mgz B is True (mg any: mgw MAGW's value);
#     B = x y s, 1 < K: mg = ls2 mg(x, y) = mgz B (ls2 MGF);
#     B = x y s, K <= 1 (fsize wraps mod 2^64): byte 1 of the window is 0
#       (mgw BYT, AT1), so the magic 1f 8b is not there: mg = False (NG,
#       a conversion over the low byte's bits: Word.cmp reads the high
#       bits first).
#   HMW(B) : RL66.HMWT()'s body (no rl66 import: it is costly to check;
#   PROOF.bend passes HMW where HMWT() is expected).
import Base
import ../core.bend as Tar
import ./ls2.bend as L2
import ./mgw.bend as Mg
import ./sk1.bend as S1
import ./xf5.bend as XF5
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/bytes.bend as By
import ../../bend2-libs/u64/u64.bend as U64

# the magic test of a window whose bytes 0 and 1 are BV(t, 0), BV(t, 1) (mgw MAGW's value)
def gmg(+t: Arr.D.BT) -> Bool:
  U32.is_eq(By.b4(By.byte0(S1.BV(t, 0)), By.byte0(S1.BV(t, 1)), Word.zero(8n), Word.zero(8n)), 35615)

def ANN(a: Bool) -> {Bool.and(Bool.not(a), a) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def ANF(a: Bool) -> {Bool.and(Bool.not(a), False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a word whose byte 1 is 0 is not the magic 1f 8b
def NG(c: U32) -> {U32.is_eq(By.b4(By.byte0(c), By.byte0(0), Word.zero(8n), Word.zero(8n)), 35615) == False{} : Bool}:
  match c:
    case U32{WCon{x0, WCon{x1, WCon{x2, WCon{x3, WCon{x4, WCon{x5, WCon{x6, WCon{x7, WCon{x8, WCon{x9, WCon{x10, WCon{x11, WCon{x12, WCon{x13, WCon{x14, WCon{x15, WCon{x16, WCon{x17, WCon{x18, WCon{x19, WCon{x20, WCon{x21, WCon{x22, WCon{x23, WCon{x24, WCon{x25, WCon{x26, WCon{x27, WCon{x28, WCon{x29, WCon{x30, WCon{x31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# a window of at most one byte has byte 1 == 0
def AT1(+x: U32, +y: U32, +s: List<&2, U32>, K: Nat, +h: {Nat.is_lt(1n, K) == False{} : Bool})
    -> {Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, K), 1n) == 0 : U32}:
  match K:
    case 0n:
      {==}
    case 1n+k:
      match k:
        case 0n:
          {==}
        case 1n+k2:
          Arr.C1.Bool.clash.tf({Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, 2n+k2), 1n) == 0 : U32}, h)

def HMC(b: Bool, +x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +hb: {Nat.is_lt(1n, K) == b : Bool})
    -> Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gz.is_gzip(Arr.AR.toArr(L2.T0(Con{x, Con{y, s}}, K))) == (Arr.AR.toArr(L2.T0(Con{x, Con{y, s}}, K)), mg) : Array<U32> & Bool}, _ =>
         {Bool.and(Bool.not(L2.mgz(Con{x, Con{y, s}})), mg) == False{} : Bool}>>:
  match b:
    case True{}:
      (L2.mg(x, y), (L2.MGF(x, y, s, K, hK, hb), ANN(L2.mg(x, y))))
    case False{}:
      +z : List<&2, U32> = Con{x, Con{y, s}}
      +T = L2.T0(z, K)
      +h1 = Equal.trans(U32, S1.BV(T, 1), Lk.at(List.take(&2, U32, z, K), 1n), 0,
        Mg.BYT(18n, {==}, List.take(&2, U32, z, K), L2.HLk(z, K, hK), 1, 1n, {==}, Mg.bd1(Arr.AR.P2(18n), Arr.AR.p2.pos(18n))),
        AT1(x, y, s, K, hb))
      +g0 = U32.is_eq(By.b4(By.byte0(S1.BV(T, 0)), By.byte0(0), Word.zero(8n), Word.zero(8n)), 35615)
      (False{}, (Equal.trans(Array<U32> & Bool, Gz.is_gzip(Arr.AR.toArr(T)), (Arr.AR.toArr(T), g0), (Arr.AR.toArr(T), False{}),
          Mg.MAGW(T, S1.BV(T, 0), 0, {==}, h1),
          Equal.cong(Bool, Array<U32> & Bool, m => (Arr.AR.toArr(T), m), g0, False{}, NG(S1.BV(T, 0)))),
        ANF(L2.mg(x, y))))

def HM0(B: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gz.is_gzip(Arr.AR.toArr(L2.T0(B, K))) == (Arr.AR.toArr(L2.T0(B, K)), mg) : Array<U32> & Bool}, _ =>
         {Bool.and(Bool.not(L2.mgz(B)), mg) == False{} : Bool}>>:
  match B:
    case Nil{}:
      (gmg(L2.T0([], K)), (Mg.MAGW(L2.T0([], K), S1.BV(L2.T0([], K), 0), S1.BV(L2.T0([], K), 1), {==}, {==}), {==}))
    case Con{+x, +t}:
      match t:
        case Nil{}:
          (gmg(L2.T0([x], K)), (Mg.MAGW(L2.T0([x], K), S1.BV(L2.T0([x], K), 0), S1.BV(L2.T0([x], K), 1), {==}, {==}), {==}))
        case Con{+y, +s}:
          HMC(Nat.is_lt(1n, K), x, y, s, K, hK, {==})

# the file's first window is ls2's T0 window
def EQA(+B: List<&2, U32>)
    -> {Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))) == Arr.AR.toArr(L2.T0(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))) : Array<U32>}:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  Equal.trans(Array<U32>, Arr.AR.toArr(XF5.t1(B, K)), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(L2.T0(B, K)),
    Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(XF5.t1(B, K)), XF5.WIN1(B, Tar.fsize(B))),
    L2.WINk(B, K, XF5.K0LE(Tar.fsize(B))))

def HMW.k(-a1: Array<U32>, -a0: Array<U32>, +e: {a1 == a0 : Array<U32>}, +B: List<&2, U32>,
    r: Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gz.is_gzip(a0) == (a0, mg) : Array<U32> & Bool}, _ => {Bool.and(Bool.not(L2.mgz(B)), mg) == False{} : Bool}>>)
    -> Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gz.is_gzip(a1) == (a1, mg) : Array<U32> & Bool}, _ => {Bool.and(Bool.not(L2.mgz(B)), mg) == False{} : Bool}>>:
  match r:
    case (+mg, r2):
      match r2:
        case (+eg, +hz):
          (mg, (Equal.trans(Array<U32> & Bool, Gz.is_gzip(a1), Gz.is_gzip(a0), (a1, mg),
              Equal.cong(Array<U32>, Array<U32> & Bool, a => Gz.is_gzip(a), a1, a0, e),
              Equal.trans(Array<U32> & Bool, Gz.is_gzip(a0), (a0, mg), (a1, mg), eg,
                Equal.cong(Array<U32>, Array<U32> & Bool, a => (a, mg), a0, a1, Equal.sym(Array<U32>, a1, a0, e)))),
            hz))

# RL66.HMWT's body
def HMW(+B: List<&2, U32>)
    -> Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool}, _ =>
         {Bool.and(Bool.not(L2.mgz(B)), mg) == False{} : Bool}>>:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  HMW.k(Arr.AR.toArr(XF5.t1(B, K)), Arr.AR.toArr(L2.T0(B, K)), EQA(B), B, HM0(B, K, XF5.K0LE(Tar.fsize(B))))
