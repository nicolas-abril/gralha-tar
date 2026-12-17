# bridge-xgz 11, layer 35: xg24 LGHYPS from the per-member streamed heads
# (xg26 PXZ, one typed value PXZA: bridge-pax's open case) -- light imports
# (no xg24: LGHYPZ is LGHYPS's text, equal by unfolding).
#   LGHYPSP(xt, px: PXZA(xt)) : LGHYPZ(xt) at cs = ls24b csl(ms, bmx ms), Bp = bmx ms:
#     xg33 HYPZ (ls24b ALLB) and xg34 FUELZ.
import Base
import ../core.bend as Tar
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./ls24b.bend as L24B
import ./xg21.bend as XG21
import ./xg33.bend as XG33
import ./xg34.bend as XG34
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# Exported: the streamed heads of every msok ms over a gzip'd b
def PXZA(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  XG33.PXZL(ms, 1024n, b, CE2.plain(ms, 1024n), [], xt)

# xg24 LGHYPS's text
def LGHYPZ(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @+gzv: Gz.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  @+A: Nat -> @+eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat} ->
  @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
  Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, Nat, Bp =>
  Sigma<&1, &1, XG21.LGHYP(ms, cs, 1024n, A, Bp, b, CE2.plain(ms, 1024n), [], xt, [], []), H =>
    {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>>

# |B| < 2^64 from |B| < 1 + T (xg24 HZB / LLN / HI)
def HZB(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

def LLN(xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, tl}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, tl), Pk.lenn(tl), LLN(tl))

def HI(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, U32, B), U64.up(64n, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, B), Pk.lenn(B), LLN(B)) : {Nat.is_lt(_, U64.up(64n, 1n)) == True{} : Bool}
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

# Exported: xg24 LGHYPS (as LGHYPZ) from the streamed heads
def LGHYPSP(+xt: U32, px: PXZA(xt)) -> LGHYPZ(xt):
  ms => b => gzv => hms => Tp => hTp => Tb => hTb => A => eA => o => ho =>
    (L24B.csl(ms, L24B.bmx(ms)), (L24B.bmx(ms),
      (XG33.HYPZ(ms, 1024n, L24B.bmx(ms), b, CE2.plain(ms, 1024n), [], xt, [], [], hms, L24B.ALLB(ms, L24B.bmx(ms), Nt.le.refl(L24B.bmx(ms))),
         HI(CE2.plain(ms, 1024n), Tp, hTp), HZB(b, Tb, hTb), gzv, A, eA, px(ms, b, hms)),
       XG34.FUELZ(ms, b, hms, Tp, hTp, Tb, hTb, A, eA, o, ho))))
