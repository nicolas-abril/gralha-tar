# bridge-xgx 3, layer 52: xg19 GHYPS (tar x's member steps over the gzip'd
# standard input) from the per-member streamed heads (px) and the regular
# member's step (kp). (A verbatim copy of GHYPS does not convert to it: the
# U64.up(32n, 1n) literals overflow the stack; so xg19 is imported.)
#   PXA(xt) = @+ms @+b @+hms -> XG51.PXL(ms, 1024, b, b, plain(ms, 1024), [], xt)
#   KPA() = @+v @+ms -> XG51.KPZ(ms, v)   (one K48Z(v) per member)
#   GHYPS_MK(xt, px: PXA(xt), kp: KPA()) : XG19.GHYPS(xt)
#     cs = RL95.csx(ms, U); H = XG51.HYPXZ (F0 = fr(clear(w, roots)): rl94
#     HU0 / HG0, rl93 AXM); the fuel XG50.FUELX (hx from XG50.HX).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./rl93.bend as RL93
import ./rl94.bend as RL94
import ./rl95.bend as RL95
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./xg15.bend as XG15
import ./xg19.bend as XG19
import ./xg50.bend as XG50
import ./xg51.bend as XG51
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the streamed heads of every msok ms over a gzip'd b (the input is b)
def PXA(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  XG51.PXL(ms, 1024n, b, b, CE2.plain(ms, 1024n), [], xt)

# Exported: the regular member's step, one copy per member, at every v
def KPA() -> Type:
  @+v: Bool -> @+ms: List<&2, CE1.Mm> -> XG51.KPZ(ms, v)

def GHYPS_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +hms: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +B: List<&2, U32>, +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>,
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +A: Nat, +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64},
    px: XG51.PXL(ms, 1024n, B, B, CE2.plain(ms, 1024n), [], xt), kp: XG51.KPZ(ms, v))
    -> Sigma<&1, &1, List<&2, Nat>, cs =>
       Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, A, RL79.fr(M.clear(w, roots)), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt), H =>
         {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>:
  +eU4 = Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, XG51.UPC(32n, 1n), eU)
  (RL95.csx(ms, U),
   (XG51.HYPXZ(ms, 1024n, U, eU4, eU, A, RL79.fr(M.clear(w, roots)), v, B, B, CE2.plain(ms, 1024n), [], xt,
      gzv, XG50.HZB(B, T2, hT2), XG50.HI(CE2.plain(ms, 1024n), T, hT), eA, RL94.HU0(w, roots, ok), RL94.HG0(w, roots, ok), kp, px,
      hms, RL93.AXM(w, roots, ok, ms, er)),
    XG50.FUELX(ms, B, hms, T, hT, T2, hT2, U, eU, XG50.HX(w, roots, sm, ms, er, U, eU), A, eA, o, ho)))

# Exported: xg19 GHYPS from the streamed heads and the regular member's step
def GHYPS_MK(+xt: U32, px: PXA(xt), kp: KPA()) -> XG19.GHYPS(xt):
  w => roots => v => ok => sm => ms => hms => er => T => hT => e => hz => B => gzv => T2 => hT2 => U => eU => A => eA => o => ho =>
    GHYPS_MK.k(xt, w, roots, v, ok, sm, ms, hms, er, T, hT, B, gzv, T2, hT2, U, eU, A, eA, o, ho, px(ms, B, hms), kp(v, ms))
