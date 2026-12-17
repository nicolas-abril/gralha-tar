# bridge-wire 1, layer 2: law tar_real wired, with only the open parameters
# left typed:
#   cgz : CE24.CGZ()  -- bridge-gzo's CE_GZ (in progress)
#   pxz : XG35.PXZA(xt) -- tar t over gzip: streamed long heads (user decision)
#   pxa : XG52.PXA(xt)  -- tar x of gzip'd stdin: streamed long heads (same case)
# PXS = rl65 PXS_MK(ls22 XBFV, rl157 XRV, ls28 LS_PLAIN, xg20 XGV_MK(cgz,
# LS_GZ, xg53 GHYPS_PX(pxa))); PEN = wr1 PENW; tar_real = rl67 TREAL.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../small.bend as SM
import ./cl27.bend as CL27
import ./ce24.bend as CE24
import ./ls22.bend as LS22
import ./ls28.bend as L28
import ./rl65.bend as RL65
import ./rl67.bend as RL67
import ./rl157.bend as RL157
import ./xg20.bend as XG20
import ./xg35.bend as XG35
import ./xg52.bend as XG52
import ./xg53.bend as XG53
import ./wr1.bend as WR1
import ../../bend2-libs/u64/u64.bend as U64

# tar x of tar c's output on stdin, gzip'd: rl65's XGV
def XGVW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt), pxa: XG52.PXA(xt)) -> RL65.XGV(xt):
  XG20.XGV_MK(xt, cgz, WR1.LGZW(xt, pxz), XG53.GHYPS_PX(xt, pxa))

# tar x -[z][v]f - of tar c's output (CL27's parameter type)
def PXSW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt), pxa: XG52.PXA(xt)) -> CL27.PXS(xt):
  RL65.PXS_MK(xt, w => roots => LS22.XBFV(w, roots), RL157.XRV(xt), L28.LS_PLAIN(xt), XGVW(xt, cgz, pxz, pxa))

# Laws.tar_real, exactly LAWS.bend's statement
# (a Pi-typed parameter is linear: cgz and pxz are taken once per use, the
#  same lemma passed twice once they close)
def TREALW(+xt: U32, cgz: CE24.CGZ(), cgz2: CE24.CGZ(), pxz: XG35.PXZA(xt), pxz2: XG35.PXZA(xt), pxa: XG52.PXA(xt)) ->
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  w => roots => gz => level => threads => ok => alive => sm =>
    RL67.TREAL(xt, w, roots, gz, level, threads, ok, alive, sm, PXSW(xt, cgz, pxz, pxa), WR1.PENW(xt, cgz2, pxz2))
