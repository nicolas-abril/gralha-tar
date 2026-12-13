# bridge-wire 2 (wr4p: the applied-lambda form of wr4, PROOF.bend's planned style): the three law wirings (wr1 TENTW / wr2 TREALW / wr3 TCLIW)
# with cgz closed to bridge-gzo 34's CG9C1.CE_GZ() : CE24.CGZ() (one call
# per use: a Pi-typed value is linear, a closed def call is not); the open
# pieces stay typed parameters:
#   pxz  : XG35.PXZA()  -- tar t over gzip: streamed long heads (user decision)
#   pxa  : XG52.PXA()   -- tar x of gzip'd stdin: the same case
#   pxf  : XF49.PXAF()  -- tar x of a gzip'd archive FILE: the same case
#   ptqa : CL27.PTQA()  -- tar c's stdout run's target facts (the user's hL decision)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../small.bend as SM
import ../fsm.bend as Fm
import ./cl27.bend as CL27
import ./xf49.bend as XF49
import ./xg35.bend as XG35
import ./xg52.bend as XG52
import ./cg9c1.bend as CG9C1
import ./wr1.bend as WR1
import ./wr2.bend as WR2
import ./wr3.bend as WR3
import ../../bend2-libs/u64/u64.bend as U64

# Laws.tar_entries, exactly LAWS.bend's statement, cgz closed
def TENTC(pxz: XG35.PXZA()) ->
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  w => roots => gz => level => threads => ok => alive => sm =>
    WR1.TENTW(CG9C1.CE_GZ(), pxz)(w, roots, gz, level, threads, ok, alive, sm)

# Laws.tar_real, exactly LAWS.bend's statement, cgz closed (twice)
def TREALC(pxz: XG35.PXZA(), pxz2: XG35.PXZA(), pxa: XG52.PXA()) ->
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  w => roots => gz => level => threads => ok => alive => sm =>
    WR2.TREALW(CG9C1.CE_GZ(), CG9C1.CE_GZ(), pxz, pxz2, pxa)(w, roots, gz, level, threads, ok, alive, sm)

# Laws.tar_cli, exactly LAWS.bend's statement, cgz closed (three times)
def TCLIC(pxz: XG35.PXZA(), pxz2: XG35.PXZA(), pxz3: XG35.PXZA(), pxa: XG52.PXA(), pxf: XF49.PXAF(), ptqa: CL27.PTQA()) ->
  @+z: Bool -> @+cv: Bool -> @+k: Nat -> @+xv: Bool -> @+w: Fs.World -> @+roots: List<&2, String> -> @+threads: U32 -> @+f: String ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+fo: {Wo.arch_ok(w, roots, f) == True{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool} ->
  @+alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool} ->
  {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  z => cv => k => xv => w => roots => threads => f => ok => fo => sm => hL => alive =>
    WR3.TCLID(CG9C1.CE_GZ(), CG9C1.CE_GZ(), CG9C1.CE_GZ(), pxz, pxz2, pxz3, pxa, pxf, ptqa, z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive)
