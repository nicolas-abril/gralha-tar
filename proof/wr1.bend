# bridge-wire 1, layer 1: law tar_entries wired, with only the open
# parameters left typed:
#   cgz : CE24.CGZ()  -- tar c -z's output is a gzip member of plain(ms, 1024)
#                        (bridge-gzo's CE_GZ, in progress)
#   pxz : XG35.PXZA(xt) -- tar t over gzip: the streamed long head of every
#                        member (awaits the user's libs-law decision)
# Everything else is a lemma: LS_PLAIN (ls28), XGW (xg36 from pxz),
# LS_GZ (ls28 LS_GZW), TAR_ENTRIES (ce24).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../small.bend as SM
import ./cl27.bend as CL27
import ./ce24.bend as CE24
import ./ls28.bend as L28
import ./xg35.bend as XG35
import ./xg36.bend as XG36
import ../../bend2-libs/u64/u64.bend as U64

# tar t of a gzip'd archive: LS_GZ from the gz walk (xg36) and LS_PLAIN
def LGZW(+xt: U32, pxz: XG35.PXZA(xt)) -> CE24.LGZ(xt):
  L28.LS_GZW(xt, XG36.XGW(xt, pxz, L28.LS_PLAIN(xt)))

# tar_entries as CL27's parameter type (for tar_real / tar_cli)
def PENW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt)) -> CL27.PEN(xt):
  w => roots => gz => level => threads => ok => alive => sm =>
    CE24.TAR_ENTRIES(xt, w, roots, gz, level, threads, ok, alive, sm, cgz, L28.LS_PLAIN(xt), LGZW(xt, pxz))

# Laws.tar_entries, exactly LAWS.bend's statement
def TENTW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt)) ->
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  w => roots => gz => level => threads => ok => alive => sm =>
    CE24.TAR_ENTRIES(xt, w, roots, gz, level, threads, ok, alive, sm, cgz, L28.LS_PLAIN(xt), LGZW(xt, pxz))
