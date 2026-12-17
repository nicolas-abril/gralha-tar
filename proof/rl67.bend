# bridge-ext, layer 67: law tar_real from CL27's PXS and PEN.
#   TREAL: rl1 TOP with ex := PXS at v = False (tar x of "-" not verbose IS
#   run_extract: extract_run's first state is PXS's), en := PEN (tar_entries,
#   bridge-entries ce24 TAR_ENTRIES), rt := fsm38 RT_ALL (rl1 RTW). The
#   law's binders and premises exactly (sm: xsmall_b; PEN takes small_b:
#   cl27 SML). PROOF.bend's wiring, once PXS/PEN are lemmas:
#     def Laws.tar_real(w, roots, gz, level, threads, ok, alive, sm):
#       RL67.TREAL(w, roots, gz, level, threads, ok, alive, sm, <PXS>, <PEN>)
#   with <PXS> = RL65.PXS_MK(<XBV>, <XRV>, <PLS>, <XGV>).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./fsm38.bend as F38
import ./rl1.bend as RL1
import ./cl27.bend as CL27
import ../../bend2-libs/u64/u64.bend as U64

def TREAL(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    pxs: CL27.PXS(xt), pen: CL27.PEN(xt))
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  RL1.TOP(xt, w, roots, gz, level, threads,
    pxs(w, roots, gz, level, threads, False{}, ok, alive, sm),
    pen(w, roots, gz, level, threads, ok, alive, CL27.SML(w, roots, sm)),
    RL1.RTW(w, roots, F38.RT_ALL(w, roots, ok)))
