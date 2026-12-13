# tar_entries, create half, gzip (bridge-gzo 18), step 9a: cg9 CE_GZP with
# the first batch's GB closed (cg8g GB0_MK, bridge-gzo 17). Left: the
# run's copies of cg8h Z8 (cg8g's TBET / TLET / PNLT, the gz flag's GZST)
# and the end's facts (cg9 ENDCT).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ./ce24.bend as CE24
import ./cg8h1.bend as CG8H1
import ./cg8g.bend as CG8G
import ./cg9.bend as CG9

def CE_GZQ(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool},
    +alive: {Tar.create_died(w, roots0, True{}, level, threads) == False{} : Bool},
    +sm: {Sm.small_b(w, roots0, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    gl: CG8H1.GCL(Con{Tar.depth(), Nil{}}), ec: CG9.ENDCT())
    -> CE24.CEZ(w, roots0, Tar.run_create(w, roots0, True{}, level, threads)):
  CG9.CE_GZP(w, roots0, level, threads, ok, alive, sm, CG8G.GB0_MK(), gl, ec)
