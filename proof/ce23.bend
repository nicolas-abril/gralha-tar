# tar_entries, create half, plain mode: CE_PLAIN = ce20 CE_PLAINF with ce17
# OFIN (O at tar c's end) as its end fact.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce17.bend as CE17
import ./ce18.bend as CE18
import ./ce20.bend as CE20

def CE_PLAIN(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}, +alive: {Tar.create_died(w, roots0, False{}, level, threads) == False{} : Bool},
    +sm: {Sm.small_b(w, roots0, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool})
    -> CE18.CEN(w, roots0, Tar.run_create(w, roots0, False{}, level, threads)):
  CE20.CE_PLAINF(w, roots0, level, threads, ok, alive, sm,
    hd => h2 => hBL => hcap => U => B40 => B64 => eU => eB => e40 => hsm => hnl => hnlen => hsz => hno => hcd => hk => N => eN => hr => hids =>
      CE17.OFIN(w, roots0, level, threads, hd, h2, hBL, hcap, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hk, N, eN, hr, hids))
