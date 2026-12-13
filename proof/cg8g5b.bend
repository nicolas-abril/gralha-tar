# tar_entries, create half, gzip (bridge-gzo 20), step 8g5b: the KaTrailer
# half of PNL_MK that does not depend on cg8g0's GF (under revision): at
# PNL{[], KaTrailer, sc, bx}, with the Bx's crc / total named (GF gives
# crcs / tots of all the batches), one run step appends the trailer of
# those: cg8f TI at lapp(S, trb(C, Tt)) (cg8f PTR, its crc / total moved).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cg1.bend as CG1
import ./cg8f.bend as CG8F

def PTX(+sc: Tar.Sc, +bx: Tar.Bx, -a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    -T: Tar.Mt, +S: List<&2, U32>, -F: CG8F.FT(), +C: U32, +Tt: U32,
    +e: {T == Tar.Mt{Tar.SCParts{[], Tar.KaTrailer{}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool},
    +hc: {Tar.bx_crc(bx) == C : U32}, +ht: {Tar.bx_total(bx) == Tt : U32},
    f: F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log))
    -> CG8F.TI(Tar.m_run(0n, T), Lk.lapp(S, CG1.trb(C, Tt)), F):
  %hc : CG8F.TI(Tar.m_run(0n, T), Lk.lapp(S, CG1.trb(_, Tt)), F)
  %ht : CG8F.TI(Tar.m_run(0n, T), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), _)), F)
  CG8F.PTR(sc, bx, a, ps, inp, out, th, tr, ms, log, T, S, F, e, hS, hso, f)
