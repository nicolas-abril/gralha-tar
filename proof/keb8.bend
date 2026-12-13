# tar_entries, create half, KEB part 8 (bridge-emit 7): the generic leaves of
# KELB (the pm_link sites at tar cz's lockstep). LERR: sc_err at the gzip run's
# Bx and at its plain image CG3.nb(bx) -- the image's O (ce15 L.sc_err) and the
# lockstep relation (a QErrText request, cg3 RN; bx opened so that bx_bad and
# nb commute). The sink is the packed one (CE4.snk of Data acc, pp), so the
# move can be written twice.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce15.bend as CE15
import ./cg3.bend as CG3
import ./keb0.bend as KEB0

def LERR(+path: String, +what: String, +err: U32, +sc: Tar.Sc, +fuel: Nat, +acc: List<&2, U32>, +pp: U32, +bx: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), CG3.nb(bx), out))
    -> KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sc_err(path, what, err, sc, fuel, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), bx), Tar.sc_err(path, what, err, sc, fuel, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), CG3.nb(bx)), fds, inp, out, th, tr, mu, log):
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{+g, +v, +ou, +l, +dp, +cp, +pl, +ch}:
          (CE15.L.sc_err(path, what, err, sc, fuel, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, ou, l, dp, cp, pl, ch}}), w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, fds, inp, out, th, tr, mu, log, o),
            (Tar.sc_err(path, what, err, sc, fuel, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, ou, l, dp, cp, pl, ch}}), ({==}, (False{}, ({==}, ({==}, {==}))))))
