# tar_entries, create half, KEB part 0 (bridge-emit 6): the TYPES of KEB / KELB,
# the emission steps of tar cz's lockstep (agreed with bridge-gzo 6). At a
# scan point SScan{k, sc, fuel, ob, bx} of the gzip run (bx its Bx) whose
# plain image is at CG3.nb(bx), with J's JK and O's OSCN (KEB: and O's KXS)
# at the image, KEB (k in KUser / KGroup) and KELB (the pm_link sites KStat,
# KFstat, KReadD, KLink) give both the image's O after the step and the
# lockstep relation with the packed sink (CG3S.RB). Unit at other (k, a).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ./cr8.bend as C8
import ./ce9.bend as CE9
import ./cg3.bend as CG3
import ./cg3s.bend as CG3S

# the image's O after the move gn, and the gzip move g in lockstep with it
def PO(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, -g: Tar.Go, -gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Pair(CE9.OM(w, roots0, C, D, L, Tar.m_turn(gn, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})), CG3S.RB(D, L, g, gn))

def KERB(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  match k:
    case Tar.KUser{+pm}:
      match a:
        case Tar.AStr{+err, +s}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case Tar.KGroup{+pm, +un}:
      match a:
        case Tar.AStr{+err, +s}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KGroup{pm, un}, Tar.AStr{err, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KGroup{pm, un}, Tar.AStr{err, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case _:
      Unit

def KELRB(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  match k:
    case Tar.KStat{+d, +name, +path}:
      match a:
        case Tar.AStat{+k2, +v, ws}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, bx), Tar.sk_step(Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case Tar.KFstat{+fd, +path}:
      match a:
        case Tar.AStat{+k2, +v, ws}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, bx), Tar.sk_step(Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case Tar.KReadD{+st, +fd, +path}:
      match a:
        case Tar.ANames{+e, ns}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KReadD{st, fd, path}, Tar.ANames{e, ns}, sc, fuel, ob, bx), Tar.sk_step(Tar.KReadD{st, fd, path}, Tar.ANames{e, ns}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case Tar.KLink{+st, +path}:
      match a:
        case Tar.AStr{+e, +s}:
          PO(w, roots0, C, D, L, Tar.sk_step(Tar.KLink{st, path}, Tar.AStr{e, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KLink{st, path}, Tar.AStr{e, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log)
        case _:
          Unit
    case _:
      Unit

# KEB's type (k in KUser / KGroup; O's KXS of k as in CE9.OS SScan)
def KEBT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +U: Nat, +B40: Nat, +B64: Nat) -> Type:
  @k: Tar.Sk -> @a: Tar.Ans -> @+sc: Tar.Sc -> @+fuel: Nat -> @ob: Words.Sink -> @+bx: Tar.Bx ->
  @fds: List<&2, M.Fd> -> @inp: List<&2, U32> -> @out: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @mu: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @hak: {C8.sk_ok(k, a) == True{} : Bool} -> @j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds) ->
  @o: CE9.OSCN(w, roots0, C, D, L, sc, ob, CG3.nb(bx), out) -> @kx: CE9.KXS(w, roots0, fds, Tar.sc_tot(sc), k) ->
  KERB(w, roots0, C, D, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log)

# KELB's type (the pm_link sites; as CE15.KEL)
def KELBT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +U: Nat, +B40: Nat, +B64: Nat) -> Type:
  @k: Tar.Sk -> @a: Tar.Ans -> @+sc: Tar.Sc -> @+fuel: Nat -> @ob: Words.Sink -> @+bx: Tar.Bx ->
  @fds: List<&2, M.Fd> -> @inp: List<&2, U32> -> @out: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @mu: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @hak: {C8.sk_ok(k, a) == True{} : Bool} -> @j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds) ->
  @o: CE9.OSCN(w, roots0, C, D, L, sc, ob, CG3.nb(bx), out) ->
  KELRB(w, roots0, C, D, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log)
