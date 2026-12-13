# tar_entries, create half, gzip (bridge-gzo), step 5b: the lockstep at a
# batch's first fill. LRG: cg3s RB between a gzip move g and its image
# move gn (the batch's sink packed), with O at the image's move, is cg5 LX
# at g's turn (every batch start uses cg5 RBRES with this). GSTART: the
# first batch (after the gzip header, SCrHead's step): cr_resume(CsNext,
# batch_new, sc_new, Bz) with O at its image at vo = [] (ce17 OSTART's
# ce11 OPL at the plain settings C0 = m_cfg(False, ..), limit L0), the
# real output anything; RB from ce7 BSTART's R of the fill.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cg3.bend as CG3
import ./cg3s.bend as CG3S
import ./ce7.bend as CE7
import ./cg5.bend as CG5
import ./ce9.bend as CE9
import ./ce11.bend as CE11
import ./ce15.bend as CE15
import ./ce17.bend as CE17

def LRG(+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, -g: Tar.Go, -gn: Tar.Go, rg: CG3S.RB(U32.to_nat(Tar.cfg_depth(C)), L, g, gn), om: CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(gn, Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})))
    -> CG5.LX(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L):
  match rg:
    case (y, (+ey, (s, rs))):
      CG5.TRG(Tar.Go, y, g, Equal.sym(Tar.Go, g, y, ey), x => CG5.LX(Tar.m_turn(x, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L), CG5.LR(ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, s, y, gn, rs, om))

def GSTART(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(Tar.m_cfg(False{}, level, threads, True{}))), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(Tar.m_cfg(False{}, level, threads, True{}))), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}))), Lk.Bd(U32.to_nat(Tar.cfg_depth(Tar.m_cfg(False{}, level, threads, True{}))))) == True{} : Bool}, +hcap: {Tar.cfg_cap(Tar.m_cfg(False{}, level, threads, True{})) == U32.shln(1, U32.to_nat(Tar.cfg_depth(Tar.m_cfg(False{}, level, threads, True{})))) : U32},
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> CG5.LX(Tar.m_turn(Tar.cr_resume(Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(Tar.m_cfg(True{}, level, threads, True{})), Tar.cfg_cap(Tar.m_cfg(True{}, level, threads, True{}))), Tar.sc_new(roots0, U64.zero(), U64.zero()), Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), M.Ps{w, fds}, inp, out, [], th, tr, mu, log, w, roots0, Tar.m_cfg(False{}, level, threads, True{}), Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})})):
  +F = CE9.F(w, roots0)
  LRG(M.Ps{w, fds}, inp, out, [], th, tr, mu, log, w, roots0, Tar.m_cfg(False{}, level, threads, True{}), Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}), Tar.cr_resume(Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(Tar.m_cfg(True{}, level, threads, True{})), Tar.cfg_cap(Tar.m_cfg(True{}, level, threads, True{}))), Tar.sc_new(roots0, U64.zero(), U64.zero()), Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}), Tar.cr_resume(Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(Tar.m_cfg(True{}, level, threads, True{})), Tar.cfg_cap(Tar.m_cfg(True{}, level, threads, True{}))), Tar.sc_new(roots0, U64.zero(), U64.zero()), CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})})), CG5.RBRES(U32.to_nat(Tar.cfg_depth(Tar.m_cfg(False{}, level, threads, True{}))), Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}), Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(Tar.m_cfg(True{}, level, threads, True{})), Tar.cfg_cap(Tar.m_cfg(True{}, level, threads, True{}))), Tar.sc_new(roots0, U64.zero(), U64.zero()), Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}, [], [],
      CE7.BSTART([], Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}), Tar.cfg_depth(Tar.m_cfg(True{}, level, threads, True{})), Tar.cfg_cap(Tar.m_cfg(True{}, level, threads, True{})), hcap, hd, h2, hBL, [], 16384n, Tar.CsNext{}, Unit{}, {==}), {==}, {==}, {==}),
    CE11.OPL(Tar.CsNext{}, w, roots0, Tar.m_cfg(False{}, level, threads, True{}), Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}), hd, h2, hBL, {==}, {==}, hcap, Tar.sc_new(roots0, U64.zero(), U64.zero()), CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}),
      fds, inp, [], th, tr, mu, log, [], [], [], 0n,
      (F, (Equal.sym(List<&2, Fs.Xe>, List.append(&2, Fs.Xe, F, []), F, CE17.APN(F)), ({==}, ({==}, ({==}, ({==}, {==})))))), {==}, {==}, {==}, {==}, Unit{}, Unit{}, {==},
      CE15.SKA_P(w, roots0, Tar.m_cfg(False{}, level, threads, True{}), Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, level, threads, True{})}), hd, h2, hBL, {==}, {==})(Tar.sc_new(roots0, U64.zero(), U64.zero()), CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}), fds, inp, [], th, tr, mu, log)))
