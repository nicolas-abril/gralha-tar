# tar_entries, create half, gzip (bridge-gzo 30), step 8k0: the goal of the
# emission chain's twins (keb2..keb12 with LXFP). GX(.., g, gn, ..): given the
# image move gn's frame, the gzip move g has cg8g0's LXFP (the keb chains'
# `out` is the IMAGE output, vo of LXFP; gout is the gzip run's). A Pi goal,
# so the twins' goal rewrites carry fg along. POG: a keb leaf's KEB0.PO (the
# image's O and cg3s RB) with zsrc False at the gzip move is GX (cg8c ZR on
# the RB, moved along its equation, then cg8i5 ADDZ): every never-TL leaf.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cg3f.bend as CG3F
import ./cg5.bend as CG5
import ./cg8c.bend as CG8C
import ./cg8g0.bend as G0
import ./cg8i5.bend as G8I5
import ./keb0.bend as KEB0

def GX(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, -g: Tar.Go, -gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  @fg: CG3F.FG(gn, D, T0, w0, L, B, U) ->
  G0.LXFP(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log}), M.Ps{w, fds}, inp, gout, out, th, tr, mu, log, w, roots0, C, L, T0, w0, B, U)

def POG(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, g: Tar.Go, gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    po: KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, gn, fds, inp, out, th, tr, mu, log),
    +hz: {G0.zsrc(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log})) == False{} : Bool})
    -> GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, gn, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U):
  match po:
    case (om, rb):
      match rb:
        case (y, (+ey, (s, rs))):
          fg =>
            lx = CG8C.ZR(M.Ps{w, fds}, inp, gout, out, th, tr, mu, log, w, roots0, C, L, T0, w0, B, U, hd, h2, hBL, s, y, gn, rs, om, fg)
            lg = CG5.TRG(Tar.Go, y, g, Equal.sym(Tar.Go, g, y, ey), z => CG8C.LXF(Tar.m_turn(z, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log}), M.Ps{w, fds}, inp, gout, out, th, tr, mu, log, w, roots0, C, L, T0, w0, B, U), lx)
            G8I5.ADDZ(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log}), M.Ps{w, fds}, inp, gout, out, th, tr, mu, log, w, roots0, C, L, T0, w0, B, U, lg, hz)
