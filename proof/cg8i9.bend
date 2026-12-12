# SPT -> EJ at F (bridge-gzo 27): a scan point (cr8's SPT, or cr7's CI with
# any error flag) at a done scan gives REVISION 2's two EJ conjuncts at the
# whole walk F: sc_tot(sc) == rtot(F) and rfit(F). ce14's DXJ3 (no roots, no
# frames, no model frames) gives EJ; F == xJ moves it onto F.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./ce9.bend as CE9
import ./ce14.bend as CE14
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8

# REVISION 2's EJ pair at sc
def XJ(+w: Fs.World, +roots0: List<&2, String>, +sc: Tar.Sc) -> Type:
  Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ =>
  {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>

# EJ at tot -> the pair at F
def EJF(+w: Fs.World, +roots0: List<&2, String>, +tot: U64.U64, ej: CE14.EJ(w, roots0, tot))
    -> Sigma<&1, &1, {tot == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ => {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>:
  match ej:
    case (+xJ, j1):
      match j1:
        case (+eF, j2):
          match j2:
            case (+tJ, +fJ):
              -L = List<&2, Fs.Xe>
              +F = CE9.F(w, roots0)
              (Equal.trans(U64.U64, tot, C7.rtot(xJ), C7.rtot(F), tJ, Equal.cong(L, U64.U64, z => C7.rtot(z), xJ, F, Equal.sym(L, F, xJ, eF))),
               Equal.trans(Bool, C7.rfit(F), C7.rfit(xJ), True{}, Equal.cong(L, Bool, z => C7.rfit(z), F, xJ, eF), fJ))

def SJ2(c: Bool, frames: List<&2, Tar.Fr>, roots: List<&2, String>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hd: {CE14.sdc(c, frames, roots) == True{} : Bool}, ci: C7.CI(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bad, fds, mfs, xs, hl)) -> CE14.EJ(w, roots0, tot):
  match c:
    case False{}:
      Arr.C1.Bool.clash.ft(CE14.EJ(w, roots0, tot), hd)
    case True{}:
      match frames:
        case Con{f, ft}:
          Arr.C1.Bool.clash.ft(CE14.EJ(w, roots0, tot), hd)
        case Nil{}:
          match roots:
            case Con{b, rt}:
              Arr.C1.Bool.clash.ft(CE14.EJ(w, roots0, tot), hd)
            case Nil{}:
              match ci:
                case (cw, ci2):
                  match ci2:
                    case (+B, ci3):
                      match ci3:
                        case (cm, bh):
                          CE14.DXJ3(mfs, w, roots0, U, B40, B64, open, links, users, groups, warned, odev, oino, tot, fds, xs, hl, cw, B, cm)

# CI at a done scan, any error flag
def CIJ(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hd: {Tar.sc_done(sc) == True{} : Bool}, ci: C7.CI(w, roots0, U, B40, B64, sc, bad, fds, mfs, xs, hl))
    -> Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ => {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>:
  match sc:
    case Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      EJF(w, roots0, tot, SJ2(U32.is_eq(open, Tar.no_fd()), frames, roots, w, roots0, U, B40, B64, open, links, users, groups, warned, odev, oino, tot, bad, fds, mfs, xs, hl, hd, ci))

# SPT at a done scan
def SPJ(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +hd: {Tar.sc_done(sc) == True{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds))
    -> Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ => {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, bk):
                  CIJ(w, roots0, U, B40, B64, sc, Tar.bx_is_bad(bx), fds, mfs, xs, hl, hd, ci)
