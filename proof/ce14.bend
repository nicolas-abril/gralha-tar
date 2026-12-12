# tar_entries, create half: the end (OFIN) and the plain batch step by its
# done flag (OPD). At SCPlain{src, done, sc, bx} with its answer AArr{a}:
# done False is ce11's OPLAIN; done True is cr_finish(bx): an error flag
# dies (FINO Unit), else the run ends at SEnd and FINO holds: O's isdone
# gives src = CsDone, so the output reversed is plain(ms, z) (z = 1024 +
# e by zk), and the members list as the model's entries: J's SPT at a done
# scan (no roots, frames or model frames: DXJ) makes J's xs the whole walk
# F with tot == rtot, rfit; ce13's UNIQ then gives O's xs == F, and
# rdall(ms) == reverse(xs) == entries(w, roots0); TIE's msok(ms) and
# |tarb(ms)| <= tot give FE's msok and |plain(ms, z)| < 2^64 (FEND, ce22).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce9.bend as CE9
import ./ce11.bend as CE11
import ./ce13.bend as CE13
import ./ce21.bend as CE21
import ./ce22.bend as CE22
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8

# sc_done's shape (as core writes it; cr11's sdc)
def sdc(c: Bool, fr: List<&2, Tar.Fr>, rs: List<&2, String>) -> Bool:
  c && Tar.fr_nil(fr) && Tar.s_nil(rs)

# J at a done scan: its entries are the whole walk's
def EJ(+w: Fs.World, +roots0: List<&2, String>, +tot: U64.U64) -> Type:
  Sigma<&1, &1, List<&2, Fs.Xe>, xs =>
  Sigma<&1, &1, {CE9.F(w, roots0) == xs : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {tot == C7.rtot(xs) : U64.U64}, _ =>
  {C7.rfit(xs) == True{} : Bool}>>>

def DXJ3(mfs: List<&2, C4.Mf>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    cw: C7.CW(w, roots0, B40, [], mfs, M.Va{xs, hl}), +B: Nat, cm: C7.CM(w, U, B64, Tar.Sc{[], [], open, links, users, groups, warned, odev, oino, tot}, fds, mfs, xs, hl, B)) -> EJ(w, roots0, tot):
  match mfs:
    case Nil{}:
      match cw:
        case (+ev, hf):
          match cm:
            case (hB, c1):
              match c1:
                case (fr, c2):
                  match c2:
                    case (op, c3):
                      match c3:
                        case (el, c4):
                          match c4:
                            case (hk, c5):
                              match c5:
                                case (nu, c6):
                                  match c6:
                                    case (ng, c7):
                                      match c7:
                                        case (+et, c8):
                                          match c8:
                                            case (+hr, eo):
                                              +V0 = M.vroots(roots0, True{}, w, M.Va{[], []})
                                              (xs, (Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), V0, M.Va{xs, hl}, Equal.sym(M.Va, M.Va{xs, hl}, V0, ev)), (et, hr)))
    case Con{m, mt}:
      match cm:
        case (hB, c1):
          match c1:
            case (fr, c2):
              Empty.absurd(EJ(w, roots0, tot), fr)

def DXJ2(c: Bool, frames: List<&2, Tar.Fr>, roots: List<&2, String>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +hd: {sdc(c, frames, roots) == True{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> EJ(w, roots0, tot):
  match c:
    case False{}:
      Arr.C1.Bool.clash.ft(EJ(w, roots0, tot), hd)
    case True{}:
      match frames:
        case Con{f, ft}:
          Arr.C1.Bool.clash.ft(EJ(w, roots0, tot), hd)
        case Nil{}:
          match roots:
            case Con{b, rt}:
              Arr.C1.Bool.clash.ft(EJ(w, roots0, tot), hd)
            case Nil{}:
              match h:
                case (+mfs, h1):
                  match h1:
                    case (+xs, h2):
                      match h2:
                        case (+hl, h3):
                          match h3:
                            case (ci, chk):
                              match ci:
                                case (cw, ci2):
                                  match ci2:
                                    case (+B, ci3):
                                      match ci3:
                                        case (cm, bh):
                                          DXJ3(mfs, w, roots0, U, B40, B64, open, links, users, groups, warned, odev, oino, tot, fds, xs, hl, cw, B, cm)

def DXJ(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +hd: {Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == True{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> EJ(w, roots0, tot):
  DXJ2(U32.is_eq(open, Tar.no_fd()), frames, roots, w, roots0, U, B40, B64, open, links, users, groups, warned, odev, oino, tot, bx, fds, hd, h)

def RVG(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RVG(t, Con{h, acc})

# O's entries at the end: O's TIE and J's EJ give rdall(ms) == entries
def TEND(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +tot: U64.U64, +preO: List<&2, Fs.Xe>,
    +eO: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, preO, xs) : List<&2, Fs.Xe>}, +er: {CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>},
    +et: {tot == C7.rtot(xs) : U64.U64}, +fO: {C7.rfit(xs) == True{} : Bool}, ej: EJ(w, roots0, tot))
    -> {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}:
  match ej:
    case (+xJ, j1):
      match j1:
        case (+eF, j2):
          match j2:
            case (+tJ, +fJ):
              -L = List<&2, Fs.Xe>
              +F = CE9.F(w, roots0)
              +eq = CE13.UNIQ(F, preO, xs, [], xJ, eO, eF, Equal.trans(U64.U64, C7.rtot(xs), tot, C7.rtot(xJ), Equal.sym(U64.U64, tot, C7.rtot(xs), et), tJ), fO, fJ)
              +exF = Equal.trans(L, xs, xJ, F, eq, Equal.sym(L, F, xJ, eF))
              Equal.trans(L, CE2.rdall(ms), List.reverse(&2, Fs.Xe, xs), List.reverse(&2, Fs.Xe, F), er, Equal.cong(L, L, z => List.reverse(&2, Fs.Xe, z), xs, F, exF))

# the end's output: FINO's SEnd claim
def FE(+w: Fs.World, +roots0: List<&2, String>, +out: List<&2, U32>) -> Type:
  Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, Nat, z =>
  Sigma<&1, &1, {List.reverse(&2, U32, out) == CE2.plain(ms, z) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
  Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, _ =>
  Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>>>>>>>>

# FE from O's TIE, J's EJ, the output and the zeros' form (ce22 ENDB: the length)
def FEND(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +tot: U64.U64, +out: List<&2, U32>, +z: Nat,
    tie: CE9.TIE(w, roots0, ms, xs, tot), ej: EJ(w, roots0, tot), +hr: {List.reverse(&2, U32, out) == CE2.plain(ms, z) : List<&2, U32>}, zks: CE9.ZE(z))
    -> FE(w, roots0, out):
  match tie:
    case (+preO, t1):
      match t1:
        case (+eO, t2):
          match t2:
            case (+er, t3):
              match t3:
                case (+et, t4):
                  match t4:
                    case (+fO, t5):
                      match t5:
                        case (+hm, +hl):
                          match zks:
                            case (+e, z1):
                              match z1:
                                case (+hz, z2):
                                  match z2:
                                    case (+zw, +hw):
                                      (ms, (z, (hr, (TEND(w, roots0, ms, xs, tot, preO, eO, er, et, fO, ej), (hm,
                                        (U64.add(Tar.arch_cap(), CE13.ONE()), (CE22.ENDB(ms, z, xs, tot, zw, hw, hl, et, fO, Tar.arch_cap(), {==}), (e, hz))))))))

def OFS(src: Tar.Cs, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, -a: Tar.Ans, +fds: List<&2, M.Fd>, +out: List<&2, U32>,
    o: CE9.OS(w, roots0, C, D, L, Tar.SCPlain{src, True{}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx}, a, out, fds),
    ej: EJ(w, roots0, tot)) -> FE(w, roots0, out):
  match src:
    case Tar.CsDone{}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  FEND(w, roots0, ms, xs, tot, out, z, tie, ej, Equal.trans(List<&2, U32>, List.reverse(&2, U32, out), Lk.rev_onto(out, []), CE2.plain(ms, z), RVG(out, []), ho), zks)
    case Tar.CsNext{}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  Arr.C1.Bool.clash.ft(FE(w, roots0, out), hf)
    case Tar.CsHead{+h, +len, +fd, +size, +path}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  Arr.C1.Bool.clash.ft(FE(w, roots0, out), hf)
    case Tar.CsData{+fd, +size, +at, +path}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  Arr.C1.Bool.clash.ft(FE(w, roots0, out), hf)
    case Tar.CsPad{+left}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  Arr.C1.Bool.clash.ft(FE(w, roots0, out), hf)
    case Tar.CsZero{+left}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+d, o3):
                  match o3:
                    case (+z, o4):
                      match o4:
                        case (tie, o5):
                          match o5:
                            case (bk, o6):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  Arr.C1.Bool.clash.ft(FE(w, roots0, out), hf)

# the end: cr_finish
def OFIN(bx: Tar.Bx, src: Tar.Cs, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    -a: Tar.Ans, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    o: CE9.OS(w, roots0, C, D, L, Tar.SCPlain{src, True{}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx}, a, out, fds),
    +hd: {Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == True{} : Bool},
    h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds))
    -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cr_finish(bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, bad, +cfg}:
      match bad:
        case True{}:
          Unit{}
        case False{}:
          OFS(src, w, roots0, C, D, L, roots, frames, open, links, users, groups, warned, odev, oino, tot, Tar.Bx{dict, crc, total, base, False{}, cfg}, a, fds, out, o,
            DXJ(w, roots0, U, B40, B64, roots, frames, open, links, users, groups, warned, odev, oino, tot, Tar.Bx{dict, crc, total, base, False{}, cfg}, fds, hd, h))
