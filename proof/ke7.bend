# tar_entries, create half, KEmit part 7 (bridge-emit 3): ce15's KE, the
# emission's step at KUser / KGroup. From EMT (the move is pm_emit(pm, un,
# gn, sc2, ..) with O's OSCN at sc2, un / gn the world's names of pm's
# owner ids, the member's KXP), the goal is rewritten to that pm_emit, the
# sink to O's snk(D, acc, pp); KXP's xs' is O's xs (XEQ: both suffixes of
# the model's list F with the same rtot = sc_tot, rfit: ce13 UNIQ); then
# ke6 KXF with ce15 SKA_P at the scan state pm_emit hands on (ke6 sck2).
# KE7(..) : CE15.KE(w, roots0, C, D0, L, U, B40, B64), D0 = to_nat(cfg_depth C).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce12.bend as CE12
import ./ce13.bend as CE13
import ./ce15.bend as CE15
import ./ce21.bend as CE21
import ./cr7.bend as C7
import ./ke0.bend as KE0
import ./ke6.bend as KE6

# KX at a suffix xs1 of F with O's tot and rfit is KX at O's xs
def XEQ(+w: Fs.World, +roots0: List<&2, String>, +fds: List<&2, M.Fd>, +xs1: List<&2, Fs.Xe>, +xs: List<&2, Fs.Xe>, +pm: Tar.Pm, +tot: U64.U64,
    kx: CE9.KX(w, roots0, fds, xs1, pm), +et1: {tot == C7.rtot(xs1) : U64.U64}, +ef1: {C7.rfit(xs1) == True{} : Bool},
    +pre: List<&2, Fs.Xe>, +eF: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>},
    +et: {tot == C7.rtot(xs) : U64.U64}, +ef: {C7.rfit(xs) == True{} : Bool}) -> CE9.KX(w, roots0, fds, xs, pm):
  match kx:
    case (+p, x1):
      match x1:
        case (+k, x2):
          match x2:
            case (+m, x3):
              match x3:
                case (+t, x4):
                  match x4:
                    case (+size, x5):
                      match x5:
                        case (+dev, x6):
                          match x6:
                            case (+ino, x7):
                              match x7:
                                case (+nlink, x8):
                                  match x8:
                                    case (+a, x9):
                                      match x9:
                                        case (+b, x10):
                                          match x10:
                                            case (+fd, x11):
                                              match x11:
                                                case (+epm, x12):
                                                  match x12:
                                                    case (dds, x13):
                                                      match x13:
                                                        case (kb, x14):
                                                          match x14:
                                                            case (+preX, +eX):
                                                              +x = M.xe(w, p, KE0.ksx(k, m), m)
                                                              +p1 = List.append(&2, Fs.Xe, preX, [x])
                                                              +e1 = Equal.trans(List<&2, Fs.Xe>, CE9.F(w, roots0), List.append(&2, Fs.Xe, preX, Con{x, xs1}), List.append(&2, Fs.Xe, p1, xs1), eX,
                                                                Equal.sym(List<&2, Fs.Xe>, List.append(&2, Fs.Xe, p1, xs1), List.append(&2, Fs.Xe, preX, Con{x, xs1}), CE12.APA(preX, [x], xs1)))
                                                              +eq = CE13.UNIQ(CE9.F(w, roots0), p1, xs1, pre, xs, e1, eF,
                                                                Equal.trans(U64.U64, C7.rtot(xs1), tot, C7.rtot(xs), Equal.sym(U64.U64, tot, C7.rtot(xs1), et1), et), ef1, ef)
                                                              %eq : CE9.KX(w, roots0, fds, _, pm)
                                                              (p, (k, (m, (t, (size, (dev, (ino, (nlink, (a, (b, (fd, (epm, (dds, (kb, (preX, eX)))))))))))))))

# the emission's move, O's facts and EMT's equations apart, the member's KXP left
def KEM2(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    -g: Tar.Go, -fuel: Nat, -ob: Words.Sink, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +pm: Tar.Pm, +un: String, +gn: String, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx2: Tar.Bx,
    +eg: {g == Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2) : Tar.Go},
    +eu: {un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}, +egn: {gn == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String},
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +acc: List<&2, U32>, +pp: U32,
    +pre: List<&2, Fs.Xe>, +eF: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>},
    +erd: {CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>}, +et: {tot == C7.rtot(xs) : U64.U64}, +ef: {C7.rfit(xs) == True{} : Bool},
    +ems: {CE21.msok(ms) == True{} : Bool}, +eln: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +ec: {Tar.bx_cfg(bx2) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx2) == L : U32},
    +eob: {ob == CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp) : Words.Sink}, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    kxp: CE9.KXP(w, roots0, fds, tot, pm)) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match kxp:
    case (+xs1, k1):
      match k1:
        case (kx, k2):
          match k2:
            case (+et1, +ef1):
              %Equal.sym(Tar.Go, g, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2), eg) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(_, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}))
              %Equal.sym(Words.Sink, ob, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), eob) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, _, bx2), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}))
              kx2 = XEQ(w, roots0, fds, xs1, xs, pm, tot, kx, et1, ef1, pre, eF, et, ef)
              KE6.KXF(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, hchk, hverb, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx2, fds, inp, out, th, tr, mu, log,
                fuel, ms, xs, acc, pp, N, eN, pm, un, gn, kx2, eu, egn, (pre, (eF, (erd, (et, (ef, (ems, eln)))))), ec, eL, hP, hl, hba, hoa)(
                CE15.SKA_P(w, roots0, C, L, hd, h2, hBL, hg, hout)(KE6.sck2(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), bx2, fds, inp, out, th, tr, mu, log))

# the emission's move keeps O (EMT taken apart, in binder order)
def KEM(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    -g: Tar.Go, -fuel: Nat, -ob: Words.Sink, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    e: CE15.EMT(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, fuel, ob, fds, out)) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match e:
    case (+pm, e1):
      match e1:
        case (+un, e2):
          match e2:
            case (+gn, e3):
              match e3:
                case (+sc2, e4):
                  match sc2:
                    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
                      match e4:
                        case (+bx2, e5):
                          match e5:
                            case (+eg, e6):
                              match e6:
                                case (+eu, e7):
                                  match e7:
                                    case (+egn, e8):
                                      match e8:
                                        case (o, kxp):
                                          match o:
                                            case (+ms, o1):
                                              match o1:
                                                case (+xs, o2):
                                                  match o2:
                                                    case (+acc, o3):
                                                      match o3:
                                                        case (+pp, o4):
                                                          match o4:
                                                            case (tie, o5):
                                                              match tie:
                                                                case (+pre, t1):
                                                                  match t1:
                                                                    case (+eF, t2):
                                                                      match t2:
                                                                        case (+erd, t3):
                                                                          match t3:
                                                                            case (+et, t4):
                                                                             match t4:
                                                                              case (+ef, t5):
                                                                               match t5:
                                                                                case (+ems, +eln):
                                                                                    match o5:
                                                                                      case (bxk, o6):
                                                                                        match bxk:
                                                                                          case (+ec, +eL):
                                                                                            match o6:
                                                                                              case (+eob, o7):
                                                                                                match o7:
                                                                                                  case (+hP, o8):
                                                                                                    match o8:
                                                                                                      case (+hl, o9):
                                                                                                        match o9:
                                                                                                          case (+hba, +hoa):
                                                                                                            KEM2(w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, g, fuel, ob, fds, inp, out, th, tr, mu, log, pm, un, gn, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx2, eg, eu, egn,
                                                                                                              ms, xs, acc, pp, pre, eF, erd, et, ef, ems, eln, ec, eL, eob, hP, hl, hba, hoa, kxp)

# ce15's KE
def KE7(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}) -> CE15.KE(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, U, B40, B64):
  k => sc => fuel => ob => bx => a => fds => inp => out => th => tr => mu => log => hak => e =>
    KEM(w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, Tar.sk_step(k, a, sc, fuel, ob, bx), fuel, ob, fds, inp, out, th, tr, mu, log, e)
