# tar_entries, create half, KEB part 7 (bridge-emit 6): KEB, ke7's KE7 at tar
# cz's lockstep. KEM2P / KEMB: the emission's move (ke7 KEM2 / KEM) at the gzip
# run's Bx and at its plain image CG3.nb(bx); LPI: pm_ids on both sides (a
# name still to ask is a request, cg3 RN); KB / KEB: the KUser / KGroup steps.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce15.bend as CE15
import ./ce21.bend as CE21
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cg3.bend as CG3
import ./ke5.bend as KE5
import ./ke7.bend as KE7
import ./keb0.bend as KEB0
import ./keb6.bend as KEB6

def KEM2P(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    -g: Tar.Go, -gi: Tar.Go, +fuel: Nat, -ob: Words.Sink, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +pm: Tar.Pm, +un: String, +gn: String, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx2: Tar.Bx,
    +eg: {g == Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2) : Tar.Go},
    +egi: {gi == Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, CG3.nb(bx2)) : Tar.Go},
    +eu: {un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}, +egn: {gn == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String},
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +acc: List<&2, U32>, +pp: U32,
    +pre: List<&2, Fs.Xe>, +eF: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>},
    +erd: {CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>}, +et: {tot == C7.rtot(xs) : U64.U64}, +ef: {C7.rfit(xs) == True{} : Bool},
    +ems: {CE21.msok(ms) == True{} : Bool}, +eln: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +ec: {Tar.bx_cfg(CG3.nb(bx2)) == C : Tar.Cfg}, +eL: {Tar.bx_limit(CG3.nb(bx2)) == L : U32},
    +eob: {ob == CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp) : Words.Sink}, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    kxp: CE9.KXP(w, roots0, fds, tot, pm), +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, gi, fds, inp, out, th, tr, mu, log):
  match kxp:
    case (+xs1, k1):
      match k1:
        case (kx, k2):
          match k2:
            case (+et1, +ef1):
              %Equal.sym(Tar.Go, g, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2), eg) : KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, _, gi, fds, inp, out, th, tr, mu, log)
              %Equal.sym(Tar.Go, gi, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, CG3.nb(bx2)), egi) : KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2), _, fds, inp, out, th, tr, mu, log)
              %Equal.sym(Words.Sink, ob, CE4.snk(U32.to_nat(Tar.cfg_depth(C)), acc, pp), eob) : KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, _, bx2), Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, _, CG3.nb(bx2)), fds, inp, out, th, tr, mu, log)
              kx2 = KE7.XEQ(w, roots0, fds, xs1, xs, pm, tot, kx, et1, ef1, pre, eF, et, ef)
              KEB6.KXFP(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, hchk, hverb, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx2, fds, inp, out, th, tr, mu, log,
                fuel, ms, xs, acc, pp, N, eN, pm, un, gn, kx2, eu, egn, (pre, (eF, (erd, (et, (ef, (ems, eln)))))), ec, eL, hP, hl, hba, hoa, hW)(
                CE15.SKA_P(w, roots0, C, L, hd, h2, hBL, hg, hout)(KEB6.sck2(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), CG3.nb(bx2), fds, inp, out, th, tr, mu, log))

# the emission's move at both Bx (ke7 KEM, the witnesses given)
def KEMB(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    +fuel: Nat, -ob: Words.Sink, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +pm: Tar.Pm, +un: String, +gn: String, +sc2: Tar.Sc, +bx2: Tar.Bx,
    +eu: {un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}, +egn: {gn == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String},
    o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc2, ob, CG3.nb(bx2), out), kxp: CE9.KXP(w, roots0, fds, Tar.sc_tot(sc2), pm), +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.pm_emit(pm, un, gn, sc2, fuel, ob, bx2), Tar.pm_emit(pm, un, gn, sc2, fuel, ob, CG3.nb(bx2)), fds, inp, out, th, tr, mu, log):
  match sc2:
    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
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
                                                                        KEM2P(w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx2), Tar.pm_emit(pm, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, CG3.nb(bx2)), fuel, ob, fds, inp, out, th, tr, mu, log, pm, un, gn, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx2, {==}, {==}, eu, egn,
                                                                          ms, xs, acc, pp, pre, eF, erd, et, ef, ems, eln, ec, eL, eob, hP, hl, hba, hoa, kxp, hW)


# pm_ids on both sides: a name to ask is a request (RN), both found emits (KEMB)
def LPI(fu: Tar.Fnd, fg: Tar.Fnd, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    +pm: Tar.Pm, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, ob, CG3.nb(bx), out), kx: CE9.KXP(w, roots0, fds, Tar.sc_tot(sc), pm),
    fuo: C7.fok(fu, Fs.users(w), Tar.pm_uid(pm)), fgo: C7.fok(fg, Fs.groups(w), Tar.pm_gid(pm)), +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.pm_ids(fu, fg, pm, sc, fuel, ob, bx), Tar.pm_ids(fu, fg, pm, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log):
  match fu, fg:
    case Tar.Fnd{True{}, +a}, Tar.Fnd{True{}, +b}:
      KEMB(w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, fuel, ob, fds, inp, out, th, tr, mu, log, pm, a, b, sc, bx, fuo, fgo, o, kx, hW)
    case Tar.Fnd{True{}, +a}, Tar.Fnd{False{}, b}:
      ((fds, ({==}, (o, kx))), (Tar.Go{Tar.QGroupName{Tar.pm_gid(pm)}, Tar.SScan{Tar.KGroup{pm, a}, sc, fuel, ob, bx}}, ({==}, (False{}, ({==}, ({==}, {==}))))))
    case Tar.Fnd{False{}, a}, Tar.Fnd{True{}, b}:
      ((fds, ({==}, (o, kx))), (Tar.Go{Tar.QUserName{Tar.pm_uid(pm)}, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}}, ({==}, (False{}, ({==}, ({==}, {==}))))))
    case Tar.Fnd{False{}, a}, Tar.Fnd{False{}, b}:
      ((fds, ({==}, (o, kx))), (Tar.Go{Tar.QUserName{Tar.pm_uid(pm)}, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}}, ({==}, (False{}, ({==}, ({==}, {==}))))))

# KEB's body per (k, a)
def KB(k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds), o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, ob, CG3.nb(bx), out), kx: CE9.KXS(w, roots0, fds, Tar.sc_tot(sc), k), +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> KEB0.KERB(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log):
  match k:
    case Tar.KUser{+pm}:
      match a:
        case Tar.AStr{+err, +s}:
          match sc:
            case Tar.Sc{+s0, +s1, +s2, +s3, +s4, +s5, +s6, +s7, +s8, +s9}:
              match j:
                case (em, ea):
                  CE15.NMEM(w, roots0, U, B40, B64, Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, CG3.nb(bx), fds, pm, em, KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, fuel, ob, bx), Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log), nu => ng =>
                    LPI(Tar.nm_find(Tar.sc_users(Tar.sc_add_user(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm)), Tar.nm_find(Tar.sc_groups(Tar.sc_add_user(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm)),
                      w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, pm, Tar.sc_add_user(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_uid(pm), s), fuel, ob, bx, fds, inp, out, th, tr, mu, log, o, kx,
                      C7.NMF(Tar.sc_users(Tar.sc_add_user(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm), Fs.users(w), (CE15.AS(err, s, 0, M.acct_name(Fs.users(w), Tar.pm_uid(pm)), ea), nu)),
                      C7.NMF(Tar.sc_groups(Tar.sc_add_user(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm), Fs.groups(w), ng), hW))
        case Tar.AGo{}:
          Unit{}
        case Tar.AArgs{x0}:
          Unit{}
        case Tar.AEnv{x0}:
          Unit{}
        case Tar.ANum{x0}:
          Unit{}
        case Tar.ASize{x0}:
          Unit{}
        case Tar.AData{x0}:
          Unit{}
        case Tar.AArr{x0}:
          Unit{}
        case Tar.AKv{x0, x1}:
          Unit{}
        case Tar.AStat{x0, x1, x2}:
          Unit{}
        case Tar.ANames{x0, x1}:
          Unit{}
        case Tar.ARead{x0, x1, x2}:
          Unit{}
        case Tar.AWr{x0, x1}:
          Unit{}
        case Tar.AWho{x0, x1, x2}:
          Unit{}
        case Tar.AWords{x0}:
          Unit{}
    case Tar.KGroup{+pm, +un}:
      match a:
        case Tar.AStr{+err, +s}:
          match sc:
            case Tar.Sc{+s0, +s1, +s2, +s3, +s4, +s5, +s6, +s7, +s8, +s9}:
              match j:
                case (em, j2):
                  match j2:
                    case (eun, ea):
                      KEMB(w, roots0, C, L, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, fuel, ob, fds, inp, out, th, tr, mu, log, pm, un, s, Tar.sc_add_group(Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}, Tar.pm_gid(pm), s), bx,
                        eun, CE15.AS(err, s, 0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm)), ea), o, kx, hW)
        case Tar.AGo{}:
          Unit{}
        case Tar.AArgs{x0}:
          Unit{}
        case Tar.AEnv{x0}:
          Unit{}
        case Tar.ANum{x0}:
          Unit{}
        case Tar.ASize{x0}:
          Unit{}
        case Tar.AData{x0}:
          Unit{}
        case Tar.AArr{x0}:
          Unit{}
        case Tar.AKv{x0, x1}:
          Unit{}
        case Tar.AStat{x0, x1, x2}:
          Unit{}
        case Tar.ANames{x0, x1}:
          Unit{}
        case Tar.ARead{x0, x1, x2}:
          Unit{}
        case Tar.AWr{x0, x1}:
          Unit{}
        case Tar.AWho{x0, x1, x2}:
          Unit{}
        case Tar.AWords{x0}:
          Unit{}
    case Tar.KGo{}:
      Unit{}
    case Tar.KStat{x0, x1, x2}:
      Unit{}
    case Tar.KOpenF{x0}:
      Unit{}
    case Tar.KFstat{x0, x1}:
      Unit{}
    case Tar.KOpenD{x0, x1}:
      Unit{}
    case Tar.KReadD{x0, x1, x2}:
      Unit{}
    case Tar.KLink{x0, x1}:
      Unit{}
    case Tar.KErr{x0}:
      Unit{}
    case Tar.KEmit{x0, x1, x2, x3}:
      Unit{}

# KEB: KE7 at tar cz's lockstep (the emission's move from KUser / KGroup)
def KEB(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}) -> KEB0.KEBT(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, U, B40, B64):
  +hW = KE5.LH(U32.to_nat(L), 266241n, U32.to_nat(Tar.cfg_depth(C)), h2, hBL, {==})
  k => a => sc => fuel => ob => bx => fds => inp => out => th => tr => mu => log => hak => j => o => kx =>
    KB(k, a, sc, fuel, ob, bx, w, roots0, C, L, U, B40, B64, hd, h2, hBL, hg, hout, hchk, hverb, N, eN, fds, inp, out, th, tr, mu, log, j, o, kx, hW)
