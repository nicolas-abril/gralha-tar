# tar_entries, create half, gzip (bridge-gzo 20), step 8g5c: cg8g5a's
# KaNext seed on the REVISED statement (bridge-gzo 21): the seed's step is
# cg8i0 SEEDPT (PSEEDF's parameters + hnz: the source is not a zero
# source; result LXFP), a typed parameter here. PSXP: one run step from
# PNL{[], KaNext{src, dw}, ..} is the next batch's LXFP.
# (Expanded by gen_cg8g5c.py from cg8g5c.bend.in.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce15.bend as CE15
import ./ce19.bend as CE19
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg3t.bend as CG3T
import ./cg5c.bend as CG5C
import ./cg5d.bend as CG5D
import ./cg7.bend as CG7
import ./cg8c.bend as CG8C
import ./cg8d.bend as CG8D
import ./cr28.bend as C28
import ./cr30.bend as C30
import ./cg8g0.bend as G0
import ./cg8i0.bend as G0I
import ./cg8g5a.bend as G5A

# the seed from the OS's parts and ROOM at L1 (src in five copies)
def PSX3P(-src: Tar.Cs, c: G5A.CS5T(src), sp: G0I.SEEDPT(), +hnz: {G0.zcs(src) == False{} : Bool}, +sc: Tar.Sc,  +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, a: Array<U32>,
    +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, hej: G0.EJS(sc, w, roots0),
    +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool}, +hba: {BL.bytes_ok(acc0) == True{} : Bool}, +hv: {C28.sinv(src, C30.HM()) == True{} : Bool},
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) : U32}, +hD: {Nat.is_lt(12n, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) == True{} : Bool}, +h30: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 30n) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +z: Nat, tie: CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)),
    +hb: {BL.bytes_ok(CE4.cb(src, d)) == True{} : Bool}, +ho: {Lk.rev_onto(List.append(&2, U32, acc0, vo0), CE4.cb(src, d)) == CE2.plain(ms, z) : List<&2, U32>},
    hs: CE4.srcok(src, d, L), dds: CE9.dd(w, fds, src, d), zks: CE9.zk(src, z),
    rm: Sigma<&1, &1, {Nat.is_lt(Nat.add(U32.to_nat(CG5C.L1(level, threads)), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ =>
       {Nat.is_lt(Nat.add(U32.to_nat(CG5C.L1(level, threads)), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}>)
    -> G0.LXFP(Tar.m_turn(Tar.step(Tar.SCParts{[], Tar.KaNext{src, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), [])))}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.AArr{a}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U):
  match c:
    case (p, (q, (r, (f, (g, (+ep, (+eq, (+er, (+ef, +eg))))))))):
      match rm:
        case (+hLH, +hW):
          +L1 = CG5C.L1(level, threads)
          +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
          +hn = G5A.RCN(acc0, h32)
          +sq = Equal.sym(Tar.Cs, q, src, eq)
          +sr = Equal.sym(Tar.Cs, r, src, er)
          +sp0 = Equal.sym(Tar.Cs, p, src, ep)
          +F0 = C28.fq(f, 32768)
          +X = CE4.cb(g, d)
          +sg = Equal.sym(Tar.Cs, g, src, eg)
          +gp = Equal.trans(Tar.Cs, g, src, p, eg, sp0)
          +hLHU = Nt.lt.sub2(Nat.add(U32.to_nat(L1), C30.HM()), U, Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), hLH)
          %ep : G0.LXFP(Tar.m_turn(Tar.step(Tar.SCParts{[], Tar.KaNext{_, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), [])))}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.AArr{a}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U)
          sp(p, RC1, sc, dict, crc, total, base, bad, a, w, roots0, level, threads,
            hd, h2, hBL, hl, hcap, hD, h30, hn, fds, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, ms, xs, d, z, tie,
            G5A.TR(Tar.Cs, g, p, gp, s => {BL.bytes_ok(Lk.rev_onto(RC1, CE4.cb(s, d))) == True{} : Bool},
              CG7.SEEDHB(acc0, X, hba, G5A.TR(Tar.Cs, src, g, sg, s => {BL.bytes_ok(CE4.cb(s, d)) == True{} : Bool}, hb))),
            G5A.TR(Tar.Cs, g, p, gp, s => {Lk.rev_onto(CG7.vn(acc0, vo0), Lk.rev_onto(RC1, CE4.cb(s, d))) == CE2.plain(ms, z) : List<&2, U32>},
              CG7.SEEDHO(acc0, vo0, X, CE2.plain(ms, z), G5A.TR(Tar.Cs, src, g, sg, s => {Lk.rev_onto(List.append(&2, U32, acc0, vo0), CE4.cb(s, d)) == CE2.plain(ms, z) : List<&2, U32>}, ho))),
            G5A.TR(Tar.Cs, q, p, Equal.trans(Tar.Cs, q, src, p, eq, sp0), s => CE4.srcok(s, d, L1),
              CG7.SRC1(q, d, L, L1, G5A.TR(Tar.Cs, src, q, sq, s => CE4.srcok(s, d, L), hs), G5A.TR(Tar.Cs, src, q, sq, s => {C28.sinv(s, C30.HM()) == True{} : Bool}, hv), hLH)),
            G5A.TR(Tar.Cs, src, p, sp0, s => CE9.dd(w, fds, s, d), dds),
            G5A.TR(Tar.Cs, src, p, sp0, s => CE9.zk(s, z), zks),
            G5A.TR(Tar.Cs, r, p, Equal.trans(Tar.Cs, r, src, p, er, sp0), s => {CG3T.cfk(Tar.cf_go(16384n, True{}, s, CE4.snk(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), RC1, 32768), L1), L1) == True{} : Bool},
              CG5D.FKSEED(r, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), RC1, 32768, L1, U, eU, F0,
                G5A.TR(Tar.Cs, f, r, Equal.trans(Tar.Cs, f, src, r, ef, sr), s => {Nat.is_lt(C28.fq(s, 32768), 1n+F0) == True{} : Bool}, Nt.le.refl(F0)), G5A.L1G(level, threads), hLHU,
                G5A.TR(Tar.Cs, src, r, sr, s => {C28.sinv(s, C30.HM()) == True{} : Bool}, hv), hW)),
            CE15.SKA_P(w, roots0, CE19.C0(level, threads), L1, hd, h2, hBL, {==}, {==})(sc, CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)}), fds, inp, CG7.vn(acc0, vo0), th, tr, mu, log),
            8192n, Equal.trans(Nat, Nat.double(Nat.double(8192n)), 32768n, Pk.lenn(RC1), Pk.eq.true(Nat.double(Nat.double(8192n)), 32768n, {==}), Equal.sym(Nat, Pk.lenn(RC1), 32768n, hn)),
            U, eU, G5A.TR(Tar.Cs, src, p, sp0, s => {G0.zcs(s) == False{} : Bool}, hnz), hej)

# the image's OS split, then PSEEDF (rc1 = rev_onto(carry(acc0), []))
def PSX2P(src: Tar.Cs, sp: G0I.SEEDPT(), +hnz: {G0.zcs(src) == False{} : Bool}, +sc: Tar.Sc,  +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, a: Array<U32>, +bxi: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, hej: G0.EJS(sc, w, roots0),
    +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool}, +hba: {BL.bytes_ok(acc0) == True{} : Bool}, +hv: {C28.sinv(src, C30.HM()) == True{} : Bool},
    os: CE9.OS(w, roots0, CE19.C0(level, threads), U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), L, Tar.SCPlain{src, False{}, sc, bxi}, Tar.AArr{Array.new(U32, 2n, 0)}, List.append(&2, U32, acc0, vo0), fds),
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) : U32}, +hD: {Nat.is_lt(12n, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) == True{} : Bool}, +h30: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 30n) == True{} : Bool})
    -> G0.LXFP(Tar.m_turn(Tar.step(Tar.SCParts{[], Tar.KaNext{src, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), [])))}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.AArr{a}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U):
  match os:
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
                          match bk:
                            case (+ec, +eL):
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
                                                  PSX3P(src, G5A.CS5(src), sp, hnz, sc, dict, crc, total, base, bad, a, w, roots0, level, threads, L, U, eU, acc0, vo0, fds, inp, out, th, tr, mu, log, hej, h32, hba, hv,
                                                    hd, h2, hBL, hl, hcap, hD, h30, ms, xs, d, z, tie, hb, ho, hs, dds, zks, CG5D.ROOM(CG5C.L1(level, threads), U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), h2, hBL))

# PSX: from the PNL state's equation, GK False's fields and sinv, the next batch's LXF after one run step
def PSXP(-T: Tar.Mt, src: Tar.Cs, sp: G0I.SEEDPT(), +hnz: {G0.zcs(src) == False{} : Bool}, -dw: Array<U32>, +sc: Tar.Sc,  +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, a: Array<U32>, +bxi: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +ps: M.Ps, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, hej: G0.EJS(sc, w, roots0),
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool}, +hba: {BL.bytes_ok(acc0) == True{} : Bool}, +hv: {C28.sinv(src, C30.HM()) == True{} : Bool},
    os: CE9.OS(w, roots0, CE19.C0(level, threads), U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), L, Tar.SCPlain{src, False{}, sc, bxi}, Tar.AArr{Array.new(U32, 2n, 0)}, List.append(&2, U32, acc0, vo0), fds))
    -> G0.LXFP(Tar.m_run(0n, T), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads),
         Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U):
  %Equal.sym(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT) : G0.LXFP(Tar.m_run(0n, _), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U)
  %Equal.sym(Array<U32>, dw, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))), edw) : G0.LXFP(Tar.m_run(0n, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, _}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U)
  %Equal.sym(M.Ps, ps, M.Ps{w, fds}, eps) : G0.LXFP(Tar.m_run(0n, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), [])))}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, _, inp, out, th, tr, mu, log}, False{}}}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U)
  CG5C.CFG1(level, threads, G0.LXFP(Tar.m_turn(Tar.step(Tar.SCParts{[], Tar.KaNext{src, Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), [])))}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.AArr{a}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), Lk.rev_onto(R.carry(acc0), [])), 8192n, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), U), hd => h2 => hBL => hl => hcap => hD => h30 =>
    PSX2P(src, sp, hnz, sc, dict, crc, total, base, bad, a, bxi, w, roots0, level, threads, L, U, eU, acc0, vo0, fds, inp, out, th, tr, mu, log, hej, h32, hba, hv, os,
      hd, h2, hBL, hl, hcap, hD, h30))
