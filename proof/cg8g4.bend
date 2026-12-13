# tar_entries, create half, gzip (bridge-gzo 31), step 8g4: TLE_MK, the
# batch end at the end's zeros (TL, cg8c LXEF True / G0.LXT): G0.TLET.
# gz off: the batch out is plain, its state's gz flag False (G4A.GZF),
# against hz. gz on: the image's frame gives the Bx (cg8g BXF2 via
# G4A.IMGF: dict / crc / total / Cfg = Cz as cg8g3, the limit L) and the
# real array's words below w0; its OM the descriptors (G4A.IMGO). The real
# fill: 1024 zeros (G4A.EZ), one cf_go step (G4A.ZST), the sink's array
# unchanged (aw zr): the sink is rev_onto(zeros k, acc). fin True (CsDone,
# k = 1024): cg8g3a TBCT with GK True (PRE's TIE / EJ, G4A.GKT); fin False
# (CsZero{nl}, the batch full at L, k + nl = 1024): cg8g3a TBCF with the
# image's OS by hand (G4A.OSZ, z = 1024) and ZX (k). xs: the first batch's
# sink reversed, or cg3g F2 at w0 = 8192 (|acc| >= 32768 from LXT's
# w0 <= q4(pp), cg8g Q4L).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/batches.bend as Bt
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./aw.bend as AW
import ./cr7.bend as C7
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg3g.bend as CG3G
import ./cg3s.bend as CG3S
import ./cg5c.bend as CG5C
import ./cg7.bend as CG7
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8g.bend as CG8G
import ./cg8g3.bend as CG8G3
import ./cg8g3a.bend as CG3A
import ./cg8g4a.bend as G4A

# xs: the sink after k zeros is the dictionary rc then xs, reversed
# -----------------------------------------------------------------

def XS(sd: Bool, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64,
    gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base),
    +acc: List<&2, U32>, +pp: U32, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hby: {BL.bytes_ok(acc) == True{} : Bool}, +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +k: Nat, +hlA: {Nat.is_lt(Pk.lenn(Lk.rev_onto(BL.zeros(k), acc)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool})
    -> CG3G.EXR(Lk.rev_onto(BL.zeros(k), acc), rc):
  match sd:
    case False{}:
      match gsd:
        case (+erc, (+eT0, (+ew0, (+eL, +eB)))):
          -LU = List<&2, U32>
          +D = G0.DD(level, threads)
          +A2 = Lk.rev_onto(BL.zeros(k), acc)
          +xs = Lk.rev_onto(A2, [])
          (xs, Equal.trans(LU, A2, Lk.rev_onto(xs, []), Lk.rev_onto(xs, rc), Equal.sym(LU, Lk.rev_onto(xs, []), A2, CG7.RR0(A2)),
            Equal.cong(LU, LU, z => Lk.rev_onto(xs, z), [], rc, Equal.sym(LU, rc, [], erc))))
    case True{}:
      match gsd:
        case (+elr, (+eT0, (+ew0, (+eL, +eB)))):
          -LU = List<&2, U32>
          +D = G0.DD(level, threads)
          +A2 = Lk.rev_onto(BL.zeros(k), acc)
          +R0 = Pk.lenn(rc)
          +A = Pk.lenn(acc)
          +TL = U32.to_nat(L)
          +hw1 = CG8F.TRG(Arr.D.BT, T0, Pk.packr(D, rc), eT0, t => {CG3G.WL(D, Pk.packr(D, acc), w0) == CG3G.WL(D, t, w0) : LU}, hwA)
          +hw2 = CG8F.TRG(Nat, w0, 8192n, ew0, n => {CG3G.WL(D, Pk.packr(D, acc), n) == CG3G.WL(D, Pk.packr(D, rc), n) : LU}, hw1)
          +hw3 = CG8F.TRG(Arr.D.BT, Pk.packr(D, acc), Pk.packr(D, A2), Equal.sym(Arr.D.BT, Pk.packr(D, A2), Pk.packr(D, acc), AW.zr(D, k, acc)),
            t => {CG3G.WL(D, t, 8192n) == CG3G.WL(D, Pk.packr(D, rc), 8192n) : LU}, hw2)
          +hN = Equal.trans(Nat, Nat.double(Nat.double(8192n)), 32768n, R0, Pk.eq.true(Nat.double(Nat.double(8192n)), 32768n, {==}), Equal.sym(Nat, R0, 32768n, elr))
          +hq8 = CG8F.TRG(Nat, w0, 8192n, ew0, n => {Nat.is_lt(n, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, hq)
          +h32 = CG8F.TRG(Nat, U32.to_nat(pp), A, hP, z => {Nat.is_lt(z, 32768n) == False{} : Bool}, CG8G.Q4L(U32.to_nat(pp), hq8))
          +ZN = Pk.lenn(BL.zeros(k))
          +h1 = Nt.le.trans(32768n, A, Nat.add(ZN, A), Nt.nlt.le(32768n, A, h32), Nt.le.addl(ZN, A))
          +h2 = CG8F.TRG(Nat, Nat.add(ZN, A), Pk.lenn(A2), Equal.sym(Nat, Pk.lenn(A2), Nat.add(ZN, A), Lk.ro.len(BL.zeros(k), acc)),
            z => {Nat.is_lt(z, 32768n) == False{} : Bool}, Nt.le.flip(32768n, Nat.add(ZN, A), h1))
          +hk = CG8F.TRG(Nat, 32768n, R0, Equal.sym(Nat, R0, 32768n, elr), z => {Nat.is_lt(Pk.lenn(A2), z) == False{} : Bool}, h2)
          +hRL = Equal.trans(Bool, Nat.is_lt(R0, 1n+TL), Nat.is_lt(R0, 1n+Nat.add(R0, U32.to_nat(CG3A.PY(threads)))), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(R0, 1n+z), TL, Nat.add(R0, U32.to_nat(CG3A.PY(threads))), hLim), Nt.le.addr(R0, U32.to_nat(CG3A.PY(threads))))
          +hlr = Nt.lelt(R0, TL, Lk.Bd(D), hRL, Nt.lt.k(16n, TL, Lk.Bd(D), hBL))
          CG3G.F2(D, A2, rc, 8192n, hw3, hN, hk, hlA, hlr, CE9.BRO(BL.zeros(k), acc, CE9.BZ(k), hby), hbr)

# The two outcomes of the step
# ----------------------------

# fin True: the 1024 zeros fit (CsDone)
def TLT2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +np: U32, +k: Nat, +hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat},
    +hle: {Nat.is_lt(U32.to_nat(np), 1n+U32.to_nat(Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)))) == True{} : Bool}, +hk: {k == 1024n : Nat},
    ex: CG3G.EXR(Lk.rev_onto(BL.zeros(k), acc), rc))
    -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc)), U32.shln(1, G0.DD(level, threads)), np}, True{}}, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match ex:
    case (+xs, +eacc):
      -LU = List<&2, U32>
      +D = G0.DD(level, threads)
      +cap = U32.shln(1, D)
      +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
      +A2 = Lk.rev_onto(BL.zeros(k), acc)
      +P0 = U32.to_nat(pp)
      +hPa = CE5.ZP(acc, pp, np, k, hP, hn)
      +hpl = Nt.le.rwb(U32.to_nat(np), U32.to_nat(Tar.bx_limit(BX)), U32.to_nat(L), Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.bx_limit(BX), L, elim), hle)
      +hla = CG8G3.HLA(level, threads, A2, np, L, hPa, hpl, hBL)
      +Rr = Lk.rev_onto(xs, rc)
      +hPR = CG8F.TRG(LU, A2, Rr, eacc, a => {U32.to_nat(np) == Pk.lenn(a) : Nat}, hPa)
      +hpay = CG3A.HPAY(threads, rc, xs, np, L, hLim, hPR, hpl)
      +eN = Equal.trans(Nat, Pk.lenn(A2), U32.to_nat(np), Nat.add(1024n, P0), Equal.sym(Nat, U32.to_nat(np), Pk.lenn(A2), hPa),
        Equal.trans(Nat, U32.to_nat(np), Nat.add(P0, k), Nat.add(1024n, P0), hn,
          Equal.trans(Nat, Nat.add(P0, k), Nat.add(P0, 1024n), Nat.add(1024n, P0), Equal.cong(Nat, Nat, z => Nat.add(P0, z), k, 1024n, hk), Nt.add.comm(P0, 1024n))))
      +hne = Equal.trans(Bool, Nat.is_lt(0n, Pk.lenn(A2)), Nat.is_lt(0n, Nat.add(1024n, P0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), Pk.lenn(A2), Nat.add(1024n, P0), eN), {==})
      +hpz = Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, A2, vo), []), CE2.plain(msm, k), CE2.plain(msm, 1024n), G4A.HZK(acc, vo, msm, k, hpre),
        Equal.cong(Nat, LU, z => CE2.plain(msm, z), k, 1024n, hk))
      +CZ = CG3A.CZB(dd, cc, tt, bb, bad, level, threads)
      +S = G0.SB(level, bs, xs, True{})
      -F = G0.GF(level, threads, bs, xs, True{}, w, roots0, L)
      -MW = G4A.MV(ps, inp, out, th, tr, ms, log)
      (xs, (True{}, CG8F.TRG(Tar.Cfg, CG5C.Cz(level, threads), Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, Equal.sym(Tar.Cfg, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, CG5C.Cz(level, threads), ecf),
        c => CG8F.PI(Tar.m_turn(CG3.TBG(Tar.CsDone{}, Pk.packr(D, acc), cap, np, True{}, sc, Tar.Bx{dd, cc, tt, bb, bad, c}), MW), S, F),
        CG8F.TRG(Arr.D.BT, Pk.packr(D, A2), Pk.packr(D, acc), AW.zr(D, k, acc), t => CG8F.PI(Tar.m_turn(CG3.TBG(Tar.CsDone{}, t, cap, np, True{}, sc, CZ), MW), S, F),
          CG8F.TRG(LU, Rr, A2, Equal.sym(LU, A2, Rr, eacc), a => CG3A.TBPT(level, threads, bs, xs, out, vo, w, roots0, L, Tar.CsDone{}, a, np, sc, CZ, ps, inp, th, tr, ms, log, bxi),
            CG3A.TBCT(level, threads, bs, rc, out, vo, w, roots0, L, xs, Tar.CsDone{}, np, sc, dd, cc, tt, bb, bad, ps, inp, th, tr, ms, log, bxi, hO, hH, hC, hfit, ecc, ett, hdd, hpay, hbm))(hPa, hla, hne, (fds, (eps, G4A.GKT(w, roots0, msm, xe, sc, bxi, A2, vo, fds, level, threads, L, tie, et, fr, hpz))))))))

# fin False: the batch fills to its limit, nl zeros left (CsZero{nl})

def TLT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base), +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +np: U32, +k: Nat, +hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat},
    +hle: {Nat.is_lt(U32.to_nat(np), 1n+U32.to_nat(Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)))) == True{} : Bool}, +hk: {k == 1024n : Nat})
    -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc)), U32.shln(1, G0.DD(level, threads)), np}, True{}}, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  -LU = List<&2, U32>
  +D = G0.DD(level, threads)
  +cap = U32.shln(1, D)
  +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
  +A2 = Lk.rev_onto(BL.zeros(k), acc)
  +P0 = U32.to_nat(pp)
  +hPa = CE5.ZP(acc, pp, np, k, hP, hn)
  +hpl = Nt.le.rwb(U32.to_nat(np), U32.to_nat(Tar.bx_limit(BX)), U32.to_nat(L), Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.bx_limit(BX), L, elim), hle)
  +hla = CG8G3.HLA(level, threads, A2, np, L, hPa, hpl, hBL)
  TLT2(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, sd, T0, w0, B, base, hbr, hwA, hq, bxi, fds, eps, msm, xe, tie, hdone, hpre, et, fr, ebk, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hby, np, k, hn, hle, hk,
    XS(sd, level, threads, bs, rc, L, T0, w0, B, base, gsd, acc, pp, hP, hby, hbr, hwA, hq, hLim, hBL, k, Arr.V.Lt.mono(Pk.lenn(A2), 16n, Lk.Bd(D), hla)))
def TLF2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, td: G4A.TT2(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +np: U32, +nl: U32, +k: Nat, +hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat},
    +hL: {U32.to_nat(np) == U32.to_nat(Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) : Nat}, +hk: {Nat.add(k, U32.to_nat(nl)) == 1024n : Nat},
    ex: CG3G.EXR(Lk.rev_onto(BL.zeros(k), acc), rc))
    -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsZero{nl}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc)), U32.shln(1, G0.DD(level, threads)), np}, False{}}, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match td:
    case (tie, tie2):
      match ex:
        case (+xs, +eacc):
          -LU = List<&2, U32>
          +D = G0.DD(level, threads)
          +cap = U32.shln(1, D)
          +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
          +A2 = Lk.rev_onto(BL.zeros(k), acc)
          +TL = U32.to_nat(L)
          +hL2 = Equal.trans(Nat, U32.to_nat(np), U32.to_nat(Tar.bx_limit(BX)), TL, hL, Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.bx_limit(BX), L, elim))
          +hPa = CE5.ZP(acc, pp, np, k, hP, hn)
          +hpl = Nt.le.rw(U32.to_nat(np), TL, TL, hL2, Nt.le.refl(TL))
          +hla = CG8G3.HLA(level, threads, A2, np, L, hPa, hpl, hBL)
          +hby2 = CE9.BRO(BL.zeros(k), acc, CE9.BZ(k), hby)
          +Rr = Lk.rev_onto(xs, rc)
          +hPR = CG8F.TRG(LU, A2, Rr, eacc, a => {U32.to_nat(np) == Pk.lenn(a) : Nat}, hPa)
          +hpay = CG3A.HPAY(threads, rc, xs, np, L, hLim, hPR, hpl)
          +R0 = Pk.lenn(rc)
          +PY = U32.to_nat(CG3A.PY(threads))
          +X = Nat.add(R0, PY)
          +eAX = Equal.trans(Nat, Pk.lenn(A2), U32.to_nat(np), X, Equal.sym(Nat, U32.to_nat(np), Pk.lenn(A2), hPa), Equal.trans(Nat, U32.to_nat(np), TL, X, hL2, hLim))
          +h1 = CG3A.PBIG(threads)
          +h3 = Nt.lt.le(PY, 266423n, X, h1, Nt.le.addl(R0, PY))
          +h4 = Nt.le.lt(32768n, 266423n, X, {==}, h3)
          +h32 = CG8F.TRG(Nat, X, Pk.lenn(A2), Equal.sym(Nat, Pk.lenn(A2), X, eAX), z => {Nat.is_lt(z, 32768n) == False{} : Bool}, Nt.le.flip(32768n, X, Nt.lt.le1(32768n, X, h4)))
          +XS2 = Pk.lenn(xs)
          +eR = Equal.trans(Nat, X, TL, Nat.add(R0, XS2), Equal.sym(Nat, TL, X, hLim),
            Equal.trans(Nat, TL, U32.to_nat(np), Nat.add(R0, XS2), Equal.sym(Nat, U32.to_nat(np), TL, hL2),
              Equal.trans(Nat, U32.to_nat(np), Pk.lenn(Rr), Nat.add(R0, XS2), hPR, Equal.trans(Nat, Pk.lenn(Rr), Nat.add(XS2, R0), Nat.add(R0, XS2), Lk.ro.len(xs, rc), Nt.add.comm(XS2, R0)))))
          +h6 = Nt.le.lt(182n, 266423n, PY, {==}, h1)
          +h8 = CG8F.TRG(Nat, X, Nat.add(R0, XS2), eR, z => {Nat.is_lt(Nat.add(R0, 182n), z) == True{} : Bool}, Nt.lt.addl(R0, 182n, PY, h6))
          +hxb = Nt.lt.addl.inv(R0, 182n, XS2, h8)
          +CZ = CG3A.CZB(dd, cc, tt, bb, bad, level, threads)
          +S = G0.SB(level, bs, xs, False{})
          -F = G0.GF(level, threads, bs, xs, False{}, w, roots0, L)
          -MW = G4A.MV(ps, inp, out, th, tr, ms, log)
          (xs, (False{}, CG8F.TRG(Tar.Cfg, CG5C.Cz(level, threads), Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, Equal.sym(Tar.Cfg, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, CG5C.Cz(level, threads), ecf),
            c => CG8F.PI(Tar.m_turn(CG3.TBG(Tar.CsZero{nl}, Pk.packr(D, acc), cap, np, False{}, sc, Tar.Bx{dd, cc, tt, bb, bad, c}), MW), S, F),
            CG8F.TRG(Arr.D.BT, Pk.packr(D, A2), Pk.packr(D, acc), AW.zr(D, k, acc), t => CG8F.PI(Tar.m_turn(CG3.TBG(Tar.CsZero{nl}, t, cap, np, False{}, sc, CZ), MW), S, F),
              CG8F.TRG(LU, Rr, A2, Equal.sym(LU, A2, Rr, eacc), a => CG3A.TBPF(level, threads, bs, xs, out, vo, w, roots0, L, Tar.CsZero{nl}, a, np, sc, CZ, ps, inp, th, tr, ms, log, bxi),
                CG3A.TBCF(level, threads, bs, rc, out, vo, w, roots0, L, xs, Tar.CsZero{nl}, np, sc, dd, cc, tt, bb, bad, ps, inp, th, tr, ms, log, bxi, hO, hH, hC, hfit, ecc, ett, hdd, hpay, hbm, hxb))(hPa, hla, h32, hby2, (fds, (eps, G4A.OSZ(w, roots0, level, threads, L, nl, sc, bxi, A2, vo, fds, msm, xe, tie, ebk, G4A.HZN(acc, vo, msm, k, nl, hpre, hk)))), (msm, (xe, (k, (tie2, (hdone, (et, (fr, (G4A.HZK(acc, vo, msm, k, hpre), hk)))))))))))))

# The step
# --------


def TLF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base), +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +np: U32, +nl: U32, +k: Nat, +hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat},
    +hL: {U32.to_nat(np) == U32.to_nat(Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) : Nat}, +hk: {Nat.add(k, U32.to_nat(nl)) == 1024n : Nat})
    -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsZero{nl}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc)), U32.shln(1, G0.DD(level, threads)), np}, False{}}, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  -LU = List<&2, U32>
  +D = G0.DD(level, threads)
  +cap = U32.shln(1, D)
  +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
  +A2 = Lk.rev_onto(BL.zeros(k), acc)
  +TL = U32.to_nat(L)
  +hL2 = Equal.trans(Nat, U32.to_nat(np), U32.to_nat(Tar.bx_limit(BX)), TL, hL, Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.bx_limit(BX), L, elim))
  +hPa = CE5.ZP(acc, pp, np, k, hP, hn)
  +hpl = Nt.le.rw(U32.to_nat(np), TL, TL, hL2, Nt.le.refl(TL))
  +hla = CG8G3.HLA(level, threads, A2, np, L, hPa, hpl, hBL)
  +hby2 = CE9.BRO(BL.zeros(k), acc, CE9.BZ(k), hby)
  TLF2(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, sd, T0, w0, B, base, hbr, hwA, hq, bxi, fds, eps, msm, xe, G4A.TD(w, roots0, msm, xe, Tar.sc_tot(sc), tie), hdone, hpre, et, fr, ebk, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hby, np, nl, k, hn, hL, hk,
    XS(sd, level, threads, bs, rc, L, T0, w0, B, base, gsd, acc, pp, hP, hby, hbr, hwA, hq, hLim, hBL, k, Arr.V.Lt.mono(Pk.lenn(A2), 16n, Lk.Bd(D), hla)))
def TL6(fuel: Nat, +hf: {Nat.is_lt(0n, fuel) == True{} : Bool},
    +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base), +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx, fe: G4A.FDT(w, ps),
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match fuel:
    case 0n:
      +D = G0.DD(level, threads)
      +cap = U32.shln(1, D)
      +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
      -MW = G4A.MV(ps, inp, out, th, tr, ms, log)
      -A = Arr.AR.toArr(Pk.packr(D, acc))
      Nt.clash.ft(G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(0n, Pk.packr(D, acc), cap, pp, sc, BX), MW), w, roots0, L), hf)
    case 1n+p:
      match fe:
        case (+fds, +eps):
          +D = G0.DD(level, threads)
          +cap = U32.shln(1, D)
          +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
          -MW = G4A.MV(ps, inp, out, th, tr, ms, log)
          -A = Arr.AR.toArr(Pk.packr(D, acc))
          +LB = Tar.bx_limit(BX)
          +hlim = Nt.le.rwb(U32.to_nat(pp), U32.to_nat(L), U32.to_nat(LB), Equal.sym(Nat, U32.to_nat(LB), U32.to_nat(L), Equal.cong(U32, Nat, z => U32.to_nat(z), LB, L, elim)), hpl)
          CG8F.TRG(U32, 1024, Tar.zeros(BX, pp), Equal.sym(U32, Tar.zeros(BX, pp), 1024, G4A.EZ(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, pp)),
            z => G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base) -> CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)) -> CE9.BXK(CE19.C0(level, threads), L, bxi) -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{z}, Words.Sink{A, cap, pp}, LB), sc, BX), MW), w, roots0, L),
            G4A.ZST(p, A, cap, pp, LB, hlim, c => G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base) -> CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)) -> CE9.BXK(CE19.C0(level, threads), L, bxi) -> G0.TBO(level, threads, bs, Tar.m_turn(Tar.cf_end(c, sc, BX), MW), w, roots0, L),
              np => k => hn => hle => hk => g => t => e => TLT(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
                sd, T0, w0, B, base, g, hbr, hwA, hq, bxi, fds, eps, msm, xe, t, hdone, hpre, et, fr, e, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hby, np, k, hn, hle, hk),
              np => nl => k => hn => hL => hk => g => t => e => TLF(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
                sd, T0, w0, B, base, g, hbr, hwA, hq, bxi, fds, eps, msm, xe, t, hdone, hpre, et, fr, e, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hby, np, nl, k, hn, hL, hk)))(gsd, tie, ebk)

    # the image's descriptors (its OM needs o = stdout, from the Cfg), then the step
def TL5(+fuel: Nat, +hf: {Nat.is_lt(0n, fuel) == True{} : Bool},
    +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +sd: Bool, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base), +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +bxi: Tar.Bx,
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +elim: {Tar.bx_limit(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, CG3.nb(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), G4A.MV(ps, inp, vo, th, tr, ms, log))))
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  +eo = Equal.cong(Tar.Cfg, String, z => Tar.cfg_out(z), Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, CG5C.Cz(level, threads), ecf)
  TL6(fuel, hf, level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
    sd, T0, w0, B, base, gsd, hbr, hwA, hq, bxi, G4A.IMGO(fuel, w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, ps, inp, vo, th, tr, ms, log, eo, om),
    msm, xe, tie, hdone, hpre, et, fr, ebk, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hpl, hby)

# The batch's frame per GSD case
# ------------------------------

def TL4(sd: Bool, +fuel: Nat, +hf: {Nat.is_lt(0n, fuel) == True{} : Bool},
    +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64, gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base), +hbr: {BL.bytes_ok(rc) == True{} : Bool},
    +hwA: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +eKB: {CG3F.K(CG3.nb(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +msm: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, msm, xe, Tar.sc_tot(sc)), +hdone: {Tar.sc_done(sc) == True{} : Bool},
    +hpre: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(msm) : List<&2, U32>},
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, CG3.nb(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), G4A.MV(ps, inp, vo, th, tr, ms, log))))
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match sd:
    case False{}:
      match gsd:
        case (+erc, (+eT0, (+ew0, (+eL, +eB)))):
          -LU = List<&2, U32>
          +D = G0.DD(level, threads)
          +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
          +TL = U32.to_nat(L)
          +L0 = CE19.L0(level, threads)
          +edd = CG8G3.EDD(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ecc = CG8G3.ECC(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ett = CG8G3.ETT(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ecf = CG8G3.ECF(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +hd0 = Equal.sym(Nat, Pk.lenn(rc), U32.to_nat(0), Equal.cong(LU, Nat, z => Pk.lenn(z), rc, [], erc))
          +hdd = Equal.trans(Nat, U32.to_nat(dd), U32.to_nat(0), Pk.lenn(rc), Equal.cong(U32, Nat, z => U32.to_nat(z), dd, 0, edd), hd0)
          +hr = CG8F.TRG(LU, [], rc, Equal.sym(LU, rc, [], erc), z => {Nat.is_lt(Pk.lenn(z), 1n+32768n) == True{} : Bool}, {==})
          +hLim = Equal.trans(Nat, TL, U32.to_nat(L0), Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))),
            Equal.cong(U32, Nat, z => U32.to_nat(z), L, L0, eL), CG3A.HLIM(threads, 0, rc, hd0, hr))
          +cbl = CE19.CBL(Tar.cfg_depth(CE19.C0(level, threads)), L0, CE19.CK(level, threads))
          +hBL = CG8F.TRG(U32, L0, L, Equal.sym(U32, L, L0, eL), z => {Nat.is_lt(Nat.add(16n, U32.to_nat(z)), Lk.Bd(D)) == True{} : Bool}, cbl)
          +BS = CG8G3.BXS(0, bs, base, level, threads)
          +elB = Equal.trans(U32, Tar.bx_limit(B), Tar.bx_limit(BS), L, Equal.cong(Tar.Bx, U32, z => Tar.bx_limit(z), B, BS, eB), Equal.sym(U32, L, L0, eL))
          +elim = Equal.trans(U32, Tar.bx_limit(BX), Tar.bx_limit(B), L, Equal.cong(Tar.Bx, U32, z => Tar.bx_limit(z), CG3F.K(CG3.nb(BX)), B, eKB), elB)
          +bxi = {Tar.Bx{0, 0, 0, U64.zero(), False{}, CE19.C0(level, threads)} : Tar.Bx}
          ebk = {({==}, Equal.sym(U32, L, L0, eL)) : CE9.BXK(CE19.C0(level, threads), L, bxi)}
          TL5(fuel, hf, level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
            False{}, T0, w0, B, base, (erc, (eT0, (ew0, (eL, eB)))), hbr, hwA, hq, bxi, msm, xe, tie, hdone, hpre, et, fr, ebk, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hpl, hby, om)
    case True{}:
      match gsd:
        case (+elr, (+eT0, (+ew0, (+eL, +eB)))):
          -LU = List<&2, U32>
          +D = G0.DD(level, threads)
          +BX = G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
          +TL = U32.to_nat(L)
          +L1 = CG5C.L1(level, threads)
          +edd = CG8G3.EDD(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ecc = CG8G3.ECC(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ett = CG8G3.ETT(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ecf = CG8G3.ECF(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +R0 = Pk.lenn(rc)
          +hd0 = Equal.trans(Nat, U32.to_nat(32768), 32768n, R0, Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, R0, 32768n, elr))
          +hdd = Equal.trans(Nat, U32.to_nat(dd), U32.to_nat(32768), R0, Equal.cong(U32, Nat, z => U32.to_nat(z), dd, 32768, edd), hd0)
          +hr = CG8F.TRG(Nat, 32768n, R0, Equal.sym(Nat, R0, 32768n, elr), z => {Nat.is_lt(z, 1n+32768n) == True{} : Bool}, Nt.le.refl(32768n))
          +hLim = Equal.trans(Nat, TL, U32.to_nat(L1), Nat.add(R0, U32.to_nat(CG3A.PY(threads))),
            Equal.cong(U32, Nat, z => U32.to_nat(z), L, L1, eL), CG3A.HLIM(threads, 32768, rc, hd0, hr))
          +dep = Tar.cfg_depth(CE19.C0(level, threads))
          +hok = Arr.BP.and.l(CE19.cfgok(dep, L1), Bool.and(Bool.not(U32.is_lt(L1, 32768)), U32.is_lt(12, dep)), CG5C.CK1(level, threads))
          +cbl = CE19.CBL(dep, L1, hok)
          +hBL = CG8F.TRG(U32, L1, L, Equal.sym(U32, L, L1, eL), z => {Nat.is_lt(Nat.add(16n, U32.to_nat(z)), Lk.Bd(D)) == True{} : Bool}, cbl)
          +BS = CG8G3.BXS(32768, bs, base, level, threads)
          +elB = Equal.trans(U32, Tar.bx_limit(B), Tar.bx_limit(BS), L, Equal.cong(Tar.Bx, U32, z => Tar.bx_limit(z), B, BS, eB), Equal.sym(U32, L, L1, eL))
          +elim = Equal.trans(U32, Tar.bx_limit(BX), Tar.bx_limit(B), L, Equal.cong(Tar.Bx, U32, z => Tar.bx_limit(z), CG3F.K(CG3.nb(BX)), B, eKB), elB)
          +bxi = {Tar.Bx{32768, 0, 0, U64.zero(), False{}, CE19.C0(level, threads)} : Tar.Bx}
          ebk = {({==}, Equal.sym(U32, L, L1, eL)) : CE9.BXK(CE19.C0(level, threads), L, bxi)}
          TL5(fuel, hf, level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
            True{}, T0, w0, B, base, (elr, (eT0, (ew0, (eL, eB)))), hbr, hwA, hq, bxi, msm, xe, tie, hdone, hpre, et, fr, ebk, hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hBL, elim, hP, hpl, hby, om)

# gz on: the image's frame, GB, the sink, PRE
def TL3(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +fuel: Nat, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    ig: G4A.FGX(G0.DD(level, threads), T0, w0, B, acc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)),
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    snkf: CG3S.SNKF(G0.DD(level, threads), L, acc, pp), +hf: {Nat.is_lt(0n, fuel) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, CG3.nb(G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), G4A.MV(ps, inp, vo, th, tr, ms, log))),
    pre: G0.PRE(w, roots0, vo, acc, sc), +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, G4A.BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match ig:
    case (+hwA, +eKB):
      match g:
        case (+hfit, (+hbm, (+hO, (+hH, (+hC, (+hbr, (+base, (sd, gsd)))))))):
          match snkf:
            case (+hP, (+hpl, +hby)):
              match pre:
                case (+msm, (+xe, (tie, (+hdone, (+hpre, (+et, +fr)))))):
                  TL4(sd, fuel, hf, level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
                    T0, w0, B, base, gsd, hbr, hwA, eKB, hq, msm, xe, tie, hdone, hpre, et, fr, hO, hH, hC, hfit, hbm, hP, hpl, hby, om)

# the Bx's gz flag: off clashes with hz
def TL2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +fuel: Nat, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    +hz: {G0.gzt(Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, bx), G4A.MV(ps, inp, out, th, tr, ms, log))) == True{} : Bool},
    snkf: CG3S.SNKF(G0.DD(level, threads), L, acc, pp), +hf: {Nat.is_lt(0n, fuel) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, CG3.nb(bx)), G4A.MV(ps, inp, vo, th, tr, ms, log))),
    fg: CG3F.FG(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, CG3.nb(bx)), G0.DD(level, threads), T0, w0, L, B, U),
    pre: G0.PRE(w, roots0, vo, acc, sc), +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TG(fuel, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, sc, bx), G4A.MV(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{gz, +v, +o, +l, +dp, +cp, +pl, +ch}:
          match gz:
            case False{}:
              +D = G0.DD(level, threads)
              +BF = {Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}} : Tar.Bx}
              -MW = G4A.MV(ps, inp, out, th, tr, ms, log)
              -T = Tar.m_turn(CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, BF), MW)
              Arr.C1.Bool.clash.ft(G0.TBO(level, threads, bs, T, w, roots0, L),
                Equal.trans(Bool, False{}, G0.gzt(T), True{}, Equal.sym(Bool, G0.gzt(T), False{}, G4A.GZF(fuel, Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, MW)), hz))
            case True{}:
              TL3(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, ps, inp, th, tr, ms, log, fuel, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, G4A.IMGF(fuel, G0.DD(level, threads), T0, w0, L, B, U, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, fg), g, snkf, hf, om, pre, hq)

# LXT's fields, the goal at the turn
def TL1(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, -tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B), +hz: {G0.gzt(tm) == True{} : Bool},
    x: G0.LXT(tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U))
    -> G0.TBO(level, threads, bs, tm, w, roots0, L):
  match x:
    case (+fuel, (+acc, (+pp, (+sc, (+bx, (+etm, (snkf, (+hf, (om, (fg, (pre, +hq))))))))))):
      +D = G0.DD(level, threads)
      -T = Tar.m_turn(CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, bx), G4A.MV(ps, inp, out, th, tr, ms, log))
      +hz2 = CG8F.TRG(Tar.Mt, tm, T, etm, t => {G0.gzt(t) == True{} : Bool}, hz)
      CG8F.TRG(Tar.Mt, T, tm, Equal.sym(Tar.Mt, tm, T, etm), t => G0.TBO(level, threads, bs, t, w, roots0, L),
        TL2(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, ps, inp, th, tr, ms, log, fuel, acc, pp, sc, bx, g, hz2, snkf, hf, om, fg, pre, hq))

# (TL) the batch end at the end's zeros, cg8c LXEF True
def TLE_MK() -> G0.TLET():
  level => threads => bs => rc => out => vo => w => roots0 => L => T0 => w0 => B => U => tm => ps => inp => th => tr => ms => log => g => hz => x =>
    TL1(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, tm, ps, inp, th, tr, ms, log, g, hz, x)
