# SIMU: the extraction simulates the source walk, not as root.
# Part D: a directory kid, one kid by kind, and the walk (SIMU).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
import ./fsm21c.bend as F21C
import ./fsm22.bend as F22
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm27.bend as F27
import ./fsm28.bend as F28
import ./fsm30.bend as F30
import ./fsm32.bend as S
import ./fsm34.bend as U
import ./fsm35.bend as V
import ./fsm36.bend as D
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# A directory kid
# ---------------

# after the directory's subtree
def DIRU.fin(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +T1: S.TS, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == True{} : Bool},
    +hlt: {Nat.is_lt(td, M.nlen(NS)) == True{} : Bool},
    +hLT: {Nat.is_lt(M.nlen(NS), M.nlen(S.tN(T1))) == True{} : Bool},
    +eP: {S.tP(T1) == F13.Ip{i, M.nlen(NS)} <> dp : List<&2, F13.Ip>},
    +eQ: {S.tQ(T1) == String.append(pre, n) <> dpp : List<&2, String>},
    +eI: {S.tI(T1) == im : List<&2, F13.Ip>},
    +b1: {M.nget(S.tN(T1), td) == Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, M.nlen(NS)})} : Fs.Node},
    +c1: {F14.ntake(M.nlen(NS), S.tN(T1)) == M.nset(NS, td, M.nget(S.tN(T1), td)) : List<&2, Fs.Node>},
    +d1: {F11.grows(NS, S.tN(T1)) == True{} : Bool},
    so: V.SOU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}),
      X0, rr, c0, us, gs, eu, eg, um, tn, T1, M.nlen(NS), [], U.Fr{td, r} <> st))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match so:
    case (+T2, (+dm2, (+ktc, (a2, (+b2, (+c2, (+d2, (+e2, (+f2, (+g2, (+h2, (+mv2, (+gi2, (+hE2, +hF2)))))))))))))):
      -LK = List<&2, Fs.Kid>
      -LI = List<&2, F13.Ip>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +L = M.nlen(NS)
      +N1 = S.tN(T1)
      +N2 = S.tN(T2)
      +A1 = M.nlen(N1)
      +A2 = M.nlen(N2)
      +hA1 = S.LT_NLT(L, A1, hLT)
      +Sk = M.subkids(nn)
      +bb = Equal.trans(Fs.Node, M.nget(N2, td), M.nget(N1, td), Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L})},
        F27.FR_GET(N1, N2, L, td, F3.LT_TR(td, L, A1, hlt, hA1), F3.LT_NE2(td, L, hlt), c2), b1)
      +ek = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(N2, L), Fs.NDir{dm2, ktc}, b2)
      +hppm = F21B.PPM_SUB(S.tP(T1), S.tQ(T1), S.tP(T2), S.tQ(T2), i, L, p, S.MV_Q(T1, T2, mv2),
        Equal.trans(Bool, F21A.ppm(S.tP(T1), S.tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, p <> dpp, i, L, p), True{},
          Equal.trans(Bool, F21A.ppm(S.tP(T1), S.tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, S.tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, p <> dpp, i, L, p),
            Equal.cong(LI, Bool, z => F21A.ppm(z, S.tQ(T1), i, L, p), S.tP(T1), F13.Ip{i, L} <> dp, eP),
            Equal.cong(List<&2, String>, Bool, z => F21A.ppm(F13.Ip{i, L} <> dp, z, i, L, p), S.tQ(T1), p <> dpp, eQ)),
          F21B.PPM_HD(dp, dpp, i, L, p)))
      +hss = Equal.trans(Bool, F24.ssorted(F24.knm(Sk)), F9.ksorted(Sk), True{}, Equal.sym(Bool, F9.ksorted(Sk), F24.ssorted(F24.knm(Sk)), F24.KSN(Sk)), F9.SORTED_KSORT(M.kids_of(nn)))
      +hst = S.ORNT(U.srt(F24.knm(Sk)), U.srt(F24.knm(ktc)), h2, U.SRT_OF(F24.knm(Sk), hss))
      +hks = Equal.trans(Bool, F9.ksorted(ktc), F24.ssorted(F24.knm(ktc)), True{}, F24.KSN(ktc), U.SRT_SS(F24.knm(ktc), hst))
      +hk0 = F11.ANDT(Bool.and(M.is_dir(M.nget(N2, L)), F18.inr(L, L, A2)), Bool.and(F18.pmem(S.tP(T2), i, L), F9.ksorted(M.kids_of(M.nget(N2, L)))),
        F11.ANDT(M.is_dir(M.nget(N2, L)), F18.inr(L, L, A2), S.DT(N2, L, dm2, ktc, b2),
          F11.ANDT(Bool.not(Nat.is_lt(L, L)), Nat.is_lt(L, A2), F14.NOTF(Nat.is_lt(L, L), S.NLT_R(L)), F3.LT_TR(L, A1, A2, hLT, e2))),
        F11.ANDT(F18.pmem(S.tP(T2), i, L), F9.ksorted(M.kids_of(M.nget(N2, L))), F21B.PPM_PMEM(S.tP(T2), S.tQ(T2), i, L, p, hppm),
          Equal.trans(Bool, F9.ksorted(M.kids_of(M.nget(N2, L))), F9.ksorted(ktc), True{}, Equal.cong(LK, Bool, z => F9.ksorted(z), M.kids_of(M.nget(N2, L)), ktc, ek), hks)))
      +hkr = Equal.trans(Bool, F22.krelu(g, Sk, M.kids_of(M.nget(N2, L)), ns, N2, S.tI(T2), S.tP(T2), L, A2), F22.krelu(g, Sk, ktc, ns, N2, S.tI(T2), S.tP(T2), L, A2), True{},
        Equal.cong(LK, Bool, z => F22.krelu(g, Sk, z, ns, N2, S.tI(T2), S.tP(T2), L, A2), M.kids_of(M.nget(N2, L)), ktc, ek),
        F21C.KRELU_WIDEN(g, Sk, ktc, ns, N2, S.tI(T2), S.tP(T2), A1, A2, L, A2, hA1, S.NLT_R(A2), f2))
      +hkd = Equal.trans(Bool, F22.kdpu(g, Sk, M.kids_of(M.nget(N2, L)), String.append(p, "/"), ns, N2, S.tP(T2), S.tQ(T2)), F22.kdpu(g, Sk, ktc, String.append(p, "/"), ns, N2, S.tP(T2), S.tQ(T2)), True{},
        Equal.cong(LK, Bool, z => F22.kdpu(g, Sk, z, String.append(p, "/"), ns, N2, S.tP(T2), S.tQ(T2)), M.kids_of(M.nget(N2, L)), ktc, ek), g2)
      +hI = Equal.trans(Bool, F17.ipre(im, S.tI(T2)), F17.ipre(S.tI(T1), S.tI(T2)), True{},
        Equal.cong(LI, Bool, z => F17.ipre(z, S.tI(T2)), im, S.tI(T1), Equal.sym(LI, S.tI(T1), im, eI)), S.MV_I(T1, T2, mv2))
      +hP0 = Equal.trans(Bool, F26.psub(F13.Ip{i, L} <> dp, S.tP(T2)), F26.psub(S.tP(T1), S.tP(T2)), True{},
        Equal.cong(LI, Bool, z => F26.psub(z, S.tP(T2)), F13.Ip{i, L} <> dp, S.tP(T1), Equal.sym(LI, S.tP(T1), F13.Ip{i, L} <> dp, eP)), S.MV_P(T1, T2, mv2))
      +hQ0 = Equal.trans(Bool, F21B.ppsub(F13.Ip{i, L} <> dp, p <> dpp, S.tP(T2), S.tQ(T2)), F21B.ppsub(S.tP(T1), S.tQ(T1), S.tP(T2), S.tQ(T2)), True{},
        Equal.trans(Bool, F21B.ppsub(F13.Ip{i, L} <> dp, p <> dpp, S.tP(T2), S.tQ(T2)), F21B.ppsub(S.tP(T1), p <> dpp, S.tP(T2), S.tQ(T2)), F21B.ppsub(S.tP(T1), S.tQ(T1), S.tP(T2), S.tQ(T2)),
          Equal.cong(LI, Bool, z => F21B.ppsub(z, p <> dpp, S.tP(T2), S.tQ(T2)), F13.Ip{i, L} <> dp, S.tP(T1), Equal.sym(LI, S.tP(T1), F13.Ip{i, L} <> dp, eP)),
          Equal.cong(List<&2, String>, Bool, z => F21B.ppsub(S.tP(T1), z, S.tP(T2), S.tQ(T2)), p <> dpp, S.tQ(T1), Equal.sym(List<&2, String>, S.tQ(T1), p <> dpp, eQ))),
        S.MV_Q(T1, T2, mv2))
      +hmv = S.MV_FROM(S.TS{NS, dfs, ans, dp, dpp, im}, T2, hI,
        F26.PSUB_TR(dp, F13.Ip{i, L} <> dp, S.tP(T2), F26.PSUB_WK(dp, dp, F13.Ip{i, L}, F26.PSUB_REFL(dp)), hP0),
        F21B.PPSUB_TR(dp, dpp, F13.Ip{i, L} <> dp, p <> dpp, S.tP(T2), S.tQ(T2), F21B.PPSUB_PUSH(dp, dpp, F13.Ip{i, L}, p), hQ0))
      (T2, (M.m_time(dm, tn), (L, (a2, (bb, (F27.FR_CHILD(NS, N1, N2, td, L, hA1, S.NLT_R(L), hlt, c1, c2), (F11.GROWS_TR(NS, N1, N2, d1, d2), (S.NLT_TR(L, A1, A2, hA1, e2),
        (U.ROWU_D(g, n, i, L, ns, N2, S.tI(T2), S.tP(T2), L, A2, hv, hd, hk0, hkr), (U.ROWDU_D(g, n, i, L, pre, ns, N2, S.tP(T2), S.tQ(T2), hv, hd, hppm, hkd), ({==}, (hmv, (gi2, (hE2, hF2))))))))))))))
