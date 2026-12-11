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
import ./fsm39.bend as F39
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt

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
    +tE: {F39.ta(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}), X0) == F39.ta(M.Va{xs, hl}, X0) : Bool},
    so: V.SOU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}),
      X0, rr, c0, us, gs, eu, eg, um, tn, T1, M.nlen(NS), [], U.Fr{td, r} <> st))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match so:
    case (+T2, (+dm2, (+ktc, (a2, (+b2, (+c2, (+d2, (+e2, (+f2, (+g2, (+h2, (+mv2, (+gi2, (+hE2, (+hF2, +hT2))))))))))))))):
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
        (U.ROWU_D(g, n, i, L, ns, N2, S.tI(T2), S.tP(T2), L, A2, hv, hd, hk0, hkr), (U.ROWDU_D(g, n, i, L, pre, ns, N2, S.tP(T2), S.tQ(T2), hv, hd, hppm, hkd), ({==}, (hmv, (gi2, (hE2, (hF2, Equal.trans(Bool, F39.ta(S.KV(g, n, i, w, pre, M.Va{xs, hl}), X0), F39.ta(M.vemit(False{}, nn, i, p, w, M.Va{xs, hl}), X0), F39.ta(M.Va{xs, hl}, X0), hT2, tE))))))))))))))))

# a directory: mkdirat, its metadata deferred, then its subtree in a new frame
def DIRU.go(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ih: V.SIHU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  -LA = List<&2, Fs.Acct>
  -LD = List<&2, M.Df>
  -LH = List<&2, M.Hl>
  +ns = Fs.nodes(w)
  +nn = M.nget(ns, i)
  +m = M.meta_of(nn)
  +sks = M.kids_of(nn)
  +hn = F30.DIRE(nn, hd)
  +p = String.append(pre, n)
  +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +L = M.nlen(NS)
  +ND0 = {Fs.NDir{M.new_meta(W, 448), []} : Fs.Node}
  +NS1 = Fs.nodes(F4.mk(W, td, n, ND0))
  +Df1 = {M.Df{M.sapp(cs, [n]), F30.ddm(w, m, p), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +T1 = {S.TS{NS1, Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp, p <> dpp, im} : S.TS}
  +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
  +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
  +F1s = {U.Fr{td, r} <> st : List<&2, U.Fr>}
  +Fc = {U.Fr{L, M.subkids(nn)} <> F1s : List<&2, U.Fr>}
  s1 = F30.STEP_DIR(w, i, m, sks, n, pre, cs, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, hn, hvp, hac, hcn, htr, htd, hk, hs)
  +hlE = Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), S.VHL_EQ(E)), F30.HL_DIR(w, i, m, sks, p, xs, hl, hn))
  +hdt = S.DT(NS, td, dm, K, htd)
  +hlt = F4.ND_LT(NS, td, hdt)
  +b1 = F4.MK_GD(W, td, n, ND0, dm, K, htd, hlt)
  +c1 = F27.FR_MK(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, ND0, hlt)
  +d1 = F11.GROWS_MK(W, td, n, ND0)
  +hLT = F4.MK_LT(W, td, n, ND0)
  +hNL = F4.MK_GL(W, td, n, ND0, hlt)
  +hdL = S.DT(NS1, L, M.new_meta(W, 448), [], hNL)
  +hdt1 = S.DT(NS1, td, M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L}), b1)
  +hkf1 = S.KFT(NS1, td, M.m_time(dm, tn), K, n, L, b1, hk)
  +htr1 = F16.TRES_GROW(cs, NS, NS1, c0, td, d1, htr)
  +hnok = Equal.trans(Bool, M.node_ok(Fs.NDir{m, sks}, ns), M.node_ok(nn, ns), True{},
    Equal.cong(Fs.Node, Bool, z => M.node_ok(z, ns), Fs.NDir{m, sks}, nn, Equal.sym(Fs.Node, nn, Fs.NDir{m, sks}, hn)), H1.NOK(ns, ns, 0n, rt, i, hno))
  +hmok = F1.andl(M.meta_ok(m), M.kids_ok(sks, ns), hnok)
  +hkok = F1.andr(M.meta_ok(m), M.kids_ok(sks, ns), hnok)
  +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
  +hR = V.GU_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
  +hO = V.GU_O(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
  +hok = V.U1(hl, NS, im, ns, c0, F0, hL)
  +h5 = S.G5(NS, dfs, ans, dp, ns, c0, hR)
  +hA = F24.ADIR_DFS(dfs, ans, NS, c0, h5)
  +own0 = Equal.trans(Bool, U.own(M.meta_of(M.nget(NS1, L)), eu, eg), U.own(M.meta_of(ND0), eu, eg), True{},
    Equal.cong(Fs.Node, Bool, z => U.own(M.meta_of(z), eu, eg), M.nget(NS1, L), ND0, hNL),
    F11.ANDT(U32.is_eq(eu, eu), U32.is_eq(eg, eg), Nt.ueqr(eu), Nt.ueqr(eg)))
  +hO1 = F11.ANDT(U.own(M.meta_of(M.nget(NS1, L)), eu, eg), U.aown(ans, NS1, eu, eg), own0,
    U.AOWN_ADD(ans, NS, NS1, td, dm, K, M.kapp(K, Fs.Kid{n, L}), tn, eu, eg, c1, htd, b1, hA, hO))
  +hR1 = F11.ANDT(Bool.and(F13.dfs_ok(Df1 <> dfs, F13.Ip{td, L} <> ans, NS1, c0), F25.dja(Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp)),
    Bool.and(F19.tdist(F13.Ip{td, L} <> ans), F25.mok(F13.Ip{i, L} <> dp, ns)),
    F11.ANDT(F13.dfs_ok(Df1 <> dfs, F13.Ip{td, L} <> ans, NS1, c0), F25.dja(Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp),
      F11.ANDT(F13.df_ok(Df1, F13.Ip{td, L}, NS1, c0), F13.dfs_ok(dfs, ans, NS1, c0),
        S.DFOK_NEW(cs, n, NS1, c0, td, L, F30.ddm(w, m, p), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)), htr1, hkf1, hdL, hcn),
        F13.DFS_GROW(dfs, ans, NS, NS1, c0, d1, h5)),
      F11.ANDT(Nat.is_eq(L, L), F25.dja(dfs, ans, dp), F11.NEQ_R(L), S.G6(NS, dfs, ans, dp, ns, c0, hR))),
    F11.ANDT(F19.tdist(F13.Ip{td, L} <> ans), F25.mok(F13.Ip{i, L} <> dp, ns),
      F11.ANDT(F19.tfresh(ans, L), F19.tdist(ans), S.ADIR_TF(ans, NS, hA), S.G7(NS, dfs, ans, dp, ns, c0, hR)),
      F11.ANDT(M.meta_ok(m), F25.mok(dp, ns), hmok, S.G8(NS, dfs, ans, dp, ns, c0, hR))))
  +hok1 = U.HOKU_ADD(hl, im, im, ns, NS, NS1, c0, td, n, i, r, st, M.subkids(nn), dm, K, M.m_time(dm, tn), L, F17.IPRE_REFL(im), d1, c1, htd, b1, hok)
  +hgi1 = V.GU_HL(F21A.va_hl(E), hl, T1, ns, c0, Fc, eu, eg, hlE, V.GU_MK(hl, NS1, Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp, p <> dpp, im, ns, c0, Fc, eu, eg,
    hok1, V.U2(hl, NS, im, ns, c0, F0, hL), S.ITOK_GROW(im, NS, NS1, d1, V.U3(hl, NS, im, ns, c0, F0, hL)), V.U4(hl, NS, im, ns, c0, F0, hL), hR1, hO1))
  +hE1 = V.EQ_HLU(F21A.va_hl(E), hl, im, NS1, ns, us, gs, eu, eg, hlE,
    Equal.trans(List<&2, Fs.EKind>, F22.hktu(hl, im, ns, NS1), F22.hktu(hl, im, ns, NS), F22.hksu(hl, ns, us, gs, eu, eg),
      U.HKU_GROW(hl, im, im, ns, NS, NS1, c0, F0, F17.IPRE_REFL(im), S.FR_NDF(NS, NS1, td, c1, hdt, hdt1), hok), hE))
  +D0 = {M.Df{[], F21A.dkx(m, p, Fs.users(w), Fs.groups(w)), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +D1 = {M.Df{[], F21A.dkx(m, p, us, Fs.groups(w)), M.acct_name(us, M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +D2 = {M.Df{[], F21A.dkx(m, p, us, gs), M.acct_name(us, M.m_uid(m)), M.acct_name(gs, M.m_gid(m))} : M.Df}
  +hF1 = Equal.trans(LD, D0 <> F25.dfx(dfs), D1 <> F25.dfx(dfs), D2 <> F25.dfy(dp, dpp, ns, us, gs),
    Equal.cong(LA, LD, z => M.Df{[], F21A.dkx(m, p, z, Fs.groups(w)), M.acct_name(z, M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} <> F25.dfx(dfs), Fs.users(w), us, hU),
    Equal.trans(LD, D1 <> F25.dfx(dfs), D2 <> F25.dfx(dfs), D2 <> F25.dfy(dp, dpp, ns, us, gs),
      Equal.cong(LA, LD, z => M.Df{[], F21A.dkx(m, p, us, z), M.acct_name(us, M.m_uid(m)), M.acct_name(z, M.m_gid(m))} <> F25.dfx(dfs), Fs.groups(w), gs, hG),
      Equal.cong(LD, LD, z => D2 <> z, F25.dfx(dfs), F25.dfy(dp, dpp, ns, us, gs), hF)))
  +hsd1 = F11.ANDT(Nat.is_lt(td, L), U.sdlt(st, L), hlt, U.SDLT_UP(st, td, L, hsd, hlt))
  +tE = F39.TA_DIR(w, i, m, sks, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hn, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk, hw)
  DIRU.fin(g, n, i, w, pre, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, T1, r, st, hv, hd, hlt, hLT, {==}, {==}, {==}, b1, c1, d1, tE,
    ih(E, T1, L, M.new_meta(W, 448), [], F1s, F28.KOK_KSORT(sks, ns, hkok), F16.VPDS(pre, cs, n, hcn, hvp), F7.ALLC_SNOC(cs, n, hac, hcn),
      H1.TRES_SNOC(cs, NS1, c0, td, n, L, htr1, hkf1, hcn, hdL), hNL, S.KABS_NIL(M.subkids(nn)), hsd1, hgi1, hE1, hF1, s1))

# One kid by kind, and the walk
# -----------------------------

# a non-device non-directory kid: first visit or a link
def SIMU.h(mq: Maybe<&2, String>, +g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hq: {M.hfind(hl, i) == mq : Maybe<&2, String>}, +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match mq:
    case None{}:
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      D.NDU.go(g, n, i, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, r, st, hU, hG, hv, hd, hfr, hq, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw,
        U.STEP_NDU.k(nn, w, i, String.append(pre, n), cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, hd, hfr, hv,
          S.NOK_META(nn, ns, H1.NOK(ns, ns, 0n, rt, i, hno), hfr), hq, hr,
          F30.KCL(pre, cs, n, hvp, hac, hcn), F30.KCP(cs, n, NS, c0, td, htr), htd, F30.KSL_KF(cs, n, K, hk), F30.KSL_CN(cs, n, hcn), hs))
    case Some{+q}:
      +ns = Fs.nodes(w)
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +hok = V.U1(hl, NS, im, ns, c0, F0, V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi))
      D.LKU.go(g, n, i, q, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, r, st, hv, hd, hfr, hq, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw, hs,
        F30.LK.a(M.clean(q), F17.ilook(im, i), q, i, im, NS, c0, {==}, {==}, U.HENT_ND(q, i, im, ns, NS, c0, F0, hv, U.HOKU_FIND(hl, i, q, im, ns, NS, c0, F0, hok, hq))))

def SIMU.k(c: Bool, +g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool}, +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hc: {M.is_dir(M.nget(Fs.nodes(w), i)) == c : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ih: V.SIHU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match c:
    case True{}:
      match hs:
        case (+hw, +hdf):
          DIRU.go(g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, r, st, hno, hU, hG, hv, hc, hcn, hvp, hac, htr, htd, hk, hsd,
            hgi, hE, hF, hw, (hw, hdf), ih)
    case False{}:
      match hs:
        case (+hw, +hdf):
          SIMU.h(M.hfind(hl, i), g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, r, st, hno, hU, hG, hr, {==}, hv,
            hc, hfr, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw, (hw, hdf))

# a device or not
def SIMU.d(c: Bool, +g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool}, +hc: {F22.is_dev(M.nget(Fs.nodes(w), i)) == c : Bool},
    +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hfrn: {M.kfresh(r, n) == True{} : Bool}, +hksr: {M.kids_ok(r, Fs.nodes(w)) == True{} : Bool}, +habr: {F28.kabs(r, K) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ihc: V.SIHU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn),
    ihr: V.SIHU(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, st):
  match c:
    case True{}:
      match hs:
        case (+hw, +hdf):
          D.DEV.go(M.hfind(hl, i), g, n, i, r, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, st, hc, hr, {==},
            hcn, hfrn, hksr, habr, hvp, hac, htr, htd, hk, hsd, hgi, hE, hF, hw, (hw, hdf), ihr)
    case False{}:
      +ns = Fs.nodes(w)
      +hlt = F4.ND_LT(NS, td, S.DT(NS, td, dm, K, htd))
      ko = SIMU.k(M.is_dir(M.nget(ns, i)), g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, r, st,
        hno, hU, hG, hr, hc, {==}, hfr, hcn, hvp, hac, htr, htd, hk, hsd, hgi, hE, hF, hs, ihc)
      V.SIMU_CONS(g, n, i, r, w, pre, cs, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, st, hc,
        hksr, hfrn, habr, hvp, hac, htr, hlt, hsd, ko, ihr)

def SIMU.a(As: M.Va, T: S.TS, +g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hks: {M.kids_ok(Fs.Kid{n, i} <> r, Fs.nodes(w)) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, S.tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(S.tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hab: {F28.kabs(Fs.Kid{n, i} <> r, K) == True{} : Bool}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(F21A.va_hl(As), T, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(F21A.va_hl(As), S.tI(T), Fs.nodes(w), S.tN(T)) == F22.hksu(F21A.va_hl(As), Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(S.tD(T)) == F25.dfy(S.tP(T), S.tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{S.tN(T), rr, c0, us, gs, eu, eg, um, tn}, S.tD(T)),
    ihc: V.SIHU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn),
    ihr: V.SIHU(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st):
  match As, T:
    case M.Va{+xs, +hl}, S.TS{+NS, +dfs, +ans, +dp, +dpp, +im}:
      +ns = Fs.nodes(w)
      +A1 = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +A2 = Bool.and(M.kfresh(r, n), M.kids_ok(r, ns))
      +a1 = F1.andl(A1, A2, hks)
      +a2 = F1.andr(A1, A2, hks)
      +hk = F26.NONE_OF(M.kfind(K, n), F1.andl(Maybe.is_none(&2, Nat, M.kfind(K, n)), F28.kabs(r, K), hab))
      SIMU.d(F22.is_dev(M.nget(ns, i)), g, n, i, r, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, st,
        hno, hU, hG, hr, {==}, F1.nott(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), a1)),
        F1.andl(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), a1),
        F1.andl(M.kfresh(r, n), M.kids_ok(r, ns), a2), F1.andr(M.kfresh(r, n), M.kids_ok(r, ns), a2), F1.andr(Maybe.is_none(&2, Nat, M.kfind(K, n)), F28.kabs(r, K), hab),
        hvp, hac, htr, htd, hk, hsd, hgi, hE, hF, hs, ihc, ihr)

# SIMU: the extraction of the walk's entries below a directory, not as
# root (source kids ks at path pre, components cs; its image td in the
# target with kids K; open frames st) builds a target tree related to the
# source by krelu/kdpu (devices skipped), with the memory, image, deferred,
# pair and owner invariants kept
def SIMU(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hks: {M.kids_ok(ks, Fs.nodes(w)) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, S.tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(S.tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hab: {F28.kabs(ks, K) == True{} : Bool}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(F21A.va_hl(As), T, Fs.nodes(w), c0, U.Fr{td, ks} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(F21A.va_hl(As), S.tI(T), Fs.nodes(w), S.tN(T)) == F22.hksu(F21A.va_hl(As), Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(S.tD(T)) == F25.dfy(S.tP(T), S.tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{S.tN(T), rr, c0, us, gs, eu, eg, um, tn}, S.tD(T)))
    -> V.SOU(f, ks, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st):
  match f, ks:
    case 0n, Nil{}:
      V.SOU_B(0n, Nil{}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, st, {==}, {==}, htd, hgi, hE, hF, hs)
    case 0n, Con{+k, +r}:
      V.SOU_B(0n, Con{k, r}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, st, {==}, {==}, htd, hgi, hE, hF, hs)
    case 1n+g, Nil{}:
      V.SOU_B(1n+g, Nil{}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, st, {==}, {==}, htd, hgi, hE, hF, hs)
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}:
      SIMU.a(As, T, g, n, i, r, w, rt, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, st, hno, hU, hG, hr, hks, hvp, hac, htr, htd, hab, hsd, hgi, hE, hF, hs,
        +As2 => +T2 => +td2 => +dm2 => +K2 => +st2 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +h8 => +h9 => +h10 => hs2 =>
          SIMU(g, M.subkids(M.nget(Fs.nodes(w), i)), w, rt, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), As2, X0, rr, c0, us, gs, eu, eg, um, tn, T2, td2, dm2, K2, st2,
            hno, hU, hG, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs2),
        +As2 => +T2 => +td2 => +dm2 => +K2 => +st2 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +h8 => +h9 => +h10 => hs2 =>
          SIMU(1n+g, r, w, rt, pre, cs, As2, X0, rr, c0, us, gs, eu, eg, um, tn, T2, td2, dm2, K2, st2,
            hno, hU, hG, hr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hs2))
