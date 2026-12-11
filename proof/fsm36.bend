# SIMU: the extraction simulates the source walk, not as root.
# Part C: one kid (device, link, first visit, directory) and the walk.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm19.bend as F19
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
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
import ./fsm39.bend as F39
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

def DEV_ND(n: Fs.Node, +hv: {F22.is_dev(n) == True{} : Bool}) -> {Bool.and(Bool.not(M.is_dir(n)), Bool.not(M.is_free(n))) == True{} : Bool}:
  match n:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(Fs.NReg{m, d})), Bool.not(M.is_free(Fs.NReg{m, d}))) == True{} : Bool}, hv)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(Fs.NDir{m, ks})), Bool.not(M.is_free(Fs.NDir{m, ks}))) == True{} : Bool}, hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(Fs.NSym{m, t})), Bool.not(M.is_free(Fs.NSym{m, t}))) == True{} : Bool}, hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(Fs.NFifo{m})), Bool.not(M.is_free(Fs.NFifo{m}))) == True{} : Bool}, hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(M.is_dir(Fs.NFree{})), Bool.not(M.is_free(Fs.NFree{}))) == True{} : Bool}, hv)

def GIR_GROW(+NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +hg: {F11.grows(NS, NS1) == True{} : Bool}, +hR: {S.GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}) -> {S.GIR(NS1, dfs, ans, dp, ns, c0) == True{} : Bool}:
  F11.ANDT(Bool.and(F13.dfs_ok(dfs, ans, NS1, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)),
    F11.ANDT(F13.dfs_ok(dfs, ans, NS1, c0), F25.dja(dfs, ans, dp), F13.DFS_GROW(dfs, ans, NS, NS1, c0, hg, S.G5(NS, dfs, ans, dp, ns, c0, hR)), S.G6(NS, dfs, ans, dp, ns, c0, hR)),
    F11.ANDT(F19.tdist(ans), F25.mok(dp, ns), S.G7(NS, dfs, ans, dp, ns, c0, hR), S.G8(NS, dfs, ans, dp, ns, c0, hR)))

# A device kid
# ------------

# a link to a device's earlier path
def DEV.lk(+g: Nat, +n: String, +i: Nat, +q: String, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>},
    +hcn: {M.cname_ok(n) == True{} : Bool}, +hksr: {M.kids_ok(r, Fs.nodes(w)) == True{} : Bool}, +habr: {F28.kabs(r, K) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    lk: U.LKSU(q, NS, c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st),
    ihr: V.SIHU(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, st):
  match lk:
    case (+tcs, (+tq, (+ec, (+htc, (+htq, (+hdq, (+hkq, +hfk))))))):
      -LH = List<&2, M.Hl>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +T = {S.TS{NS, dfs, ans, dp, dpp, im} : S.TS}
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +F1s = {U.Fr{td, r} <> st : List<&2, U.Fr>}
      +hn = DEV_ND(nn, hv)
      +hd = F1.nott(M.is_dir(nn), F1.andl(Bool.not(M.is_dir(nn)), Bool.not(M.is_free(nn)), hn))
      +hfr = F1.nott(M.is_free(nn), F1.andr(Bool.not(M.is_dir(nn)), Bool.not(M.is_free(nn)), hn))
      +d = M.slast(tcs)
      +hfo = F1.andl(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(Fs.Kid{n, i} <> r, d)), U.frok(st, tq, d), hfk)
      s = U.STEP_LINKU_M(nn, w, i, q, pre, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, tcs, tq, r, hd, hfr, hf, hvp, hac, hcn, htr, htd, hk,
        ec, htc, htq, hdq, hkq, hfo, hs)
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +Vv = S.KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = S.VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      +hlE = Equal.trans(LH, F21A.va_hl(Vv), F21A.va_hl(E), hl, Equal.cong(M.Va, LH, z => F21A.va_hl(z), Vv, E, eV),
        Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), S.VHL_EQ(E)), F30.HL_LK(nn, w, i, q, p, xs, hl, hd, hfr, hf)))
      +g1 = V.GU_ST(hl, T, ns, c0, F0, F1s, eu, eg, hgi, +NS2 => +im2 => +e => U.HOKU_SHIFT(hl, im2, ns, NS2, c0, td, n, i, r, st, e))
      +tE = Equal.trans(Bool, F39.ta(Vv, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), Vv, E, eV),
        F39.TA_LK(nn, w, i, q, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hf, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk,
          F39.TMK_LT(q, M.sapp(cs, [n]), NS, rr, c0, us, gs, eu, eg, um, tn, tcs, tq, ec, U.LNEU.c(M.seq(tcs, M.sapp(cs, [n])), tcs, cs, n, NS, c0, td, tq, r, {==}, htr, htq, hfo), htq, hdq,
            F39.TG_NONE(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), U32.is_eq(eu, 0), NS, hkq, hr)), hw))
      V.SOU_DEV(g, n, i, r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st, hv, tE,
        ihr(Vv, T, td, dm, K, st, hksr, hvp, hac, htr, htd, habr, hsd, V.GU_HL(F21A.va_hl(Vv), hl, T, ns, c0, F1s, eu, eg, hlE, g1),
          V.EQ_HLU(F21A.va_hl(Vv), hl, im, NS, ns, us, gs, eu, eg, hlE, hE), hF,
          S.XRV(Vv, E, X0, Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, s)))

def DEV.go(mq: Maybe<&2, String>, +g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hr: {U32.is_eq(eu, 0) == False{} : Bool}, +hq: {M.hfind(hl, i) == mq : Maybe<&2, String>},
    +hcn: {M.cname_ok(n) == True{} : Bool}, +hfrn: {M.kfresh(r, n) == True{} : Bool}, +hksr: {M.kids_ok(r, Fs.nodes(w)) == True{} : Bool}, +habr: {F28.kabs(r, K) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hsd: {U.sdlt(st, td) == True{} : Bool},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ihr: V.SIHU(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> V.SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, st):
  match mq:
    case None{}:
      -LH = List<&2, M.Hl>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +T = {S.TS{NS, dfs, ans, dp, dpp, im} : S.TS}
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +F1s = {U.Fr{td, r} <> st : List<&2, U.Fr>}
      +hn = DEV_ND(nn, hv)
      +hd = F1.nott(M.is_dir(nn), F1.andl(Bool.not(M.is_dir(nn)), Bool.not(M.is_free(nn)), hn))
      +hfr = F1.nott(M.is_free(nn), F1.andr(Bool.not(M.is_dir(nn)), Bool.not(M.is_free(nn)), hn))
      +hpc = F30.KCL(pre, cs, n, hvp, hac, hcn)
      s = U.STEP_DEVU(nn, w, i, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, hv, hq, hr, hpc, F30.KCP(cs, n, NS, c0, td, htr), hs)
      +l = Nat.sub(M.nlink(ns, i), 1n)
      +hl1 = {M.Hl{i, p, l} <> hl : List<&2, M.Hl>}
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +Vv = S.KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = S.VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      +hlE = Equal.trans(LH, F21A.va_hl(Vv), F21A.va_hl(E), hl1, Equal.cong(M.Va, LH, z => F21A.va_hl(z), Vv, E, eV),
        Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl1, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), S.VHL_EQ(E)), F30.HL_ND(nn, w, i, p, xs, hl, hd, hfr, hq)))
      +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hX = U.hdv(M.clean(p), NS, c0, F1s)
      +hY = F28.hq(M.clean(p), F17.ilook(im, i), NS, c0)
      +hok1 = F11.ANDT(Bool.pick(Bool, F22.is_dev(nn), hX, hY), U.hoku(hl, im, ns, NS, c0, F1s),
        U.PKT(F22.is_dev(nn), hX, hY, hv, U.HDV_NEW(p, cs, n, NS, c0, td, dm, K, r, st, hpc, hcn, htr, htd, hk, hfrn, hsd)),
        U.HOKU_SHIFT(hl, im, ns, NS, c0, td, n, i, r, st, V.U1(hl, NS, im, ns, c0, F0, hL)))
      +g1 = V.GU_MK(hl1, NS, dfs, ans, dp, dpp, im, ns, c0, F1s, eu, eg, hok1, S.IMH_GROW(im, hl, M.Hl{i, p, l}, V.U2(hl, NS, im, ns, c0, F0, hL)),
        V.U3(hl, NS, im, ns, c0, F0, hL), V.U4(hl, NS, im, ns, c0, F0, hL),
        V.GU_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi), V.GU_O(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi))
      +hE1 = U.HKU_DEV(hl, im, NS, ns, us, gs, eu, eg, i, p, l, hv, hE)
      +tE = Equal.trans(Bool, F39.ta(Vv, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), Vv, E, eV),
        F39.TA_ND(nn, w, i, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hq, hpc, htr, htd, hk, hw))
      V.SOU_DEV(g, n, i, r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st, hv, tE,
        ihr(Vv, T, td, dm, K, st, hksr, hvp, hac, htr, htd, habr, hsd, V.GU_HL(F21A.va_hl(Vv), hl1, T, ns, c0, F1s, eu, eg, hlE, g1),
          V.EQ_HLU(F21A.va_hl(Vv), hl1, im, NS, ns, us, gs, eu, eg, hlE, hE1), hF,
          S.XRV(Vv, E, X0, Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, s)))
    case Some{+q}:
      +ns = Fs.nodes(w)
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +ht = U.HENT_D(q, i, im, ns, NS, c0, F0, hv, U.HOKU_FIND(hl, i, q, im, ns, NS, c0, F0, V.U1(hl, NS, im, ns, c0, F0, hL), hq))
      DEV.lk(g, n, i, q, r, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, st, hv, hq, hcn, hksr, habr, hvp, hac, htr, htd, hk, hsd,
        hgi, hE, hF, hr, hw, hs, U.LKU.a(M.clean(q), q, NS, c0, F0, {==}, ht), ihr)

# A non-device, non-directory kid
# -------------------------------

# seen before at q: a hard link to q's image
def LKU.go(+g: Nat, +n: String, +i: Nat, +q: String, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    lk: F30.LKS(q, i, im, NS, c0))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match lk:
    case (+tcs, (+tq, (+j, (+ec, (+ej, (+hc, (+et, (+hdq, (+hkq, (+hjd, +hjf)))))))))):
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +X = M.n_addkid(M.nget(NS, td), tn, Fs.Kid{n, j})
      +NS1 = M.nset(NS, td, X)
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +F1s = {U.Fr{td, r} <> st : List<&2, U.Fr>}
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +Vv = S.KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = S.VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      s = F30.STEP_LINK(nn, w, i, q, pre, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, tcs, tq, j, hd, hfr, hf, hvp, hac, hcn, htr, htd, hk,
        ec, hc, et, hdq, hkq, hjd, hjf, hs)
      +hlE = Equal.trans(List<&2, M.Hl>, F21A.va_hl(Vv), F21A.va_hl(E), hl, Equal.cong(M.Va, List<&2, M.Hl>, z => F21A.va_hl(z), Vv, E, eV),
        Equal.trans(List<&2, M.Hl>, F21A.va_hl(E), F30.vhl(E), hl, Equal.sym(List<&2, M.Hl>, F30.vhl(E), F21A.va_hl(E), S.VHL_EQ(E)), F30.HL_LK(nn, w, i, q, p, xs, hl, hd, hfr, hf)))
      +hdt = S.DT(NS, td, dm, K, htd)
      +hlt = F4.ND_LT(NS, td, hdt)
      +b = Equal.trans(Fs.Node, M.nget(NS1, td), X, Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, j})}, F1.ngs_eq(NS, td, X, hlt),
        Equal.cong(Fs.Node, Fs.Node, z => M.n_addkid(z, tn, Fs.Kid{n, j}), M.nget(NS, td), Fs.NDir{dm, K}, htd))
      +c = F27.FR_ADD(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, j, hlt)
      +d = F11.GROWS_ADD(W, td, n, j)
      +e = Equal.trans(Bool, Nat.is_lt(M.nlen(NS1), M.nlen(NS)), Nat.is_lt(M.nlen(NS), M.nlen(NS)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, M.nlen(NS)), M.nlen(NS1), M.nlen(NS), F1.nlen_set(NS, td, X)), S.NLT_R(M.nlen(NS)))
      +hdt1 = Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(NS1, td), Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, j})}, b)
      +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hR = V.GU_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hO = V.GU_O(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hok = V.U1(hl, NS, im, ns, c0, F0, hL)
      +hok1 = U.HOKU_DROP(hl, im, ns, NS1, c0, M.nlen(NS), [], F1s,
        U.HOKU_ADD(hl, im, im, ns, NS, NS1, c0, td, n, i, r, st, [], dm, K, M.m_time(dm, tn), j, F17.IPRE_REFL(im), d, c, htd, b, hok))
      +hO1 = U.AOWN_ADD(ans, NS, NS1, td, dm, K, M.kapp(K, Fs.Kid{n, j}), tn, eu, eg, c, htd, b, F24.ADIR_DFS(dfs, ans, NS, c0, S.G5(NS, dfs, ans, dp, ns, c0, hR)), hO)
      +g1 = V.GU_MK(hl, NS1, dfs, ans, dp, dpp, im, ns, c0, F1s, eu, eg, hok1, V.U2(hl, NS, im, ns, c0, F0, hL),
        S.ITOK_GROW(im, NS, NS1, d, V.U3(hl, NS, im, ns, c0, F0, hL)), V.U4(hl, NS, im, ns, c0, F0, hL), GIR_GROW(NS, NS1, dfs, ans, dp, ns, c0, d, hR), hO1)
      +ndf = S.FR_NDF(NS, NS1, td, c, hdt, hdt1)
      +hE1 = Equal.trans(List<&2, Fs.EKind>, F22.hktu(hl, im, ns, NS1), F22.hktu(hl, im, ns, NS), F22.hksu(hl, ns, us, gs, eu, eg),
        U.HKU_GROW(hl, im, im, ns, NS, NS1, c0, F0, F17.IPRE_REFL(im), ndf, hok), hE)
      +tT = Equal.trans(Bool, F39.ta(Vv, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), Vv, E, eV),
        F39.TA_LK(nn, w, i, q, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hf, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk,
          F39.TMK_LKD(q, cs, n, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, tcs, tq, j, htr, htd, hk, ec, et, hdq, hkq, hjd, hjf), hw))
      (S.TS{NS1, dfs, ans, dp, dpp, im}, (M.m_time(dm, tn), (j, (S.XRV(Vv, E, X0, Fs.World{NS1, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, s), (b, (c, (d, (e,
        (U.ROWU_ND(g, n, i, j, ns, NS1, im, dp, M.nlen(NS), M.nlen(NS1), hv, hd, hfr, ej), (U.ROWDU_ND(g, n, i, j, pre, ns, NS1, dp, dpp, hv, hd), ({==},
        (S.MV_MK(dp, dpp, im, dp, dpp, im, F17.IPRE_REFL(im), F26.PSUB_REFL(dp), F21B.PPSUB_REFL(dp, dpp)),
        (V.GU_HL(F21A.va_hl(Vv), hl, S.TS{NS1, dfs, ans, dp, dpp, im}, ns, c0, F1s, eu, eg, hlE, g1),
        (V.EQ_HLU(F21A.va_hl(Vv), hl, im, NS1, ns, us, gs, eu, eg, hlE, hE1), (hF, tT)))))))))))))))

# a first visit: a new image at the next index, owned by the runner
def NDU.go(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {V.giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0, U.Fr{td, Fs.Kid{n, i} <> r} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(hl, im, Fs.nodes(w), NS) == F22.hksu(hl, Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    nr: F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}))), X0),
      Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, td, n, dfs,
      M.k_own(M.kx(M.ekind(M.nget(Fs.nodes(w), i)), String.append(pre, n), M.acct_name(Fs.users(w), M.m_uid(M.meta_of(M.nget(Fs.nodes(w), i)))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(M.nget(Fs.nodes(w), i))))), eu, eg)))
    -> V.KOU(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, S.TS{NS, dfs, ans, dp, dpp, im}, td, K, r, st):
  match nr:
    case (+N, (r1, (+ek, +hnd))):
      -LH = List<&2, M.Hl>
      -LA = List<&2, Fs.Acct>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +mm = M.meta_of(nn)
      +p = String.append(pre, n)
      +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +NS1 = Fs.nodes(F4.mk(W, td, n, N))
      +L = M.nlen(NS)
      +l = Nat.sub(M.nlink(ns, i), 1n)
      +hl1 = {M.Hl{i, p, l} <> hl : List<&2, M.Hl>}
      +im1 = F17.iapp(im, F13.Ip{i, L})
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +F1s = {U.Fr{td, r} <> st : List<&2, U.Fr>}
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +Vv = S.KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = S.VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      +hlE = Equal.trans(LH, F21A.va_hl(Vv), F21A.va_hl(E), hl1, Equal.cong(M.Va, LH, z => F21A.va_hl(z), Vv, E, eV),
        Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl1, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), S.VHL_EQ(E)), F30.HL_ND(nn, w, i, p, xs, hl, hd, hfr, hf)))
      +hdt = S.DT(NS, td, dm, K, htd)
      +hlt = F4.ND_LT(NS, td, hdt)
      +b = F4.MK_GD(W, td, n, N, dm, K, htd, hlt)
      +c = F27.FR_MK(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, N, hlt)
      +d = F11.GROWS_MK(W, td, n, N)
      +hLT = F4.MK_LT(W, td, n, N)
      +hdt1 = S.DT(NS1, td, M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L}), b)
      +hNL = F4.MK_GL(W, td, n, N, hlt)
      +hnN = Equal.trans(Bool, S.ndnf(M.nget(NS1, L)), S.ndnf(N), True{}, Equal.cong(Fs.Node, Bool, z => S.ndnf(z), M.nget(NS1, L), N, hNL), hnd)
      +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hR = V.GU_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hO = V.GU_O(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +hok = V.U1(hl, NS, im, ns, c0, F0, hL)
      +ilk = F17.ILOOK_NEW(im, i, L, S.IMH_NONE(im, hl, i, V.U2(hl, NS, im, ns, c0, F0, hL), hf))
      +hq = S.HQ_NEW(M.clean(p), F17.ilook(im1, i), cs, n, NS1, c0, td, L, F30.KCL(pre, cs, n, hvp, hac, hcn), ilk, hcn,
        F16.TRES_GROW(cs, NS, NS1, c0, td, d, htr), hdt1, S.KFT(NS1, td, M.m_time(dm, tn), K, n, L, b, hk), hnN)
      +hX = U.hdv(M.clean(p), NS1, c0, F1s)
      +hY = F28.hq(M.clean(p), F17.ilook(im1, i), NS1, c0)
      +hok1 = F11.ANDT(Bool.pick(Bool, F22.is_dev(nn), hX, hY), U.hoku(hl, im1, ns, NS1, c0, F1s), U.PKI(F22.is_dev(nn), hX, hY, hv, hq),
        U.HOKU_DROP(hl, im1, ns, NS1, c0, L, [], F1s,
          U.HOKU_ADD(hl, im, im1, ns, NS, NS1, c0, td, n, i, r, st, [], dm, K, M.m_time(dm, tn), L, F17.IPRE_APP(im, F13.Ip{i, L}), d, c, htd, b, hok)))
      +hO1 = U.AOWN_ADD(ans, NS, NS1, td, dm, K, M.kapp(K, Fs.Kid{n, L}), tn, eu, eg, c, htd, b, F24.ADIR_DFS(dfs, ans, NS, c0, S.G5(NS, dfs, ans, dp, ns, c0, hR)), hO)
      +g1 = V.GU_MK(hl1, NS1, dfs, ans, dp, dpp, im1, ns, c0, F1s, eu, eg, hok1,
        S.IMH_APP(im, hl1, i, L, S.IMH_GROW(im, hl, M.Hl{i, p, l}, V.U2(hl, NS, im, ns, c0, F0, hL)), S.HF_HEAD(hl, i, p, l)),
        S.ITOK_APP(im, NS1, i, L, S.ITOK_GROW(im, NS, NS1, d, V.U3(hl, NS, im, ns, c0, F0, hL)), hnN),
        S.TDIST_APP(im, NS, i, V.U3(hl, NS, im, ns, c0, F0, hL), V.U4(hl, NS, im, ns, c0, F0, hL)),
        GIR_GROW(NS, NS1, dfs, ans, dp, ns, c0, d, hR), hO1)
      +k0 = M.kx(M.ekind(nn), p, M.acct_name(Fs.users(w), M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm)))
      +k1 = M.kx(M.ekind(nn), p, M.acct_name(us, M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm)))
      +hkN = Equal.trans(Fs.EKind, M.ekind(N), M.k_own(k0, eu, eg), M.k_own(F21A.xk(M.ekind(nn), mm, p, us, gs), eu, eg), ek,
        Equal.trans(Fs.EKind, M.k_own(k0, eu, eg), M.k_own(k1, eu, eg), M.k_own(F21A.xk(M.ekind(nn), mm, p, us, gs), eu, eg),
          Equal.cong(LA, Fs.EKind, z => M.k_own(M.kx(M.ekind(nn), p, M.acct_name(z, M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm))), eu, eg), Fs.users(w), us, hU),
          Equal.cong(LA, Fs.EKind, z => M.k_own(M.kx(M.ekind(nn), p, M.acct_name(us, M.m_uid(mm)), M.acct_name(z, M.m_gid(mm))), eu, eg), Fs.groups(w), gs, hG)))
      +hdN = F1.nott(M.is_dir(N), F1.andl(Bool.not(M.is_dir(N)), Bool.not(M.is_free(N)), hnd))
      +ndf = S.FR_NDF(NS, NS1, td, c, hdt, hdt1)
      +hE1 = U.HKU_PUSH(hl, im, im1, NS, NS1, ns, us, gs, eu, eg, i, p, l, L, N, hv, ilk, hNL, hdN, hkN,
        U.HKU_GROW(hl, im, im1, ns, NS, NS1, c0, F0, F17.IPRE_APP(im, F13.Ip{i, L}), ndf, hok), hE)
      +tT = Equal.trans(Bool, F39.ta(Vv, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), Vv, E, eV),
        F39.TA_ND(nn, w, i, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hf, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk, hw))
      (S.TS{NS1, dfs, ans, dp, dpp, im1}, (M.m_time(dm, tn), (L, (S.XRV(Vv, E, X0, Fs.World{NS1, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, r1), (b, (c, (d, (S.LT_NLT(L, M.nlen(NS1), hLT),
        (U.ROWU_ND(g, n, i, L, ns, NS1, im1, dp, L, M.nlen(NS1), hv, hd, hfr, ilk), (U.ROWDU_ND(g, n, i, L, pre, ns, NS1, dp, dpp, hv, hd), ({==},
        (S.MV_MK(dp, dpp, im, dp, dpp, im1, F17.IPRE_APP(im, F13.Ip{i, L}), F26.PSUB_REFL(dp), F21B.PPSUB_REFL(dp, dpp)),
        (V.GU_HL(F21A.va_hl(Vv), hl1, S.TS{NS1, dfs, ans, dp, dpp, im1}, ns, c0, F1s, eu, eg, hlE, g1),
        (V.EQ_HLU(F21A.va_hl(Vv), hl1, im1, NS1, ns, us, gs, eu, eg, hlE, hE1), (hF, tT)))))))))))))))
