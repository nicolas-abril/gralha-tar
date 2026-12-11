# SIMU: the extraction simulates the source walk, not as root.
# Part C: one kid (device, link, first visit, directory) and the walk.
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
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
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
      V.SOU_DEV(g, n, i, r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st, hv,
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
      V.SOU_DEV(g, n, i, r, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st, hv,
        ihr(Vv, T, td, dm, K, st, hksr, hvp, hac, htr, htd, habr, hsd, V.GU_HL(F21A.va_hl(Vv), hl1, T, ns, c0, F1s, eu, eg, hlE, g1),
          V.EQ_HLU(F21A.va_hl(Vv), hl1, im, NS, ns, us, gs, eu, eg, hlE, hE1), hF,
          S.XRV(Vv, E, X0, Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, s)))
    case Some{+q}:
      +ns = Fs.nodes(w)
      +F0 = {U.Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, U.Fr>}
      +hL = V.GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, F0, eu, eg, hgi)
      +ht = U.HENT_D(q, i, im, ns, NS, c0, F0, hv, U.HOKU_FIND(hl, i, q, im, ns, NS, c0, F0, V.U1(hl, NS, im, ns, c0, F0, hL), hq))
      DEV.lk(g, n, i, q, r, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, st, hv, hq, hcn, hksr, habr, hvp, hac, htr, htd, hk, hsd,
        hgi, hE, hF, hs, U.LKU.a(M.clean(q), q, NS, c0, F0, {==}, ht), ihr)
