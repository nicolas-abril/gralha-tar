# SIMU: the extraction simulates the source walk, not as root.
# Part B: the state, its invariants, and a level built from its kids
# (devices skipped). The memory invariant hoku sees the open directory
# frames: a level over kids ks into td runs at Fr{td, ks} <> st and ends
# at st.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm21a.bend as F21A
import ./fsm21c.bend as F21C
import ./fsm22.bend as F22
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm27.bend as F27
import ./fsm28.bend as F28
import ./fsm32.bend as S
import ./fsm34.bend as U
import ./fsm39.bend as F39
import ../../bend2-libs/u64/u64.bend as U64

# The invariants
# --------------

def GILU(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>) -> Bool:
  Bool.and(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)))

def giu(+hl: List<&2, M.Hl>, T: S.TS, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32) -> Bool:
  match T:
    case S.TS{+NS, +dfs, +ans, +dp, dpp, +im}:
      Bool.and(Bool.and(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0)), U.aown(ans, NS, eu, eg))

def GU_MK(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +h1: {U.hoku(hl, im, ns, NS, c0, st) == True{} : Bool}, +h2: {S.imh(im, hl) == True{} : Bool}, +h3: {S.itok(im, NS) == True{} : Bool}, +h4: {F19.tdist(im) == True{} : Bool},
    +hR: {S.GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}, +hO: {U.aown(ans, NS, eu, eg) == True{} : Bool})
    -> {giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, ns, c0, st, eu, eg) == True{} : Bool}:
  F11.ANDT(Bool.and(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0)), U.aown(ans, NS, eu, eg),
    F11.ANDT(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0),
      F11.ANDT(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)),
        F11.ANDT(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl), h1, h2), F11.ANDT(S.itok(im, NS), F19.tdist(im), h3, h4)), hR), hO)

def GU_L(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +h: {giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, ns, c0, st, eu, eg) == True{} : Bool}) -> {GILU(hl, NS, im, ns, c0, st) == True{} : Bool}:
  F1.andl(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0), F1.andl(Bool.and(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0)), U.aown(ans, NS, eu, eg), h))

def GU_R(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +h: {giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, ns, c0, st, eu, eg) == True{} : Bool}) -> {S.GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}:
  F1.andr(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0), F1.andl(Bool.and(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0)), U.aown(ans, NS, eu, eg), h))

def GU_O(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +h: {giu(hl, S.TS{NS, dfs, ans, dp, dpp, im}, ns, c0, st, eu, eg) == True{} : Bool}) -> {U.aown(ans, NS, eu, eg) == True{} : Bool}:
  F1.andr(Bool.and(GILU(hl, NS, im, ns, c0, st), S.GIR(NS, dfs, ans, dp, ns, c0)), U.aown(ans, NS, eu, eg), h)

def U1(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>,
    +h: {GILU(hl, NS, im, ns, c0, st) == True{} : Bool}) -> {U.hoku(hl, im, ns, NS, c0, st) == True{} : Bool}:
  F1.andl(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl), F1.andl(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)), h))

def U2(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>,
    +h: {GILU(hl, NS, im, ns, c0, st) == True{} : Bool}) -> {S.imh(im, hl) == True{} : Bool}:
  F1.andr(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl), F1.andl(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)), h))

def U3(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>,
    +h: {GILU(hl, NS, im, ns, c0, st) == True{} : Bool}) -> {S.itok(im, NS) == True{} : Bool}:
  F1.andl(S.itok(im, NS), F19.tdist(im), F1.andr(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)), h))

def U4(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>,
    +h: {GILU(hl, NS, im, ns, c0, st) == True{} : Bool}) -> {F19.tdist(im) == True{} : Bool}:
  F1.andr(S.itok(im, NS), F19.tdist(im), F1.andr(Bool.and(U.hoku(hl, im, ns, NS, c0, st), S.imh(im, hl)), Bool.and(S.itok(im, NS), F19.tdist(im)), h))

# the memory part with another frame stack (same state otherwise)
def GU_ST(+hl: List<&2, M.Hl>, T: S.TS, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +st2: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +h: {giu(hl, T, ns, c0, st, eu, eg) == True{} : Bool},
    f: @+NS: List<&2, Fs.Node> -> @+im: List<&2, F13.Ip> -> @+e: {U.hoku(hl, im, ns, NS, c0, st) == True{} : Bool} -> {U.hoku(hl, im, ns, NS, c0, st2) == True{} : Bool})
    -> {giu(hl, T, ns, c0, st2, eu, eg) == True{} : Bool}:
  match T:
    case S.TS{+NS, +dfs, +ans, +dp, +dpp, +im}:
      +hL = GU_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, st, eu, eg, h)
      GU_MK(hl, NS, dfs, ans, dp, dpp, im, ns, c0, st2, eu, eg, f(NS, im, U1(hl, NS, im, ns, c0, st, hL)), U2(hl, NS, im, ns, c0, st, hL), U3(hl, NS, im, ns, c0, st, hL), U4(hl, NS, im, ns, c0, st, hL),
        GU_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, st, eu, eg, h), GU_O(hl, NS, dfs, ans, dp, dpp, im, ns, c0, st, eu, eg, h))

def GU_HL(+a: List<&2, M.Hl>, +b: List<&2, M.Hl>, +T: S.TS, +ns: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, U.Fr>, +eu: U32, +eg: U32,
    +e: {a == b : List<&2, M.Hl>}, +h: {giu(b, T, ns, c0, st, eu, eg) == True{} : Bool}) -> {giu(a, T, ns, c0, st, eu, eg) == True{} : Bool}:
  Equal.trans(Bool, giu(a, T, ns, c0, st, eu, eg), giu(b, T, ns, c0, st, eu, eg), True{}, Equal.cong(List<&2, M.Hl>, Bool, z => giu(z, T, ns, c0, st, eu, eg), a, b, e), h)

def EQ_HLU(+a: List<&2, M.Hl>, +b: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +e: {a == b : List<&2, M.Hl>}, +h: {F22.hktu(b, im, ns, NS) == F22.hksu(b, ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {F22.hktu(a, im, ns, NS) == F22.hksu(a, ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
  -LE = List<&2, Fs.EKind>
  -LH = List<&2, M.Hl>
  Equal.trans(LE, F22.hktu(a, im, ns, NS), F22.hktu(b, im, ns, NS), F22.hksu(a, ns, us, gs, eu, eg), Equal.cong(LH, LE, z => F22.hktu(z, im, ns, NS), a, b, e),
    Equal.trans(LE, F22.hktu(b, im, ns, NS), F22.hksu(b, ns, us, gs, eu, eg), F22.hksu(a, ns, us, gs, eu, eg), h, Equal.cong(LH, LE, z => F22.hksu(z, ns, us, gs, eu, eg), b, a, Equal.sym(LH, a, b, e))))

# What a walk segment leaves (SOB with giu at stack st and the runner's kinds)
# ---------------------------------------------------------------------------

def SOBU(+V: M.Va, +A0: M.Va, +X0: M.Xs, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +T2: S.TS, +td: Nat, +dm2: Fs.Meta, +KK: List<&2, Fs.Kid>, +RK: Bool, +RD: Bool, +SR: Bool, +ns: List<&2, Fs.Node>, +st: List<&2, U.Fr>) -> Type:
  Sigma<&1, &1, F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), Fs.World{S.tN(T2), r, c0, us, gs, eu, eg, um, tn}, S.tD(T2)), a =>
  Sigma<&1, &1, {M.nget(S.tN(T2), td) == Fs.NDir{dm2, KK} : Fs.Node}, b =>
  Sigma<&1, &1, {F14.ntake(M.nlen(S.tN(T)), S.tN(T2)) == M.nset(S.tN(T), td, M.nget(S.tN(T2), td)) : List<&2, Fs.Node>}, c =>
  Sigma<&1, &1, {F11.grows(S.tN(T), S.tN(T2)) == True{} : Bool}, d =>
  Sigma<&1, &1, {Nat.is_lt(M.nlen(S.tN(T2)), M.nlen(S.tN(T))) == False{} : Bool}, e =>
  Sigma<&1, &1, {RK == True{} : Bool}, f =>
  Sigma<&1, &1, {RD == True{} : Bool}, g =>
  Sigma<&1, &1, {SR == True{} : Bool}, h =>
  Sigma<&1, &1, {S.mv(T, T2) == True{} : Bool}, i =>
  Sigma<&1, &1, {giu(F21A.va_hl(V), T2, ns, c0, st, eu, eg) == True{} : Bool}, j =>
  Sigma<&1, &1, {F22.hktu(F21A.va_hl(V), S.tI(T2), ns, S.tN(T2)) == F22.hksu(F21A.va_hl(V), ns, us, gs, eu, eg) : List<&2, Fs.EKind>}, k =>
  Sigma<&1, &1, {F25.dfx(S.tD(T2)) == F25.dfy(S.tP(T2), S.tQ(T2), ns, us, gs) : List<&2, M.Df>}, l =>
  {F39.ta(V, X0) == F39.ta(A0, X0) : Bool}>>>>>>>>>>>>

def SOU(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>) -> Type:
  Sigma<&1, &1, S.TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, List<&2, Fs.Kid>, kt =>
    SOBU(M.vw(f, ks, False{}, w, pre, As), As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, F26.kcat(K, kt),
      F22.krelu(f, ks, kt, Fs.nodes(w), S.tN(T2), S.tI(T2), S.tP(T2), M.nlen(S.tN(T)), M.nlen(S.tN(T2))),
      F22.kdpu(f, ks, kt, pre, Fs.nodes(w), S.tN(T2), S.tP(T2), S.tQ(T2)), Bool.or(Bool.not(U.srt(F24.knm(ks))), U.srt(F24.knm(kt))), Fs.nodes(w), st)>>>

def KOU(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +K: List<&2, Fs.Kid>, +rk: List<&2, Fs.Kid>, +st: List<&2, U.Fr>) -> Type:
  Sigma<&1, &1, S.TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, Nat, j =>
    SOBU(S.KV(g, n, i, w, pre, As), As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, M.kapp(K, Fs.Kid{n, j}),
      F22.krelu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], Fs.nodes(w), S.tN(T2), S.tI(T2), S.tP(T2), M.nlen(S.tN(T)), M.nlen(S.tN(T2))),
      F22.kdpu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, Fs.nodes(w), S.tN(T2), S.tP(T2), S.tQ(T2)), True{}, Fs.nodes(w), U.Fr{td, rk} <> st)>>>

def SIHU(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64) -> Type:
  @+As: M.Va -> @+T: S.TS -> @+td: Nat -> @+dm: Fs.Meta -> @+K: List<&2, Fs.Kid> -> @+st: List<&2, U.Fr> ->
  @+hks: {M.kids_ok(ks, Fs.nodes(w)) == True{} : Bool} ->
  @+hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps} -> @+hac: {F7.all_cn(cs) == True{} : Bool} ->
  @+htr: {F16.tres(cs, S.tN(T), c0) == Some{td} : Maybe<&2, Nat>} -> @+htd: {M.nget(S.tN(T), td) == Fs.NDir{dm, K} : Fs.Node} ->
  @+hab: {F28.kabs(ks, K) == True{} : Bool} -> @+hsd: {U.sdlt(st, td) == True{} : Bool} ->
  @+hgi: {giu(F21A.va_hl(As), T, Fs.nodes(w), c0, U.Fr{td, ks} <> st, eu, eg) == True{} : Bool} ->
  @+hE: {F22.hktu(F21A.va_hl(As), S.tI(T), Fs.nodes(w), S.tN(T)) == F22.hksu(F21A.va_hl(As), Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>} ->
  @+hF: {F25.dfx(S.tD(T)) == F25.dfy(S.tP(T), S.tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>} ->
  @hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{S.tN(T), r, c0, us, gs, eu, eg, um, tn}, S.tD(T)) ->
  SOU(f, ks, w, pre, As, X0, r, c0, us, gs, eu, eg, um, tn, T, td, K, st)

# The base cases and a kid followed by the rest
# ---------------------------------------------

def SOU_B(+f: Nat, +ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hk: {F22.krelu(f, ks, [], Fs.nodes(w), S.tN(T), S.tI(T), S.tP(T), M.nlen(S.tN(T)), M.nlen(S.tN(T))) == True{} : Bool},
    +hd: {F22.kdpu(f, ks, [], pre, Fs.nodes(w), S.tN(T), S.tP(T), S.tQ(T)) == True{} : Bool},
    +htd: {M.nget(S.tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hgi: {giu(F21A.va_hl(As), T, Fs.nodes(w), c0, U.Fr{td, ks} <> st, eu, eg) == True{} : Bool},
    +hE: {F22.hktu(F21A.va_hl(As), S.tI(T), Fs.nodes(w), S.tN(T)) == F22.hksu(F21A.va_hl(As), Fs.nodes(w), us, gs, eu, eg) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(S.tD(T)) == F25.dfy(S.tP(T), S.tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{S.tN(T), r, c0, us, gs, eu, eg, um, tn}, S.tD(T)))
    -> Sigma<&1, &1, S.TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, List<&2, Fs.Kid>, kt =>
    SOBU(As, As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, F26.kcat(K, kt),
      F22.krelu(f, ks, kt, Fs.nodes(w), S.tN(T2), S.tI(T2), S.tP(T2), M.nlen(S.tN(T)), M.nlen(S.tN(T2))),
      F22.kdpu(f, ks, kt, pre, Fs.nodes(w), S.tN(T2), S.tP(T2), S.tQ(T2)), Bool.or(Bool.not(U.srt(F24.knm(ks))), U.srt(F24.knm(kt))), Fs.nodes(w), st)>>>:
  +b = Equal.trans(Fs.Node, M.nget(S.tN(T), td), Fs.NDir{dm, K}, Fs.NDir{dm, F26.kcat(K, [])}, htd,
    Equal.cong(List<&2, Fs.Kid>, Fs.Node, z => Fs.NDir{dm, z}, K, F26.kcat(K, []), Equal.sym(List<&2, Fs.Kid>, F26.kcat(K, []), K, F26.KCAT_NIL(K))))
  +ns = Fs.nodes(w)
  +hl = F21A.va_hl(As)
  +g2 = GU_ST(hl, T, ns, c0, U.Fr{td, ks} <> st, st, eu, eg, hgi, +NS => +im => +e => U.HOKU_DROP(hl, im, ns, NS, c0, td, ks, st, e))
  (T, (dm, ([], (hs, (b, (F27.FR_REFL(S.tN(T), td), (F11.GROWS_REFL(S.tN(T)), (S.NLT_R(M.nlen(S.tN(T))), (hk, (hd, (F18.ORT2(Bool.not(U.srt(F24.knm(ks))), True{}, {==}), (S.MV_REFL(T), (g2, (hE, (hF, {==})))))))))))))))

def SCU.c(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +T2: S.TS, +td: Nat, +K: List<&2, Fs.Kid>, +j: Nat, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hlt: {Nat.is_lt(td, M.nlen(S.tN(T))) == True{} : Bool},
    +c1: {F14.ntake(M.nlen(S.tN(T)), S.tN(T2)) == M.nset(S.tN(T), td, M.nget(S.tN(T2), td)) : List<&2, Fs.Node>},
    +d1: {F11.grows(S.tN(T), S.tN(T2)) == True{} : Bool},
    +e1: {Nat.is_lt(M.nlen(S.tN(T2)), M.nlen(S.tN(T))) == False{} : Bool},
    +f1: {F22.krelu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], Fs.nodes(w), S.tN(T2), S.tI(T2), S.tP(T2), M.nlen(S.tN(T)), M.nlen(S.tN(T2))) == True{} : Bool},
    +g1: {F22.kdpu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, Fs.nodes(w), S.tN(T2), S.tP(T2), S.tQ(T2)) == True{} : Bool},
    +mv1: {S.mv(T, T2) == True{} : Bool},
    +t1: {F39.ta(S.KV(g, n, i, w, pre, As), X0) == F39.ta(As, X0) : Bool},
    so: SOU(1n+g, r, w, pre, S.KV(g, n, i, w, pre, As), X0, rr, c0, us, gs, eu, eg, um, tn, T2, td, M.kapp(K, Fs.Kid{n, j}), st))
    -> SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st):
  match so:
    case (+T3, (+dm3, (+kt, (a3, (+b3, (+c3, (+d3, (+e3, (+f3, (+g3, (+h3, (+mv3, (+gi3, (+hE3, (+hF3, +hT3))))))))))))))):
      -LK = List<&2, Fs.Kid>
      +ns = Fs.nodes(w)
      +N = S.tN(T)
      +N2 = S.tN(T2)
      +N3 = S.tN(T3)
      +A = M.nlen(N)
      +A2 = M.nlen(N2)
      +A3 = M.nlen(N3)
      +x = {Fs.Kid{n, i} : Fs.Kid}
      +y = {Fs.Kid{n, j} : Fs.Kid}
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +D = F22.is_dev(nn)
      +b = Equal.trans(Fs.Node, M.nget(N3, td), Fs.NDir{dm3, F26.kcat(M.kapp(K, y), kt)}, Fs.NDir{dm3, F26.kcat(K, y <> kt)}, b3,
        Equal.cong(LK, Fs.Node, z => Fs.NDir{dm3, z}, F26.kcat(M.kapp(K, y), kt), F26.kcat(K, y <> kt), F26.KCAT_KAPP(K, y, kt)))
      +hs2 = F27.FR_SL(N2, N3, td, A, A2, hlt, S.NLT_R(A2), c3)
      +rk3 = F21C.KRELU_WIDEN(1n+g, [x], [y], ns, N3, S.tI(T3), S.tP(T3), A, A2, A, A3, S.NLT_R(A), e3,
        F21C.KRELU_TR2(1n+g, [x], [y], ns, N2, N3, S.tI(T2), S.tI(T3), S.tP(T2), S.tP(T3), A, A2, hs2, S.MV_I(T2, T3, mv3), S.MV_P(T2, T3, mv3), f1))
      +P = Bool.pick(Bool, M.is_dir(nn), Bool.and(F18.kd0(j, N3, A, A3, S.tP(T3), i), F22.krelu(g, M.subkids(nn), M.kids_of(M.nget(N3, j)), ns, N3, S.tI(T3), S.tP(T3), A, A3)), F18.knd(i, j, ns, S.tI(T3)))
      +X = Bool.and(String.eq(n, n), P)
      +E0 = F22.krelu(1n+g, [], [], ns, N3, S.tI(T3), S.tP(T3), A, A3)
      +hx = F1.andl(X, E0, U.PKE(D, F22.krelu(1n+g, [], [y], ns, N3, S.tI(T3), S.tP(T3), A, A3), Bool.and(X, E0), hv, rk3))
      +rr3 = F21C.KRELU_WIDEN(1n+g, r, kt, ns, N3, S.tI(T3), S.tP(T3), A2, A3, A, A3, e1, S.NLT_R(A3), f3)
      +kd3 = F21C.KDPU_TR2(1n+g, [x], [y], pre, ns, N2, N3, S.tP(T2), S.tQ(T2), S.tP(T3), S.tQ(T3), S.tI(T2), S.tP(T2), A, A2, hs2, S.MV_Q(T2, T3, mv3), f1, g1)
      +Pd = Bool.pick(Bool, M.is_dir(nn), Bool.and(F21A.ppm(S.tP(T3), S.tQ(T3), i, j, p), F22.kdpu(g, M.subkids(nn), M.kids_of(M.nget(N3, j)), String.append(p, "/"), ns, N3, S.tP(T3), S.tQ(T3))), True{})
      +D0 = F22.kdpu(1n+g, [], [], pre, ns, N3, S.tP(T3), S.tQ(T3))
      +hpd = F1.andl(Pd, D0, U.PKE(D, F22.kdpu(1n+g, [], [y], pre, ns, N3, S.tP(T3), S.tQ(T3)), Bool.and(Pd, D0), hv, kd3))
      +RK = F22.krelu(1n+g, r, kt, ns, N3, S.tI(T3), S.tP(T3), A, A3)
      +RD = F22.kdpu(1n+g, r, kt, pre, ns, N3, S.tP(T3), S.tQ(T3))
      (T3, (dm3, (y <> kt, (a3, (b, (F27.FR_TR(N, N2, N3, td, e1, c1, c3), (F11.GROWS_TR(N, N2, N3, d1, d3), (S.NLT_TR(A, A2, A3, e1, e3),
        (U.PKI(D, F22.krelu(1n+g, r, y <> kt, ns, N3, S.tI(T3), S.tP(T3), A, A3), Bool.and(X, RK), hv, F11.ANDT(X, RK, hx, rr3)),
        (U.PKI(D, F22.kdpu(1n+g, r, y <> kt, pre, ns, N3, S.tP(T3), S.tQ(T3)), Bool.and(Pd, RD), hv, F11.ANDT(Pd, RD, hpd, g3)),
        (U.SR_ND(g, n, r, kt, ns, N3, S.tI(T3), S.tP(T3), A2, A3, f3, h3), (S.MV_TR(T, T2, T3, mv1, mv3), (gi3, (hE3, (hF3, Equal.trans(Bool, F39.ta(M.vw(1n+g, r, False{}, w, pre, S.KV(g, n, i, w, pre, As)), X0), F39.ta(S.KV(g, n, i, w, pre, As), X0), F39.ta(As, X0), hT3, t1))))))))))))))))

def SIMU_CONS(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hksr: {M.kids_ok(r, Fs.nodes(w)) == True{} : Bool},
    +hfr: {M.kfresh(r, n) == True{} : Bool}, +habr: {F28.kabs(r, K) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, S.tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +hlt: {Nat.is_lt(td, M.nlen(S.tN(T))) == True{} : Bool},
    +hsd: {U.sdlt(st, td) == True{} : Bool},
    ko: KOU(g, n, i, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, r, st),
    ih: SIHU(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st):
  match ko:
    case (+T2, (+dm2, (+j, (a, (+b, (+c, (+d, (+e, (+f, (+gg, (+h, (+mv1, (+hgi, (+hE, (+hF, +hT))))))))))))))):
      SCU.c(g, n, i, r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, T2, td, K, j, st, hv, hlt, c, d, e, f, gg, mv1, hT,
        ih(S.KV(g, n, i, w, pre, As), T2, td, dm2, M.kapp(K, Fs.Kid{n, j}), st, hksr, hvp, hac,
          F16.TRES_GROW(cs, S.tN(T), S.tN(T2), c0, td, d, htr), b, F28.KABS_APP(r, K, n, j, hfr, habr), hsd, hgi, hE, hF, a))

# a device kid: its walk step leaves the target as it was; rows skip it
def SOU_DEV(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: S.TS, +td: Nat, +K: List<&2, Fs.Kid>, +st: List<&2, U.Fr>,
    +hv: {F22.is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool},
    +t1: {F39.ta(S.KV(g, n, i, w, pre, As), X0) == F39.ta(As, X0) : Bool},
    so: SOU(1n+g, r, w, pre, S.KV(g, n, i, w, pre, As), X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st))
    -> SOU(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K, st):
  match so:
    case (+T3, (+dm3, (+kt, (a3, (+b3, (+c3, (+d3, (+e3, (+f3, (+g3, (+h3, (+mv3, (+gi3, (+hE3, (+hF3, +hT3))))))))))))))):
      +ns = Fs.nodes(w)
      +N3 = S.tN(T3)
      (T3, (dm3, (kt, (a3, (b3, (c3, (d3, (e3,
        (U.KRU_DEV(g, n, i, r, kt, ns, N3, S.tI(T3), S.tP(T3), M.nlen(S.tN(T)), M.nlen(N3), hv, f3),
        (U.KDU_DEV(g, n, i, r, kt, pre, ns, N3, S.tP(T3), S.tQ(T3), hv, g3),
        (U.SR_DEV(n, r, kt, h3), (mv3, (gi3, (hE3, (hF3, Equal.trans(Bool, F39.ta(M.vw(1n+g, r, False{}, w, pre, S.KV(g, n, i, w, pre, As)), X0), F39.ta(S.KV(g, n, i, w, pre, As), X0), F39.ta(As, X0), hT3, t1))))))))))))))))
