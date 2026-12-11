# The simulation's one-kid steps over a literal target World: the walk's
# next entry (a source kid Kid{n, i} at path pre ++ n, its directory's
# image td holding kids K that lack n) is one x_ent of the extraction
# state; each step gives the new state (an XR), the node made, and the
# facts SIM needs about the new target nodes.
# STEP_DIR: a directory (mkdirat; its metadata deferred, as shown: kx'd).
# STEP_ND: a first visit of a non-directory (by kind; as root the new node's
# kind is the entry's: ekind(N) == kx(ekind o, p, un, gn)).
# STEP_LINK: a non-directory seen before at q (hard link to q's image).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm10.bend as F10
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm15.bend as F15
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm20.bend as F20
import ./fsm26.bend as F26
import ./fsm28.bend as F28
import ./fsm29.bend as F29
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# The state as an XR
# ------------------

# an XR state is Xs{Ps{W, fds}, dfs} for its own descriptors
def XR_XS(+x: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, r: F6.XR(x, W, dfs)) -> {x == M.Xs{M.Ps{W, M.ps_fds(F6.xps(x))}, dfs} : M.Xs}:
  match r:
    case (+hw, +hd):
      +F = M.ps_fds(F6.xps(x))
      +e1 = Equal.trans(M.Xs, x, M.Xs{F6.xps(x), F6.xdf(x)}, M.Xs{M.Ps{M.ps_w(F6.xps(x)), F}, F6.xdf(x)}, F6.XS_ETA(x),
        Equal.cong(M.Ps, M.Xs, z => M.Xs{z, F6.xdf(x)}, F6.xps(x), M.Ps{M.ps_w(F6.xps(x)), F}, F6.PS_ETA(F6.xps(x))))
      +e2 = Equal.cong(Fs.World, M.Xs, z => M.Xs{M.Ps{z, F}, F6.xdf(x)}, F6.xw(x), W, hw)
      +e3 = Equal.cong(List<&2, M.Df>, M.Xs, z => M.Xs{M.Ps{W, F}, z}, F6.xdf(x), dfs, hd)
      Equal.trans(M.Xs, x, M.Xs{M.Ps{F6.xw(x), F}, F6.xdf(x)}, M.Xs{M.Ps{W, F}, dfs}, e1,
        Equal.trans(M.Xs, M.Xs{M.Ps{F6.xw(x), F}, F6.xdf(x)}, M.Xs{M.Ps{W, F}, F6.xdf(x)}, M.Xs{M.Ps{W, F}, dfs}, e2, e3))

# rewrite an XR's world
def XR_W(+x: M.Xs, +W1: Fs.World, +W2: Fs.World, +dfs: List<&2, M.Df>, +e: {W1 == W2 : Fs.World}, r: F6.XR(x, W1, dfs)) -> F6.XR(x, W2, dfs):
  match r:
    case (+hw, +hd):
      (Equal.trans(Fs.World, F6.xw(x), W1, W2, hw, e), hd)

# the walk's new head entry X after xs, from the state at xs
def XR_SNOC(+X: Fs.Xe, +xs: List<&2, Fs.Xe>, +X0: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, r: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), W, dfs))
    -> {M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0) == M.x_ent(X, M.Xs{M.Ps{W, M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))}, dfs}) : M.Xs}:
  +x = M.x_all(List.reverse(&2, Fs.Xe, xs), X0)
  +S = {M.Xs{M.Ps{W, M.ps_fds(F6.xps(x))}, dfs} : M.Xs}
  Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, x), M.x_ent(X, S), F10.XA_SNOC(X, xs, X0),
    Equal.cong(M.Xs, M.Xs, z => M.x_ent(X, z), x, S, XR_XS(x, W, dfs, r)))

# Path facts of a kid
# -------------------

# p = pre ++ n cleans to cs ++ [n]
def KCL(+pre: String, +cs: List<&2, String>, +n: String,
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps},
    +hac: {F7.all_cn(cs) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool})
    -> {M.clean(String.append(pre, n)) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}:
  F7.CLEAN_P(String.append(pre, n), cs, n, F7.COMPS_P(pre, cs, n, hcn, F16.VPD_VP(pre, cs, hvp)), hac, hcn)

# the entry's directory chain reaches td
def KCP(+cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>})
    -> F3.CP(M.sinit(M.sapp(cs, [n])), NS, c0, td):
  F11.CPB_CP(M.sinit(M.sapp(cs, [n])), NS, c0, td,
    Equal.trans(Bool, F11.cpb(M.sinit(M.sapp(cs, [n])), NS, c0, td), F11.cpb(cs, NS, c0, td), True{},
      Equal.cong(List<&2, String>, Bool, z => F11.cpb(z, NS, c0, td), M.sinit(M.sapp(cs, [n])), cs, F7.SINIT_SNOC(cs, n)),
      F16.TRES_CPB(cs, NS, c0, td, htr)))

def KSL_KF(+cs: List<&2, String>, +n: String, +K: List<&2, Fs.Kid>, +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>})
    -> {M.kfind(K, M.slast(M.sapp(cs, [n]))) == None{} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, M.kfind(K, M.slast(M.sapp(cs, [n]))), M.kfind(K, n), None{},
    Equal.cong(String, Maybe<&2, Nat>, z => M.kfind(K, z), M.slast(M.sapp(cs, [n])), n, F7.SLAST_SNOC(cs, n)), hk)

def KSL_CN(+cs: List<&2, String>, +n: String, +hcn: {M.cname_ok(n) == True{} : Bool})
    -> {M.cname_ok(M.slast(M.sapp(cs, [n]))) == True{} : Bool}:
  Equal.trans(Bool, M.cname_ok(M.slast(M.sapp(cs, [n]))), M.cname_ok(n), True{},
    Equal.cong(String, Bool, z => M.cname_ok(z), M.slast(M.sapp(cs, [n])), n, F7.SLAST_SNOC(cs, n)), hcn)

def KSL_MK(+W: Fs.World, +td: Nat, +cs: List<&2, String>, +n: String, +N: Fs.Node)
    -> {F4.mk(W, td, M.slast(M.sapp(cs, [n])), N) == F4.mk(W, td, n, N) : Fs.World}:
  Equal.cong(String, Fs.World, z => F4.mk(W, td, z, N), M.slast(M.sapp(cs, [n])), n, F7.SLAST_SNOC(cs, n))

# A directory kid
# ---------------

# the deferred metadata of a directory entry at p (= F21A.dkx(m, p, users w, groups w))
def ddm(+w: Fs.World, +m: Fs.Meta, +p: String) -> Fs.Meta:
  M.zns(m, M.ns_keep(String.append(p, "/"), 53, m, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)), "", 0, 0))

def STEP_DIR(+w: Fs.World, +i: Nat, +m: Fs.Meta, +sks: List<&2, Fs.Kid>, +n: String, +pre: String, +cs: List<&2, String>,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, sks} : Fs.Node},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps},
    +hac: {F7.all_cn(cs) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}))), X0),
         F4.mk(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, n, Fs.NDir{M.new_meta(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, 448), []}),
         M.Df{M.sapp(cs, [n]), ddm(w, m, String.append(pre, n)), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} <> dfs):
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +p = String.append(pre, n)
  +cs2 = M.sapp(cs, [n])
  +un = M.acct_name(Fs.users(w), M.m_uid(m))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
  +X = {Fs.Xe{Fs.Ent{p, Fs.EDir{ddm(w, m, p)}}, un, gn} : Fs.Xe}
  +x = M.x_all(List.reverse(&2, Fs.Xe, xs), X0)
  +F = M.ps_fds(F6.xps(x))
  +N = {Fs.NDir{M.new_meta(W, 448), []} : Fs.Node}
  +dfs2 = {M.Df{cs2, ddm(w, m, p), un, gn} <> dfs : List<&2, M.Df>}
  +e1 = Equal.cong(Fs.Node, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, z, i, p, w, M.Va{xs, hl}))), X0), M.nget(Fs.nodes(w), i), Fs.NDir{m, sks}, hn)
  +e2 = XR_SNOC(X, xs, X0, W, dfs, hs)
  r1 = F6.ENT_DIR(p, ddm(w, m, p), un, gn, W, F, dfs, cs2, td, dm, K, KCL(pre, cs, n, hvp, hac, hcn), KCP(cs, n, NS, c0, td, htr), htd, KSL_KF(cs, n, K, hk), KSL_CN(cs, n, hcn))
  F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}))), X0), M.x_ent(X, M.Xs{M.Ps{W, F}, dfs}), F4.mk(W, td, n, N), dfs2,
    Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}))), X0), M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, M.Xs{M.Ps{W, F}, dfs}), e1, e2),
    XR_W(M.x_ent(X, M.Xs{M.Ps{W, F}, dfs}), F4.mk(W, td, M.slast(cs2), N), F4.mk(W, td, n, N), dfs2, KSL_MK(W, td, cs, n, N), r1))

# A first visit of a non-directory
# --------------------------------

def AN2(+us1: List<&2, Fs.Acct>, +us2: List<&2, Fs.Acct>, +a: U32, +b: U32, +hU: {us1 == us2 : List<&2, Fs.Acct>}, +ha: {a == b : U32})
    -> {M.acct_name(us1, a) == M.acct_name(us2, b) : String}:
  Equal.trans(String, M.acct_name(us1, a), M.acct_name(us2, a), M.acct_name(us2, b),
    Equal.cong(List<&2, Fs.Acct>, String, z => M.acct_name(z, a), us1, us2, hU),
    Equal.cong(U32, String, z => M.acct_name(us2, z), a, b, ha))

def USY(m: Fs.Meta) -> {M.m_uid(M.m_sym(m)) == M.m_uid(m) : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

def GSY(m: Fs.Meta) -> {M.m_gid(M.m_sym(m)) == M.m_gid(m) : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

# as root, the extracted metadata is the entry's (names as W shows them)
def XMR(+W: Fs.World, +m: Fs.Meta, +un: String, +gn: String, +b: Fs.Meta,
    +eu: {un == M.acct_name(Fs.users(W), M.m_uid(m)) : String}, +eg: {gn == M.acct_name(Fs.groups(W), M.m_gid(m)) : String},
    +hr: {M.is_root(W) == True{} : Bool}, +hm: {M.meta_ok(m) == True{} : Bool},
    +hus: {M.accts_ok(Fs.users(W)) == True{} : Bool}, +hgs: {M.accts_ok(Fs.groups(W)) == True{} : Bool})
    -> {F4.xm(W, m, un, gn, True{}, b) == m : Fs.Meta}:
  +u2 = M.acct_name(Fs.users(W), M.m_uid(m))
  +g2 = M.acct_name(Fs.groups(W), M.m_gid(m))
  Equal.trans(Fs.Meta, F4.xm(W, m, un, gn, True{}, b), F4.xm(W, m, u2, g2, True{}, b), m,
    Equal.trans(Fs.Meta, F4.xm(W, m, un, gn, True{}, b), F4.xm(W, m, u2, gn, True{}, b), F4.xm(W, m, u2, g2, True{}, b),
      Equal.cong(String, Fs.Meta, z => F4.xm(W, m, z, gn, True{}, b), un, u2, eu),
      Equal.cong(String, Fs.Meta, z => F4.xm(W, m, u2, z, True{}, b), gn, g2, eg)),
    F15.XM_R(W, m, b, hr, hm, hus, hgs))

def XMS(+W: Fs.World, +m: Fs.Meta, +un: String, +gn: String, +b: Fs.Meta,
    +eu: {un == M.acct_name(Fs.users(W), M.m_uid(m)) : String}, +eg: {gn == M.acct_name(Fs.groups(W), M.m_gid(m)) : String},
    +hr: {M.is_root(W) == True{} : Bool},
    +hus: {M.accts_ok(Fs.users(W)) == True{} : Bool}, +hgs: {M.accts_ok(Fs.groups(W)) == True{} : Bool})
    -> {M.m_sym(F4.xm(W, m, un, gn, False{}, b)) == M.m_sym(m) : Fs.Meta}:
  +u2 = M.acct_name(Fs.users(W), M.m_uid(m))
  +g2 = M.acct_name(Fs.groups(W), M.m_gid(m))
  Equal.trans(Fs.Meta, M.m_sym(F4.xm(W, m, un, gn, False{}, b)), M.m_sym(F4.xm(W, m, u2, g2, False{}, b)), M.m_sym(m),
    Equal.trans(Fs.Meta, M.m_sym(F4.xm(W, m, un, gn, False{}, b)), M.m_sym(F4.xm(W, m, u2, gn, False{}, b)), M.m_sym(F4.xm(W, m, u2, g2, False{}, b)),
      Equal.cong(String, Fs.Meta, z => M.m_sym(F4.xm(W, m, z, gn, False{}, b)), un, u2, eu),
      Equal.cong(String, Fs.Meta, z => M.m_sym(F4.xm(W, m, u2, z, False{}, b)), gn, g2, eg)),
    F26.XM_SYM(W, m, b, hr, hus, hgs))

# the new node's facts and the state after a non-directory's first visit
def NDR(+x: M.Xs, +W: Fs.World, +td: Nat, +n: String, +dfs: List<&2, M.Df>, +k: Fs.EKind) -> Type:
  Sigma<&1, &1, Fs.Node, N => Sigma<&1, &1, F6.XR(x, F4.mk(W, td, n, N), dfs), h => Sigma<&1, &1, {M.ekind(N) == k : Fs.EKind}, e => {Bool.and(Bool.not(M.is_dir(N)), Bool.not(M.is_free(N))) == True{} : Bool}>>>

def NDFIN(+V: M.Va, +X: Fs.Xe, +xs: List<&2, Fs.Xe>, +X0: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, +td: Nat, +cs: List<&2, String>, +n: String, +N: Fs.Node,
    +ev: {M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0) == M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0) : M.Xs},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), W, dfs),
    r1: F6.XR(M.x_ent(X, M.Xs{M.Ps{W, M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))}, dfs}), F4.mk(W, td, M.slast(M.sapp(cs, [n])), N), dfs))
    -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), F4.mk(W, td, n, N), dfs):
  +S = {M.Xs{M.Ps{W, M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))}, dfs} : M.Xs}
  F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_ent(X, S), F4.mk(W, td, n, N), dfs,
    Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, S), ev, XR_SNOC(X, xs, X0, W, dfs, hs)),
    XR_W(M.x_ent(X, S), F4.mk(W, td, M.slast(M.sapp(cs, [n])), N), F4.mk(W, td, n, N), dfs, KSL_MK(W, td, cs, n, N), r1))

def NDK(-T: Type, +h: {True{} == False{} : Bool}) -> T:
  Arr.C1.Bool.clash.tf(T, h)

def STEP_ND.k(o: Fs.Node, +w: Fs.World, +i: Nat, +p: String, +cs: List<&2, String>, +n: String,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hm: {M.meta_ok(M.meta_of(o)) == True{} : Bool},
    +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(M.sapp(cs, [n])), NS, c0, td),
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, M.slast(M.sapp(cs, [n]))) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(M.sapp(cs, [n]))) == True{} : Bool},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, o, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, n, dfs,
         M.kx(M.ekind(o), p, M.acct_name(Fs.users(w), M.m_uid(M.meta_of(o))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(o))))):
  match o:
    case Fs.NDir{m, ks}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      NDK(NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hl}))), X0), W, td, n, dfs, M.kx(Fs.EDir{m}, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)))), hd)
    case Fs.NFree{}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      NDK(NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hl}))), X0), W, td, n, dfs, M.kx(Fs.ELink{""}, p, M.acct_name(Fs.users(w), M.m_uid(M.meta_of(Fs.NFree{}))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(Fs.NFree{}))))), hfr)
    case Fs.NReg{+m, +d}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, 48, m, un, gn, "", 0, 0)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EReg{Mz, d}}, un, gn} : Fs.Xe}
      +b = M.new_meta(W, 384)
      +N = {Fs.NReg{F4.xm(W, Mz, un, gn, True{}, b), d} : Fs.Node}
      +V = M.vemit(False{}, Fs.NReg{m, d}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EReg{m, d}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = XMR(W, Mz, un, gn, b, AN2(Fs.users(w), us, M.m_uid(m), M.m_uid(Mz), hU, Equal.sym(U32, M.m_uid(Mz), M.m_uid(m), F29.ZNS_UID(m, kp))),
        AN2(Fs.groups(w), gs, M.m_gid(m), M.m_gid(Mz), hG, Equal.sym(U32, M.m_gid(Mz), M.m_gid(m), F29.ZNS_GID(m, kp))), hr, F29.ZNS_OK(m, kp, hm), hus, hgs)
      (N, (NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_REG(p, Mz, d, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EReg{z, d}, F4.xm(W, Mz, un, gn, True{}, b), Mz, em), {==})))
    case Fs.NSym{+m, +tg}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +ms = M.m_sym(m)
      +kp = M.ns_keep(p, 50, ms, un, gn, tg, 0, 0)
      +Mz = M.zns(ms, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.ESym{Mz, tg}}, un, gn} : Fs.Xe}
      +b = M.meta_of(F5.sym_node(W, tg))
      +N = F5.lmn(W, F5.sym_node(W, tg), False{}, Mz, un, gn)
      +V = M.vemit(False{}, Fs.NSym{m, tg}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.ESym{ms, tg}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +eu1 = Equal.sym(U32, M.m_uid(Mz), M.m_uid(m), Equal.trans(U32, M.m_uid(Mz), M.m_uid(ms), M.m_uid(m), F29.ZNS_UID(ms, kp), USY(m)))
      +eg1 = Equal.sym(U32, M.m_gid(Mz), M.m_gid(m), Equal.trans(U32, M.m_gid(Mz), M.m_gid(ms), M.m_gid(m), F29.ZNS_GID(ms, kp), GSY(m)))
      +em = Equal.trans(Fs.Meta, M.m_sym(F4.xm(W, Mz, un, gn, False{}, b)), M.m_sym(Mz), Mz,
        XMS(W, Mz, un, gn, b, AN2(Fs.users(w), us, M.m_uid(m), M.m_uid(Mz), hU, eu1), AN2(Fs.groups(w), gs, M.m_gid(m), M.m_gid(Mz), hG, eg1), hr, hus, hgs),
        F29.MSYM_ZNS(m, kp))
      (N, (NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_SYM(p, Mz, tg, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.ESym{z, tg}, M.m_sym(F4.xm(W, Mz, un, gn, False{}, b)), Mz, em), {==})))
    case Fs.NFifo{+m}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, 54, m, un, gn, "", 0, 0)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EFifo{Mz}}, un, gn} : Fs.Xe}
      +b = M.new_meta(W, 384)
      +N = F5.lmn(W, Fs.NFifo{b}, True{}, Mz, un, gn)
      +V = M.vemit(False{}, Fs.NFifo{m}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EFifo{m}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = XMR(W, Mz, un, gn, b, AN2(Fs.users(w), us, M.m_uid(m), M.m_uid(Mz), hU, Equal.sym(U32, M.m_uid(Mz), M.m_uid(m), F29.ZNS_UID(m, kp))),
        AN2(Fs.groups(w), gs, M.m_gid(m), M.m_gid(Mz), hG, Equal.sym(U32, M.m_gid(Mz), M.m_gid(m), F29.ZNS_GID(m, kp))), hr, F29.ZNS_OK(m, kp, hm), hus, hgs)
      (N, (NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_FIFO(p, Mz, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EFifo{z}, F4.xm(W, Mz, un, gn, True{}, b), Mz, em), {==})))
    case Fs.NDev{+m, +bk, +x, +y}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, Bool.pick(U32, bk, 52, 51), m, un, gn, "", x, y)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EDev{Mz, bk, x, y}}, un, gn} : Fs.Xe}
      +b = M.new_meta(W, 384)
      +N = F5.lmn(W, Fs.NDev{b, bk, x, y}, True{}, Mz, un, gn)
      +V = M.vemit(False{}, Fs.NDev{m, bk, x, y}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EDev{m, bk, x, y}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = XMR(W, Mz, un, gn, b, AN2(Fs.users(w), us, M.m_uid(m), M.m_uid(Mz), hU, Equal.sym(U32, M.m_uid(Mz), M.m_uid(m), F29.ZNS_UID(m, kp))),
        AN2(Fs.groups(w), gs, M.m_gid(m), M.m_gid(Mz), hG, Equal.sym(U32, M.m_gid(Mz), M.m_gid(m), F29.ZNS_GID(m, kp))), hr, F29.ZNS_OK(m, kp, hm), hus, hgs)
      (N, (NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_DEV_R(p, Mz, bk, x, y, un, gn, W, F, dfs, cs2, td, dm, K, hr, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDev{z, bk, x, y}, F4.xm(W, Mz, un, gn, True{}, b), Mz, em), {==})))

# A hard link: a non-directory seen before at q
# ---------------------------------------------

def SEQL(xs: List<&2, String>, ys: List<&2, String>, +h: {M.seq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, String>}:
  match xs, ys:
    case Nil{}, Nil{}:
      {==}
    case Con{+a, +t}, Con{+b, +u}:
      +ea = F1.seqs(a, b, F1.andl(String.eq(a, b), M.seq(t, u), h))
      +et = SEQL(t, u, F1.andr(String.eq(a, b), M.seq(t, u), h))
      Equal.trans(List<&2, String>, a <> t, b <> t, b <> u,
        Equal.cong(String, List<&2, String>, z => z <> t, a, b, ea),
        Equal.cong(List<&2, String>, List<&2, String>, z => b <> z, t, u, et))
    case Nil{}, Con{b, u}:
      Arr.C1.Bool.clash.ft({Nil{} == Con{b, u} : List<&2, String>}, h)
    case Con{a, t}, Nil{}:
      Arr.C1.Bool.clash.ft({Con{a, t} == Nil{} : List<&2, String>}, h)

def DIRE(n: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}) -> {n == Fs.NDir{M.meta_of(n), M.kids_of(n)} : Fs.Node}:
  match n:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({Fs.NReg{m, d} == Fs.NDir{M.meta_of(Fs.NReg{m, d}), M.kids_of(Fs.NReg{m, d})} : Fs.Node}, h)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({Fs.NSym{m, t} == Fs.NDir{M.meta_of(Fs.NSym{m, t}), M.kids_of(Fs.NSym{m, t})} : Fs.Node}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({Fs.NFifo{m} == Fs.NDir{M.meta_of(Fs.NFifo{m}), M.kids_of(Fs.NFifo{m})} : Fs.Node}, h)
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({Fs.NDev{m, b, x, y} == Fs.NDir{M.meta_of(Fs.NDev{m, b, x, y}), M.kids_of(Fs.NDev{m, b, x, y})} : Fs.Node}, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Fs.NFree{} == Fs.NDir{M.meta_of(Fs.NFree{}), M.kids_of(Fs.NFree{})} : Fs.Node}, h)

# the link's target path is not the new entry's own (it names j, the new name is missing)
def LNE.c(c: Bool, +tcs: List<&2, String>, +cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +tq: Nat, +j: Nat,
    +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hc: {M.seq(tcs, M.sapp(cs, [n])) == c : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htq: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hkq: {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == Some{j} : Maybe<&2, Nat>},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      -L = List<&2, String>
      -MN = Maybe<&2, Nat>
      +cs2 = M.sapp(cs, [n])
      +e = SEQL(tcs, cs2, hc)
      +e1 = Equal.trans(MN, F16.tres(cs, NS, c0), F16.tres(M.sinit(cs2), NS, c0), Some{tq},
        Equal.cong(L, MN, z => F16.tres(z, NS, c0), cs, M.sinit(cs2), Equal.sym(L, M.sinit(cs2), cs, F7.SINIT_SNOC(cs, n))),
        Equal.trans(MN, F16.tres(M.sinit(cs2), NS, c0), F16.tres(M.sinit(tcs), NS, c0), Some{tq},
          Equal.cong(L, MN, z => F16.tres(M.sinit(z), NS, c0), cs2, tcs, Equal.sym(L, tcs, cs2, e)), htq))
      +et = F16.SOME_INJ(td, tq, Equal.trans(MN, Some{td}, F16.tres(cs, NS, c0), Some{tq}, Equal.sym(MN, F16.tres(cs, NS, c0), Some{td}, htr), e1))
      +en = Equal.trans(String, n, M.slast(cs2), M.slast(tcs), Equal.sym(String, M.slast(cs2), n, F7.SLAST_SNOC(cs, n)), Equal.cong(L, String, z => M.slast(z), cs2, tcs, Equal.sym(L, tcs, cs2, e)))
      +e2 = Equal.trans(MN, M.kfind(K, n), M.kfind(M.kids_of(M.nget(NS, td)), n), Some{j},
        Equal.cong(Fs.Node, MN, z => M.kfind(M.kids_of(z), n), Fs.NDir{dm, K}, M.nget(NS, td), Equal.sym(Fs.Node, M.nget(NS, td), Fs.NDir{dm, K}, htd)),
        Equal.trans(MN, M.kfind(M.kids_of(M.nget(NS, td)), n), M.kfind(M.kids_of(M.nget(NS, tq)), n), Some{j},
          Equal.cong(Nat, MN, z => M.kfind(M.kids_of(M.nget(NS, z)), n), td, tq, et),
          Equal.trans(MN, M.kfind(M.kids_of(M.nget(NS, tq)), n), M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), Some{j},
            Equal.cong(String, MN, z => M.kfind(M.kids_of(M.nget(NS, tq)), z), n, M.slast(tcs), en), hkq)))
      F11.MCL({True{} == False{} : Bool}, j, Equal.trans(MN, None{}, M.kfind(K, n), Some{j}, Equal.sym(MN, M.kfind(K, n), None{}, hk), e2))

def STEP_LINK(+o: Fs.Node, +w: Fs.World, +i: Nat, +q: String, +pre: String, +cs: List<&2, String>, +n: String,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +tcs: List<&2, String>, +tq: Nat, +j: Nat,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps},
    +hac: {F7.all_cn(cs) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hto: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    +htq: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, +hdq: {M.is_dir(M.nget(NS, tq)) == True{} : Bool},
    +hkq: {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == Some{j} : Maybe<&2, Nat>},
    +hjd: {M.is_dir(M.nget(NS, j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(NS, j)) == False{} : Bool},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, o, i, String.append(pre, n), w, M.Va{xs, hl}))), X0),
         M.addkid(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, n, j), dfs):
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +p = String.append(pre, n)
  +cs2 = M.sapp(cs, [n])
  +un = M.acct_name(Fs.users(w), M.m_uid(M.meta_of(o)))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(o)))
  +X = {Fs.Xe{Fs.Ent{p, Fs.ELink{q}}, un, gn} : Fs.Xe}
  +x = M.x_all(List.reverse(&2, Fs.Xe, xs), X0)
  +S = {M.Xs{M.Ps{W, M.ps_fds(F6.xps(x))}, dfs} : M.Xs}
  +V = M.vemit(False{}, o, i, p, w, M.Va{xs, hl})
  +V1 = M.v_nd(False{}, w, M.ekind(o), M.meta_of(o), i, p, M.Va{xs, hl})
  +ea = Equal.cong(M.Va, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(z)), X0), V, V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr))
  +eb = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, M.ekind(o), M.meta_of(o), i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), Some{q}, hf)
  +ev = Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V1)), X0), M.x_ent(X, S), ea,
    Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V1)), X0), M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, S), eb, XR_SNOC(X, xs, X0, W, dfs, hs)))
  +hne = LNE.c(M.seq(tcs, cs2), tcs, cs, n, NS, c0, td, tq, j, dm, K, {==}, htr, htq, htd, hkq, hk)
  hpt = F11.CPB_CP(M.sinit(tcs), NS, c0, tq, F16.TRES_CPB(M.sinit(tcs), NS, c0, tq, htq))
  r1 = F6.ENT_LINK(p, q, un, gn, W, M.ps_fds(F6.xps(x)), dfs, cs2, td, dm, K, tcs, tq, j, M.meta_of(M.nget(NS, tq)), M.kids_of(M.nget(NS, tq)),
    KCL(pre, cs, n, hvp, hac, hcn), KCP(cs, n, NS, c0, td, htr), htd, KSL_KF(cs, n, K, hk), KSL_CN(cs, n, hcn), hto, hne, DIRE(M.nget(NS, tq), hdq), hkq, htc, hjd, hjf, hpt)
  F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_ent(X, S), M.addkid(W, td, n, j), dfs, ev,
    XR_W(M.x_ent(X, S), M.addkid(W, td, M.slast(cs2), j), M.addkid(W, td, n, j), dfs,
      Equal.cong(String, Fs.World, z => M.addkid(W, td, z, j), M.slast(cs2), n, F7.SLAST_SNOC(cs, n)), r1))

# The link's target facts from the hard-link memory's invariant (F28.hok)
# -----------------------------------------------------------------------

def MCLS(-T: Type, +q: String, +h: {None{} == Some{q} : Maybe<&2, String>}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.cong(Maybe<&2, String>, Bool, x => Maybe.is_some(&2, String, x), None{}, Some{q}, h))

def SINJ(+a: String, +b: String, +h: {Some{a} == Some{b} : Maybe<&2, String>}) -> {a == b : String}:
  Equal.cong(Maybe<&2, String>, String, x => Maybe.default(&2, String, x, ""), Some{a}, Some{b}, h)

def HOK_FIND.c(c: Bool, +j: Nat, +p: String, +t: List<&2, M.Hl>, +i: Nat, +q: String, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +hc: {Nat.is_eq(j, i) == c : Bool},
    +hh: {F28.hq(M.clean(p), F17.ilook(im, j), NS, c0) == True{} : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{p}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>},
    ih: @+hf2: {M.hfind(t, i) == Some{q} : Maybe<&2, String>} -> {F28.hq(M.clean(q), F17.ilook(im, i), NS, c0) == True{} : Bool})
    -> {F28.hq(M.clean(q), F17.ilook(im, i), NS, c0) == True{} : Bool}:
  match c:
    case True{}:
      +ej = F11.NEQ_S(j, i, hc)
      +ep = SINJ(p, q, hf)
      Equal.trans(Bool, F28.hq(M.clean(q), F17.ilook(im, i), NS, c0), F28.hq(M.clean(p), F17.ilook(im, j), NS, c0), True{},
        Equal.trans(Bool, F28.hq(M.clean(q), F17.ilook(im, i), NS, c0), F28.hq(M.clean(p), F17.ilook(im, i), NS, c0), F28.hq(M.clean(p), F17.ilook(im, j), NS, c0),
          Equal.cong(String, Bool, z => F28.hq(M.clean(z), F17.ilook(im, i), NS, c0), q, p, Equal.sym(String, p, q, ep)),
          Equal.cong(Nat, Bool, z => F28.hq(M.clean(p), F17.ilook(im, z), NS, c0), i, j, Equal.sym(Nat, j, i, ej))),
        hh)
    case False{}:
      ih(hf)

# a memory path found for i satisfies the memory's invariant
def HOK_FIND(hl: List<&2, M.Hl>, +i: Nat, +q: String, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +h: {F28.hok(hl, im, NS, c0) == True{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>})
    -> {F28.hq(M.clean(q), F17.ilook(im, i), NS, c0) == True{} : Bool}:
  match hl:
    case Nil{}:
      MCLS({F28.hq(M.clean(q), F17.ilook(im, i), NS, c0) == True{} : Bool}, q, hf)
    case Con{M.Hl{+j, +p, l}, +t}:
      +A = F28.hq(M.clean(p), F17.ilook(im, j), NS, c0)
      HOK_FIND.c(Nat.is_eq(j, i), j, p, t, i, q, im, NS, c0, {==}, F1.andl(A, F28.hok(t, im, NS, c0), h), hf,
        +hf2 => HOK_FIND(t, i, q, im, NS, c0, F1.andr(A, F28.hok(t, im, NS, c0), h), hf2))

# the facts, unpacked
def LKD(+q: String, +i: Nat, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat, +tcs: List<&2, String>, +tq: Nat, +j: Nat) -> Type:
  Sigma<&1, &1, {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, a =>
  Sigma<&1, &1, {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, b =>
  Sigma<&1, &1, {M.cname_ok(M.slast(tcs)) == True{} : Bool}, c =>
  Sigma<&1, &1, {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, d =>
  Sigma<&1, &1, {M.is_dir(M.nget(NS, tq)) == True{} : Bool}, e =>
  Sigma<&1, &1, {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == Some{j} : Maybe<&2, Nat>}, f =>
  Sigma<&1, &1, {M.is_dir(M.nget(NS, j)) == False{} : Bool}, g =>
  {M.is_free(M.nget(NS, j)) == False{} : Bool}>>>>>>>

def LKS(+q: String, +i: Nat, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat) -> Type:
  Sigma<&1, &1, List<&2, String>, tcs => Sigma<&1, &1, Nat, tq => Sigma<&1, &1, Nat, j => LKD(q, i, im, NS, c0, tcs, tq, j)>>>

def LK.b(mt: Maybe<&2, Nat>, +q: String, +i: Nat, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat, +tcs: List<&2, String>, +j: Nat,
    +ec: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, +ej: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>},
    +hc: {M.cname_ok(M.slast(tcs)) == True{} : Bool}, +et: {F16.tres(M.sinit(tcs), NS, c0) == mt : Maybe<&2, Nat>},
    +h2: {F28.hq2(mt, M.slast(tcs), j, NS) == True{} : Bool}) -> LKS(q, i, im, NS, c0):
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft(LKS(q, i, im, NS, c0), h2)
    case Some{+tq}:
      +a1 = M.is_dir(M.nget(NS, tq))
      +a2 = F13.meq(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), j)
      +a3 = Bool.not(M.is_dir(M.nget(NS, j)))
      +a4 = Bool.not(M.is_free(M.nget(NS, j)))
      +r1 = F1.andr(a1, Bool.and(a2, Bool.and(a3, a4)), h2)
      +r2 = F1.andr(a2, Bool.and(a3, a4), r1)
      (tcs, (tq, (j, (ec, (ej, (hc, (et, (F1.andl(a1, Bool.and(a2, Bool.and(a3, a4)), h2),
        (F13.MEQ_S(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), j, F1.andl(a2, Bool.and(a3, a4), r1)),
        (F1.nott(M.is_dir(M.nget(NS, j)), F1.andl(a3, a4, r2)), F1.nott(M.is_free(M.nget(NS, j)), F1.andr(a3, a4, r2))))))))))))

def LK.a(mc: Maybe<&2, List<&2, String>>, mj: Maybe<&2, Nat>, +q: String, +i: Nat, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +ec: {M.clean(q) == mc : Maybe<&2, List<&2, String>>}, +ej: {F17.ilook(im, i) == mj : Maybe<&2, Nat>},
    +h: {F28.hq(mc, mj, NS, c0) == True{} : Bool}) -> LKS(q, i, im, NS, c0):
  match mc, mj:
    case Some{+tcs}, Some{+j}:
      +A = M.cname_ok(M.slast(tcs))
      +B = F28.hq2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), j, NS)
      LK.b(F16.tres(M.sinit(tcs), NS, c0), q, i, im, NS, c0, tcs, j, ec, ej, F1.andl(A, B, h), {==}, F1.andr(A, B, h))
    case Some{tcs}, None{}:
      Arr.C1.Bool.clash.ft(LKS(q, i, im, NS, c0), h)
    case None{}, mj:
      Arr.C1.Bool.clash.ft(LKS(q, i, im, NS, c0), h)

def LINK_FACTS(hl: List<&2, M.Hl>, +i: Nat, +q: String, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +h: {F28.hok(hl, im, NS, c0) == True{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>}) -> LKS(q, i, im, NS, c0):
  LK.a(M.clean(q), F17.ilook(im, i), q, i, im, NS, c0, {==}, {==}, HOK_FIND(hl, i, q, im, NS, c0, h, hf))

# The memory after a step
# -----------------------

def vhl(v: M.Va) -> List<&2, M.Hl>:
  match v:
    case M.Va{xs, hl}:
      hl

def HL_ND(+o: Fs.Node, +w: Fs.World, +i: Nat, +p: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>})
    -> {vhl(M.vemit(False{}, o, i, p, w, M.Va{xs, hl})) == M.Hl{i, p, Nat.sub(M.nlink(Fs.nodes(w), i), 1n)} <> hl : List<&2, M.Hl>}:
  +V1 = M.v_nd(False{}, w, M.ekind(o), M.meta_of(o), i, p, M.Va{xs, hl})
  Equal.trans(List<&2, M.Hl>, vhl(M.vemit(False{}, o, i, p, w, M.Va{xs, hl})), vhl(V1), M.Hl{i, p, Nat.sub(M.nlink(Fs.nodes(w), i), 1n)} <> hl,
    Equal.cong(M.Va, List<&2, M.Hl>, z => vhl(z), M.vemit(False{}, o, i, p, w, M.Va{xs, hl}), V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr)),
    Equal.cong(Maybe<&2, String>, List<&2, M.Hl>, z => vhl(M.v_seen(z, False{}, w, M.ekind(o), M.meta_of(o), i, p, M.nlink(Fs.nodes(w), i), xs, hl)), M.hfind(hl, i), None{}, hf))

def HL_LK(+o: Fs.Node, +w: Fs.World, +i: Nat, +q: String, +p: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>})
    -> {vhl(M.vemit(False{}, o, i, p, w, M.Va{xs, hl})) == hl : List<&2, M.Hl>}:
  +V1 = M.v_nd(False{}, w, M.ekind(o), M.meta_of(o), i, p, M.Va{xs, hl})
  Equal.trans(List<&2, M.Hl>, vhl(M.vemit(False{}, o, i, p, w, M.Va{xs, hl})), vhl(V1), hl,
    Equal.cong(M.Va, List<&2, M.Hl>, z => vhl(z), M.vemit(False{}, o, i, p, w, M.Va{xs, hl}), V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr)),
    Equal.cong(Maybe<&2, String>, List<&2, M.Hl>, z => vhl(M.v_seen(z, False{}, w, M.ekind(o), M.meta_of(o), i, p, M.nlink(Fs.nodes(w), i), xs, hl)), M.hfind(hl, i), Some{q}, hf))

def HL_DIR(+w: Fs.World, +i: Nat, +m: Fs.Meta, +sks: List<&2, Fs.Kid>, +p: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, sks} : Fs.Node})
    -> {vhl(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl})) == hl : List<&2, M.Hl>}:
  Equal.cong(Fs.Node, List<&2, M.Hl>, z => vhl(M.vemit(False{}, z, i, p, w, M.Va{xs, hl})), M.nget(Fs.nodes(w), i), Fs.NDir{m, sks}, hn)
