# bridge-xfile, layer 32: the archive file's frame across one member of
# tar x (model level, no machine steps). The file F of the walk (xf8 KB:
# F names iF in the cwd, iF holds B) stays as it is when fs_apply applies
# a tame entry E (fsm39 tame_e): every tame x_ent only mk's / addkid's in
# a directory td where E's last name is absent (fsm6 ENT_*), and mknode /
# addkid keep kfind's first match in every directory and every old node
# (xf8 MKN / ADK; td is a directory, so not iF). No "name /= F" fact is
# needed: the absent name is already the tame fact.
#   xcn(E): the names fsm6 asks to be cname_ok: E's last name and, for a
#     hard link, its target's last name (both by Tar.comps).
#   KBT: KB moves along a world equation.  KMK / KAD: mk / addkid keep KB.
#   KBE(E, X, kb, tm, hcn): KB(xw X) -> KB(xw(x_ent(E, X))).
#   FXE(E, X, ps, ps2, fx, ew, tm, hcn, ew2, hw): FX(ps) with ps_w(ps) ==
#     xw X, ps_w(ps2) == xw(x_ent(E, X)) and fdw_ok(ps_fds ps2, iF) give
#     FX(ps2) (the descriptor part must come from the fs layer).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./fsm39.bend as F39
import ./rl16.bend as RL16
import ./rl17.bend as RL17
import ./rl22.bend as RL22
import ./xf8.bend as XF8
import ../../bend2-libs/proof-kit/array.bend as Arr

# The names
# ---------

def kcn(k: Fs.EKind) -> Bool:
  match k:
    case Fs.ELink{+to}:
      M.cname_ok(M.slast(Tar.comps(to)))
    case _:
      True{}

def xcn(E: Fs.Xe) -> Bool:
  match E:
    case Fs.Xe{Fs.Ent{+p, +k}, un, gn}:
      Bool.and(M.cname_ok(M.slast(Tar.comps(p))), kcn(k))

# a cleaned name's last component, from comps
def CNC(+p: String, +cs: List<&2, String>, +e: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, +h: {M.cname_ok(M.slast(Tar.comps(p))) == True{} : Bool})
    -> {M.cname_ok(M.slast(cs)) == True{} : Bool}:
  %RL16.CLEAN_CS(p, cs, e) : {M.cname_ok(M.slast(_)) == True{} : Bool}
  h

# KB along worlds
# ---------------

def KBT(+W1: Fs.World, +W2: Fs.World, +F: String, +iF: Nat, +B: List<&2, U32>, +e: {W1 == W2 : Fs.World}, kb: XF8.KB(Fs.nodes(W2), Fs.cwd(W2), F, iF, B))
    -> XF8.KB(Fs.nodes(W1), Fs.cwd(W1), F, iF, B):
  %Equal.sym(Fs.World, W1, W2, e) : XF8.KB(Fs.nodes(_), Fs.cwd(_), F, iF, B)
  kb

# a directory is not free
def DNF(+ns: List<&2, Fs.Node>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hd: {M.nget(ns, d) == Fs.NDir{dm, dks} : Fs.Node}) -> {M.is_free(M.nget(ns, d)) == False{} : Bool}:
  %Equal.sym(Fs.Node, M.nget(ns, d), Fs.NDir{dm, dks}, hd) : {M.is_free(_) == False{} : Bool}
  {==}

def KMK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node, +F: String, +iF: Nat, +B: List<&2, U32>, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hd: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F4.mk(w, d, c, n)), Fs.cwd(F4.mk(w, d, c, n)), F, iF, B):
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      match kb:
        case (+hk, +hb):
          +eg = F1.ngapp_lt(ns, [n], d, XF8.NGLT(ns, d, DNF(ns, d, dm, dks, hd)))
          %eg : XF8.KB(M.nset(M.napp(ns, [n]), d, M.n_addkid(_, t, Fs.Kid{c, M.nlen(ns)})), cw, F, iF, B)
          XF8.MKN(ns, cw, d, c, n, t, F, iF, B, hk, hb)

def KAD(w: Fs.World, +d: Nat, +c: String, +j: Nat, +F: String, +iF: Nat, +B: List<&2, U32>, kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(M.addkid(w, d, c, j)), Fs.cwd(M.addkid(w, d, c, j)), F, iF, B):
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      match kb:
        case (hk, hb):
          XF8.ADK(ns, cw, d, c, j, t, F, iF, B, hk, hb)

# An entry
# --------

# the world an entry's XR names, KB there -> KB after x_ent
def KXR(+x: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, +F: String, +iF: Nat, +B: List<&2, U32>, r: F6.XR(x, W, dfs), kb: XF8.KB(Fs.nodes(W), Fs.cwd(W), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(x)), Fs.cwd(F6.xw(x)), F, iF, B):
  match r:
    case (+hw, +hd):
      KBT(F6.xw(x), W, F, iF, B, hw, kb)

# a device: as root a node, else nothing
def KDEV(rt: Bool, +p: String, +m: Fs.Meta, +b: Bool, +x: U32, +y: U32, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +F: String, +iF: Nat, +B: List<&2, U32>, +hr: {M.is_root(w) == rt : Bool},
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match rt:
    case True{}:
      +nd : Fs.Node = F5.lmn(w, Fs.NDev{M.new_meta(w, 384), b, x, y}, True{}, m, un, gn)
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), nd), dfs, F, iF, B, F6.ENT_DEV_R(p, m, b, x, y, un, gn, w, fds, dfs, cs, d, dm, dks, hr, hp, hc, hdn, hk, hcn), KMK(w, d, M.slast(cs), nd, F, iF, B, dm, dks, hdn, kb))
    case False{}:
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), w, dfs, F, iF, B, F6.ENT_DEV_U(p, m, b, x, y, un, gn, w, fds, dfs, cs, d, hr, hp, hc), kb)

# a hard link: the target's node (an existing non-directory) or, not root, none
def KLJ(mj: Maybe<&2, Nat>, +p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +tcs: List<&2, String>, +q: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>, +F: String, +iF: Nat, +B: List<&2, U32>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},
    +htn: {M.nget(Fs.nodes(w), q) == Fs.NDir{tm, tks} : Fs.Node}, +emj: {M.kfind(tks, M.slast(tcs)) == mj : Maybe<&2, Nat>}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    hpt: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), q),
    +hg: {F39.tm_tg(mj, M.is_root(w), Fs.nodes(w)) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match mj:
    case Some{+j}:
      +NS = Fs.nodes(w)
      +A = Bool.not(M.is_dir(M.nget(NS, j)))
      +C = Bool.not(M.is_free(M.nget(NS, j)))
      +hjd = F1.nott(M.is_dir(M.nget(NS, j)), RL17.AND_L(A, C, hg))
      +hjf = F1.nott(M.is_free(M.nget(NS, j)), RL17.AND_R(A, C, hg))
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), M.addkid(w, d, M.slast(cs), j), dfs, F, iF, B,
        F6.ENT_LINK(p, to, un, gn, w, fds, dfs, cs, d, dm, dks, tcs, q, j, tm, tks, hp, hc, hdn, hk, hcn, hto, hne, htn, emj, htc, hjd, hjf, hpt),
        KAD(w, d, M.slast(cs), j, F, iF, B, kb))
    case None{}:
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), w, dfs, F, iF, B,
        F6.ENT_LINK_M(p, to, un, gn, w, fds, dfs, cs, d, dm, dks, tcs, q, tm, tks, hp, hc, hdn, hk, hcn, hto, hne, htn, emj, htc, hpt),
        kb)

def KLQ.d(+q: Nat, +p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +tcs: List<&2, String>, +F: String, +iF: Nat, +B: List<&2, U32>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    hpt: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), q),
    +hq: {F39.tm_tg(M.kfind(M.kids_of(M.nget(Fs.nodes(w), q)), M.slast(tcs)), M.is_root(w), Fs.nodes(w)) == True{} : Bool},
    r: F11.ISD(M.nget(Fs.nodes(w), q)),
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match r:
    case (+tm, r1):
      match r1:
        case (+tks, +e):
          +NS = Fs.nodes(w)
          +ek = Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), M.slast(tcs)), Fs.NDir{tm, tks}, M.nget(NS, q), Equal.sym(Fs.Node, M.nget(NS, q), Fs.NDir{tm, tks}, e))
          KLJ(M.kfind(M.kids_of(M.nget(NS, q)), M.slast(tcs)), p, to, un, gn, w, fds, dfs, cs, d, dm, dks, tcs, q, tm, tks, F, iF, B, hp, hc, hdn, hk, hcn, hto, hne, e, ek, htc, hpt, hq, kb)

# the link target's parent directory
def KLQ(mt: Maybe<&2, Nat>, +p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +tcs: List<&2, String>, +F: String, +iF: Nat, +B: List<&2, U32>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    +emt: {F16.tres(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w)) == mt : Maybe<&2, Nat>},
    +hl: {F39.tm_lt(mt, M.slast(tcs), M.is_root(w), Fs.nodes(w)) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft(XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B), hl)
    case Some{+q}:
      +NS = Fs.nodes(w)
      +A = M.is_dir(M.nget(NS, q))
      +G = F39.tm_tg(M.kfind(M.kids_of(M.nget(NS, q)), M.slast(tcs)), M.is_root(w), NS)
      +hq = RL17.AND_R(A, G, hl)
      hpt = F11.CPB_CP(M.sinit(tcs), NS, Fs.cwd(w), q, F16.TRES_CPB(M.sinit(tcs), NS, Fs.cwd(w), q, emt))
      KLQ.d(q, p, to, un, gn, w, fds, dfs, cs, d, dm, dks, tcs, F, iF, B, hp, hc, hdn, hk, hcn, hto, hne, htc, hpt, hq, F11.DIRV(M.nget(NS, q), RL17.AND_L(A, G, hl)), kb)

# the link's target cleans
def KLC(m: Maybe<&2, List<&2, String>>, +p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +F: String, +iF: Nat, +B: List<&2, U32>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +em: {M.clean(to) == m : Maybe<&2, List<&2, String>>}, +htc0: {M.cname_ok(M.slast(Tar.comps(to))) == True{} : Bool},
    +hl: {F39.tm_lk(m, cs, w) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft(XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B), hl)
    case Some{+tcs}:
      +A = Bool.not(M.seq(tcs, cs))
      +L = F39.tm_lt(F16.tres(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w)), M.slast(tcs), M.is_root(w), Fs.nodes(w))
      +hne = F1.nott(M.seq(tcs, cs), RL17.AND_L(A, L, hl))
      KLQ(F16.tres(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w)), p, to, un, gn, w, fds, dfs, cs, d, dm, dks, tcs, F, iF, B, hp, hc, hdn, hk, hcn, em, hne, CNC(to, tcs, em, htc0), {==}, RL17.AND_R(A, L, hl), kb)

# per kind, the parent's facts unpacked
def KBK(k: Fs.EKind, +p: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +F: String, +iF: Nat, +B: List<&2, U32>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hkk: {F39.tm_k(k, cs, w) == True{} : Bool}, +hkc: {kcn(k) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match k:
    case Fs.EReg{+m, +data}:
      +nd : Fs.Node = Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EReg{m, data}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), nd), dfs, F, iF, B,
        F6.ENT_REG(p, m, data, un, gn, w, fds, dfs, cs, d, dm, dks, hp, hc, hdn, hk, hcn), KMK(w, d, M.slast(cs), nd, F, iF, B, dm, dks, hdn, kb))
    case Fs.EDir{+m}:
      +nd : Fs.Node = Fs.NDir{M.new_meta(w, 448), []}
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDir{m}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), nd), M.Df{cs, m, un, gn} <> dfs, F, iF, B,
        F6.ENT_DIR(p, m, un, gn, w, fds, dfs, cs, d, dm, dks, hp, hc, hdn, hk, hcn), KMK(w, d, M.slast(cs), nd, F, iF, B, dm, dks, hdn, kb))
    case Fs.ESym{+m, +tg}:
      +nd : Fs.Node = F5.lmn(w, F5.sym_node(w, tg), False{}, m, un, gn)
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ESym{m, tg}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), nd), dfs, F, iF, B,
        F6.ENT_SYM(p, m, tg, un, gn, w, fds, dfs, cs, d, dm, dks, hp, hc, hdn, hk, hcn), KMK(w, d, M.slast(cs), nd, F, iF, B, dm, dks, hdn, kb))
    case Fs.EFifo{+m}:
      +nd : Fs.Node = F5.lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, m, un, gn)
      KXR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EFifo{m}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), nd), dfs, F, iF, B,
        F6.ENT_FIFO(p, m, un, gn, w, fds, dfs, cs, d, dm, dks, hp, hc, hdn, hk, hcn), KMK(w, d, M.slast(cs), nd, F, iF, B, dm, dks, hdn, kb))
    case Fs.EDev{+m, +b, +x, +y}:
      KDEV(M.is_root(w), p, m, b, x, y, un, gn, w, fds, dfs, cs, d, dm, dks, F, iF, B, {==}, hp, hc, hdn, hk, hcn, kb)
    case Fs.ELink{+to}:
      KLC(M.clean(to), p, to, un, gn, w, fds, dfs, cs, d, dm, dks, F, iF, B, hp, hc, hdn, hk, hcn, {==}, hkc, hkk, kb)

# a tame entry, unpacked (rl22 TU)
def KBU(+p: String, +k: Fs.EKind, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +F: String, +iF: Nat, +B: List<&2, U32>,
    t: RL22.TUS(p, k, w), +hcn: {M.cname_ok(M.slast(Tar.comps(p))) == True{} : Bool}, +hkc: {kcn(k) == True{} : Bool}, kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B))
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), Fs.cwd(F6.xw(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}))), F, iF, B):
  match t:
    case (+cs, t1):
      match t1:
        case (+hp, t2):
          match t2:
            case (+hkk, t3):
              match t3:
                case (+d, t4):
                  match t4:
                    case (+et, t5):
                      match t5:
                        case (+dm, t6):
                          match t6:
                            case (+dks, t7):
                              match t7:
                                case (+hdn, +hk):
                                  hc = F11.CPB_CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d, F16.TRES_CPB(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d, et))
                                  KBK(k, p, un, gn, w, fds, dfs, cs, d, dm, dks, F, iF, B, hp, hc, hdn, hk, CNC(p, cs, hp, hcn), hkk, hkc, kb)

# KBE: a tame entry keeps the file
def KBE(+E: Fs.Xe, +X: M.Xs, +F: String, +iF: Nat, +B: List<&2, U32>, kb: XF8.KB(Fs.nodes(F6.xw(X)), Fs.cwd(F6.xw(X)), F, iF, B),
    +tm: {F39.tame_e(E, F6.xw(X)) == True{} : Bool}, +hcn: {xcn(E) == True{} : Bool})
    -> XF8.KB(Fs.nodes(F6.xw(M.x_ent(E, X))), Fs.cwd(F6.xw(M.x_ent(E, X))), F, iF, B):
  match E:
    case Fs.Xe{en, +un, +gn}:
      match en:
        case Fs.Ent{+p, +k}:
          match X:
            case M.Xs{xp, +dfs}:
              match xp:
                case M.Ps{+w, +fds}:
                  +A = M.cname_ok(M.slast(Tar.comps(p)))
                  KBU(p, k, un, gn, w, fds, dfs, F, iF, B, RL22.TU(p, k, un, gn, w, tm), RL17.AND_L(A, kcn(k), hcn), RL17.AND_R(A, kcn(k), hcn), kb)

# KB at ps2's world and the descriptor part give FX
def FXK(+ps2: M.Ps, +F: String, +iF: Nat, +B: List<&2, U32>, +hw: {XF8.fdw_ok(M.ps_fds(ps2), iF) == True{} : Bool}, kb: XF8.KB(Fs.nodes(M.ps_w(ps2)), Fs.cwd(M.ps_w(ps2)), F, iF, B))
    -> XF8.FX(ps2, F, iF, B):
  match kb:
    case (hk2, hb2):
      (hk2, (hb2, hw))

# FXE: the frame FX across one entry, given the descriptor part after it
def FXE(+E: Fs.Xe, +X: M.Xs, +ps: M.Ps, +ps2: M.Ps, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B),
    +ew: {M.ps_w(ps) == F6.xw(X) : Fs.World}, +tm: {F39.tame_e(E, F6.xw(X)) == True{} : Bool}, +hcn: {xcn(E) == True{} : Bool},
    +ew2: {M.ps_w(ps2) == F6.xw(M.x_ent(E, X)) : Fs.World}, +hw: {XF8.fdw_ok(M.ps_fds(ps2), iF) == True{} : Bool})
    -> XF8.FX(ps2, F, iF, B):
  match fx:
    case (hk, r):
      match r:
        case (hb, hw0):
          FXK(ps2, F, iF, B, hw, KBT(M.ps_w(ps2), F6.xw(M.x_ent(E, X)), F, iF, B, ew2,
            KBE(E, X, F, iF, B, KBT(F6.xw(X), M.ps_w(ps), F, iF, B, Equal.sym(Fs.World, M.ps_w(ps), F6.xw(X), ew), (hk, hb)), tm, hcn)))
