# bridge-real, layer 7: tar x's fs layer answered by the model, as a pure
# driver, and its first member kind. Between two reads of the archive the
# walk hands the fs layer an Fx: a request (FxQ) whose answer x_ans turns
# into the next Fx, until the member is done (FxSkip) or a regular file is
# open for its data (FxData). In a run answered by the model (OqM) each
# answer is ma_of's (the model's call on the process state ps). fxr runs
# that loop with fuel, one unit per request and one per answer (FzX: an Fx
# at ps; FzA: an answer to hand to x_ans).
#
# Step lemmas (one per request kind, the name's resolution a hypothesis):
# S_A (an answer handed on), S_UNL (unlinkat of a missing name: ENOENT),
# S_MKF (mknodat of a FIFO on a missing name), S_LM (lmetaat on the node
# just made; LMG: lmetaat with any owner/mode/time on a new node).
# FX_FIFO: a FIFO member whose parents are open (x_final) makes the FIFO
# and sets its metadata: FxSkip{x}, world mk(w, d, c, node) (fsm4's mk).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./fsm2.bend as F2
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./rl4.bend as RL4
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# The model's answer
# ------------------

# MaBad: a request whose answer in a real run is not the model's alone
# (it reads or changes the input, output, threads or log, or stops the
# run): the driver stops there (rl28's view answers it as the run does)
type Ma is Type:
  Ma{a: Tar.Ans, ps: M.Ps}
  MaBad{q: Tar.Req, ps: M.Ps}

def ma_man(mn: Ft.Man, +r: Ft.Rq) -> Ma:
  match mn:
    case Ft.Man{+ps2, +fa}:
      Ma{Tar.m_ans(r, fa, M.ps_w(ps2)), ps2}

def ma_mr(r: Tar.Mr) -> Ma:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps2, inp, out, th, tr, ms, log}, stop}:
      Ma{a, ps2}

# as core's adapter (m_om): an open whose descriptor the machine's word
# cannot hold (not fd_fits) fails with AKv{6, 24}, the model's open not
# applied; any other request is the model's (no look at its answer)
def ma_fit(+mn: Ft.Man, r: Ft.Rq, +ps: M.Ps) -> Ma:
  match r:
    case Ft.QOpen{+d, +n, +fl, +md}:
      Bool.pick(Ma, Tar.rs_fits(Ft.a_rs(Ft.ma_a(mn))), ma_man(mn, Ft.QOpen{d, n, fl, md}), Ma{Tar.AKv{6, 24}, ps})
    case r2:
      ma_man(mn, r2)

# a data write: the model's state and core's AWr answer (m_omw)
def ma_wr(mn: Ft.Man, a: Array<U32>) -> Ma:
  match mn:
    case Ft.Man{+ps2, +fa}:
      Ma{Tar.AWr{a, Tar.rs_err(Ft.a_rs(fa))}, ps2}

# the other requests the fs layer sends: their answers read the model's
# state only (as m_other's); any other request: MaBad
def ma_no(q: Tar.Req, +ps: M.Ps) -> Ma:
  match q:
    case Tar.QSay{+line}:
      ma_mr(Tar.m_other(Tar.QSay{line}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QPrint{+line}:
      ma_mr(Tar.m_other(Tar.QPrint{line}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QStatAt{+d, +name, +follow}:
      ma_mr(Tar.m_other(Tar.QStatAt{d, name, follow}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QReadDir{+fd}:
      ma_mr(Tar.m_other(Tar.QReadDir{fd}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QReadLinkAt{+d, +name}:
      ma_mr(Tar.m_other(Tar.QReadLinkAt{d, name}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QUserName{+id}:
      ma_mr(Tar.m_other(Tar.QUserName{id}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QGroupName{+id}:
      ma_mr(Tar.m_other(Tar.QGroupName{id}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QErrText{+err}:
      ma_mr(Tar.m_other(Tar.QErrText{err}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case Tar.QLTime{+t}:
      ma_mr(Tar.m_other(Tar.QLTime{t}, Tar.OqM{}, ps, [], [], 0, [], [], []))
    case q2:
      MaBad{q2, ps}

def ma_of(f: Tar.Fq, +ps: M.Ps) -> Ma:
  match f:
    case Tar.FqRq{+r}:
      ma_fit(Ft.mans(ps, r), r, ps)
    case Tar.FqWrite{+r, a}:
      ma_wr(Ft.mans(ps, r), a)
    case Tar.FqNo{q}:
      ma_no(q, ps)

# The driver
# ----------

type Fz is Type:
  FzX{r: Tar.Fx, ps: M.Ps}
  FzA{a: Ma, xo: Tar.Xo, mc: Tar.Mc, x: Tar.Xs}

def fxr(n: Nat, z: Fz) -> Fz:
  match n, z:
    case 1n+p, FzX{Tar.FxQ{q, xo, mc, x}, +ps}:
      fxr(p, FzA{ma_of(Tar.fs_rq(q), ps), xo, mc, x})
    case 1n+p, FzA{Ma{ans, ps2}, xo, mc, x}:
      fxr(p, FzX{Tar.x_ans(mc, xo, x, ans), ps2})
    case n2, z2:
      z2

def S_A(+p: Nat, -a: Tar.Ans, +ps: M.Ps, -xo: Tar.Xo, +mc: Tar.Mc, +x: Tar.Xs)
    -> {fxr(1n+p, FzA{Ma{a, ps}, xo, mc, x}) == fxr(p, FzX{Tar.x_ans(mc, xo, x, a), ps}) : Fz}:
  {==}

# unlinkat of a missing name
def S_UNL(+p: Nat, +top: U32, +c: String, +mc: Tar.Mc, +x: Tar.Xs, +ps: M.Ps, +d: Nat,
    +hm: {M.at(ps, Tar.m_dir(top), c, False{}) == M.VMiss{d, c} : M.Rv})
    -> {fxr(1n+p, FzX{Tar.FxQ{Tar.QUnlinkAt{top, c, 0}, Tar.XoUnlink{False{}}, mc, x}, ps}) == fxr(p, FzA{Ma{Tar.AKv{1, 2}, ps}, Tar.XoUnlink{False{}}, mc, x}) : Fz}:
  Equal.cong(M.Rv, Fz, z => fxr(p, FzA{ma_man(Ft.ma_pr(M.unl_rv(z, False{}, ps)), Ft.QUnlink{Tar.m_dir(top), c, False{}}), Tar.XoUnlink{False{}}, mc, x}), M.at(ps, Tar.m_dir(top), c, False{}), M.VMiss{d, c}, hm)

# mknodat of a FIFO on a missing name
def S_MKF(+p: Nat, +top: U32, +c: String, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {fxr(1n+p, FzX{Tar.FxQ{Tar.QMknodAt{top, c, 4, mode, maj, min}, Tar.XoFinal{}, mc, x}, M.Ps{w, fds}}) == fxr(p, FzA{Ma{Tar.AKv{0, U32.from_nat(0n)}, M.Ps{F4.mk(w, d, c, Fs.NFifo{M.new_meta(w, mode)}), fds}}, Tar.XoFinal{}, mc, x}) : Fz}:
  +D = Tar.m_dir(top)
  +n = M.nk_node(M.NkFifo{}, M.new_meta(w, mode), maj, min)
  Equal.cong(M.Pr, Fz, z => fxr(p, FzA{ma_man(Ft.ma_pr(z), Ft.QMknod{D, c, M.NkFifo{}, mode, maj, min}), Tar.XoFinal{}, mc, x}), M.new_at(M.at(M.Ps{w, fds}, D, c, False{}), M.Ps{w, fds}, n), M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}}, F5.NEW_MISS(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc))

# lmetaat on the node just made, any owner, mode flag, mode and time
def lmg_n(+w: Fs.World, +n: Fs.Node, +ch: Bool, +U: U32, +G: U32, +cm: Bool, +mo: U32, +mt: U64.U64, +nx: U32) -> Fs.Node:
  M.with_meta(n, M.meta_set(M.meta_of(n), M.is_root(w), ch, U, G, Bool.and(cm, Bool.not(M.is_sym(n))), mo, mt, nx))

def LMG(w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +n: Fs.Node, +ch: Bool, +U: U32, +G: U32, +cm: Bool, +mo: U32, +mt: U64.U64, +nx: U32, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {M.is_free(n) == False{} : Bool})
    -> {M.lmetaat(M.Ps{F4.mk(w, d, c, n), fds}, D, c, ch, U, G, cm, mo, mt, nx) == M.Pr{M.Ps{F4.mk(w, d, c, lmg_n(w, n, ch, U, G, cm, mo, mt, nx)), fds}, M.meta_rs(M.is_root(w), ch)} : M.Pr}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +L = M.nlen(ns)
      +ps1 = {M.Ps{F4.mk(w, d, c, n), fds} : M.Ps}
      +P = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, L})
      +ns1 = M.nset(M.napp(ns, [n]), d, P)
      +n2 = lmg_n(w, n, ch, U, G, cm, mo, mt, nx)
      +rt = U32.is_eq(u, 0)
      +hd = F4.HDL(ns, d, dm, dks, hdn)
      +RS = M.meta_rs(rt, ch)
      +e1 = Equal.cong(M.Rv, M.Pr, x => M.lm_rv(x, ps1, ch, U, G, cm, mo, mt, nx), M.at(ps1, D, c, False{}), M.VHit{d, c, L}, F4.AT_NEW(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc, hn))
      +e2 = Equal.cong(Fs.Node, M.Pr, z => M.Pr{M.Ps{Fs.World{M.nset(ns1, L, M.with_meta(z, M.meta_set(M.meta_of(z), rt, ch, U, G, Bool.and(cm, Bool.not(M.is_sym(z))), mo, mt, nx))), r, cw, us, gs, u, g, k, t}, fds}, RS}, M.nget(ns1, L), n, F4.MK_GL(w, d, c, n, hd))
      +e3 = Equal.cong(List<&2, Fs.Node>, M.Pr, z => M.Pr{M.Ps{Fs.World{z, r, cw, us, gs, u, g, k, t}, fds}, RS}, M.nset(ns1, L, n2), M.nset(M.napp(ns, [n2]), d, P), F4.NSA(ns, d, P, n, n2, hd))
      Equal.trans(M.Pr, M.lm_rv(M.at(ps1, D, c, False{}), ps1, ch, U, G, cm, mo, mt, nx), M.lm_rv(M.VHit{d, c, L}, ps1, ch, U, G, cm, mo, mt, nx), M.Pr{M.Ps{F4.mk(w, d, c, n2), fds}, RS}, e1,
      Equal.trans(M.Pr, M.Pr{M.Ps{Fs.World{M.nset(ns1, L, M.with_meta(M.nget(ns1, L), M.meta_set(M.meta_of(M.nget(ns1, L)), rt, ch, U, G, Bool.and(cm, Bool.not(M.is_sym(M.nget(ns1, L)))), mo, mt, nx))), r, cw, us, gs, u, g, k, t}, fds}, RS},
        M.Pr{M.Ps{Fs.World{M.nset(ns1, L, n2), r, cw, us, gs, u, g, k, t}, fds}, RS}, M.Pr{M.Ps{F4.mk(w, d, c, n2), fds}, RS}, e2, e3))

def S_LM(+p: Nat, +top: U32, +c: String, +own: U32, +U: U32, +G: U32, +sm: U32, +mo: U32, +mt: U64.U64, +nx: U32, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +n: Fs.Node, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {M.is_free(n) == False{} : Bool})
    -> {fxr(1n+p, FzX{Tar.FxQ{Tar.QLMetaAt{top, c, own, U, G, sm, mo, mt, nx}, Tar.XoMeta{}, mc, x}, M.Ps{F4.mk(w, d, c, n), fds}})
        == fxr(p, FzA{Ma{Tar.ANum{Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(own)))}, M.Ps{F4.mk(w, d, c, lmg_n(w, n, Tar.u_nz(own), U, G, Tar.u_nz(sm), mo, mt, nx)), fds}}, Tar.XoMeta{}, mc, x}) : Fz}:
  +D = Tar.m_dir(top)
  +ch = Tar.u_nz(own)
  +cm = Tar.u_nz(sm)
  +r = {Ft.QLMeta{D, c, ch, U, G, cm, mo, mt, nx} : Ft.Rq}
  Equal.cong(M.Pr, Fz, z => fxr(p, FzA{ma_man(Ft.ma_pr(z), r), Tar.XoMeta{}, mc, x}), M.lmetaat(M.Ps{F4.mk(w, d, c, n), fds}, D, c, ch, U, G, cm, mo, mt, nx), M.Pr{M.Ps{F4.mk(w, d, c, lmg_n(w, n, ch, U, G, cm, mo, mt, nx)), fds}, M.meta_rs(M.is_root(w), ch)}, LMG(w, fds, D, d, c, n, ch, U, G, cm, mo, mt, nx, dm, dks, hD, hdn, hk, hc, hn))

def AND_F(b: Bool) -> {Bool.and(False{}, b) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# A FIFO member whose parents are open
# ------------------------------------

def mc0(+m: Hd.Mh, +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64) -> Tar.Mc:
  Tar.Mc{m, [], c, cs, 0n, off, False{}, raw, dev, ino}

def mh_k(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32) -> Hd.Mh:
  Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}

def xs_of(+on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +root: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>) -> Tar.Xs:
  Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}

# the FIFO's node after its metadata (as the machine asks it)
def fifo_n(+w: Fs.World, +R: Bool, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32) -> Fs.Node:
  lmg_n(w, Fs.NFifo{M.new_meta(w, mode)}, Tar.u_nz(Ustar.b2u(R)), uid, gid, Tar.u_nz(1), mode, mtime, ns)

def FX_FIFO(+p: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(Tar.xs_top(xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)))) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool})
    -> {fxr((6n + p : Nat), FzX{Tar.x_final(False{}, False{}, mc0(mh_k(path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino), xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)), M.Ps{w, fds}}) == fxr(p, FzX{Tar.FxSkip{xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)}, M.Ps{F4.mk(w, d, c, fifo_n(w, R, mode, uid, gid, mtime, ns)), fds}}) : Fz}:
  match R:
    case True{}:
      +mc = mc0(mh_k(path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino)
      +x = xs_of(on, stk, defer, True{}, bad, slash, at, kv, cu, cg, uw, gw, gk)
      +top = Tar.xs_top(x)
      +PS = {M.Ps{w, fds} : M.Ps}
      +NF = {Fs.NFifo{M.new_meta(w, mode)} : Fs.Node}
      +PS2 = {M.Ps{F4.mk(w, d, c, NF), fds} : M.Ps}
      +PS3 = {M.Ps{F4.mk(w, d, c, fifo_n(w, True{}, mode, uid, gid, mtime, ns)), fds} : M.Ps}
      +hm = F2.AT_MISS(PS, Tar.m_dir(top), d, c, hc, hD, F4.HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk))
      -L0 = fxr((6n + p : Nat), FzX{Tar.x_final(False{}, False{}, mc, x), PS})
      -B1 = fxr((5n + p : Nat), FzA{Ma{Tar.AKv{1, 2}, PS}, Tar.XoUnlink{False{}}, mc, x})
      -B3 = fxr((3n + p : Nat), FzA{Ma{Tar.AKv{0, U32.from_nat(0n)}, PS2}, Tar.XoFinal{}, mc, x})
      -B5 = fxr(1n+p, FzA{Ma{Tar.ANum{Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(Ustar.b2u(True{}))))}, PS3}, Tar.XoMeta{}, mc, x})
      -C = fxr(p, FzX{Tar.FxSkip{x}, PS3})
      +e1 = S_UNL((5n + p : Nat), top, c, mc, x, PS, d, hm)
      +e3 = S_MKF((3n + p : Nat), top, c, mode, maj, min, mc, x, w, fds, d, dm, dks, hD, hdn, hk, hc)
      +e5 = S_LM(1n+p, top, c, Ustar.b2u(True{}), uid, gid, 1, mode, mtime, ns, mc, x, w, fds, d, NF, dm, dks, hD, hdn, hk, hc, {==})
      +e6 = Equal.cong(Bool, Fz, b => fxr(1n+p, FzA{Ma{Tar.ANum{Tar.rs_err(M.meta_rs(b, True{}))}, PS3}, Tar.XoMeta{}, mc, x}), M.is_root(w), True{}, hr)
      Equal.trans(Fz, L0, B1, C, e1, Equal.trans(Fz, B1, B3, C, e3, Equal.trans(Fz, B3, B5, C, e5, e6)))
    case False{}:
      +mc = mc0(mh_k(path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino)
      +x = xs_of(on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk)
      +top = Tar.xs_top(x)
      +PS = {M.Ps{w, fds} : M.Ps}
      +NF = {Fs.NFifo{M.new_meta(w, mode)} : Fs.Node}
      +PS2 = {M.Ps{F4.mk(w, d, c, NF), fds} : M.Ps}
      +PS3 = {M.Ps{F4.mk(w, d, c, fifo_n(w, False{}, mode, uid, gid, mtime, ns)), fds} : M.Ps}
      +hm = F2.AT_MISS(PS, Tar.m_dir(top), d, c, hc, hD, F4.HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk))
      -L0 = fxr((6n + p : Nat), FzX{Tar.x_final(False{}, False{}, mc, x), PS})
      -B1 = fxr((5n + p : Nat), FzA{Ma{Tar.AKv{1, 2}, PS}, Tar.XoUnlink{False{}}, mc, x})
      -B3 = fxr((3n + p : Nat), FzA{Ma{Tar.AKv{0, U32.from_nat(0n)}, PS2}, Tar.XoFinal{}, mc, x})
      -B5 = fxr(1n+p, FzA{Ma{Tar.ANum{Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(Ustar.b2u(False{}))))}, PS3}, Tar.XoMeta{}, mc, x})
      -C = fxr(p, FzX{Tar.FxSkip{x}, PS3})
      +e1 = S_UNL((5n + p : Nat), top, c, mc, x, PS, d, hm)
      +e3 = S_MKF((3n + p : Nat), top, c, mode, maj, min, mc, x, w, fds, d, dm, dks, hD, hdn, hk, hc)
      +e5 = S_LM(1n+p, top, c, Ustar.b2u(False{}), uid, gid, 1, mode, mtime, ns, mc, x, w, fds, d, NF, dm, dks, hD, hdn, hk, hc, {==})
      +e6 = Equal.cong(Bool, Fz, z => fxr(1n+p, FzA{Ma{Tar.ANum{Tar.rs_err(Bool.pick(M.Rs, z, M.RErr{M.EOther{}}, M.ROk{0n}))}, PS3}, Tar.XoMeta{}, mc, x}), Bool.and(False{}, Bool.not(M.is_root(w))), False{}, AND_F(Bool.not(M.is_root(w))))
      Equal.trans(Fz, L0, B1, C, e1, Equal.trans(Fz, B1, B3, C, e3, Equal.trans(Fz, B3, B5, C, e5, e6)))
