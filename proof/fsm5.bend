# fsm.bend's extraction steps, continued: a symlink, a FIFO, a device (as
# root; skipped otherwise) made on a missing good name, their metadata
# set by name (LMN); a hard link to an existing non-directory (ELINK), or
# to a missing name (ELINK_MISS: nothing changes).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# A new node's metadata set by name
# ---------------------------------

def LA(rv: M.Rv, +ps: M.Ps, +w: Fs.World, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.ps_w(M.pr_ps(M.lm_rv(rv, ps, M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m))))

def RN2(+n: Fs.Node, +w: Fs.World, +ns1: List<&2, Fs.Node>, +L: Nat, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.w_nodes(w, M.nset(ns1, L, M.with_meta(n, M.meta_set(M.meta_of(n), M.is_root(w), M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), Bool.and(chmod, Bool.not(M.is_sym(n))), M.m_mode(m), M.m_mtime(m), M.m_ns(m)))))

# the node after its metadata is set by name (a symlink's mode kept)
def lmn(+w: Fs.World, +n: Fs.Node, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Fs.Node:
  M.with_meta(n, F4.xm(w, m, un, gn, Bool.and(chmod, Bool.not(M.is_sym(n))), M.meta_of(n)))

def LMN(w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +n: Fs.Node, +v: Nat, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {M.is_free(n) == False{} : Bool})
    -> {M.ps_w(M.lmeta_x(M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{v}}, D, c, chmod, m, un, gn)) == F4.mk(w, d, c, lmn(w, n, chmod, m, un, gn)) : Fs.World}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      -W = Fs.World
      +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +L = M.nlen(ns)
      +ps1 = {M.Ps{F4.mk(w, d, c, n), fds} : M.Ps}
      +P = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, L})
      +ns1 = M.nset(M.napp(ns, [n]), d, P)
      +n2 = lmn(w, n, chmod, m, un, gn)
      +hd = F4.HDL(ns, d, dm, dks, hdn)
      +e1 = Equal.cong(M.Rv, W, x => LA(x, ps1, w, chmod, m, un, gn), M.at(ps1, D, c, False{}), M.VHit{d, c, L}, F4.AT_NEW(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc, hn))
      +e2 = Equal.cong(Fs.Node, W, z => RN2(z, w, ns1, L, chmod, m, un, gn), M.nget(ns1, L), n, F4.MK_GL(w, d, c, n, hd))
      +e3 = Equal.cong(List<&2, Fs.Node>, W, z => M.w_nodes(w, z), M.nset(ns1, L, n2), M.nset(M.napp(ns, [n2]), d, P), F4.NSA(ns, d, P, n, n2, hd))
      Equal.trans(W, LA(M.at(ps1, D, c, False{}), ps1, w, chmod, m, un, gn), LA(M.VHit{d, c, L}, ps1, w, chmod, m, un, gn), F4.mk(w, d, c, n2), e1,
      Equal.trans(W, RN2(M.nget(ns1, L), w, ns1, L, chmod, m, un, gn), RN2(n, w, ns1, L, chmod, m, un, gn), F4.mk(w, d, c, n2), e2, e3))

# a node made on a missing name
def NEW_MISS(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +n: Fs.Node, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.new_at(M.at(M.Ps{w, fds}, D, c, False{}), M.Ps{w, fds}, n) == M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}} : M.Pr}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +hd = F4.HDL(Fs.nodes(w), d, dm, dks, hdn)
  Equal.trans(M.Pr, M.new_at(M.at(ps, D, c, False{}), ps, n), M.Pr{M.Ps{M.mknode(w, d, c, n), fds}, M.ROk{0n}}, M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}},
    Equal.cong(M.Rv, M.Pr, x => M.new_at(x, ps, n), M.at(ps, D, c, False{}), M.VMiss{d, c}, F2.AT_MISS(ps, D, d, c, hc, hD, F4.HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk))),
    Equal.cong(Fs.World, M.Pr, z => M.Pr{M.Ps{z, fds}, M.ROk{0n}}, M.mknode(w, d, c, n), F4.mk(w, d, c, n), F4.MK(w, d, c, n, hd)))

# made by a call on ps (unlink-first done: a no-op), then the metadata by name
def MKM(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +n: Fs.Node, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, -call: M.Pr,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {M.is_free(n) == False{} : Bool},
    +he: {call == M.new_at(M.at(M.Ps{w, fds}, D, c, False{}), M.Ps{w, fds}, n) : M.Pr})
    -> {M.ps_w(M.lmeta_x(call, D, c, chmod, m, un, gn)) == F4.mk(w, d, c, lmn(w, n, chmod, m, un, gn)) : Fs.World}:
  +e = Equal.trans(M.Pr, call, M.new_at(M.at(M.Ps{w, fds}, D, c, False{}), M.Ps{w, fds}, n), M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}}, he, NEW_MISS(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc))
  Equal.trans(Fs.World, M.ps_w(M.lmeta_x(call, D, c, chmod, m, un, gn)), M.ps_w(M.lmeta_x(M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}}, D, c, chmod, m, un, gn)), F4.mk(w, d, c, lmn(w, n, chmod, m, un, gn)),
    Equal.cong(M.Pr, Fs.World, p => M.ps_w(M.lmeta_x(p, D, c, chmod, m, un, gn)), call, M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}}, e),
    LMN(w, fds, D, d, c, n, 0n, chmod, m, un, gn, dm, dks, hD, hdn, hk, hc, hn))

def UNL(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.unlink_first(M.Ps{w, fds}, D, c) == M.Ps{w, fds} : M.Ps}:
  F2.UNL_MISS(M.Ps{w, fds}, D, d, c, hc, hD, F4.HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk))

def sym_node(+w: Fs.World, +tg: String) -> Fs.Node:
  Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, tg}

# a symlink
def ESYM(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +tg: String, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.ps_w(M.x_file(Fs.ESym{m, tg}, cs, M.Ps{w, fds}, D, c, un, gn)) == F4.mk(w, d, c, lmn(w, sym_node(w, tg), False{}, m, un, gn)) : Fs.World}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +n = sym_node(w, tg)
  Equal.trans(Fs.World, M.ps_w(M.lmeta_x(M.symlinkat(M.unlink_first(ps, D, c), tg, D, c), D, c, False{}, m, un, gn)), M.ps_w(M.lmeta_x(M.symlinkat(ps, tg, D, c), D, c, False{}, m, un, gn)), F4.mk(w, d, c, lmn(w, n, False{}, m, un, gn)),
    Equal.cong(M.Ps, Fs.World, q => M.ps_w(M.lmeta_x(M.symlinkat(q, tg, D, c), D, c, False{}, m, un, gn)), M.unlink_first(ps, D, c), ps, UNL(w, fds, D, d, c, dm, dks, hD, hdn, hk, hc)),
    MKM(w, fds, D, d, c, n, False{}, m, un, gn, dm, dks, M.symlinkat(ps, tg, D, c), hD, hdn, hk, hc, {==}, {==}))

# a FIFO: made 0600, then its metadata
def EFIFO(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.ps_w(M.x_file(Fs.EFifo{m}, cs, M.Ps{w, fds}, D, c, un, gn)) == F4.mk(w, d, c, lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, m, un, gn)) : Fs.World}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +n = {Fs.NFifo{M.new_meta(w, 384)} : Fs.Node}
  Equal.trans(Fs.World, M.ps_w(M.lmeta_x(M.mknodat(M.unlink_first(ps, D, c), D, c, M.NkFifo{}, 384, 0, 0), D, c, True{}, m, un, gn)), M.ps_w(M.lmeta_x(M.mknodat(ps, D, c, M.NkFifo{}, 384, 0, 0), D, c, True{}, m, un, gn)), F4.mk(w, d, c, lmn(w, n, True{}, m, un, gn)),
    Equal.cong(M.Ps, Fs.World, q => M.ps_w(M.lmeta_x(M.mknodat(q, D, c, M.NkFifo{}, 384, 0, 0), D, c, True{}, m, un, gn)), M.unlink_first(ps, D, c), ps, UNL(w, fds, D, d, c, dm, dks, hD, hdn, hk, hc)),
    MKM(w, fds, D, d, c, n, True{}, m, un, gn, dm, dks, M.mknodat(ps, D, c, M.NkFifo{}, 384, 0, 0), hD, hdn, hk, hc, {==}, {==}))

# mknodat of a device as root: the node made
def MKNOD_DEV(b: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +c: String, +x: U32, +y: U32, +hr: {M.is_root(w) == True{} : Bool})
    -> {M.mknodat(M.Ps{w, fds}, D, c, M.blk_nk(b), 384, x, y) == M.new_at(M.at(M.Ps{w, fds}, D, c, False{}), M.Ps{w, fds}, Fs.NDev{M.new_meta(w, 384), b, x, y}) : M.Pr}:
  match b:
    case True{}:
      +ps = {M.Ps{w, fds} : M.Ps}
      Equal.cong(Bool, M.Pr, z => M.mknod_go(Bool.not(z), M.at(ps, D, c, False{}), ps, Fs.NDev{M.new_meta(w, 384), True{}, x, y}), M.is_root(w), True{}, hr)
    case False{}:
      +ps = {M.Ps{w, fds} : M.Ps}
      Equal.cong(Bool, M.Pr, z => M.mknod_go(Bool.not(z), M.at(ps, D, c, False{}), ps, Fs.NDev{M.new_meta(w, 384), False{}, x, y}), M.is_root(w), True{}, hr)

# a device as root: made 0600, then its metadata
def EDEV_R(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +b: Bool, +x: U32, +y: U32, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hr: {M.is_root(w) == True{} : Bool},
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.ps_w(M.x_file(Fs.EDev{m, b, x, y}, cs, M.Ps{w, fds}, D, c, un, gn)) == F4.mk(w, d, c, lmn(w, Fs.NDev{M.new_meta(w, 384), b, x, y}, True{}, m, un, gn)) : Fs.World}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +n = {Fs.NDev{M.new_meta(w, 384), b, x, y} : Fs.Node}
  +K = M.blk_nk(b)
  +e0 = Equal.cong(Bool, Fs.World, z => M.ps_w(M.x_dev(z, ps, D, c, K, m, x, y, un, gn)), M.is_root(w), True{}, hr)
  Equal.trans(Fs.World, M.ps_w(M.x_dev(M.is_root(w), ps, D, c, K, m, x, y, un, gn)), M.ps_w(M.lmeta_x(M.mknodat(M.unlink_first(ps, D, c), D, c, K, 384, x, y), D, c, True{}, m, un, gn)), F4.mk(w, d, c, lmn(w, n, True{}, m, un, gn)), e0,
  Equal.trans(Fs.World, M.ps_w(M.lmeta_x(M.mknodat(M.unlink_first(ps, D, c), D, c, K, 384, x, y), D, c, True{}, m, un, gn)), M.ps_w(M.lmeta_x(M.mknodat(ps, D, c, K, 384, x, y), D, c, True{}, m, un, gn)), F4.mk(w, d, c, lmn(w, n, True{}, m, un, gn)),
    Equal.cong(M.Ps, Fs.World, q => M.ps_w(M.lmeta_x(M.mknodat(q, D, c, K, 384, x, y), D, c, True{}, m, un, gn)), M.unlink_first(ps, D, c), ps, UNL(w, fds, D, d, c, dm, dks, hD, hdn, hk, hc)),
    MKM(w, fds, D, d, c, n, True{}, m, un, gn, dm, dks, M.mknodat(ps, D, c, K, 384, x, y), hD, hdn, hk, hc, {==}, MKNOD_DEV(b, w, fds, D, c, x, y, hr))))

# a device, not as root: nothing
def EDEV_U(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +b: Bool, +x: U32, +y: U32, +un: String, +gn: String, +hr: {M.is_root(w) == False{} : Bool})
    -> {M.ps_w(M.x_file(Fs.EDev{m, b, x, y}, cs, M.Ps{w, fds}, D, c, un, gn)) == w : Fs.World}:
  Equal.cong(Bool, Fs.World, z => M.ps_w(M.x_dev(z, M.Ps{w, fds}, D, c, M.blk_nk(b), m, x, y, un, gn)), M.is_root(w), False{}, hr)

# Hard links
# ----------

def PSW_CLD(ps: M.Ps, d: M.Dir) -> {M.ps_w(M.close_dir(ps, d)) == M.ps_w(ps) : Fs.World}:
  match ps, d:
    case M.Ps{w, fds}, M.DCwd{}:
      {==}
    case M.Ps{w, fds}, M.DFd{a}:
      {==}

# a directory argument kept by a frame of all the old descriptors
def DFR(+w: Fs.World, +fds: List<&2, M.Fd>, +fds2: List<&2, M.Fd>, D: M.Dir, +d: Nat, +h: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, fr: F3.FR(fds, fds2, M.flen(fds))) -> {M.dres(M.Ps{w, fds2}, D) == M.DOk{d} : M.Dr}:
  match D:
    case M.DCwd{}:
      h
    case M.DFd{+a}:
      +ns = Fs.nodes(w)
      Equal.trans(M.Dr, M.dfd(M.fget(fds2, a), ns), M.dfd(M.fget(fds, a), ns), M.DOk{d},
        Equal.cong(M.Fd, M.Dr, f => M.dfd(f, ns), M.fget(fds2, a), M.fget(fds, a), fr(a, F3.FD_LT(fds, a, ns, d, h))), h)

def LK_OLD(b: Bool, +ps: M.Ps, +nv: M.Rv, +j: Nat, +hb: {b == False{} : Bool}) -> {M.lnk_old(b, nv, ps, j) == M.lnk_new(nv, ps, j) : M.Pr}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.tf({M.lnk_old(True{}, nv, ps, j) == M.lnk_new(nv, ps, j) : M.Pr}, hb)
    case False{}:
      {==}

def LX(ch: M.Ch, +tc: String, +D: M.Dir, +c: String) -> Fs.World:
  M.ps_w(M.x_link_ch(ch, tc, D, c))

# the link made from the reached target directory
def ELINK.l(+w: Fs.World, +fds2: List<&2, M.Fd>, +D2: M.Dir, +D: M.Dir, +d: Nat, +c: String, +td: Nat, +tc: String, +j: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD2: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{td} : M.Dr}, +hD: {M.dres(M.Ps{w, fds2}, D) == M.DOk{d} : M.Dr}, +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, tc) == Some{j} : Maybe<&2, Nat>}, +htc: {M.cname_ok(tc) == True{} : Bool},
    +hjd: {M.is_dir(M.nget(Fs.nodes(w), j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(Fs.nodes(w), j)) == False{} : Bool},
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.ps_w(M.close_dir(M.pr_ps(M.linkat(M.Ps{w, fds2}, D2, tc, D, c)), D2)) == M.addkid(w, d, c, j) : Fs.World}:
  +ps = {M.Ps{w, fds2} : M.Ps}
  +ns = Fs.nodes(w)
  +htk2 = Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, td)), tc), M.kfind(tks, tc), Some{j}, Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), tc), M.nget(ns, td), Fs.NDir{tm, tks}, htn), htk)
  +eo = F2.AT_HIT(ps, D2, td, tc, j, htc, hD2, htk2, hjf)
  +en = F2.AT_MISS(ps, D, d, c, hc, hD, F4.HKM(ns, d, c, dm, dks, hdn, hk))
  +e1 = PSW_CLD(M.pr_ps(M.linkat(ps, D2, tc, D, c)), D2)
  +e2 = Equal.cong(M.Rv, Fs.World, x => M.ps_w(M.pr_ps(M.lnk_rv(x, M.at(ps, D, c, False{}), ps))), M.at(ps, D2, tc, False{}), M.VHit{td, tc, j}, eo)
  +e3 = Equal.cong(M.Pr, Fs.World, p => M.ps_w(M.pr_ps(p)), M.lnk_old(M.is_dir(M.nget(ns, j)), M.at(ps, D, c, False{}), ps, j), M.lnk_new(M.at(ps, D, c, False{}), ps, j), LK_OLD(M.is_dir(M.nget(ns, j)), ps, M.at(ps, D, c, False{}), j, hjd))
  +e4 = Equal.cong(M.Rv, Fs.World, x => M.ps_w(M.pr_ps(M.lnk_new(x, ps, j))), M.at(ps, D, c, False{}), M.VMiss{d, c}, en)
  Equal.trans(Fs.World, M.ps_w(M.close_dir(M.pr_ps(M.linkat(ps, D2, tc, D, c)), D2)), M.ps_w(M.pr_ps(M.linkat(ps, D2, tc, D, c))), M.addkid(w, d, c, j), e1,
  Equal.trans(Fs.World, M.ps_w(M.pr_ps(M.lnk_rv(M.at(ps, D2, tc, False{}), M.at(ps, D, c, False{}), ps))), M.ps_w(M.pr_ps(M.lnk_old(M.is_dir(M.nget(ns, j)), M.at(ps, D, c, False{}), ps, j))), M.addkid(w, d, c, j), e2,
  Equal.trans(Fs.World, M.ps_w(M.pr_ps(M.lnk_old(M.is_dir(M.nget(ns, j)), M.at(ps, D, c, False{}), ps, j))), M.ps_w(M.pr_ps(M.lnk_new(M.at(ps, D, c, False{}), ps, j))), M.addkid(w, d, c, j), e3, e4)))

# a missing target: nothing
def ELINK_M.l(+w: Fs.World, +fds2: List<&2, M.Fd>, +D2: M.Dir, +D: M.Dir, +c: String, +td: Nat, +tc: String, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>,
    +hD2: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{td} : M.Dr}, +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, tc) == None{} : Maybe<&2, Nat>}, +htc: {M.cname_ok(tc) == True{} : Bool})
    -> {M.ps_w(M.close_dir(M.pr_ps(M.linkat(M.Ps{w, fds2}, D2, tc, D, c)), D2)) == w : Fs.World}:
  +ps = {M.Ps{w, fds2} : M.Ps}
  +ns = Fs.nodes(w)
  +eo = F2.AT_MISS(ps, D2, td, tc, htc, hD2, F4.HKM(ns, td, tc, tm, tks, htn, htk))
  Equal.trans(Fs.World, M.ps_w(M.close_dir(M.pr_ps(M.linkat(ps, D2, tc, D, c)), D2)), M.ps_w(M.pr_ps(M.linkat(ps, D2, tc, D, c))), w, PSW_CLD(M.pr_ps(M.linkat(ps, D2, tc, D, c)), D2),
    Equal.cong(M.Rv, Fs.World, x => M.ps_w(M.pr_ps(M.lnk_rv(x, M.at(ps, D, c, False{}), ps))), M.at(ps, D2, tc, False{}), M.VMiss{td, tc}, eo))

# the target's directory reached from the cwd: what x_link_ch makes of it
def ELINK.c(+w: Fs.World, +fds: List<&2, M.Fd>, +tcs: List<&2, String>, +td: Nat, +tc: String, +D: M.Dir, +c: String, -R: Fs.World,
    +htl: {M.slast(tcs) == tc : String},
    k: @+fds2: List<&2, M.Fd> -> @+D2: M.Dir -> @+hD2: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{td} : M.Dr} -> @fr: F3.FR(fds, fds2, M.flen(fds)) -> {M.ps_w(M.close_dir(M.pr_ps(M.linkat(M.Ps{w, fds2}, D2, tc, D, c)), D2)) == R : Fs.World},
    r: F3.CR(M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), w, fds, td, M.flen(fds)))
    -> {LX(M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), M.slast(tcs), D, c) == R : Fs.World}:
  match r:
    case (+fds2, r1):
      match r1:
        case (+D2, r2):
          match r2:
            case (+he, r3):
              match r3:
                case (+hd, fr):
                  +X = M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{})
                  Equal.trans(Fs.World, LX(X, M.slast(tcs), D, c), LX(M.ChOk{M.Ps{w, fds2}, D2}, tc, D, c), R,
                    Equal.trans(Fs.World, LX(X, M.slast(tcs), D, c), LX(X, tc, D, c), LX(M.ChOk{M.Ps{w, fds2}, D2}, tc, D, c),
                      Equal.cong(String, Fs.World, z => LX(X, z, D, c), M.slast(tcs), tc, htl),
                      Equal.cong(M.Ch, Fs.World, z => LX(z, tc, D, c), X, M.ChOk{M.Ps{w, fds2}, D2}, he)),
                    k(fds2, D2, hd, fr))

# the link's steps before the chain: a safe target, not the entry's own
# name; c missing (unlink-first a no-op)
def ELINK.p(+w: Fs.World, +fds: List<&2, M.Fd>, +to: String, +tcs: List<&2, String>, +cs: List<&2, String>, +D: M.Dir, +d: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +un: String, +gn: String,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool})
    -> {M.ps_w(M.x_file(Fs.ELink{to}, cs, M.Ps{w, fds}, D, c, un, gn)) == LX(M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), M.slast(tcs), D, c) : Fs.World}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +e1 = Equal.cong(Maybe<&2, List<&2, String>>, Fs.World, z => M.ps_w(M.x_link_t(z, cs, ps, D, c)), M.clean(to), Some{tcs}, hto)
  +e2 = Equal.cong(Bool, Fs.World, b => M.ps_w(Bool.pick(M.Ps, b, ps, M.x_link_ch(M.chain(M.sinit(tcs), M.ChOk{M.unlink_first(ps, D, c), M.DCwd{}}, False{}), M.slast(tcs), D, c))), M.seq(tcs, cs), False{}, hne)
  +e3 = Equal.cong(M.Ps, Fs.World, q => LX(M.chain(M.sinit(tcs), M.ChOk{q, M.DCwd{}}, False{}), M.slast(tcs), D, c), M.unlink_first(ps, D, c), ps, UNL(w, fds, D, d, c, dm, dks, hD, hdn, hk, hc))
  Equal.trans(Fs.World, M.ps_w(M.x_link_t(M.clean(to), cs, ps, D, c)), M.ps_w(M.x_link_t(Some{tcs}, cs, ps, D, c)), LX(M.chain(M.sinit(tcs), M.ChOk{ps, M.DCwd{}}, False{}), M.slast(tcs), D, c), e1,
  Equal.trans(Fs.World, M.ps_w(Bool.pick(M.Ps, M.seq(tcs, cs), ps, M.x_link_ch(M.chain(M.sinit(tcs), M.ChOk{M.unlink_first(ps, D, c), M.DCwd{}}, False{}), M.slast(tcs), D, c))), LX(M.chain(M.sinit(tcs), M.ChOk{M.unlink_first(ps, D, c), M.DCwd{}}, False{}), M.slast(tcs), D, c), LX(M.chain(M.sinit(tcs), M.ChOk{ps, M.DCwd{}}, False{}), M.slast(tcs), D, c), e2, e3))

# ELINK: a hard link to an existing non-directory: its inode named c in d
def ELINK(+w: Fs.World, +fds: List<&2, M.Fd>, +to: String, +tcs: List<&2, String>, +cs: List<&2, String>, +D: M.Dir, +d: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +un: String, +gn: String,
    +td: Nat, +tc: String, +j: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},
    hp: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), td), +htl: {M.slast(tcs) == tc : String}, +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, tc) == Some{j} : Maybe<&2, Nat>}, +htc: {M.cname_ok(tc) == True{} : Bool},
    +hjd: {M.is_dir(M.nget(Fs.nodes(w), j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(Fs.nodes(w), j)) == False{} : Bool})
    -> {M.ps_w(M.x_file(Fs.ELink{to}, cs, M.Ps{w, fds}, D, c, un, gn)) == M.addkid(w, d, c, j) : Fs.World}:
  +N = M.flen(fds)
  Equal.trans(Fs.World, M.ps_w(M.x_file(Fs.ELink{to}, cs, M.Ps{w, fds}, D, c, un, gn)), LX(M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), M.slast(tcs), D, c), M.addkid(w, d, c, j),
    ELINK.p(w, fds, to, tcs, cs, D, d, c, dm, dks, un, gn, hD, hdn, hk, hc, hto, hne),
    ELINK.c(w, fds, tcs, td, tc, D, c, M.addkid(w, d, c, j), htl,
      +fds2 => +D2 => +hD2 => fr => ELINK.l(w, fds2, D2, D, d, c, td, tc, j, tm, tks, dm, dks, hD2, DFR(w, fds, fds2, D, d, hD, fr), htn, htk, htc, hjd, hjf, hdn, hk, hc), F3.CHAIN(M.sinit(tcs), w, fds, M.DCwd{}, Fs.cwd(w), td, False{}, N, {==}, F3.NLT_REFL(N), {==}, hp)))

# ELINK_MISS: a hard link whose target is missing (a device not made): nothing
def ELINK_MISS(+w: Fs.World, +fds: List<&2, M.Fd>, +to: String, +tcs: List<&2, String>, +cs: List<&2, String>, +D: M.Dir, +d: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +un: String, +gn: String,
    +td: Nat, +tc: String, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},
    hp: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), td), +htl: {M.slast(tcs) == tc : String}, +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, tc) == None{} : Maybe<&2, Nat>}, +htc: {M.cname_ok(tc) == True{} : Bool})
    -> {M.ps_w(M.x_file(Fs.ELink{to}, cs, M.Ps{w, fds}, D, c, un, gn)) == w : Fs.World}:
  +N = M.flen(fds)
  Equal.trans(Fs.World, M.ps_w(M.x_file(Fs.ELink{to}, cs, M.Ps{w, fds}, D, c, un, gn)), LX(M.chain(M.sinit(tcs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), M.slast(tcs), D, c), w,
    ELINK.p(w, fds, to, tcs, cs, D, d, c, dm, dks, un, gn, hD, hdn, hk, hc, hto, hne),
    ELINK.c(w, fds, tcs, td, tc, D, c, w, htl,
      +fds2 => +D2 => +hD2 => fr => ELINK_M.l(w, fds2, D2, D, c, td, tc, tm, tks, hD2, htn, htk, htc), F3.CHAIN(M.sinit(tcs), w, fds, M.DCwd{}, Fs.cwd(w), td, False{}, N, {==}, F3.NLT_REFL(N), {==}, hp)))
