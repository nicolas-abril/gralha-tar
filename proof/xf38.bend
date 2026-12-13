# bridge-xfile, layer 38: the archive file's frame BACKWARDS across a
# regular member's data (for xf35: xf30 DATAF asks xf8 FX at the state
# before the data, Ps{w2, fds2}, while the fs layer's RX -- hence xf32
# KBE's KB -- is at rl58 PSF(w2, fds2, fd, d, ..), the state after it).
#   PSF's world is w2 with one node i rewritten twice: M.write's wr_node
#   (kids kept: WRK; bytes changed, so i /= iF: fdw1 of the write descriptor,
#   NEI) and fmc's meta_at (with_meta keeps kids and bytes: WMK / WMB); the
#   close keeps the world; the cwd is w2's throughout.
#   KBN / KBNW: KB through nset(ns, i, n) when n keeps i's kids and bytes /
#     keeps its kids and i /= iF (fst4 KS_SET, fsm1 ngs_ne, NBSET).
#   KBPSF(w, fds, fd, d, .., hw: fdw_ok(fds, iF), kb: KB at PSF's world)
#     : KB(nodes w, cwd w, F, iF, B)   (no premise on fd: any descriptor).
#   FXPSF: with fdw_ok(fds, iF), FX at Ps{w, fds}.
#   FXR: xf32 FXE's twin for the regular member: FX at the state before the
#     fs layer (ps, ps_w ps == xw X), tame_e(E), xcn(E), the fs layer's RX
#     world fact at PSF (ps_w(PSF(w2, fds2, ..)) == xw(x_ent(E, X))) and fw
#     on fds2 give FX at Ps{w2, fds2} -- what xf30 DATAF asks.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fst4.bend as FT4
import ./rl6.bend as RL6
import ./rl58.bend as RL58
import ./xf8.bend as XF8
import ./xf32.bend as XF32
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64

# a write keeps a node's kids
def WRK(n: Fs.Node, +t: U64.U64, +off: Nat, +bs: List<&2, U32>) -> {M.kids_of(M.wr_node(n, t, off, bs)) == M.kids_of(n) : List<&2, Fs.Kid>}:
  match n:
    case Fs.NReg{m, d}:
      match m:
        case Fs.Meta{md, o, x, u, g}:
          {==}
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NSym{m, t2}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

# with_meta keeps a node's kids and bytes
def WMK(n: Fs.Node, +m: Fs.Meta) -> {M.kids_of(M.with_meta(n, m)) == M.kids_of(n) : List<&2, Fs.Kid>}:
  match n:
    case Fs.NReg{o, d}:
      {==}
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NSym{o, t}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

def WMB(n: Fs.Node, +m: Fs.Meta) -> {Tar.node_bytes(M.with_meta(n, m)) == Tar.node_bytes(n) : Maybe<&2, List<&2, U32>>}:
  match n:
    case Fs.NReg{o, d}:
      {==}
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NSym{o, t}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

# a node replaced by one with the same bytes (fst4 KS_SET's twin)
def NBSET(ns: List<&2, Fs.Node>, d: Nat, j: Nat, +n: Fs.Node, +hb: {Tar.node_bytes(n) == Tar.node_bytes(M.nget(ns, d)) : Maybe<&2, List<&2, U32>>})
    -> {Tar.node_bytes(M.nget(M.nset(ns, d, n), j)) == Tar.node_bytes(M.nget(ns, j)) : Maybe<&2, List<&2, U32>>}:
  match ns, d, j:
    case Nil{}, d, j:
      {==}
    case Con{x, r}, 0n, 0n:
      hb
    case Con{x, r}, 0n, 1n+q:
      {==}
    case Con{x, r}, 1n+p, 0n:
      {==}
    case Con{x, r}, 1n+p, 1n+q:
      NBSET(r, p, q, n, hb)

# the write descriptor's node is not the archive file's
def NEI(+i: Nat, +iF: Nat, +h: {XF8.fdw1(M.FdOpen{i, True{}, 0n}, iF) == True{} : Bool}) -> {Nat.is_eq(i, iF) == False{} : Bool}:
  Nt.not.t(Nat.is_eq(i, iF), Equal.sym(Bool, Bool.not(Nat.is_eq(i, iF)), True{}, h))

# KB through nset(ns, i, n): n keeps i's kids and bytes
def KBN(+ns: List<&2, Fs.Node>, +i: Nat, +n: Fs.Node, +c: Nat, +F: String, +iF: Nat, +B: List<&2, U32>,
    +hk: {M.kids_of(n) == M.kids_of(M.nget(ns, i)) : List<&2, Fs.Kid>}, +hb: {Tar.node_bytes(n) == Tar.node_bytes(M.nget(ns, i)) : Maybe<&2, List<&2, U32>>},
    kb: XF8.KB(M.nset(ns, i, n), c, F, iF, B)) -> XF8.KB(ns, c, F, iF, B):
  match kb:
    case (+h1, +h2):
      (Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, c)), F), M.kfind(M.kids_of(M.nget(M.nset(ns, i, n), c)), F), Some{iF},
         Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, l => M.kfind(l, F), M.kids_of(M.nget(ns, c)), M.kids_of(M.nget(M.nset(ns, i, n), c)),
           Equal.sym(List<&2, Fs.Kid>, M.kids_of(M.nget(M.nset(ns, i, n), c)), M.kids_of(M.nget(ns, c)), FT4.KS_SET(ns, i, c, n, hk))), h1),
       Equal.trans(Maybe<&2, List<&2, U32>>, Tar.node_bytes(M.nget(ns, iF)), Tar.node_bytes(M.nget(M.nset(ns, i, n), iF)), Some{B},
         Equal.sym(Maybe<&2, List<&2, U32>>, Tar.node_bytes(M.nget(M.nset(ns, i, n), iF)), Tar.node_bytes(M.nget(ns, iF)), NBSET(ns, i, iF, n, hb)), h2))

# KB through nset(ns, i, n): n keeps i's kids and i /= iF
def KBNW(+ns: List<&2, Fs.Node>, +i: Nat, +n: Fs.Node, +c: Nat, +F: String, +iF: Nat, +B: List<&2, U32>,
    +hk: {M.kids_of(n) == M.kids_of(M.nget(ns, i)) : List<&2, Fs.Kid>}, +hne: {Nat.is_eq(i, iF) == False{} : Bool},
    kb: XF8.KB(M.nset(ns, i, n), c, F, iF, B)) -> XF8.KB(ns, c, F, iF, B):
  match kb:
    case (+h1, +h2):
      (Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, c)), F), M.kfind(M.kids_of(M.nget(M.nset(ns, i, n), c)), F), Some{iF},
         Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, l => M.kfind(l, F), M.kids_of(M.nget(ns, c)), M.kids_of(M.nget(M.nset(ns, i, n), c)),
           Equal.sym(List<&2, Fs.Kid>, M.kids_of(M.nget(M.nset(ns, i, n), c)), M.kids_of(M.nget(ns, c)), FT4.KS_SET(ns, i, c, n, hk))), h1),
       Equal.trans(Maybe<&2, List<&2, U32>>, Tar.node_bytes(M.nget(ns, iF)), Tar.node_bytes(M.nget(M.nset(ns, i, n), iF)), Some{B},
         Equal.cong(Fs.Node, Maybe<&2, List<&2, U32>>, y => Tar.node_bytes(y), M.nget(ns, iF), M.nget(M.nset(ns, i, n), iF),
           Equal.sym(Fs.Node, M.nget(M.nset(ns, i, n), iF), M.nget(ns, iF), F1.ngs_ne(ns, i, iF, n, hne))), h2))

# fmc's fmeta + close, backwards (any descriptor)
def KBFM(f: M.Fd, +ns0: List<&2, Fs.Node>, +r: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +k: U32, +tn: U64.U64,
    +fds: List<&2, M.Fd>, +fd: Nat, +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32, +F: String, +iF: Nat, +B: List<&2, U32>,
    kb: XF8.KB(Fs.nodes(M.ps_w(M.pr_ps(M.close(M.pr_ps(M.fm_fd(f, M.Ps{Fs.World{ns0, r, c, us, gs, eu, eg, k, tn}, fds}, ch, U, G, mo, mt, nx)), fd)))),
      Fs.cwd(M.ps_w(M.pr_ps(M.close(M.pr_ps(M.fm_fd(f, M.Ps{Fs.World{ns0, r, c, us, gs, eu, eg, k, tn}, fds}, ch, U, G, mo, mt, nx)), fd)))), F, iF, B))
    -> XF8.KB(ns0, c, F, iF, B):
  match f:
    case M.FdOpen{+i, wr, off}:
      KBN(ns0, i, M.with_meta(M.nget(ns0, i), M.meta_set(M.meta_of(M.nget(ns0, i)), U32.is_eq(eu, 0), ch, U, G, Bool.and(True{}, Bool.not(M.is_sym(M.nget(ns0, i)))), mo, mt, nx)), c, F, iF, B,
        WMK(M.nget(ns0, i), M.meta_set(M.meta_of(M.nget(ns0, i)), U32.is_eq(eu, 0), ch, U, G, Bool.and(True{}, Bool.not(M.is_sym(M.nget(ns0, i)))), mo, mt, nx)),
        WMB(M.nget(ns0, i), M.meta_set(M.meta_of(M.nget(ns0, i)), U32.is_eq(eu, 0), ch, U, G, Bool.and(True{}, Bool.not(M.is_sym(M.nget(ns0, i)))), mo, mt, nx)), kb)
    case M.FdNone{}:
      kb

# the write, then fmc, backwards
def KBPSF.k(f: M.Fd, +ns0: List<&2, Fs.Node>, +r: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +k: U32, +tn: U64.U64,
    +fds: List<&2, M.Fd>, +fd: Nat, +d: List<&2, U32>, +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32, +F: String, +iF: Nat, +B: List<&2, U32>,
    +h1: {XF8.fdw1(f, iF) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(M.ps_w(RL6.fmc(M.pr_ps(M.wr_fd(f, M.Ps{Fs.World{ns0, r, c, us, gs, eu, eg, k, tn}, fds}, fd, d)), fd, ch, U, G, mo, mt, nx))),
      Fs.cwd(M.ps_w(RL6.fmc(M.pr_ps(M.wr_fd(f, M.Ps{Fs.World{ns0, r, c, us, gs, eu, eg, k, tn}, fds}, fd, d)), fd, ch, U, G, mo, mt, nx))), F, iF, B))
    -> XF8.KB(ns0, c, F, iF, B):
  match f:
    case M.FdOpen{+i, wr, +off}:
      match wr:
        case True{}:
          KBNW(ns0, i, M.wr_node(M.nget(ns0, i), tn, off, d), c, F, iF, B, WRK(M.nget(ns0, i), tn, off, d), NEI(i, iF, h1),
            KBFM(M.fget(M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(off, List.length(&2, U32, d))}), fd), M.nset(ns0, i, M.wr_node(M.nget(ns0, i), tn, off, d)), r, c, us, gs, eu, eg, k, tn,
              M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(off, List.length(&2, U32, d))}), fd, ch, U, G, mo, mt, nx, F, iF, B, kb))
        case False{}:
          KBFM(M.fget(fds, fd), ns0, r, c, us, gs, eu, eg, k, tn, fds, fd, ch, U, G, mo, mt, nx, F, iF, B, kb)
    case M.FdNone{}:
      KBFM(M.fget(fds, fd), ns0, r, c, us, gs, eu, eg, k, tn, fds, fd, ch, U, G, mo, mt, nx, F, iF, B, kb)

# Exported: the archive file's KB before a regular member's data, from the one after it
def KBPSF(w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, +x2: Tar.Xs, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +F: String, +iF: Nat, +B: List<&2, U32>, +hw: {XF8.fdw_ok(fds, iF) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(M.ps_w(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns))), Fs.cwd(M.ps_w(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns))), F, iF, B))
    -> XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B):
  match w:
    case Fs.World{+ns0, +r, +c, +us, +gs, +eu, +eg, +k, +tn}:
      KBPSF.k(M.fget(fds, U32.to_nat(fd)), ns0, r, c, us, gs, eu, eg, k, tn, fds, U32.to_nat(fd), d, Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), uid, gid, mode, mtime, ns, F, iF, B,
        XF8.FGET(fds, U32.to_nat(fd), iF, hw), kb)

# FX before the data
def FXK(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +iF: Nat, +B: List<&2, U32>, +hw: {XF8.fdw_ok(fds, iF) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B)) -> XF8.FX(M.Ps{w, fds}, F, iF, B):
  match kb:
    case (+hk, +hb):
      (hk, (hb, hw))

def FXPSF(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, +x2: Tar.Xs, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +F: String, +iF: Nat, +B: List<&2, U32>, +hw: {XF8.fdw_ok(fds, iF) == True{} : Bool},
    kb: XF8.KB(Fs.nodes(M.ps_w(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns))), Fs.cwd(M.ps_w(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns))), F, iF, B))
    -> XF8.FX(M.Ps{w, fds}, F, iF, B):
  FXK(w, fds, F, iF, B, hw, KBPSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns, F, iF, B, hw, kb))

# FX before the data from FX before the member (xf32 FXE's twin; for xf35)
def FXR(+E: Fs.Xe, +X: M.Xs, +ps: M.Ps, +w2: Fs.World, +fds2: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, +x2: Tar.Xs, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B),
    +ew: {M.ps_w(ps) == F6.xw(X) : Fs.World}, +tm: {F39.tame_e(E, F6.xw(X)) == True{} : Bool}, +hcn: {XF32.xcn(E) == True{} : Bool},
    +ew2: {M.ps_w(RL58.PSF(w2, fds2, fd, d, x2, uid, gid, mode, mtime, ns)) == F6.xw(M.x_ent(E, X)) : Fs.World},
    +fw: {XF8.fdw_ok(fds2, iF) == True{} : Bool})
    -> XF8.FX(M.Ps{w2, fds2}, F, iF, B):
  match fx:
    case (+hk, r):
      match r:
        case (+hb, +hw0):
          FXPSF(w2, fds2, fd, d, x2, uid, gid, mode, mtime, ns, F, iF, B, fw,
            XF32.KBT(M.ps_w(RL58.PSF(w2, fds2, fd, d, x2, uid, gid, mode, mtime, ns)), F6.xw(M.x_ent(E, X)), F, iF, B, ew2,
              XF32.KBE(E, X, F, iF, B, XF32.KBT(F6.xw(X), M.ps_w(ps), F, iF, B, Equal.sym(Fs.World, M.ps_w(ps), F6.xw(X), ew), (hk, hb)), tm, hcn)))
