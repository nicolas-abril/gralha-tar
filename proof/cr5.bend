# Create scan, per-name world facts (the model's answers to tar c's scan
# requests for a frame's next kid). A frame's directory d is held by a
# descriptor the model resolves to d (dres == DOk{d}); its next kid
# Kid{c, i} is found by name (cr4's kin: KIN_HEAD), so:
# STAT_KID: fstatat(dir, c, no follow) answers the kid's own stat.
# OPEN_KID: a directory kid opened (tar c's flags 49: O_DIRECTORY |
# O_NOFOLLOW) gets the next descriptor; READ_NEW: readdir on it lists the
# kid's names (the frame tar c pushes, sorted, is cr4's subkids).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./cr4.bend as C4
import ../core.bend as Tar

# a found kid that is not free: the lookup hits it
def AT_KID(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>,
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.is_free(M.nget(Fs.nodes(M.ps_w(ps)), i)) == False{} : Bool})
    -> {M.at(ps, D, c, False{}) == M.VHit{d, c, i} : M.Rv}:
  F2.AT_HIT(ps, D, d, c, i, hc, hD, C4.KIN_HEAD(c, i, t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), hk), hn)

def EMPTY_NE(+c: String, +h: {M.cname_ok(c) == True{} : Bool}) -> {String.is_empty(c) == False{} : Bool}:
  F1.cn_ne(c, h)

# fstatat(dir, c) of a frame's next kid: the kid's stat
def STAT_KID(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>,
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.is_free(M.nget(Fs.nodes(M.ps_w(ps)), i)) == False{} : Bool})
    -> {M.statat(ps, D, c, False{}) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}:
  %Equal.sym(Bool, String.is_empty(c), False{}, EMPTY_NE(c, hc)) : {M.st_rv(Bool.pick(M.Rv, _, M.at(ps, D, ".", False{}), M.at(ps, D, c, False{})), Fs.nodes(M.ps_w(ps))) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}
  %Equal.sym(M.Rv, M.at(ps, D, c, False{}), M.VHit{d, c, i}, AT_KID(ps, D, d, c, i, t, hc, hD, hk, hn)) : {M.st_rv(_, Fs.nodes(M.ps_w(ps))) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}
  {==}

def FL49() -> {Tar.m_fl(49) == M.fl_dir() : M.Fl}:
  {==}

# a directory kid opened with flags 49: the next descriptor
def OPEN_KID(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>, +m: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.nget(Fs.nodes(M.ps_w(ps)), i) == Fs.NDir{m, ks} : Fs.Node})
    -> {M.openat(ps, D, c, Tar.m_fl(49), 0) == M.fd_new(ps, i, False{}) : M.Pr}:
  F2.OPEN_DIR(ps, D, d, c, i, m, ks, hc, hD, C4.KIN_HEAD(c, i, t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), hk), hn)

# readdir on the descriptor just made for directory i: i's names
def READ_NEW(+w: Fs.World, fds: List<&2, M.Fd>, +i: Nat)
    -> {M.readdir(M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.flen(fds)) == M.knames(M.kids_of(M.nget(Fs.nodes(w), i))) : List<&2, String>}:
  %Equal.sym(M.Fd, M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.FdOpen{i, False{}, 0n}, F3.FGA_EQ(fds, M.FdOpen{i, False{}, 0n})) : {M.rd_fd(_, M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}) == M.knames(M.kids_of(M.nget(Fs.nodes(w), i))) : List<&2, String>}
  {==}
