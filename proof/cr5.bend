# Create scan, per-name world facts (the model's answers to tar c's scan
# requests for a frame's next kid). A frame's directory d is held by a
# descriptor the model resolves to d (dres == DOk{d}); its next kid
# Kid{c, i} is found by name (cr4's kin: KIN_HEAD), so:
# STAT_KID: fstatat(dir, c, no follow) answers the kid's own stat.
# OPEN_KID: a directory kid opened (tar c's flags 49: O_DIRECTORY |
# O_NOFOLLOW) gets the next descriptor; READ_NEW: readdir on it lists the
# kid's names (the frame tar c pushes, sorted, is cr4's subkids).
# Descriptor words (U = 2^32 as a parameter): a descriptor n with n + 1 < U
# reads back as n and is not AT_FDCWD (NE_CWD, MDIR); then the kid's stat
# (KSTAT), a directory kid's open and readdir through the word (KOPEND,
# KREADD), a regular kid's open and fstat (KOPENF, KFSTAT), a symlink
# kid's readlink (KLINK), a root's stat and open from the current directory
# (ROOT_AT, ROOT_STAT, ROOT_OPEND; an empty root fails to open: ROOT_EMPTY).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./cr4.bend as C4
import ../core.bend as Tar
import ./rl2.bend as R2
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/proof/word.bend as Wd
import ../../bend2-libs/proof-kit/nat.bend as Nt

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

# Descriptor words
# ----------------

def NE_CWD.c(c: Bool, +n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool},
    +e: {U32.is_eq(U32.from_nat(n), 4294967295) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +x = U32.from_nat(n)
      +hx = Nt.ueq(x, 4294967295, e)
      +tn = Wd.TNFN(n, U, eU, Nt.ltB(n, 1n+n, U, Nt.lt.succ(n, 1n+n, Nt.lt.self2(n)), h))
      +h2 = Nt.lt.rw(1n+U32.to_nat(x), 1n+n, U, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(x), n, tn), h)
      +ui = Wd.uinc(x, U, eU, h2)
      +a = Equal.cong(U32, Nat, z => U32.to_nat(U32.inc(z)), x, 4294967295, hx)
      +b = Equal.trans(Nat, 0n, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), Equal.sym(Nat, U32.to_nat(U32.inc(x)), 0n, a), ui)
      Nt.clash0({True{} == False{} : Bool}, U32.to_nat(x), b)

# a descriptor below 2^32 - 1 is not AT_FDCWD
def NE_CWD(+n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool})
    -> {U32.is_eq(U32.from_nat(n), 4294967295) == False{} : Bool}:
  NE_CWD.c(U32.is_eq(U32.from_nat(n), 4294967295), n, U, eU, h, {==})

def LT1(+n: Nat, +U: Nat, +h: {Nat.is_lt(1n+n, U) == True{} : Bool}) -> {Nat.is_lt(n, U) == True{} : Bool}:
  Nt.ltB(n, 1n+n, U, Nt.lt.succ(n, 1n+n, Nt.lt.self2(n)), h)

# the word read back
def TN(+n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool})
    -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  Wd.TNFN(n, U, eU, LT1(n, U, h))

# a descriptor's word as a call's directory argument: that descriptor
def MDIR(+n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool})
    -> {Tar.m_dir(U32.from_nat(n)) == M.DFd{n} : M.Dir}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(n), 4294967295), False{}, NE_CWD(n, U, eU, h)) : {Bool.pick(M.Dir, _, M.DCwd{}, M.DFd{U32.to_nat(U32.from_nat(n))}) == M.DFd{n} : M.Dir}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, TN(n, U, eU, h)) : {M.DFd{_} == M.DFd{n} : M.Dir}
  {==}

def MCWD() -> {Tar.m_dir(4294967295) == M.DCwd{} : M.Dir}:
  {==}

# Kids through a frame's descriptor word
# ---------------------------------------

# tar c's QStatAt{fd, c, 0} of a frame's next kid (core's m_other: not the
# fstat form, c is not empty): the kid's stat
def KSTAT(+ps: M.Ps, +fd: Nat, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hU: {Nat.is_lt(1n+fd, U) == True{} : Bool},
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, M.DFd{fd}) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.is_free(M.nget(Fs.nodes(M.ps_w(ps)), i)) == False{} : Bool})
    -> {Tar.m_stat(Bool.and(String.is_empty(c), Bool.not(U32.is_eq(U32.from_nat(fd), 4294967295))), ps, U32.from_nat(fd), c, Tar.u_nz(0)) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}:
  %Equal.sym(Bool, String.is_empty(c), False{}, EMPTY_NE(c, hc)) : {Tar.m_stat(Bool.and(_, Bool.not(U32.is_eq(U32.from_nat(fd), 4294967295))), ps, U32.from_nat(fd), c, False{}) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}
  %Equal.sym(M.Dir, Tar.m_dir(U32.from_nat(fd)), M.DFd{fd}, MDIR(fd, U, eU, hU)) : {M.statat(ps, _, c, False{}) == M.st_node(M.nget(Fs.nodes(M.ps_w(ps)), i), i, M.nlink(Fs.nodes(M.ps_w(ps)), i)) : M.Sr}
  STAT_KID(ps, M.DFd{fd}, d, c, i, t, hc, hD, hk, hn)

# a directory kid opened through the frame's word
def KOPEND(+ps: M.Ps, +fd: Nat, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>, +m: Fs.Meta, +ks: List<&2, Fs.Kid>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hU: {Nat.is_lt(1n+fd, U) == True{} : Bool},
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, M.DFd{fd}) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.nget(Fs.nodes(M.ps_w(ps)), i) == Fs.NDir{m, ks} : Fs.Node})
    -> {M.openat(ps, Tar.m_dir(U32.from_nat(fd)), c, Tar.m_fl(49), 0) == M.fd_new(ps, i, False{}) : M.Pr}:
  %Equal.sym(M.Dir, Tar.m_dir(U32.from_nat(fd)), M.DFd{fd}, MDIR(fd, U, eU, hU)) : {M.openat(ps, _, c, Tar.m_fl(49), 0) == M.fd_new(ps, i, False{}) : M.Pr}
  OPEN_KID(ps, M.DFd{fd}, d, c, i, t, m, ks, hc, hD, hk, hn)

# readdir through the word of the descriptor just made
def KREADD(+w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hU: {Nat.is_lt(1n+M.flen(fds), U) == True{} : Bool})
    -> {M.readdir(M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, U32.to_nat(U32.from_nat(M.flen(fds)))) == M.knames(M.kids_of(M.nget(Fs.nodes(w), i))) : List<&2, String>}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(M.flen(fds))), M.flen(fds), TN(M.flen(fds), U, eU, hU)) : {M.readdir(M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, _) == M.knames(M.kids_of(M.nget(Fs.nodes(w), i))) : List<&2, String>}
  READ_NEW(w, fds, i)

# a regular kid opened through the frame's word (flags 81)
def KOPENF(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>, +m: Fs.Meta, +data: List<&2, U32>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hU: {Nat.is_lt(1n+fd, U) == True{} : Bool},
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(M.Ps{w, fds}, M.DFd{fd}) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(w), d))) == True{} : Bool},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node})
    -> {M.openat(M.Ps{w, fds}, Tar.m_dir(U32.from_nat(fd)), c, Tar.m_fl(81), 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}:
  +hf = Equal.trans(Bool, M.is_free(M.nget(Fs.nodes(w), i)), M.is_free(Fs.NReg{m, data}), False{}, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(Fs.nodes(w), i), Fs.NReg{m, data}, hn), {==})
  +hv = AT_KID(M.Ps{w, fds}, M.DFd{fd}, d, c, i, t, hc, hD, hk, hf)
  %Equal.sym(M.Dir, Tar.m_dir(U32.from_nat(fd)), M.DFd{fd}, MDIR(fd, U, eU, hU)) : {M.openat(M.Ps{w, fds}, _, c, Tar.m_fl(81), 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}
  R2.OPENF(w, fds, M.DFd{fd}, c, d, c, i, m, data, hv, hn)

# tar c's fstat (QStatAt{v, "", 0}) of the descriptor just made
def KFSTAT(+w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hU: {Nat.is_lt(1n+M.flen(fds), U) == True{} : Bool})
    -> {Tar.m_stat(Bool.and(String.is_empty(""), Bool.not(U32.is_eq(U32.from_nat(M.flen(fds)), 4294967295))), M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, U32.from_nat(M.flen(fds)), "", Tar.u_nz(0)) == M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)) : M.Sr}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(M.flen(fds)), 4294967295), False{}, NE_CWD(M.flen(fds), U, eU, hU)) : {Tar.m_stat(Bool.and(True{}, Bool.not(_)), M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, U32.from_nat(M.flen(fds)), "", False{}) == M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)) : M.Sr}
  R2.FSTAT(w, fds, i, False{}, 0n, "", False{}, U, eU, LT1(M.flen(fds), U, hU))

# a symlink kid's target through the frame's word
def KLINK(+ps: M.Ps, +fd: Nat, +d: Nat, +c: String, +i: Nat, +t: List<&2, Fs.Kid>, +m: Fs.Meta, +tg: String, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hU: {Nat.is_lt(1n+fd, U) == True{} : Bool},
    +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, M.DFd{fd}) == M.DOk{d} : M.Dr},
    +hk: {C4.kin(Fs.Kid{c, i} <> t, M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d))) == True{} : Bool},
    +hn: {M.nget(Fs.nodes(M.ps_w(ps)), i) == Fs.NSym{m, tg} : Fs.Node})
    -> {M.readlinkat(ps, Tar.m_dir(U32.from_nat(fd)), c) == M.LOk{tg} : M.Rl}:
  +hf = Equal.trans(Bool, M.is_free(M.nget(Fs.nodes(M.ps_w(ps)), i)), M.is_free(Fs.NSym{m, tg}), False{}, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(Fs.nodes(M.ps_w(ps)), i), Fs.NSym{m, tg}, hn), {==})
  %Equal.sym(M.Dir, Tar.m_dir(U32.from_nat(fd)), M.DFd{fd}, MDIR(fd, U, eU, hU)) : {M.readlinkat(ps, _, c) == M.LOk{tg} : M.Rl}
  %Equal.sym(M.Rv, M.at(ps, M.DFd{fd}, c, False{}), M.VHit{d, c, i}, AT_KID(ps, M.DFd{fd}, d, c, i, t, hc, hD, hk, hf)) : {M.rl_rv(_, Fs.nodes(M.ps_w(ps))) == M.LOk{tg} : M.Rl}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(M.ps_w(ps)), i), Fs.NSym{m, tg}, hn) : {M.rl_node(_) == M.LOk{tg} : M.Rl}
  {==}

# Roots (from the current directory, AT_FDCWD)
# ---------------------------------------------

# a root looked up from AT_FDCWD is the model's res from the cwd
def ROOT_AT(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +f: Bool)
    -> {M.at(M.Ps{w, fds}, Tar.m_dir(4294967295), b, f) == M.res(w, Fs.cwd(w), b, f) : M.Rv}:
  {==}

# tar c's QStatAt{AT_FDCWD, b, 0} of a (non-empty) root: the model's
# st_rv of the root's lookup (what M.vroots and Wo.roots_hit look at)
def ROOT_STAT(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +he: {String.is_empty(b) == False{} : Bool})
    -> {Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0)) == M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)) : M.Sr}:
  %Equal.sym(Bool, String.is_empty(b), False{}, he) : {Tar.m_stat(Bool.and(_, False{}), M.Ps{w, fds}, 4294967295, b, False{}) == M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)) : M.Sr}
  %Equal.sym(Bool, String.is_empty(b), False{}, he) : {M.st_rv(Bool.pick(M.Rv, _, M.at(M.Ps{w, fds}, M.DCwd{}, ".", False{}), M.at(M.Ps{w, fds}, M.DCwd{}, b, False{})), Fs.nodes(w)) == M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)) : M.Sr}
  {==}

# a root that is a directory, opened (flags 49) from AT_FDCWD
def ROOT_OPEND(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +j: Nat, +c2: String, +i: Nat, +m: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +hv: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{j, c2, i} : M.Rv},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node})
    -> {M.openat(M.Ps{w, fds}, Tar.m_dir(4294967295), b, Tar.m_fl(49), 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}:
  %Equal.sym(M.Rv, M.res(w, Fs.cwd(w), b, False{}), M.VHit{j, c2, i}, hv) : {M.op_rv(M.Ps{w, fds}, Tar.m_fl(49), _, 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDir{m, ks}, hn) : {M.op_hit(M.Ps{w, fds}, Tar.m_fl(49), _, i) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}
  {==}

# a regular root opened (flags 81) from AT_FDCWD
def ROOT_OPENF(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +j: Nat, +c2: String, +i: Nat, +m: Fs.Meta, +data: List<&2, U32>,
    +hv: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{j, c2, i} : M.Rv},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node})
    -> {M.openat(M.Ps{w, fds}, Tar.m_dir(4294967295), b, Tar.m_fl(81), 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}:
  R2.OPENF(w, fds, M.DCwd{}, b, j, c2, i, m, data, hv, hn)

# a symlink root's target
def ROOT_LINK(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +j: Nat, +c2: String, +i: Nat, +m: Fs.Meta, +tg: String,
    +hv: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{j, c2, i} : M.Rv},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NSym{m, tg} : Fs.Node})
    -> {M.readlinkat(M.Ps{w, fds}, Tar.m_dir(4294967295), b) == M.LOk{tg} : M.Rl}:
  %Equal.sym(M.Rv, M.res(w, Fs.cwd(w), b, False{}), M.VHit{j, c2, i}, hv) : {M.rl_rv(_, Fs.nodes(w)) == M.LOk{tg} : M.Rl}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NSym{m, tg}, hn) : {M.rl_node(_) == M.LOk{tg} : M.Rl}
  {==}

# the empty root: tar c's stat reads it as "." (the cwd), but every open
# of it fails (ENOENT), as the model's res of "" (Wo.roots_hit: missed)
def ROOT_EMPTY(+w: Fs.World, +fds: List<&2, M.Fd>, +fl: M.Fl, +mode: U32)
    -> {M.openat(M.Ps{w, fds}, Tar.m_dir(4294967295), "", fl, mode) == M.err(M.Ps{w, fds}, M.ENoEnt{}) : M.Pr}:
  {==}
