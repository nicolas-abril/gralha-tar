# bridge-real, layer 4: RX, the relation between tar x's extraction state
# (core's Xs, with the process state ps the model answers it from) and
# fs_apply's (fsm's Xs) between members, for a tame run (fsm39).
#
#   RX(x, ps, X) :=  M.ps_w(ps) == F6.xw(X)          (the worlds are EQUAL;
#                                                    the descriptors differ)
#                 && rx_b(x, ps, X) == True:
#                    - xs_on(x) (extracting) and xs_root(x) == is_root(world)
#                    - stk_ok: the parents held open (innermost first) are
#                      the directories their names lead to from the current
#                      directory, each descriptor open on its directory and
#                      not the word 4294967295 (AT_FDCWD); sdec: their words
#                      strictly decrease down the stack, the top one below
#                      flen(fds) (distinct, all below the next descriptor)
#                    - dfr: the deferred directories match fs_apply's, in
#                      order: same components (not empty), mode and times as read back,
#                      as root the owner ids fs_apply's x_uid / x_gid
#                      (dm_meta), and the device word {0, 1} and inode
#                      word of the directory the components lead to
#                    - ic_ok: the user/group name caches agree with the
#                      world's accounts
#
# Tame runs never unlink (every parent exists, every last name is absent),
# and adding a fresh name changes no other lookup (kfind finds the first
# match, kapp appends): stk_ok and dfr survive each member for free.
#
# Next (rl5+): MEM (one member: the moves answered by the model (OqM) from
# RX(x, ps, X) reach RX(x', ps', x_ent(e, X)) when tame_e(e, xw X)),
# LMETA_DIR (the end pass's lmetaat by name == fin_ch's open + fmeta +
# close, for a directory still at its name), FIN (x_fin_next over the
# deferred list == M.x_fin), then RD_X and EXT. WRITE_CHUNKS is rl3.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm16.bend as F16
import ../../bend2-libs/u64/u64.bend as U64

# The parents held open
# ---------------------

def fd_is(f: M.Fd, +j: Nat) -> Bool:
  match f:
    case M.FdNone{}:
      False{}
    case M.FdOpen{i, wr, off}:
      Nat.is_eq(i, j)

# directory j, if descriptor fd (a word, not AT_FDCWD) is open on it
def fd_at(m: Maybe<&2, Nat>, +fd: U32, +fds: List<&2, M.Fd>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+j}:
      Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.not(U32.is_eq(fd, 4294967295)), fd_is(M.fget(fds, U32.to_nat(fd)), j)), Some{j}, None{})

def pd_d(m: Maybe<&2, Nat>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+d}:
      fd_at(F16.tres([n], ns, d), fd, fds)

# the innermost held directory (the current directory when none is held),
# None if the stack is not valid
def stk_d(stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat) -> Maybe<&2, Nat>:
  match stk:
    case Nil{}:
      Some{cwd}
    case Con{Tar.Pd{+n, +fd}, t}:
      pd_d(stk_d(t, fds, ns, cwd), n, fd, fds, ns)

# the held descriptor words strictly decreasing from the top, the top below
# B (= flen(fds) in rx_b: distinct, each below the model's next descriptor)
def sdec(stk: List<&2, Tar.Pd>, +B: Nat) -> Bool:
  match stk:
    case Nil{}:
      True{}
    case Con{Tar.Pd{n, +fd}, t}:
      Bool.and(Nat.is_lt(U32.to_nat(fd), B), sdec(t, U32.to_nat(fd)))

def stk_ok(+x: Tar.Xs, +ps: M.Ps) -> Bool:
  +w = M.ps_w(ps)
  Maybe.is_some(&2, Nat, stk_d(Tar.xs_stk(x), M.ps_fds(ps), Fs.nodes(w), Fs.cwd(w)))

# The deferred directories
# ------------------------

# the header tar x read back for a directory (its owner ids as looked up
# for the member) and fs_apply's deferred metadata and owner names agree:
# mode and times equal, and as root (r) the ids are fs_apply's x_uid /
# x_gid over the accounts us / gs (as non-root the ids are not set)
def own_ok(r: Bool, +uid: U32, +gid: U32, +U: U32, +G: U32) -> Bool:
  match r:
    case True{}:
      Bool.and(U32.is_eq(uid, U), U32.is_eq(gid, G))
    case False{}:
      True{}

def dm_meta(h: Hd.Mh, +m: Fs.Meta, +un: String, +gn: String, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> Bool:
  match h, m:
    case Hd.Mh{path, k, +mode, +uid, +gid, sz, +mtime, +ns, uname, gname, link, maj, min}, Fs.Meta{+md, +t, +x, +u, +g}:
      +a = Bool.and(Bool.and(U32.is_eq(mode, md), U64.eq(mtime, t)), U32.is_eq(ns, x))
      Bool.and(a, own_ok(r, uid, gid, M.own_id(M.acct_id(us, un), u), M.own_id(M.acct_id(gs, gn), g)))

def ino_at(m: Maybe<&2, Nat>, +ino: U64.U64) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+i}:
      U64.eq(ino, U64.from_nat(i))

def dm_df(d: Tar.Dm, f: M.Df, +ns: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> Bool:
  match d, f:
    case Tar.Dm{+comps, +h, +dev, +ino}, M.Df{+cs, +m, +un, +gn}:
      +a = Bool.and(Bool.and(M.seq(comps, cs), Bool.not(Tar.lnil(cs))), dm_meta(h, m, un, gn, r, us, gs))
      Bool.and(a, Bool.and(U64.eq(dev, U64.U64{0, 1}), ino_at(F16.tres(cs, ns, cwd), ino)))

def dfr(ds: List<&2, Tar.Dm>, fs: List<&2, M.Df>, +ns: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> Bool:
  match ds, fs:
    case Nil{}, Nil{}:
      True{}
    case Con{d, s}, Con{f, t}:
      Bool.and(dm_df(d, f, ns, cwd, r, us, gs), dfr(s, t, ns, cwd, r, us, gs))
    case _, _:
      False{}

# Name caches
# -----------

def ic_m(m: Maybe<&2, U32>, +ok: Bool, +id: U32) -> Bool:
  match m:
    case None{}:
      Bool.not(ok)
    case Some{+v}:
      Bool.and(ok, U32.is_eq(v, id))

def ic_ok(c: Tar.Ic, +as: List<&2, Fs.Acct>) -> Bool:
  match c:
    case Tar.Ic{+n, +ok, +id}:
      ic_m(M.acct_id(as, n), ok, id)

# The relation (its Bool part; the world equality is separate)
# ------------------------------------------------------------

def b_eq(a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def rx_b(+x: Tar.Xs, +ps: M.Ps, +X: M.Xs) -> Bool:
  +w = M.ps_w(ps)
  +ns = Fs.nodes(w)
  +a = Bool.and(Tar.xs_on(x), b_eq(Tar.xs_root(x), M.is_root(w)))
  +b = Bool.and(Bool.and(stk_ok(x, ps), sdec(Tar.xs_stk(x), M.flen(M.ps_fds(ps)))), dfr(Tar.xs_take_defer(x), F6.xdf(X), ns, Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))
  +c = Bool.and(ic_ok(Tar.xs_cu(x), Fs.users(w)), ic_ok(Tar.xs_cg(x), Fs.groups(w)))
  Bool.and(Bool.and(a, b), c)

# RX as a package: the worlds equal and the Bool part
def RX(+x: Tar.Xs, +ps: M.Ps, +X: M.Xs) -> Type:
  Sigma<&1, &1, {M.ps_w(ps) == F6.xw(X) : Fs.World}, a => {rx_b(x, ps, X) == True{} : Bool}>

# Start: a fresh extraction state (no parents, nothing deferred, caches
# empty) relates to fs_apply's start state over the same world, when no
# account is named "" (ids_ok)
def ic0_ok(+as: List<&2, Fs.Acct>, +h: {M.acct_id(as, "") == None{} : Maybe<&2, U32>}) -> {ic_ok(Tar.ic0(), as) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, M.acct_id(as, ""), None{}, h) : {ic_m(_, False{}, 0) == True{} : Bool}
  {==}
