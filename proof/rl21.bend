# bridge-real, layer 21: what a member's world change keeps. A tame member
# only adds (mk of a fresh name, addkid of a link): the nodes grow (fsm11
# grows), and every resolution that succeeded still does (fsm16
# TRES_GROW). So:
#   STK_GROW: a valid stack stays valid on the same directory,
#   DM_GROW / DFR_GROW: the deferred directories stay related (fsm's Df),
#   TRES_MK: a directory member's own components (sinit cs ++ [slast cs],
#     IL) resolve to the new node nlen(ns) in mk(w, d, c, n) for a
#     directory node n (dfr's new entry, rl12 dm_new's inode word).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm4.bend as F4
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl17.bend as RL17
import ./rl18.bend as RL18
import ./rl19.bend as RL19
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

# A valid stack after growth
# --------------------------

def SG.c(+t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    +hg: {F11.grows(ns, ns2) == True{} : Bool},
    ih: @+d2: Nat -> @+em: {RL4.stk_d(t, fds, ns, cwd) == Some{d2} : Maybe<&2, Nat>} -> {RL4.stk_d(t, fds, ns2, cwd) == Some{d2} : Maybe<&2, Nat>},
    r: RL18.ST(t, n, fd, fds, ns, cwd, d))
    -> {RL4.stk_d(Con{Tar.Pd{n, fd}, t}, fds, ns2, cwd) == Some{d} : Maybe<&2, Nat>}:
  match r:
    case (+d2, r1):
      match r1:
        case (+em, +h2):
          +T1 = F16.tres([n], ns, d2)
          +T2 = F16.tres([n], ns2, d2)
          +e1 = RL18.FA_SOME(T1, fd, fds, d, h2)
          +e2 = F16.TRES_GROW([n], ns, ns2, d2, d, hg, e1)
          Equal.trans(Maybe<&2, Nat>, RL4.pd_d(RL4.stk_d(t, fds, ns2, cwd), n, fd, fds, ns2), RL4.fd_at(T2, fd, fds), Some{d},
            Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.pd_d(z, n, fd, fds, ns2), RL4.stk_d(t, fds, ns2, cwd), Some{d2}, ih(d2, em)),
            Equal.trans(Maybe<&2, Nat>, RL4.fd_at(T2, fd, fds), RL4.fd_at(T1, fd, fds), Some{d},
              Equal.trans(Maybe<&2, Nat>, RL4.fd_at(T2, fd, fds), RL4.fd_at(Some{d}, fd, fds), RL4.fd_at(T1, fd, fds),
                Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.fd_at(z, fd, fds), T2, Some{d}, e2),
                Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL4.fd_at(z, fd, fds), Some{d}, T1, Equal.sym(Maybe<&2, Nat>, T1, Some{d}, e1))),
              h2))

def STK_GROW(stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {RL4.stk_d(stk, fds, ns, cwd) == Some{d} : Maybe<&2, Nat>})
    -> {RL4.stk_d(stk, fds, ns2, cwd) == Some{d} : Maybe<&2, Nat>}:
  match stk:
    case Nil{}:
      h
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          SG.c(t, n, fd, fds, ns, ns2, cwd, d, hg, +d2 => +em => STK_GROW(t, fds, ns, ns2, cwd, d2, hg, em), RL18.STK_T(t, n, fd, fds, ns, cwd, d, h))

# The deferred directories after growth
# -------------------------------------

def IA.c(m: Maybe<&2, Nat>, +cs: List<&2, String>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cwd: Nat, +ino: U64.U64,
    +hg: {F11.grows(ns, ns2) == True{} : Bool}, +em: {F16.tres(cs, ns, cwd) == m : Maybe<&2, Nat>}, +h: {RL4.ino_at(m, ino) == True{} : Bool})
    -> {RL4.ino_at(F16.tres(cs, ns2, cwd), ino) == True{} : Bool}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({RL4.ino_at(F16.tres(cs, ns2, cwd), ino) == True{} : Bool}, h)
    case Some{+i}:
      Equal.trans(Bool, RL4.ino_at(F16.tres(cs, ns2, cwd), ino), RL4.ino_at(Some{i}, ino), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => RL4.ino_at(z, ino), F16.tres(cs, ns2, cwd), Some{i}, F16.TRES_GROW(cs, ns, ns2, cwd, i, hg, em)), h)

def DM_GROW(d: Tar.Dm, f: M.Df, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {RL4.dm_df(d, f, ns, cwd, r, us, gs) == True{} : Bool})
    -> {RL4.dm_df(d, f, ns2, cwd, r, us, gs) == True{} : Bool}:
  match d, f:
    case Tar.Dm{+comps, +hh, +dev, +ino}, M.Df{+cs, +m, +un, +gn}:
      +A = Bool.and(Bool.and(M.seq(comps, cs), Bool.not(Tar.lnil(cs))), RL4.dm_meta(hh, m, un, gn, r, us, gs))
      +B = U64.eq(dev, U64.U64{0, 1})
      +I1 = RL4.ino_at(F16.tres(cs, ns, cwd), ino)
      +I2 = RL4.ino_at(F16.tres(cs, ns2, cwd), ino)
      +hA = RL17.AND_L(A, Bool.and(B, I1), h)
      +hBI = RL17.AND_R(A, Bool.and(B, I1), h)
      +hB = RL17.AND_L(B, I1, hBI)
      +hI = RL17.AND_R(B, I1, hBI)
      F11.ANDT(A, Bool.and(B, I2), hA, F11.ANDT(B, I2, hB, IA.c(F16.tres(cs, ns, cwd), cs, ns, ns2, cwd, ino, hg, {==}, hI)))

def DFR_GROW(ds: List<&2, Tar.Dm>, fs: List<&2, M.Df>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {RL4.dfr(ds, fs, ns, cwd, r, us, gs) == True{} : Bool})
    -> {RL4.dfr(ds, fs, ns2, cwd, r, us, gs) == True{} : Bool}:
  match ds, fs:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{f, t}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case Con{+d, +s}, Nil{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case Con{+d, +s}, Con{+f, +t}:
      +h1 = RL17.AND_L(RL4.dm_df(d, f, ns, cwd, r, us, gs), RL4.dfr(s, t, ns, cwd, r, us, gs), h)
      +h2 = RL17.AND_R(RL4.dm_df(d, f, ns, cwd, r, us, gs), RL4.dfr(s, t, ns, cwd, r, us, gs), h)
      F11.ANDT(RL4.dm_df(d, f, ns2, cwd, r, us, gs), RL4.dfr(s, t, ns2, cwd, r, us, gs), DM_GROW(d, f, ns, ns2, cwd, r, us, gs, hg, h1), DFR_GROW(s, t, ns, ns2, cwd, r, us, gs, hg, h2))

# The new directory resolves
# --------------------------

# mk keeps the current directory (and every other field but the nodes)
def CWD_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {Fs.cwd(F4.mk(w, d, c, n)) == Fs.cwd(w) : Nat}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def CWD_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {Fs.cwd(M.addkid(w, d, c, i)) == Fs.cwd(w) : Nat}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

# a non-empty component list is its init and last
def IL(cs: List<&2, String>, +h: {Tar.lnil(cs) == False{} : Bool}) -> {List.append(&2, String, M.sinit(cs), [M.slast(cs)]) == cs : List<&2, String>}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({List.append(&2, String, M.sinit([]), [M.slast([])]) == [] : List<&2, String>}, h)
    case Con{+x, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+a, +b}:
          Equal.cong(List<&2, String>, List<&2, String>, z => x <> z, List.append(&2, String, M.sinit(Con{a, b}), [M.slast(Con{a, b})]), Con{a, b}, IL(Con{a, b}, {==}))

def TRES_MK(+w: Fs.World, +P: List<&2, String>, +d: Nat, +c: String, +n: Fs.Node, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +nm: Fs.Meta, +nks: List<&2, Fs.Kid>,
    +hP: {F16.tres(P, Fs.nodes(w), Fs.cwd(w)) == Some{d} : Maybe<&2, Nat>}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node},
    +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {n == Fs.NDir{nm, nks} : Fs.Node})
    -> {F16.tres(List.append(&2, String, P, [c]), Fs.nodes(F4.mk(w, d, c, n)), Fs.cwd(w)) == Some{M.nlen(Fs.nodes(w))} : Maybe<&2, Nat>}:
  +W1 = F4.mk(w, d, c, n)
  +ns = Fs.nodes(w)
  +ns2 = Fs.nodes(W1)
  +L = M.nlen(ns)
  +cw = Fs.cwd(w)
  +hd = F4.HDL(ns, d, dm, dks, hdn)
  +hgd = F4.MK_GD(w, d, c, n, dm, dks, hdn, hd)
  +hk1 = Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns2, d)), c), M.kfind(M.kapp(dks, Fs.Kid{c, L}), c), Some{L},
    Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), c), M.nget(ns2, d), Fs.NDir{M.m_time(dm, Fs.now(w)), M.kapp(dks, Fs.Kid{c, L})}, hgd),
    F4.KF_APP(dks, c, L, hk))
  +hnl = Equal.trans(Fs.Node, M.nget(ns2, L), n, Fs.NDir{nm, nks}, F4.MK_GL(w, d, c, n, hd), hn)
  +hP2 = F16.TRES_GROW(P, ns, ns2, cw, d, F11.GROWS_MK(w, d, c, n), hP)
  Equal.trans(Maybe<&2, Nat>, F16.tres(List.append(&2, String, P, [c]), ns2, cw), RL19.tm(F16.tres(P, ns2, cw), [c], ns2), Some{L}, RL19.TRES_APP(P, [c], ns2, cw),
    Equal.trans(Maybe<&2, Nat>, RL19.tm(F16.tres(P, ns2, cw), [c], ns2), RL19.tm(Some{d}, [c], ns2), Some{L},
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => RL19.tm(z, [c], ns2), F16.tres(P, ns2, cw), Some{d}, hP2),
      RL18.TRES1(c, ns2, d, L, nm, nks, hk1, hnl, hc)))

# mk and addkid keep the euid and the accounts
def ROOT_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {M.is_root(F4.mk(w, d, c, n)) == M.is_root(w) : Bool}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def USERS_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {Fs.users(F4.mk(w, d, c, n)) == Fs.users(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def GROUPS_MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {Fs.groups(F4.mk(w, d, c, n)) == Fs.groups(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def ROOT_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {M.is_root(M.addkid(w, d, c, i)) == M.is_root(w) : Bool}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def USERS_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {Fs.users(M.addkid(w, d, c, i)) == Fs.users(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}

def GROUPS_ADD(w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {Fs.groups(M.addkid(w, d, c, i)) == Fs.groups(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{ns, r, cw, us, gs, u, g, k, t}:
      {==}
