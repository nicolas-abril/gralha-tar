# fsm.bend's extraction steps on a missing good name c in a directory d
# reached by a directory argument: the world after a directory (EDIR) or
# a regular file (EREG) is made there. A new node named c in d is
# mk(w, d, c, n): appended, d's names gain c (its mtime now).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# Lists
# -----

def APP_NIL(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.append(&2, U32, t, []), t, APP_NIL(t))

def NSS(xs: List<&2, Fs.Node>, i: Nat, +a: Fs.Node, +b: Fs.Node) -> {M.nset(M.nset(xs, i, a), i, b) == M.nset(xs, i, b) : List<&2, Fs.Node>}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{x, t}, 0n:
      {==}
    case Con{+x, t}, 1n+p:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => x <> z, M.nset(M.nset(t, p, a), p, b), M.nset(t, p, b), NSS(t, p, a, b))

def NSA0(ns: List<&2, Fs.Node>, +n0: Fs.Node, +n1: Fs.Node) -> {M.nset(M.napp(ns, [n0]), M.nlen(ns), n1) == M.napp(ns, [n1]) : List<&2, Fs.Node>}:
  match ns:
    case Nil{}:
      {==}
    case Con{+x, t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => x <> z, M.nset(M.napp(t, [n0]), M.nlen(t), n1), M.napp(t, [n1]), NSA0(t, n0, n1))

def NSA(ns: List<&2, Fs.Node>, d: Nat, +P: Fs.Node, +n0: Fs.Node, +n1: Fs.Node, +h: {Nat.is_lt(d, M.nlen(ns)) == True{} : Bool}) -> {M.nset(M.nset(M.napp(ns, [n0]), d, P), M.nlen(ns), n1) == M.nset(M.napp(ns, [n1]), d, P) : List<&2, Fs.Node>}:
  match ns, d:
    case Nil{}, d:
      Nt.clash.lt0({M.nset(M.nset(M.napp([], [n0]), d, P), 0n, n1) == M.nset(M.napp([], [n1]), d, P) : List<&2, Fs.Node>}, d, h)
    case Con{x, t}, 0n:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => P <> z, M.nset(M.napp(t, [n0]), M.nlen(t), n1), M.napp(t, [n1]), NSA0(t, n0, n1))
    case Con{+x, t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => x <> z, M.nset(M.nset(M.napp(t, [n0]), q, P), M.nlen(t), n1), M.nset(M.napp(t, [n1]), q, P), NSA(t, q, P, n0, n1, h))

# a directory's index is below the length
def ND_LT(ns: List<&2, Fs.Node>, d: Nat, +h: {M.is_dir(M.nget(ns, d)) == True{} : Bool}) -> {Nat.is_lt(d, M.nlen(ns)) == True{} : Bool}:
  match ns, d:
    case Nil{}, d:
      Arr.C1.Bool.clash.ft({Nat.is_lt(d, 0n) == True{} : Bool}, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+q:
      ND_LT(t, q, h)

def FGS_EQ(fds: List<&2, M.Fd>, a: Nat, +x: M.Fd, +h: {Nat.is_lt(a, M.flen(fds)) == True{} : Bool}) -> {M.fget(M.fset(fds, a, x), a) == x : M.Fd}:
  match fds, a:
    case Nil{}, a:
      Nt.clash.lt0({M.FdNone{} == x : M.Fd}, a, h)
    case Con{y, t}, 0n:
      {==}
    case Con{y, t}, 1n+p:
      FGS_EQ(t, p, x, h)

def KF_C(b: Bool, +i: Nat, +L: Nat, +A: Maybe<&2, Nat>, +B: Maybe<&2, Nat>, +h: {Bool.pick(Maybe<&2, Nat>, b, Some{i}, A) == None{} : Maybe<&2, Nat>}, ih: @+hA: {A == None{} : Maybe<&2, Nat>} -> {B == Some{L} : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, b, Some{i}, B) == Some{L} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.tf({Some{i} == Some{L} : Maybe<&2, Nat>}, Equal.cong(Maybe<&2, Nat>, Bool, x => Maybe.is_some(&2, Nat, x), Some{i}, None{}, h))
    case False{}:
      ih(h)

# a name not among ks, appended: found as the new inode
def KF_APP(ks: List<&2, Fs.Kid>, +c: String, +L: Nat, +h: {M.kfind(ks, c) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.kapp(ks, Fs.Kid{c, L}), c) == Some{L} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{L}, None{}), String.eq(c, c), True{}, F1.seq(c))
    case Con{Fs.Kid{+m, +i}, +t}:
      KF_C(String.eq(m, c), i, L, M.kfind(t, c), M.kfind(M.kapp(t, Fs.Kid{c, L}), c), h, +hA => KF_APP(t, c, L, hA))

# New nodes
# ---------

# the node n named c in d (d's names gain c, its mtime now)
def mk(+w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> Fs.World:
  +ns = Fs.nodes(w)
  M.w_nodes(w, M.nset(M.napp(ns, [n]), d, M.n_addkid(M.nget(ns, d), Fs.now(w), Fs.Kid{c, M.nlen(ns)})))

def MK(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node, +h: {Nat.is_lt(d, M.nlen(Fs.nodes(w))) == True{} : Bool}) -> {M.mknode(w, d, c, n) == mk(w, d, c, n) : Fs.World}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      Equal.cong(Fs.Node, Fs.World, z => Fs.World{M.nset(M.napp(ns, [n]), d, M.n_addkid(z, t, Fs.Kid{c, M.nlen(ns)})), r, cw, us, gs, u, g, k, t}, M.nget(M.napp(ns, [n]), d), M.nget(ns, d), F1.ngapp_lt(ns, [n], d, h))

def MK_GL(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node, +h: {Nat.is_lt(d, M.nlen(Fs.nodes(w))) == True{} : Bool}) -> {M.nget(Fs.nodes(mk(w, d, c, n)), M.nlen(Fs.nodes(w))) == n : Fs.Node}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +P = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, M.nlen(ns)})
      Equal.trans(Fs.Node, M.nget(M.nset(M.napp(ns, [n]), d, P), M.nlen(ns)), M.nget(M.napp(ns, [n]), M.nlen(ns)), n,
        F1.ngs_ne(M.napp(ns, [n]), d, M.nlen(ns), P, F3.LT_NE(d, M.nlen(ns), h)), F1.ngapp_len(ns, n))

def LT_APP(+ns: List<&2, Fs.Node>, +n: Fs.Node, +d: Nat, +h: {Nat.is_lt(d, 1n+M.nlen(ns)) == True{} : Bool}) -> {Nat.is_lt(d, M.nlen(M.napp(ns, [n]))) == True{} : Bool}:
  Nt.lt.sub2(d, M.nlen(M.napp(ns, [n])), 1n+M.nlen(ns), F1.nlen_app(ns, n), h)

def MK_GD(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +h: {Nat.is_lt(d, M.nlen(Fs.nodes(w))) == True{} : Bool})
    -> {M.nget(Fs.nodes(mk(w, d, c, n)), d) == Fs.NDir{M.m_time(dm, Fs.now(w)), M.kapp(dks, Fs.Kid{c, M.nlen(Fs.nodes(w))})} : Fs.Node}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +K = {Fs.Kid{c, M.nlen(ns)} : Fs.Kid}
      +P = M.n_addkid(M.nget(ns, d), t, K)
      Equal.trans(Fs.Node, M.nget(M.nset(M.napp(ns, [n]), d, P), d), P, Fs.NDir{M.m_time(dm, t), M.kapp(dks, K)},
        F1.ngs_eq(M.napp(ns, [n]), d, P, LT_APP(ns, n, d, Nt.lt.succ(d, M.nlen(ns), h))),
        Equal.cong(Fs.Node, Fs.Node, z => M.n_addkid(z, t, K), M.nget(ns, d), Fs.NDir{dm, dks}, hdn))

# the new node's index is below the new length
def MK_LT(w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {Nat.is_lt(M.nlen(Fs.nodes(w)), M.nlen(Fs.nodes(mk(w, d, c, n)))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +P = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, M.nlen(ns)})
      Nt.lt.sub2(M.nlen(ns), M.nlen(M.nset(M.napp(ns, [n]), d, P)), 1n+M.nlen(ns),
        Equal.trans(Nat, M.nlen(M.nset(M.napp(ns, [n]), d, P)), M.nlen(M.napp(ns, [n])), 1n+M.nlen(ns), F1.nlen_set(M.napp(ns, [n]), d, P), F1.nlen_app(ns, n)),
        Nt.lt.self(M.nlen(ns)))

# Directory arguments survive changes that keep their directories
# ----------------------------------------------------------------

def dr_ino(r: M.Dr) -> Nat:
  match r:
    case M.DOk{d}:
      d
    case M.DBad{e}:
      0n

def DK_P(b: Bool, +i: Nat, +d: Nat, +h: {Bool.pick(M.Dr, b, M.DOk{i}, M.DBad{M.ENotDir{}}) == M.DOk{d} : M.Dr}) -> {i == d : Nat}:
  match b:
    case True{}:
      Equal.cong(M.Dr, Nat, r => dr_ino(r), M.DOk{i}, M.DOk{d}, h)
    case False{}:
      Arr.C1.Bool.clash.ft({i == d : Nat}, Equal.cong(M.Dr, Bool, r => F3.dr_ok(r), M.DBad{M.ENotDir{}}, M.DOk{d}, h))

def DFK(f: M.Fd, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +d: Nat, +h: {M.dfd(f, ns) == M.DOk{d} : M.Dr}, +hd: {M.is_dir(M.nget(ns2, d)) == True{} : Bool}) -> {M.dfd(f, ns2) == M.DOk{d} : M.Dr}:
  match f:
    case M.FdNone{}:
      Arr.C1.Bool.clash.ft({M.DBad{M.EOther{}} == M.DOk{d} : M.Dr}, Equal.cong(M.Dr, Bool, r => F3.dr_ok(r), M.DBad{M.EOther{}}, M.DOk{d}, h))
    case M.FdOpen{+i, wr, off}:
      +e = DK_P(M.is_dir(M.nget(ns, i)), i, d, h)
      %Equal.sym(Nat, i, d, e) : {Bool.pick(M.Dr, M.is_dir(M.nget(ns2, _)), M.DOk{_}, M.DBad{M.ENotDir{}}) == M.DOk{d} : M.Dr}
      F2.DFD.n(M.nget(ns2, d), d, hd)

def DRK(+w: Fs.World, +w2: Fs.World, +fds: List<&2, M.Fd>, D: M.Dir, +d: Nat, +h: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hc: {Fs.cwd(w2) == Fs.cwd(w) : Nat}, +hd: {M.is_dir(M.nget(Fs.nodes(w2), d)) == True{} : Bool}) -> {M.dres(M.Ps{w2, fds}, D) == M.DOk{d} : M.Dr}:
  match D:
    case M.DCwd{}:
      Equal.trans(M.Dr, M.DOk{Fs.cwd(w2)}, M.DOk{Fs.cwd(w)}, M.DOk{d}, Equal.cong(Nat, M.Dr, z => M.DOk{z}, Fs.cwd(w2), Fs.cwd(w), hc), h)
    case M.DFd{+a}:
      DFK(M.fget(fds, a), Fs.nodes(w), Fs.nodes(w2), d, h, hd)

# the name is missing (as fsm2's lemmas take it)
def HKM(+ns: List<&2, Fs.Node>, +d: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(ns, d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.kids_of(M.nget(ns, d)), c) == None{} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, d)), c), M.kfind(dks, c), None{}, Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), c), M.nget(ns, d), Fs.NDir{dm, dks}, hdn), hk)

def HDL(+ns: List<&2, Fs.Node>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(ns, d) == Fs.NDir{dm, dks} : Fs.Node}) -> {Nat.is_lt(d, M.nlen(ns)) == True{} : Bool}:
  ND_LT(ns, d, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(ns, d), Fs.NDir{dm, dks}, hdn))

# the new name, looked up after mk
def AT_NEW(w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +n: Fs.Node, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hn: {M.is_free(n) == False{} : Bool})
    -> {M.at(M.Ps{mk(w, d, c, n), fds}, D, c, False{}) == M.VHit{d, c, M.nlen(Fs.nodes(w))} : M.Rv}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +W = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +W1 = mk(W, d, c, n)
      +L = M.nlen(ns)
      +hd = HDL(ns, d, dm, dks, hdn)
      +hgd = MK_GD(W, d, c, n, dm, dks, hdn, hd)
      +hD1 = DRK(W, W1, fds, D, d, hD, {==}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(Fs.nodes(W1), d), Fs.NDir{M.m_time(dm, t), M.kapp(dks, Fs.Kid{c, L})}, hgd))
      +hk1 = Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(Fs.nodes(W1), d)), c), M.kfind(M.kapp(dks, Fs.Kid{c, L}), c), Some{L},
        Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), c), M.nget(Fs.nodes(W1), d), Fs.NDir{M.m_time(dm, t), M.kapp(dks, Fs.Kid{c, L})}, hgd),
        KF_APP(dks, c, L, hk))
      +hf = Equal.trans(Bool, M.is_free(M.nget(Fs.nodes(W1), L)), M.is_free(n), False{}, Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(Fs.nodes(W1), L), n, MK_GL(W, d, c, n, hd)), hn)
      F2.AT_HIT(M.Ps{W1, fds}, D, d, c, L, hc, hD1, hk1, hf)

# The steps
# ---------

# a directory: made 0700, its metadata deferred
def EDIR(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool}, +hl: {M.slast(cs) == c : String})
    -> {M.x_last(Fs.EDir{m}, cs, M.Ps{w, fds}, D, un, gn, dfs) == M.Xs{M.Ps{mk(w, d, c, Fs.NDir{M.new_meta(w, 448), []}), fds}, M.Df{cs, m, un, gn} <> dfs} : M.Xs}:
  +ps = {M.Ps{w, fds} : M.Ps}
  +df = {M.Df{cs, m, un, gn} : M.Df}
  +n = {Fs.NDir{M.new_meta(w, 448), []} : Fs.Node}
  +e1 = Equal.cong(String, M.Xs, z => M.x_dir_mk(M.mkdirat(ps, D, z, 448), D, z, df, dfs), M.slast(cs), c, hl)
  +e2 = Equal.cong(M.Pr, M.Xs, p => M.x_dir_mk(p, D, c, df, dfs), M.mkdirat(ps, D, c, 448), M.ok_w(ps, M.mknode(w, d, c, n)), F2.MKDIR_MISS(ps, D, d, c, 448, hc, hD, HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk)))
  +e3 = Equal.cong(Fs.World, M.Xs, z => M.Xs{M.Ps{z, fds}, df <> dfs}, M.mknode(w, d, c, n), mk(w, d, c, n), MK(w, d, c, n, HDL(Fs.nodes(w), d, dm, dks, hdn)))
  Equal.trans(M.Xs, M.x_dir_mk(M.mkdirat(ps, D, M.slast(cs), 448), D, M.slast(cs), df, dfs), M.x_dir_mk(M.mkdirat(ps, D, c, 448), D, c, df, dfs), M.Xs{M.Ps{mk(w, d, c, n), fds}, df <> dfs}, e1,
    Equal.trans(M.Xs, M.x_dir_mk(M.mkdirat(ps, D, c, 448), D, c, df, dfs), M.Xs{M.Ps{M.mknode(w, d, c, n), fds}, df <> dfs}, M.Xs{M.Ps{mk(w, d, c, n), fds}, df <> dfs}, e2, e3))

# the metadata extraction gives a node (base: the node's own before)
def xm(+w: Fs.World, +m: Fs.Meta, +un: String, +gn: String, +chmod: Bool, +b: Fs.Meta) -> Fs.Meta:
  M.meta_set(b, M.is_root(w), M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m))

# the regular file's steps as functions of what they rewrite
def RG(+W: Fs.World, +fds: List<&2, M.Fd>, +F: Nat, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.ps_w(M.fmeta_x(M.pr_ps(M.write(M.Ps{W, fds}, F, data)), F, m, un, gn))

def RW(f: M.Fd, +W: Fs.World, +fds: List<&2, M.Fd>, +F: Nat, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.ps_w(M.fmeta_x(M.pr_ps(M.wr_fd(f, M.Ps{W, fds}, F, data)), F, m, un, gn))

def RM(+n: Fs.Node, +w: Fs.World, +ns1: List<&2, Fs.Node>, +L: Nat, +fds: List<&2, M.Fd>, +F: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.ps_w(M.fmeta_x(M.Ps{M.w_nodes(w, M.nset(ns1, L, n)), fds}, F, m, un, gn))

def RF(f: M.Fd, +W: Fs.World, +fds: List<&2, M.Fd>, +F: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.ps_w(M.pr_ps(M.close(M.pr_ps(M.fm_fd(f, M.Ps{W, fds}, M.is_root(W), M.x_uid(W, un, m), M.x_gid(W, gn, m), M.m_mode(m), M.m_mtime(m), M.m_ns(m))), F)))

def RN(+n: Fs.Node, +w: Fs.World, +ns2: List<&2, Fs.Node>, +L: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Fs.World:
  M.w_nodes(w, M.nset(ns2, L, M.with_meta(n, M.meta_set(M.meta_of(n), M.is_root(w), M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), Bool.and(True{}, Bool.not(M.is_sym(n))), M.m_mode(m), M.m_mtime(m), M.m_ns(m)))))

def EREG.w(+ns: List<&2, Fs.Node>, +r: Nat, +cw: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +u: U32, +g: U32, +k: U32, +t: U64.U64, +fds: List<&2, M.Fd>, +d: Nat, +c: String, +m: Fs.Meta, +data: List<&2, U32>, +un: String, +gn: String, +hd: {Nat.is_lt(d, M.nlen(ns)) == True{} : Bool})
    -> {RG(mk(Fs.World{ns, r, cw, us, gs, u, g, k, t}, d, c, Fs.NReg{M.new_meta(Fs.World{ns, r, cw, us, gs, u, g, k, t}, 384), []}), M.fadd(fds, M.FdOpen{M.nlen(ns), True{}, 0n}), M.flen(fds), data, m, un, gn)
        == mk(Fs.World{ns, r, cw, us, gs, u, g, k, t}, d, c, Fs.NReg{xm(Fs.World{ns, r, cw, us, gs, u, g, k, t}, m, un, gn, True{}, M.new_meta(Fs.World{ns, r, cw, us, gs, u, g, k, t}, 384)), data}) : Fs.World}:
  -W = Fs.World
  -LF = List<&2, M.Fd>
  -LN = List<&2, Fs.Node>
  +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
  +L = M.nlen(ns)
  +F = M.flen(fds)
  +M0 = M.new_meta(w, 384)
  +n0 = {Fs.NReg{M0, []} : Fs.Node}
  +n1 = {Fs.NReg{M0, data} : Fs.Node}
  +n2 = {Fs.NReg{xm(w, m, un, gn, True{}, M0), data} : Fs.Node}
  +X1 = {M.FdOpen{L, True{}, 0n} : M.Fd}
  +X2 = {M.FdOpen{L, True{}, List.length(&2, U32, data)} : M.Fd}
  +fds1 = M.fadd(fds, X1)
  +fds2 = M.fset(fds1, F, X2)
  +W1 = mk(w, d, c, n0)
  +P = M.n_addkid(M.nget(ns, d), t, Fs.Kid{c, L})
  +ns1 = M.nset(M.napp(ns, [n0]), d, P)
  +ns2 = M.nset(ns1, L, n1)
  +e4 = Equal.cong(M.Fd, W, f => RW(f, W1, fds1, F, data, m, un, gn), M.fget(fds1, F), X1, F3.FGA_EQ(fds, X1))
  +e5 = Equal.cong(Fs.Node, W, z => RM(M.wr_node(z, t, 0n, data), w, ns1, L, fds2, F, m, un, gn), M.nget(ns1, L), n0, MK_GL(w, d, c, n0, hd))
  +e6 = Equal.cong(List<&2, U32>, W, z => RM(Fs.NReg{M0, z}, w, ns1, L, fds2, F, m, un, gn), List.append(&2, U32, data, []), data, APP_NIL(data))
  +hF = Nt.lt.sub2(F, M.flen(fds1), 1n+F, F3.FLA(fds, X1), Nt.lt.self(F))
  +e7 = Equal.cong(M.Fd, W, f => RF(f, M.w_nodes(w, ns2), fds2, F, m, un, gn), M.fget(fds2, F), X2, FGS_EQ(fds1, F, X2, hF))
  +e8 = Equal.cong(Fs.Node, W, z => RN(z, w, ns2, L, m, un, gn), M.nget(ns2, L), n1, F1.ngs_eq(ns1, L, n1, MK_LT(w, d, c, n0)))
  +e9 = Equal.cong(LN, W, z => M.w_nodes(w, z), M.nset(ns2, L, n2), M.nset(ns1, L, n2), NSS(ns1, L, n1, n2))
  +e10 = Equal.cong(LN, W, z => M.w_nodes(w, z), M.nset(ns1, L, n2), M.nset(M.napp(ns, [n2]), d, P), NSA(ns, d, P, n0, n2, hd))
  Equal.trans(W, RW(M.fget(fds1, F), W1, fds1, F, data, m, un, gn), RW(X1, W1, fds1, F, data, m, un, gn), mk(w, d, c, n2), e4,
  Equal.trans(W, RM(M.wr_node(M.nget(ns1, L), t, 0n, data), w, ns1, L, fds2, F, m, un, gn), RM(M.wr_node(n0, t, 0n, data), w, ns1, L, fds2, F, m, un, gn), mk(w, d, c, n2), e5,
  Equal.trans(W, RM(Fs.NReg{M0, List.append(&2, U32, data, [])}, w, ns1, L, fds2, F, m, un, gn), RM(n1, w, ns1, L, fds2, F, m, un, gn), mk(w, d, c, n2), e6,
  Equal.trans(W, RF(M.fget(fds2, F), M.w_nodes(w, ns2), fds2, F, m, un, gn), RF(X2, M.w_nodes(w, ns2), fds2, F, m, un, gn), mk(w, d, c, n2), e7,
  Equal.trans(W, RN(M.nget(ns2, L), w, ns2, L, m, un, gn), RN(n1, w, ns2, L, m, un, gn), mk(w, d, c, n2), e8,
  Equal.trans(W, M.w_nodes(w, M.nset(ns2, L, n2)), M.w_nodes(w, M.nset(ns1, L, n2)), mk(w, d, c, n2), e9, e10))))))

# a regular file: O_CREAT|O_EXCL, its data written, its metadata set
def EREG(w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +data: List<&2, U32>, +un: String, +gn: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.ps_w(M.x_file(Fs.EReg{m, data}, cs, M.Ps{w, fds}, D, c, un, gn)) == mk(w, d, c, Fs.NReg{xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}) : Fs.World}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      -W = Fs.World
      +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +ps = {M.Ps{w, fds} : M.Ps}
      +L = M.nlen(ns)
      +n0 = {Fs.NReg{M.new_meta(w, 384), []} : Fs.Node}
      +fds1 = M.fadd(fds, M.FdOpen{L, True{}, 0n})
      +hd = HDL(ns, d, dm, dks, hdn)
      +hkm = HKM(ns, d, c, dm, dks, hdn, hk)
      +e1 = Equal.cong(M.Ps, W, q => M.ps_w(M.x_reg_fd(M.openat(q, D, c, M.fl_new(), 384), data, m, un, gn)), M.unlink_first(ps, D, c), ps, F2.UNL_MISS(ps, D, d, c, hc, hD, hkm))
      +e2 = Equal.cong(M.Pr, W, p => M.ps_w(M.x_reg_fd(p, data, m, un, gn)), M.openat(ps, D, c, M.fl_new(), 384), M.fd_new(M.ps_set(ps, M.mknode(w, d, c, n0)), L, True{}), F2.CREAT_MISS(ps, D, d, c, 384, hc, hD, hkm))
      +e3 = Equal.cong(W, W, z => RG(z, fds1, M.flen(fds), data, m, un, gn), M.mknode(w, d, c, n0), mk(w, d, c, n0), MK(w, d, c, n0, hd))
      Equal.trans(W, M.ps_w(M.x_reg_fd(M.openat(M.unlink_first(ps, D, c), D, c, M.fl_new(), 384), data, m, un, gn)), M.ps_w(M.x_reg_fd(M.openat(ps, D, c, M.fl_new(), 384), data, m, un, gn)), mk(w, d, c, Fs.NReg{xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}), e1,
      Equal.trans(W, M.ps_w(M.x_reg_fd(M.openat(ps, D, c, M.fl_new(), 384), data, m, un, gn)), RG(M.mknode(w, d, c, n0), fds1, M.flen(fds), data, m, un, gn), mk(w, d, c, Fs.NReg{xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}), e2,
      Equal.trans(W, RG(M.mknode(w, d, c, n0), fds1, M.flen(fds), data, m, un, gn), RG(mk(w, d, c, n0), fds1, M.flen(fds), data, m, un, gn), mk(w, d, c, Fs.NReg{xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}), e3,
        EREG.w(ns, r, cw, us, gs, u, g, k, t, fds, d, c, m, data, un, gn, hd))))
