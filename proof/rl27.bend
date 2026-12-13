# bridge-real, layer 27: FIN per Dm. One deferred directory of tar x's end
# pass (x_fin_next's x_go on mc_plan(m, cs, ini cs, lst cs, 0, fin True,
# ..)) from a valid stack (rl4 stk_d Some d0, sdec below flen(fds)), the
# Dm related to fs_apply's Df by rl4 dm_df (over the current world):
#   FIN_DM: the parents phase (rl20 XGO_PAR, P = ini cs), then FX_FIN
#   (rl26: fstatat finds the directory i the components lead to, its
#   metadata set by name) reach FxSkip on the world fsm6 FIN1 leaves,
#   dset(w, i, NDir{xm(w, m, un, gn, True, im), iks}); the stack after
#   (spush(ptodo, sdrop(pk, stk), flen fds)) valid on the parent td, its
#   words below flen(fds2); and the model's step (FIN1) on any
#   descriptors.
# dm_df's booleans become FX_FIN's hypotheses: SEQL (components equal),
# U64EQ (dev {0, 1}; ino the node's index, INO), the header's mode, mtime
# and ns equal to the Df's (Nt.ueq / U64EQ), own_ok -> the ids as root
# (HUG), ino_at(tres(cs)) -> the parent and the kid (TSNOC: tres of a
# snoc). DSET_*: the world's cwd, root flag and accounts survive dset.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl13.bend as RL13
import ./rl17.bend as RL17
import ./rl19.bend as RL19
import ./rl20.bend as RL20
import ./rl21.bend as RL21
import ./rl26.bend as RL26
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# Booleans to equalities
# ----------------------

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

def LEXR(c: Cmp, d: Cmp) -> Type:
  Sigma<&1, &1, {Cmp.is_eq(c) == True{} : Bool}, a => {Cmp.is_eq(d) == True{} : Bool}>

def LEX_EQ(c: Cmp, +d: Cmp, +h: {Cmp.is_eq(U64.lex(c, d)) == True{} : Bool}) -> LEXR(c, d):
  match c:
    case LT{}:
      Arr.C1.Bool.clash.ft(LEXR(LT{}, d), h)
    case EQ{}:
      ({==}, h)
    case GT{}:
      Arr.C1.Bool.clash.ft(LEXR(GT{}, d), h)

def U64EQ.k(+xh: U32, +xl: U32, +yh: U32, +yl: U32, r: LEXR(U32.cmp(xh, yh), U32.cmp(xl, yl))) -> {U64.U64{xh, xl} == U64.U64{yh, yl} : U64.U64}:
  match r:
    case (+a, +b):
      +eh = Nt.ueq(xh, yh, a)
      +el = Nt.ueq(xl, yl, b)
      Equal.trans(U64.U64, U64.U64{xh, xl}, U64.U64{yh, xl}, U64.U64{yh, yl},
        Equal.cong(U32, U64.U64, z => U64.U64{z, xl}, xh, yh, eh),
        Equal.cong(U32, U64.U64, z => U64.U64{yh, z}, xl, yl, el))

def U64EQ(x: U64.U64, y: U64.U64, +h: {U64.eq(x, y) == True{} : Bool}) -> {x == y : U64.U64}:
  match x, y:
    case U64.U64{+xh, +xl}, U64.U64{+yh, +yl}:
      U64EQ.k(xh, xl, yh, yl, LEX_EQ(U32.cmp(xh, yh), U32.cmp(xl, yl), h))

# the inode word ino_at accepts: the index the path resolves to
def INOR(+m: Maybe<&2, Nat>, +ino: U64.U64) -> Type:
  Sigma<&1, &1, Nat, i => Sigma<&1, &1, {m == Some{i} : Maybe<&2, Nat>}, a => {ino == U64.from_nat(i) : U64.U64}>>

def INO(m: Maybe<&2, Nat>, +ino: U64.U64, +h: {RL4.ino_at(m, ino) == True{} : Bool}) -> INOR(m, ino):
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft(INOR(None{}, ino), h)
    case Some{+i}:
      (i, ({==}, U64EQ(ino, U64.from_nat(i), h)))

# tres of a snoc: the parent, then one kid directory
def TMR(+m: Maybe<&2, Nat>, +c: String, +ns: List<&2, Fs.Node>, +i: Nat) -> Type:
  Sigma<&1, &1, Nat, td => Sigma<&1, &1, {m == Some{td} : Maybe<&2, Nat>}, e => F3.CP([c], ns, td, i)>>

def TM.c(m: Maybe<&2, Nat>, +c: String, +ns: List<&2, Fs.Node>, +i: Nat, +h: {RL19.tm(m, [c], ns) == Some{i} : Maybe<&2, Nat>}) -> TMR(m, c, ns, i):
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft(TMR(None{}, c, ns, i), Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), None{}, Some{i}, h))
    case Some{+td}:
      (td, ({==}, F11.CPB_CP([c], ns, td, i, F16.TRES_CPB([c], ns, td, i, h))))

def TSNOC(+cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +i: Nat, +hl: {Tar.lnil(cs) == False{} : Bool}, +h: {F16.tres(cs, ns, d) == Some{i} : Maybe<&2, Nat>})
    -> TMR(F16.tres(M.sinit(cs), ns, d), M.slast(cs), ns, i):
  +A = List.append(&2, String, M.sinit(cs), [M.slast(cs)])
  +T = RL19.tm(F16.tres(M.sinit(cs), ns, d), [M.slast(cs)], ns)
  +e1 = Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, ns, d), A, cs, RL21.IL(cs, hl))
  +e2 = RL19.TRES_APP(M.sinit(cs), [M.slast(cs)], ns, d)
  +h2 = Equal.trans(Maybe<&2, Nat>, T, F16.tres(A, ns, d), Some{i}, Equal.sym(Maybe<&2, Nat>, F16.tres(A, ns, d), T, e2),
    Equal.trans(Maybe<&2, Nat>, F16.tres(A, ns, d), F16.tres(cs, ns, d), Some{i}, e1, h))
  TM.c(F16.tres(M.sinit(cs), ns, d), M.slast(cs), ns, i, h2)

# own_ok over the current world -> FIN_W's ids as root
def HUGR(+R: Bool, +w: Fs.World, +uid: U32, +gid: U32, +un: String, +gn: String, +mode: U32, +mtime: U64.U64, +nx: U32, +u0: U32, +g0: U32) -> Type:
  Sigma<&1, &1, {M.pick_u32(R, uid, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32}, a =>
    {M.pick_u32(R, gid, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32}>

def HUG(R: Bool, +w: Fs.World, +uid: U32, +gid: U32, +un: String, +gn: String, +mode: U32, +mtime: U64.U64, +nx: U32, +u0: U32, +g0: U32,
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +ho: {RL4.own_ok(M.is_root(w), uid, gid, M.own_id(M.acct_id(Fs.users(w), un), u0), M.own_id(M.acct_id(Fs.groups(w), gn), g0)) == True{} : Bool})
    -> HUGR(R, w, uid, gid, un, gn, mode, mtime, nx, u0, g0):
  match R:
    case True{}:
      +U = M.own_id(M.acct_id(Fs.users(w), un), u0)
      +G = M.own_id(M.acct_id(Fs.groups(w), gn), g0)
      +ho2 = Equal.trans(Bool, RL4.own_ok(True{}, uid, gid, U, G), RL4.own_ok(M.is_root(w), uid, gid, U, G), True{},
        Equal.cong(Bool, Bool, z => RL4.own_ok(z, uid, gid, U, G), True{}, M.is_root(w), Equal.sym(Bool, M.is_root(w), True{}, hr)), ho)
      (Nt.ueq(uid, U, RL17.AND_L(U32.is_eq(uid, U), U32.is_eq(gid, G), ho2)), Nt.ueq(gid, G, RL17.AND_R(U32.is_eq(uid, U), U32.is_eq(gid, G), ho2)))
    case False{}:
      ({==}, {==})

# The world after dset
# --------------------

def DSET_CWD(w: Fs.World, +i: Nat, +n: Fs.Node) -> {Fs.cwd(F6.dset(w, i, n)) == Fs.cwd(w) : Nat}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      {==}

def DSET_ROOT(w: Fs.World, +i: Nat, +n: Fs.Node) -> {M.is_root(F6.dset(w, i, n)) == M.is_root(w) : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      {==}

def DSET_USERS(w: Fs.World, +i: Nat, +n: Fs.Node) -> {Fs.users(F6.dset(w, i, n)) == Fs.users(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      {==}

def DSET_GROUPS(w: Fs.World, +i: Nat, +n: Fs.Node) -> {Fs.groups(F6.dset(w, i, n)) == Fs.groups(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      {==}

# The end step, any directory metadata
# ------------------------------------

# x_final with fin True asks fstatat whatever dir says
def XF(b: Bool, +mc: Tar.Mc, +x: Tar.Xs) -> {Tar.x_final(True{}, b, mc, x) == Tar.x_final(True{}, True{}, mc, x) : Tar.Fx}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FX_FIN then FIN_W, the directory's metadata im still a variable
def FXF(im: Fs.Meta, +p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +c: String, +cs: List<&2, String>, +off: U32, +raw: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +i: Nat, +iks: List<&2, Fs.Kid>, +u0: U32, +g0: U32, +un: String, +gn: String,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(Tar.xs_top(RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)))) == M.DOk{d} : M.Dr},
    +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == Some{i} : Maybe<&2, Nat>},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hu: {M.pick_u32(R, uid, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, gid, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32})
    -> {RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, RL26.mcf(RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), c, cs, off, raw, i), RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)), M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzX{Tar.FxSkip{RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)}, M.Ps{F6.dset(w, i, Fs.NDir{F4.xm(w, Fs.Meta{mode, mtime, nx, u0, g0}, un, gn, True{}, im), iks}), fds}}) : RL7.Fz}:
  match im:
    case Fs.Meta{+md, +t, +x, +u, +g}:
      +X = RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)
      +F = RL26.fin_w(w, i, md, t, x, u, g, iks, R, uid, gid, mode, mtime, nx)
      +D = F6.dset(w, i, Fs.NDir{F4.xm(w, Fs.Meta{mode, mtime, nx, u0, g0}, un, gn, True{}, Fs.Meta{md, t, x, u, g}), iks})
      -L = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, RL26.mcf(RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), c, cs, off, raw, i), X), M.Ps{w, fds}})
      Equal.trans(RL7.Fz, L, RL7.fxr(p, RL7.FzX{Tar.FxSkip{X}, M.Ps{F, fds}}), RL7.fxr(p, RL7.FzX{Tar.FxSkip{X}, M.Ps{D, fds}}),
        RL26.FX_FIN(p, path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min, c, cs, off, raw, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, d, i, md, t, x, u, g, iks, hD, hk, hn, hc, hr),
        Equal.cong(Fs.World, RL7.Fz, z => RL7.fxr(p, RL7.FzX{Tar.FxSkip{X}, M.Ps{z, fds}}), F, D,
          RL26.FIN_W(w, i, md, t, x, u, g, iks, R, uid, gid, mode, mtime, nx, u0, g0, un, gn, hr, hu, hg)))

# FIN per Dm
# ----------

# what one deferred directory's end leaves: the descriptors fds2, the
# directory i (metadata im, kids iks) under the parent td; the walk at
# FxSkip on FIN1's world; i is that directory; the stack S3 valid on td,
# words below flen(fds2) = npl(ptodo, flen fds); FIN1's model step
def FDR(+p: Nat, +h: Hd.Mh, +comps: List<&2, String>, +dev: U64.U64, +ino: U64.U64, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>) -> Type:
  +P = Tar.ini(comps)
  +S3 = RL13.spush(RL19.ptodo(stk, P), RL13.sdrop(RL19.pk(stk, P), stk), M.flen(fds))
  +NS = Fs.nodes(w)
  +CW = Fs.cwd(w)
  Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, Nat, td => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, im => Sigma<&1, &1, List<&2, Fs.Kid>, iks =>
    Sigma<&1, &1, {RL7.fxr(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), (4n + p : Nat))), RL7.FzX{Tar.x_go(Tar.mc_plan(h, comps, P, Tar.lst(comps), 0, True{}, Tar.mh_path(h), stk, dev, ino), RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)), M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzX{Tar.FxSkip{RL7.xs_of(on, S3, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)}, M.Ps{F6.dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks}), fds2}}) : RL7.Fz}, h1 =>
    Sigma<&1, &1, {M.nget(NS, i) == Fs.NDir{im, iks} : Fs.Node}, h2 =>
    Sigma<&1, &1, {RL4.stk_d(S3, fds2, NS, CW) == Some{td} : Maybe<&2, Nat>}, h3 =>
    Sigma<&1, &1, {RL4.sdec(S3, M.flen(fds2)) == True{} : Bool}, h4 =>
    Sigma<&1, &1, {M.flen(fds2) == RL13.npl(RL19.ptodo(stk, P), M.flen(fds)) : Nat}, h5 =>
    @+fdsM: List<&2, M.Fd> -> @+t: List<&2, M.Df> ->
      Sigma<&1, &1, List<&2, M.Fd>, fds4 => {M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fdsM}) == M.x_fin(t, M.Ps{F6.dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks}), fds4}) : M.Ps}>>>>>>>>>>>

# the components' facts (from dm_df's first part) and the parents phase
def FIN_DM.x(+p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +comps: List<&2, String>, +dev: U64.U64, +ino: U64.U64, +cs: List<&2, String>, +md0: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d0: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +ecs: {comps == cs : List<&2, String>}, +hl: {Tar.lnil(cs) == False{} : Bool},
    +emd: {mode == md0 : U32}, +emt: {mtime == t0 : U64.U64}, +enx: {nx == x0 : U32}, +hdev: {dev == U64.U64{0, 1} : U64.U64},
    +hu: {M.pick_u32(R, uid, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, gid, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +i: Nat, +hino: {ino == U64.from_nat(i) : U64.U64},
    +td: Nat, +htd: {F16.tres(M.sinit(cs), Fs.nodes(w), Fs.cwd(w)) == Some{td} : Maybe<&2, Nat>},
    cp: F3.CP([M.slast(cs)], Fs.nodes(w), td, i), +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    xp: RL20.XP(Tar.ini(comps), (4n + p : Nat), RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), Tar.lst(comps), comps, 0, True{}, path, dev, ino, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, td))
    -> FDR(p, RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), comps, dev, ino, cs, Fs.Meta{md0, t0, x0, u0, g0}, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds):
  match cp:
    case (+j, c1):
      match c1:
        case (+hk, c2):
          match c2:
            case (+im, c3):
              match c3:
                case (+iks, c4):
                  match c4:
                    case (+hn, c5):
                      match c5:
                        case (+hc, eji):
                          match xp:
                            case (+fds2, x1):
                              match x1:
                                case (+e1, x2):
                                  match x2:
                                    case (+hD, x3):
                                      match x3:
                                        case (+h3, x4):
                                          match x4:
                                            case (+h4, +h5):
                                              +h = RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min)
                                              +P = Tar.ini(comps)
                                              +NS = Fs.nodes(w)
                                              +CW = Fs.cwd(w)
                                              +c = M.slast(cs)
                                              +MH = {Fs.Meta{mode, mtime, nx, u0, g0} : Fs.Meta}
                                              +MF = {Fs.Meta{md0, t0, x0, u0, g0} : Fs.Meta}
                                              +eL = Equal.trans(String, Tar.lst(comps), M.slast(comps), c, RL17.LST_EQ(comps), Equal.cong(List<&2, String>, String, z => M.slast(z), comps, cs, ecs))
                                              +eino = Equal.trans(U64.U64, ino, U64.from_nat(i), U64.from_nat(j), hino, Equal.cong(Nat, U64.U64, z => U64.from_nat(z), i, j, Equal.sym(Nat, j, i, eji)))
                                              +eMH = Equal.trans(Fs.Meta, MH, Fs.Meta{md0, mtime, nx, u0, g0}, MF, Equal.cong(U32, Fs.Meta, z => Fs.Meta{z, mtime, nx, u0, g0}, mode, md0, emd),
                                                Equal.trans(Fs.Meta, Fs.Meta{md0, mtime, nx, u0, g0}, Fs.Meta{md0, t0, nx, u0, g0}, MF, Equal.cong(U64.U64, Fs.Meta, z => Fs.Meta{md0, z, nx, u0, g0}, mtime, t0, emt),
                                                  Equal.cong(U32, Fs.Meta, z => Fs.Meta{md0, t0, z, u0, g0}, nx, x0, enx)))
                                              +S3 = RL13.spush(RL19.ptodo(stk, P), RL13.sdrop(RL19.pk(stk, P), stk), M.flen(fds))
                                              +X3 = RL7.xs_of(on, S3, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)
                                              +PS2 = {M.Ps{w, fds2} : M.Ps}
                                              +MC0 = {Tar.Mc{h, [], Tar.lst(comps), comps, 0n, 0, True{}, path, dev, ino} : Tar.Mc}
                                              +MC1 = RL26.mcf(h, c, comps, 0, path, j)
                                              +eMC = Equal.trans(Tar.Mc, MC0, Tar.Mc{h, [], c, comps, 0n, 0, True{}, path, dev, ino}, MC1,
                                                Equal.cong(String, Tar.Mc, z => Tar.Mc{h, [], z, comps, 0n, 0, True{}, path, dev, ino}, Tar.lst(comps), c, eL),
                                                Equal.trans(Tar.Mc, Tar.Mc{h, [], c, comps, 0n, 0, True{}, path, dev, ino}, Tar.Mc{h, [], c, comps, 0n, 0, True{}, path, U64.U64{0, 1}, ino}, MC1,
                                                  Equal.cong(U64.U64, Tar.Mc, z => Tar.Mc{h, [], c, comps, 0n, 0, True{}, path, z, ino}, dev, U64.U64{0, 1}, hdev),
                                                  Equal.cong(U64.U64, Tar.Mc, z => Tar.Mc{h, [], c, comps, 0n, 0, True{}, path, U64.U64{0, 1}, z}, ino, U64.from_nat(j), eino)))
                                              +WH = F6.dset(w, j, Fs.NDir{F4.xm(w, MH, un, gn, True{}, im), iks})
                                              +WF = F6.dset(w, j, Fs.NDir{F4.xm(w, MF, un, gn, True{}, im), iks})
                                              -L0 = RL7.fxr(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), (4n + p : Nat))), RL7.FzX{Tar.x_go(Tar.mc_plan(h, comps, P, Tar.lst(comps), 0, True{}, Tar.mh_path(h), stk, dev, ino), RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)), M.Ps{w, fds}})
                                              -B1 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, U32.is_eq(kind, 53), MC0, X3), PS2})
                                              -B2 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, MC0, X3), PS2})
                                              -B3 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, MC1, X3), PS2})
                                              -B4 = RL7.fxr(p, RL7.FzX{Tar.FxSkip{X3}, M.Ps{WH, fds2}})
                                              -C = RL7.fxr(p, RL7.FzX{Tar.FxSkip{X3}, M.Ps{WF, fds2}})
                                              +s1 = Equal.cong(Tar.Fx, RL7.Fz, z => RL7.fxr((4n + p : Nat), RL7.FzX{z, PS2}), Tar.x_final(True{}, U32.is_eq(kind, 53), MC0, X3), Tar.x_final(True{}, True{}, MC0, X3), XF(U32.is_eq(kind, 53), MC0, X3))
                                              +s2 = Equal.cong(Tar.Mc, RL7.Fz, z => RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, z, X3), PS2}), MC0, MC1, eMC)
                                              +s3 = FXF(im, p, path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min, c, comps, 0, path, on, S3, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds2, td, j, iks, u0, g0, un, gn, hD, hk, hn, hc, hr, hu, hg)
                                              +s4 = Equal.cong(Fs.Meta, RL7.Fz, z => RL7.fxr(p, RL7.FzX{Tar.FxSkip{X3}, M.Ps{F6.dset(w, j, Fs.NDir{F4.xm(w, z, un, gn, True{}, im), iks}), fds2}}), MH, MF, eMH)
                                              +ew = Equal.trans(RL7.Fz, L0, B1, C, e1, Equal.trans(RL7.Fz, B1, B2, C, s1, Equal.trans(RL7.Fz, B2, B3, C, s2, Equal.trans(RL7.Fz, B3, B4, C, s3, s4))))
                                              (fds2, (td, (j, (im, (iks, (ew, (hn, (h3, (h4, (h5, fdsM => t => F6.FIN1(cs, MF, un, gn, t, w, fdsM, td, j, im, iks, F11.CPB_CP(M.sinit(cs), NS, CW, td, F16.TRES_CPB(M.sinit(cs), NS, CW, td, htd)), hk, hn, hc)))))))))))

# the parent and the kid from TSNOC, then the parents phase
def FIN_DM.s(+p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +comps: List<&2, String>, +dev: U64.U64, +ino: U64.U64, +cs: List<&2, String>, +md0: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d0: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +ecs: {comps == cs : List<&2, String>}, +hl: {Tar.lnil(cs) == False{} : Bool},
    +emd: {mode == md0 : U32}, +emt: {mtime == t0 : U64.U64}, +enx: {nx == x0 : U32}, +hdev: {dev == U64.U64{0, 1} : U64.U64},
    +hu: {M.pick_u32(R, uid, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, gid, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +i: Nat, +hino: {ino == U64.from_nat(i) : U64.U64},
    +hS: {RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hb: {Nat.is_lt(RL13.npl(RL19.ptodo(stk, Tar.ini(comps)), M.flen(fds)), U) == True{} : Bool},
    sn: TMR(F16.tres(M.sinit(cs), Fs.nodes(w), Fs.cwd(w)), M.slast(cs), Fs.nodes(w), i))
    -> FDR(p, RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), comps, dev, ino, cs, Fs.Meta{md0, t0, x0, u0, g0}, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds):
  match sn:
    case (+td, sn1):
      match sn1:
        case (+htd, cp):
          +P = Tar.ini(comps)
          +NS = Fs.nodes(w)
          +CW = Fs.cwd(w)
          +eP = Equal.trans(List<&2, String>, P, M.sinit(comps), M.sinit(cs), RL17.INI_EQ(comps), Equal.cong(List<&2, String>, List<&2, String>, z => M.sinit(z), comps, cs, ecs))
          +hP = Equal.trans(Maybe<&2, Nat>, F16.tres(P, NS, CW), F16.tres(M.sinit(cs), NS, CW), Some{td}, Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, NS, CW), P, M.sinit(cs), eP), htd)
          FIN_DM.x(p, path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min, comps, dev, ino, cs, md0, t0, x0, u0, g0, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, d0, U, eU, ecs, hl, emd, emt, enx, hdev, hu, hg, i, hino, td, htd, cp, hr,
            RL20.XGO_PAR(P, td, d0, (4n + p : Nat), RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), Tar.lst(comps), comps, 0, True{}, path, dev, ino, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, U, eU, hS, hQ, hP, hb))

# the ids as root and the directory index from ino_at
def FIN_DM.u(+p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +comps: List<&2, String>, +dev: U64.U64, +ino: U64.U64, +cs: List<&2, String>, +md0: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d0: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +ecs: {comps == cs : List<&2, String>}, +hl: {Tar.lnil(cs) == False{} : Bool},
    +emd: {mode == md0 : U32}, +emt: {mtime == t0 : U64.U64}, +enx: {nx == x0 : U32}, +hdev: {dev == U64.U64{0, 1} : U64.U64},
    +hS: {RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hb: {Nat.is_lt(RL13.npl(RL19.ptodo(stk, Tar.ini(comps)), M.flen(fds)), U) == True{} : Bool},
    ug: HUGR(R, w, uid, gid, un, gn, mode, mtime, nx, u0, g0), io: INOR(F16.tres(cs, Fs.nodes(w), Fs.cwd(w)), ino))
    -> FDR(p, RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), comps, dev, ino, cs, Fs.Meta{md0, t0, x0, u0, g0}, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds):
  match ug:
    case (+hu, +hg):
      match io:
        case (+i, io1):
          match io1:
            case (+htr, +hino):
              FIN_DM.s(p, path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min, comps, dev, ino, cs, md0, t0, x0, u0, g0, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, d0, U, eU, ecs, hl, emd, emt, enx, hdev, hu, hg, i, hino, hS, hQ, hr, hb, TSNOC(cs, Fs.nodes(w), Fs.cwd(w), i, hl, htr))

# FIN per Dm: from dm_df over the current world
def FIN_DM(+p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +comps: List<&2, String>, +dev: U64.U64, +ino: U64.U64, +cs: List<&2, String>, +md0: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d0: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hdm: {RL4.dm_df(Tar.Dm{comps, RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), dev, ino}, M.Df{cs, Fs.Meta{md0, t0, x0, u0, g0}, un, gn}, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool},
    +hS: {RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hb: {Nat.is_lt(RL13.npl(RL19.ptodo(stk, Tar.ini(comps)), M.flen(fds)), U) == True{} : Bool})
    -> FDR(p, RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min), comps, dev, ino, cs, Fs.Meta{md0, t0, x0, u0, g0}, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds):
  +h = RL7.mh_k(path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min)
  +NS = Fs.nodes(w)
  +CW = Fs.cwd(w)
  +r = M.is_root(w)
  +us = Fs.users(w)
  +gs = Fs.groups(w)
  +MF = {Fs.Meta{md0, t0, x0, u0, g0} : Fs.Meta}
  +S1 = M.seq(comps, cs)
  +L1 = Bool.not(Tar.lnil(cs))
  +DM = RL4.dm_meta(h, MF, un, gn, r, us, gs)
  +A = Bool.and(Bool.and(S1, L1), DM)
  +B = U64.eq(dev, U64.U64{0, 1})
  +I = RL4.ino_at(F16.tres(cs, NS, CW), ino)
  +hA = RL17.AND_L(A, Bool.and(B, I), hdm)
  +hBI = RL17.AND_R(A, Bool.and(B, I), hdm)
  +hSL = RL17.AND_L(Bool.and(S1, L1), DM, hA)
  +hDM = RL17.AND_R(Bool.and(S1, L1), DM, hA)
  +ecs = SEQL(comps, cs, RL17.AND_L(S1, L1, hSL))
  +hl = RL17.NOT_T(Tar.lnil(cs), RL17.AND_R(S1, L1, hSL))
  +hdev = U64EQ(dev, U64.U64{0, 1}, RL17.AND_L(B, I, hBI))
  +E1 = U32.is_eq(mode, md0)
  +E2 = U64.eq(mtime, t0)
  +E3 = U32.is_eq(nx, x0)
  +O = RL4.own_ok(r, uid, gid, M.own_id(M.acct_id(us, un), u0), M.own_id(M.acct_id(gs, gn), g0))
  +hM = RL17.AND_L(Bool.and(Bool.and(E1, E2), E3), O, hDM)
  +ho = RL17.AND_R(Bool.and(Bool.and(E1, E2), E3), O, hDM)
  +hM12 = RL17.AND_L(Bool.and(E1, E2), E3, hM)
  +emd = Nt.ueq(mode, md0, RL17.AND_L(E1, E2, hM12))
  +emt = U64EQ(mtime, t0, RL17.AND_R(E1, E2, hM12))
  +enx = Nt.ueq(nx, x0, RL17.AND_R(Bool.and(E1, E2), E3, hM))
  FIN_DM.u(p, path, kind, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min, comps, dev, ino, cs, md0, t0, x0, u0, g0, un, gn, on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, d0, U, eU, ecs, hl, emd, emt, enx, hdev, hS, hQ, hr, hb,
    HUG(R, w, uid, gid, un, gn, mode, mtime, nx, u0, g0, hr, ho), INO(F16.tres(cs, NS, CW), ino, RL17.AND_R(B, I, hBI)))
