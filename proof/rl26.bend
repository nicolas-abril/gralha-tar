# bridge-real, layer 26: FX_FIN, a deferred directory's end step. With
# its parents open (x_go reached Mc{.., [], c, cs, 0, off, fin True, raw,
# dev, ino}), tar x asks fstatat on the name c, finds the directory i it
# made (type 2, dev {0, 1}, ino i: mc_same), then QLMetaAt (setmode 1)
# with the header's ids, mode, mtime and ns, and goes on (FxSkip). 4 fuel
# (any kind: the deferred pass looks only at the header's ids and times).
# The world: node i's metadata set as lmetaat does (lmg_n); FIN_W says it
# is fsm6 FIN1's dset(w, i, NDir{xm(w, m, un, gn, True, im), iks}) given
# b_eq(root, is_root w) and, as root, the ids x_uid / x_gid (rl8 MSET).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./rl1.bend as RL1
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl8.bend as RL8
import ./rl23.bend as RL23
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# the deferred pass's Mc for directory i named c, its parents open
def mcf(+m: Hd.Mh, +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +i: Nat) -> Tar.Mc:
  Tar.Mc{m, [], c, cs, 0n, off, True{}, raw, U64.U64{0, 1}, U64.from_nat(i)}

# fstatat on an existing directory i (named c in d)
def S_STF(+p: Nat, +top: U32, +c: String, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == Some{i} : Maybe<&2, Nat>},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL7.fxr(1n+p, RL7.FzX{Tar.FxQ{Tar.QStatAt{top, c, 0}, Tar.XoFinSt{}, mc, x}, M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, im, 0n, i, M.nlink(Fs.nodes(w), i), 0, 0}}), M.Ps{w, fds}}, Tar.XoFinSt{}, mc, x}) : RL7.Fz}:
  +D = Tar.m_dir(top)
  +PS = {M.Ps{w, fds} : M.Ps}
  +ns = Fs.nodes(w)
  +NL = M.nlink(ns, i)
  -R = RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, im, 0n, i, NL, 0, 0}}), PS}, Tar.XoFinSt{}, mc, x})
  +he = F1.cn_ne(c, hc)
  +hf = Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NDir{im, iks}, hn)
  %Equal.sym(Bool, String.is_empty(c), False{}, he) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(Tar.m_stat(Bool.and(_, Bool.not(U32.is_eq(top, 4294967295))), PS, top, c, False{})), PS}, Tar.XoFinSt{}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Bool, Bool.and(False{}, Bool.not(U32.is_eq(top, 4294967295))), False{}, RL7.AND_F(Bool.not(U32.is_eq(top, 4294967295)))) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(Tar.m_stat(_, PS, top, c, False{})), PS}, Tar.XoFinSt{}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Bool, String.is_empty(c), False{}, he) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_rv(Bool.pick(M.Rv, _, M.at(PS, D, ".", False{}), M.at(PS, D, c, False{})), ns)), PS}, Tar.XoFinSt{}, mc, x}) == R : RL7.Fz}
  %Equal.sym(M.Rv, M.at(PS, D, c, False{}), M.VHit{d, c, i}, F2.AT_HIT(PS, D, d, c, i, hc, hD, hk, hf)) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_rv(_, ns)), PS}, Tar.XoFinSt{}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Fs.Node, M.nget(ns, i), Fs.NDir{im, iks}, hn) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_node(_, i, NL)), PS}, Tar.XoFinSt{}, mc, x}) == R : RL7.Fz}
  {==}

# the stat words show the directory made: same device and inode
def MSAME(+md: U32, +t: U64.U64, +nx: U32, +u: U32, +g: U32, +NL: Nat, +m: Hd.Mh, +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +i: Nat)
    -> {Tar.mc_same(Tar.stt_of(Tar.st_words(M.St{2, Fs.Meta{md, t, nx, u, g}, 0n, i, NL, 0, 0})), mcf(m, c, cs, off, raw, i)) == True{} : Bool}:
  +io = U64.from_nat(i)
  Equal.trans(Bool, U64.eq(U64.U64{U64.high(io), U64.low(io)}, io), U64.eq(io, io), True{},
    Equal.cong(U64.U64, Bool, z => U64.eq(z, io), U64.U64{U64.high(io), U64.low(io)}, io, RL1.U64_ETA(io)), RL23.U64_EQR(io))

# the metadata by name on an existing node i (named c in d)
def LMH(+w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>, +ch: Bool, +U: U32, +G: U32, +cm: Bool, +mo: U32, +mt: U64.U64, +nx: U32,
    +hD: {M.dres(M.Ps{w, fds}, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == Some{i} : Maybe<&2, Nat>},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.lmetaat(M.Ps{w, fds}, D, c, ch, U, G, cm, mo, mt, nx) == M.Pr{M.Ps{F6.dset(w, i, RL7.lmg_n(w, Fs.NDir{im, iks}, ch, U, G, cm, mo, mt, nx)), fds}, M.meta_rs(M.is_root(w), ch)} : M.Pr}:
  +PS = {M.Ps{w, fds} : M.Ps}
  +ns = Fs.nodes(w)
  +rt = M.is_root(w)
  +RS = M.meta_rs(rt, ch)
  +hf = Equal.cong(Fs.Node, Bool, z => M.is_free(z), M.nget(ns, i), Fs.NDir{im, iks}, hn)
  +e1 = Equal.cong(M.Rv, M.Pr, v => M.lm_rv(v, PS, ch, U, G, cm, mo, mt, nx), M.at(PS, D, c, False{}), M.VHit{d, c, i}, F2.AT_HIT(PS, D, d, c, i, hc, hD, hk, hf))
  +e2 = Equal.cong(Fs.Node, M.Pr, z => M.Pr{M.Ps{M.w_nodes(w, M.nset(ns, i, M.with_meta(z, M.meta_set(M.meta_of(z), rt, ch, U, G, Bool.and(cm, Bool.not(M.is_sym(z))), mo, mt, nx)))), fds}, RS}, M.nget(ns, i), Fs.NDir{im, iks}, hn)
  -A = M.lm_rv(M.at(PS, D, c, False{}), PS, ch, U, G, cm, mo, mt, nx)
  -B = M.lm_rv(M.VHit{d, c, i}, PS, ch, U, G, cm, mo, mt, nx)
  -C = {M.Pr{M.Ps{F6.dset(w, i, RL7.lmg_n(w, Fs.NDir{im, iks}, ch, U, G, cm, mo, mt, nx)), fds}, RS} : M.Pr}
  Equal.trans(M.Pr, A, B, C, e1, e2)

def S_LMH(+p: Nat, +top: U32, +c: String, +own: U32, +U: U32, +G: U32, +sm: U32, +mo: U32, +mt: U64.U64, +nx: U32, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == Some{i} : Maybe<&2, Nat>},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL7.fxr(1n+p, RL7.FzX{Tar.FxQ{Tar.QLMetaAt{top, c, own, U, G, sm, mo, mt, nx}, Tar.XoMeta{}, mc, x}, M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.ANum{Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(own)))}, M.Ps{F6.dset(w, i, RL7.lmg_n(w, Fs.NDir{im, iks}, Tar.u_nz(own), U, G, Tar.u_nz(sm), mo, mt, nx)), fds}}, Tar.XoMeta{}, mc, x}) : RL7.Fz}:
  +D = Tar.m_dir(top)
  +ch = Tar.u_nz(own)
  +cm = Tar.u_nz(sm)
  +r = {Ft.QLMeta{D, c, ch, U, G, cm, mo, mt, nx} : Ft.Rq}
  Equal.cong(M.Pr, RL7.Fz, z => RL7.fxr(p, RL7.FzA{RL7.ma_man(Ft.ma_pr(z), r), Tar.XoMeta{}, mc, x}), M.lmetaat(M.Ps{w, fds}, D, c, ch, U, G, cm, mo, mt, nx), M.Pr{M.Ps{F6.dset(w, i, RL7.lmg_n(w, Fs.NDir{im, iks}, ch, U, G, cm, mo, mt, nx)), fds}, M.meta_rs(M.is_root(w), ch)}, LMH(w, fds, D, d, c, i, im, iks, ch, U, G, cm, mo, mt, nx, hD, hk, hn, hc))

# the chown QLMetaAt asks (as root only) succeeds
def RS_OK(R: Bool, +w: Fs.World, +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool}) -> {Tar.is_ok(Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(Ustar.b2u(R))))) == True{} : Bool}:
  match R:
    case True{}:
      Equal.trans(Bool, Tar.is_ok(Tar.rs_err(M.meta_rs(M.is_root(w), True{}))), Tar.is_ok(Tar.rs_err(M.meta_rs(True{}, True{}))), True{},
        Equal.cong(Bool, Bool, b => Tar.is_ok(Tar.rs_err(M.meta_rs(b, True{}))), M.is_root(w), True{}, hr), {==})
    case False{}:
      Equal.cong(Bool, Bool, z => Tar.is_ok(Tar.rs_err(Bool.pick(M.Rs, z, M.RErr{M.EOther{}}, M.ROk{0n}))), Bool.and(False{}, Bool.not(M.is_root(w))), False{}, RL7.AND_F(Bool.not(M.is_root(w))))

# the world FX_FIN leaves
def fin_w(+w: Fs.World, +i: Nat, +md: U32, +t: U64.U64, +nx: U32, +u: U32, +g: U32, +iks: List<&2, Fs.Kid>, +R: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32) -> Fs.World:
  F6.dset(w, i, RL7.lmg_n(w, Fs.NDir{Fs.Meta{md, t, nx, u, g}, iks}, Tar.u_nz(Ustar.b2u(R)), uid, gid, Tar.u_nz(1), mode, mtime, ns))

def FX_FIN(+p: Nat, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +c: String, +cs: List<&2, String>, +off: U32, +raw: String,
    +on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +i: Nat, +md: U32, +t: U64.U64, +nx: U32, +u: U32, +g: U32, +iks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(Tar.xs_top(RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)))) == M.DOk{d} : M.Dr},
    +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == Some{i} : Maybe<&2, Nat>},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{Fs.Meta{md, t, nx, u, g}, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool})
    -> {RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, mcf(RL7.mh_k(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, i), RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)), M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzX{Tar.FxSkip{RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)}, M.Ps{fin_w(w, i, md, t, nx, u, g, iks, R, uid, gid, mode, mtime, ns), fds}}) : RL7.Fz}:
  +h = RL7.mh_k(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
  +mc = mcf(h, c, cs, off, raw, i)
  +x = RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)
  +top = Tar.xs_top(x)
  +im = {Fs.Meta{md, t, nx, u, g} : Fs.Meta}
  +PS = {M.Ps{w, fds} : M.Ps}
  +NL = M.nlink(Fs.nodes(w), i)
  +own = Ustar.b2u(R)
  +W3 = fin_w(w, i, md, t, nx, u, g, iks, R, uid, gid, mode, mtime, ns)
  +PS3 = {M.Ps{W3, fds} : M.Ps}
  +E = Tar.rs_err(M.meta_rs(M.is_root(w), Tar.u_nz(own)))
  -L0 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(True{}, True{}, mc, x), PS})
  -B1 = RL7.fxr((3n + p : Nat), RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, im, 0n, i, NL, 0, 0}}), PS}, Tar.XoFinSt{}, mc, x})
  -B2 = RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_fin_st(Tar.mc_same(Tar.stt_of(Tar.st_words(M.St{2, im, 0n, i, NL, 0, 0})), mc), mc, x), PS})
  -B3 = RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_fin_st(True{}, mc, x), PS})
  -B5 = RL7.fxr(1n+p, RL7.FzA{RL7.Ma{Tar.ANum{E}, PS3}, Tar.XoMeta{}, mc, x})
  -B6 = RL7.fxr(p, RL7.FzX{Tar.x_meta_ans(Tar.is_ok(E), E, mc, x), PS3})
  -C = RL7.fxr(p, RL7.FzX{Tar.FxSkip{x}, PS3})
  +e1 = S_STF((3n + p : Nat), top, c, mc, x, w, fds, d, i, im, iks, hD, hk, hn, hc)
  +e2 = Equal.cong(Bool, RL7.Fz, b => RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_fin_st(b, mc, x), PS}), Tar.mc_same(Tar.stt_of(Tar.st_words(M.St{2, im, 0n, i, NL, 0, 0})), mc), True{}, MSAME(md, t, nx, u, g, NL, h, c, cs, off, raw, i))
  +e3 = S_LMH(1n+p, top, c, own, uid, gid, 1, mode, mtime, ns, mc, x, w, fds, d, i, im, iks, hD, hk, hn, hc)
  +e4 = Equal.cong(Bool, RL7.Fz, b => RL7.fxr(p, RL7.FzX{Tar.x_meta_ans(b, E, mc, x), PS3}), Tar.is_ok(E), True{}, RS_OK(R, w, hr))
  Equal.trans(RL7.Fz, L0, B1, C, e1, Equal.trans(RL7.Fz, B1, B2, C, ({==} : {B1 == B2 : RL7.Fz}), Equal.trans(RL7.Fz, B2, B3, C, e2,
    Equal.trans(RL7.Fz, B3, B5, C, e3, Equal.trans(RL7.Fz, B5, B6, C, ({==} : {B5 == B6 : RL7.Fz}), e4)))))

# FX_FIN's world is fsm6 FIN1's for m = the header's mode, mtime, ns
def FIN_W(+w: Fs.World, +i: Nat, +md: U32, +t: U64.U64, +nx: U32, +u: U32, +g: U32, +iks: List<&2, Fs.Kid>, +R: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +u0: U32, +g0: U32, +un: String, +gn: String,
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hu: {M.pick_u32(R, uid, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, ns, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, gid, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, ns, u0, g0}), 0) : U32})
    -> {fin_w(w, i, md, t, nx, u, g, iks, R, uid, gid, mode, mtime, ns) == F6.dset(w, i, Fs.NDir{F4.xm(w, Fs.Meta{mode, mtime, ns, u0, g0}, un, gn, True{}, Fs.Meta{md, t, nx, u, g}), iks}) : Fs.World}:
  +m = {Fs.Meta{mode, mtime, ns, u0, g0} : Fs.Meta}
  +r = M.is_root(w)
  +XU = M.x_uid(w, un, m)
  +XG = M.x_gid(w, gn, m)
  Equal.cong(Fs.Meta, Fs.World, z => F6.dset(w, i, Fs.NDir{z, iks}),
    M.meta_set(Fs.Meta{md, t, nx, u, g}, r, Tar.u_nz(Ustar.b2u(R)), uid, gid, True{}, mode, mtime, ns), M.meta_set(Fs.Meta{md, t, nx, u, g}, r, r, XU, XG, True{}, mode, mtime, ns),
    RL8.MSET(R, r, True{}, hr, md, md, t, t, nx, nx, u, g, uid, gid, XU, XG, mode, mtime, ns, {==}, hu, hg))
