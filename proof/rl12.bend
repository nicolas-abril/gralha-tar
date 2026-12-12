# bridge-real, layer 12: a directory member (kind '5') with its parents
# open: mkdirat(0700) makes it (missing name), fstatat (no follow) reads it
# back, and its metadata is deferred to the end with the device word
# {0, 1} and its inode word (FX_DIR: FxSkip{xs_defer(x, Dm{cs, h, {0,1},
# from_nat(L)})}, L the new node's index; the world fsm's EDIR world: mk
# of NDir{new_meta(w, 448), []}, no metadata set now).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./rl1.bend as RL1
import ./rl7.bend as RL7
import ../../bend2-libs/u64/u64.bend as U64

def dir_n(+w: Fs.World) -> Fs.Node:
  Fs.NDir{M.new_meta(w, 448), []}

# mkdirat(0700) on a missing name
def S_MKD(+p: Nat, +top: U32, +c: String, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL7.fxr(1n+p, RL7.FzX{Tar.FxQ{Tar.QMkdirAt{top, c, 448}, Tar.XoFinal{}, mc, x}, M.Ps{w, fds}}) == RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.AKv{0, U32.from_nat(0n)}, M.Ps{F4.mk(w, d, c, dir_n(w)), fds}}, Tar.XoFinal{}, mc, x}) : RL7.Fz}:
  +D = Tar.m_dir(top)
  +PS = {M.Ps{w, fds} : M.Ps}
  +n = dir_n(w)
  Equal.cong(M.Pr, RL7.Fz, z => RL7.fxr(p, RL7.FzA{RL7.ma_man(Ft.ma_pr(z), Ft.QMkdir{D, c, 448}), Tar.XoFinal{}, mc, x}), M.new_at(M.at(PS, D, c, False{}), PS, n), M.Pr{M.Ps{F4.mk(w, d, c, n), fds}, M.ROk{0n}}, F5.NEW_MISS(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc))

# fstatat (no follow) of the directory just made
def S_STD(+p: Nat, +top: U32, +c: String, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL7.fxr(1n+p, RL7.FzX{Tar.FxQ{Tar.QStatAt{top, c, 0}, Tar.XoDirSt{True{}}, mc, x}, M.Ps{F4.mk(w, d, c, dir_n(w)), fds}})
        == RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, M.new_meta(w, 448), 0n, M.nlen(Fs.nodes(w)), M.nlink(Fs.nodes(F4.mk(w, d, c, dir_n(w))), M.nlen(Fs.nodes(w))), 0, 0}}), M.Ps{F4.mk(w, d, c, dir_n(w)), fds}}, Tar.XoDirSt{True{}}, mc, x}) : RL7.Fz}:
  +D = Tar.m_dir(top)
  +n = dir_n(w)
  +W2 = F4.mk(w, d, c, n)
  +PS2 = {M.Ps{F4.mk(w, d, c, dir_n(w)), fds} : M.Ps}
  +L = M.nlen(Fs.nodes(w))
  +NL = M.nlink(Fs.nodes(W2), L)
  -R = RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, M.new_meta(w, 448), 0n, L, NL, 0, 0}}), PS2}, Tar.XoDirSt{True{}}, mc, x})
  +he = F1.cn_ne(c, hc)
  %Equal.sym(Bool, String.is_empty(c), False{}, he) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(Tar.m_stat(Bool.and(_, Bool.not(U32.is_eq(top, 4294967295))), PS2, top, c, False{})), PS2}, Tar.XoDirSt{True{}}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Bool, Bool.and(False{}, Bool.not(U32.is_eq(top, 4294967295))), False{}, RL7.AND_F(Bool.not(U32.is_eq(top, 4294967295)))) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(Tar.m_stat(_, PS2, top, c, False{})), PS2}, Tar.XoDirSt{True{}}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Bool, String.is_empty(c), False{}, he) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_rv(Bool.pick(M.Rv, _, M.at(PS2, D, ".", False{}), M.at(PS2, D, c, False{})), Fs.nodes(W2))), PS2}, Tar.XoDirSt{True{}}, mc, x}) == R : RL7.Fz}
  %Equal.sym(M.Rv, M.at(PS2, D, c, False{}), M.VHit{d, c, L}, F4.AT_NEW(w, fds, D, d, c, n, dm, dks, hD, hdn, hk, hc, {==})) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_rv(_, Fs.nodes(W2))), PS2}, Tar.XoDirSt{True{}}, mc, x}) == R : RL7.Fz}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(W2), L), n, F4.MK_GL(w, d, c, n, F4.HDL(Fs.nodes(w), d, dm, dks, hdn))) : {RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.st_ans(M.st_node(_, L, NL)), PS2}, Tar.XoDirSt{True{}}, mc, x}) == R : RL7.Fz}
  {==}

# the Dm deferred for the directory made at index L
def dm_new(+cs: List<&2, String>, +h: Hd.Mh, +L: Nat) -> Tar.Dm:
  Tar.Dm{cs, h, U64.U64{0, 1}, U64.from_nat(L)}

def FX_DIR(+p: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(Tar.xs_top(x))) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(False{}, True{}, RL7.mc0(RL7.mh_k(path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino), x), M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_defer(x, dm_new(cs, RL7.mh_k(path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), M.nlen(Fs.nodes(w))))}, M.Ps{F4.mk(w, d, c, dir_n(w)), fds}}) : RL7.Fz}:
  +h = RL7.mh_k(path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
  +mc = RL7.mc0(h, c, cs, off, raw, dev, ino)
  +top = Tar.xs_top(x)
  +PS = {M.Ps{w, fds} : M.Ps}
  +PS2 = {M.Ps{F4.mk(w, d, c, dir_n(w)), fds} : M.Ps}
  +L = M.nlen(Fs.nodes(w))
  +NL = M.nlink(Fs.nodes(F4.mk(w, d, c, dir_n(w))), L)
  -L0 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(False{}, True{}, mc, x), PS})
  -B1 = RL7.fxr((3n + p : Nat), RL7.FzA{RL7.Ma{Tar.AKv{0, U32.from_nat(0n)}, PS2}, Tar.XoFinal{}, mc, x})
  -B3 = RL7.fxr(1n+p, RL7.FzA{RL7.Ma{Tar.st_ans(M.SOk{M.St{2, M.new_meta(w, 448), 0n, L, NL, 0, 0}}), PS2}, Tar.XoDirSt{True{}}, mc, x})
  -B4 = RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_defer(x, Tar.Dm{cs, h, U64.U64{0, 1}, U64.U64{U64.high(U64.from_nat(L)), U64.low(U64.from_nat(L))}})}, PS2})
  -C = RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_defer(x, dm_new(cs, h, L))}, PS2})
  +e1 = S_MKD((3n + p : Nat), top, c, mc, x, w, fds, d, dm, dks, hD, hdn, hk, hc)
  +e3 = S_STD(1n+p, top, c, mc, x, w, fds, d, dm, dks, hD, hdn, hk, hc)
  +e5 = Equal.cong(U64.U64, RL7.Fz, z => RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_defer(x, Tar.Dm{cs, h, U64.U64{0, 1}, z})}, PS2}), U64.U64{U64.high(U64.from_nat(L)), U64.low(U64.from_nat(L))}, U64.from_nat(L), RL1.U64_ETA(U64.from_nat(L)))
  Equal.trans(RL7.Fz, L0, B1, C, e1, Equal.trans(RL7.Fz, B1, B3, C, e3, Equal.trans(RL7.Fz, B3, B4, C, ({==} : {B3 == B4 : RL7.Fz}), e5)))
