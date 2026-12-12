# bridge-real, layer 10: a regular-file member (kind '0') with its parents
# open: the old name unlinked (missing: ENOENT), then openat(O_WRONLY|
# O_CREAT|O_EXCL|O_NOFOLLOW, 0600) makes an empty file, and the fs layer
# hands the walk the descriptor (FX_REG: FxData{x, fd, m}, fd the model's
# next descriptor, given fd_fits: rl7's adapter). The data's chunks, fmeta and close are rl3/rl6's
# (WRITE_CHUNKS, CHUNKS_FM) once the walk has written them.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./fsm2.bend as F2
import ./fsm4.bend as F4
import ./rl7.bend as RL7
import ../../bend2-libs/u64/u64.bend as U64

# the state after the open: the file made, its descriptor added
def reg_ps(+w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +c: String) -> M.Ps:
  M.Ps{M.mknode(w, d, c, Fs.NReg{M.new_meta(w, 384), []}), M.fadd(fds, M.FdOpen{M.nlen(Fs.nodes(w)), True{}, 0n})}

def S_OPEN(+p: Nat, +top: U32, +c: String, +mc: Tar.Mc, +x: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(top)) == M.DOk{d} : M.Dr}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c) == None{} : Maybe<&2, Nat>}, +hf: {Tar.fd_fits(M.flen(fds)) == True{} : Bool})
    -> {RL7.fxr(1n+p, RL7.FzX{Tar.FxQ{Tar.QOpenAt{top, c, 30, 384}, Tar.XoFinal{}, mc, x}, M.Ps{w, fds}}) == RL7.fxr(p, RL7.FzA{RL7.Ma{Tar.AKv{0, U32.from_nat(M.flen(fds))}, reg_ps(w, fds, d, c)}, Tar.XoFinal{}, mc, x}) : RL7.Fz}:
  +D = Tar.m_dir(top)
  +ps = {M.Ps{w, fds} : M.Ps}
  +r = {Ft.QOpen{D, c, Tar.m_fl(30), 384} : Ft.Rq}
  +P2 = M.fd_new(M.ps_set(ps, M.mknode(w, d, c, Fs.NReg{M.new_meta(w, 384), []})), M.nlen(Fs.nodes(w)), True{})
  -A = {RL7.Ma{Tar.AKv{0, U32.from_nat(M.flen(fds))}, reg_ps(w, fds, d, c)} : RL7.Ma}
  -L = RL7.fxr(p, RL7.FzA{RL7.ma_fit(Ft.ma_pr(M.openat(ps, D, c, M.fl_new(), 384)), r, ps), Tar.XoFinal{}, mc, x})
  -B = RL7.fxr(p, RL7.FzA{Bool.pick(RL7.Ma, Tar.fd_fits(M.flen(fds)), A, RL7.Ma{Tar.AKv{6, 24}, ps}), Tar.XoFinal{}, mc, x})
  -C = RL7.fxr(p, RL7.FzA{A, Tar.XoFinal{}, mc, x})
  Equal.trans(RL7.Fz, L, B, C,
    Equal.cong(M.Pr, RL7.Fz, z => RL7.fxr(p, RL7.FzA{RL7.ma_fit(Ft.ma_pr(z), r, ps), Tar.XoFinal{}, mc, x}), M.openat(ps, D, c, M.fl_new(), 384), P2, F2.CREAT_MISS(ps, D, d, c, 384, hc, hD, hk)),
    Equal.cong(Bool, RL7.Fz, b => RL7.fxr(p, RL7.FzA{Bool.pick(RL7.Ma, b, A, RL7.Ma{Tar.AKv{6, 24}, ps}), Tar.XoFinal{}, mc, x}), Tar.fd_fits(M.flen(fds)), True{}, hf))

def FX_REG(+p: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +c: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs,
    +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hD: {M.dres(M.Ps{w, fds}, Tar.m_dir(Tar.xs_top(x))) == M.DOk{d} : M.Dr}, +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, c) == None{} : Maybe<&2, Nat>}, +hc: {M.cname_ok(c) == True{} : Bool},
    +hf: {Tar.fd_fits(M.flen(fds)) == True{} : Bool})
    -> {RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(False{}, False{}, RL7.mc0(RL7.mh_k(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino), x), M.Ps{w, fds}})
        == RL7.fxr(p, RL7.FzX{Tar.FxData{x, U32.from_nat(M.flen(fds)), RL7.mh_k(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)}, reg_ps(w, fds, d, c)}) : RL7.Fz}:
  +mc = RL7.mc0(RL7.mh_k(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), c, cs, off, raw, dev, ino)
  +top = Tar.xs_top(x)
  +PS = {M.Ps{w, fds} : M.Ps}
  +hk2 = F4.HKM(Fs.nodes(w), d, c, dm, dks, hdn, hk)
  +hm = F2.AT_MISS(PS, Tar.m_dir(top), d, c, hc, hD, hk2)
  -L0 = RL7.fxr((4n + p : Nat), RL7.FzX{Tar.x_final(False{}, False{}, mc, x), PS})
  -B1 = RL7.fxr((3n + p : Nat), RL7.FzA{RL7.Ma{Tar.AKv{1, 2}, PS}, Tar.XoUnlink{False{}}, mc, x})
  -B3 = RL7.fxr(1n+p, RL7.FzA{RL7.Ma{Tar.AKv{0, U32.from_nat(M.flen(fds))}, reg_ps(w, fds, d, c)}, Tar.XoFinal{}, mc, x})
  -C = RL7.fxr(p, RL7.FzX{Tar.FxData{x, U32.from_nat(M.flen(fds)), RL7.mh_k(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)}, reg_ps(w, fds, d, c)})
  +e1 = RL7.S_UNL((3n + p : Nat), top, c, mc, x, PS, d, hm)
  +e3 = S_OPEN(1n+p, top, c, mc, x, w, fds, d, hD, hc, hk2, hf)
  Equal.trans(RL7.Fz, L0, B1, C, e1, Equal.trans(RL7.Fz, B1, B3, C, e3, ({==} : {B3 == C : RL7.Fz})))
