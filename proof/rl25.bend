# bridge-real, layer 25: a regular file member's end. After MEM_REG (rl24:
# FxData on descriptor F = flen(fds2) of the new empty file, reg_ps), the
# walk writes the member's data in chunks, then asks QFMeta (chown flag
# u_nz(b2u(root)), the header's ids, mode, mtime, ns) and QClose on F. The
# model's answers to those (wr_all, then rl6's fmc) reach
#   REG_P:   fmr of the written file (rl6), its descriptor closed;
#   REG_W:   the world fs_apply's x_file gives for EReg (fsm4 EREG.w):
#            mk(w, td, c, NReg{xm(w, m, un, gn, True, new_meta(w, 384)),
#            concat chunks}), given b_eq(root, is_root w) and, as root,
#            the header's ids x_uid / x_gid (rl8 MSET's hu/hg);
#   REG_FDS: the descriptors: fds2, the data descriptor added, moved to
#            the data's end, closed.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./rl3.bend as R3
import ./rl4.bend as RL4
import ./rl6.bend as RL6
import ./rl8.bend as RL8
import ./rl10.bend as RL10
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# the descriptors after the data descriptor's open, writes and close
def rfds(+fds2: List<&2, M.Fd>, +L: Nat, +D: List<&2, U32>) -> List<&2, M.Fd>:
  M.fset(M.fset(M.fadd(fds2, M.FdOpen{L, True{}, 0n}), M.flen(fds2), M.FdOpen{L, True{}, List.length(&2, U32, D)}), M.flen(fds2), M.FdNone{})

def REG_P(+chunks: List<&2, List<&2, U32>>, w: Fs.World, +fds2: List<&2, M.Fd>, +td: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node},
    +ch: Bool, +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32)
    -> {RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), M.flen(fds2)), M.flen(fds2), ch, UID, GID, mode, mtime, nx)
        == RL6.fmr(M.nset(Fs.nodes(F4.mk(w, td, c, Fs.NReg{M.new_meta(w, 384), []})), M.nlen(Fs.nodes(w)), Fs.NReg{Fs.Meta{M.umasked(384, Fs.umask(w)), Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, List.concat(&2, U32, chunks)}),
             Fs.root(w), Fs.cwd(w), Fs.users(w), Fs.groups(w), Fs.euid(w), Fs.egid(w), Fs.umask(w), Fs.now(w),
             M.fset(M.fadd(fds2, M.FdOpen{M.nlen(Fs.nodes(w)), True{}, 0n}), M.flen(fds2), M.FdOpen{M.nlen(Fs.nodes(w)), True{}, List.length(&2, U32, List.concat(&2, U32, chunks))}),
             M.flen(fds2), M.nlen(Fs.nodes(w)), M.umasked(384, Fs.umask(w)), Fs.euid(w), Fs.egid(w), List.concat(&2, U32, chunks), ch, UID, GID, mode, mtime, nx) : M.Ps}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +hd = F4.HDL(ns, td, dm, dks, hdn)
      +N0 = {Fs.NReg{M.new_meta(w, 384), []} : Fs.Node}
      +W0 = F4.mk(w, td, c, N0)
      +L = M.nlen(ns)
      +F = M.flen(fds2)
      +X0 = {M.FdOpen{L, True{}, 0n} : M.Fd}
      +fds0 = M.fadd(fds2, X0)
      +D = List.concat(&2, U32, chunks)
      +MD = M.umasked(384, k)
      +NS0 = Fs.nodes(W0)
      +X1 = {M.FdOpen{L, True{}, List.length(&2, U32, D)} : M.Fd}
      +NR = {Fs.NReg{Fs.Meta{MD, t, 0, u, g}, D} : Fs.Node}
      +hf = F3.FGA_EQ(fds2, X0)
      +hn = F4.MK_GL(w, td, c, N0, hd)
      +e0 = Equal.cong(Fs.World, M.Ps, z => RL6.fmc(R3.wr_all(chunks, M.Ps{z, fds0}, F), F, ch, UID, GID, mode, mtime, nx), M.mknode(w, td, c, N0), W0, F4.MK(w, td, c, N0, hd))
      +e1 = RL6.CHUNKS_FM(chunks, W0, fds0, F, L, MD, t, 0, u, g, [], ch, UID, GID, mode, mtime, nx, hf, hn)
      +e2 = Equal.cong(M.Ps, M.Ps, z => RL6.fmc(z, F, ch, UID, GID, mode, mtime, nx), M.pr_ps(M.write(M.Ps{W0, fds0}, F, D)), R3.wend(W0, fds0, F, L, MD, u, g, D), R3.W1(W0, fds0, F, L, MD, t, 0, u, g, [], D, hf, hn))
      +hf1 = R3.FGE(fds0, F, X1, R3.FO(fds0, F, L, True{}, 0n, hf))
      +hn1 = R3.NGE(NS0, L, NR, R3.NF(NS0, L, Fs.Meta{MD, t, 0, u, g}, [], hn))
      +e3 = RL6.FMC(M.nset(NS0, L, NR), r, cw, us, gs, u, g, k, t, M.fset(fds0, F, X1), F, L, True{}, List.length(&2, U32, D), MD, t, 0, u, g, D, ch, UID, GID, mode, mtime, nx, hf1, hn1)
      -A0 = RL6.fmc(R3.wr_all(chunks, M.Ps{M.mknode(w, td, c, N0), fds0}, F), F, ch, UID, GID, mode, mtime, nx)
      -A1 = RL6.fmc(R3.wr_all(chunks, M.Ps{W0, fds0}, F), F, ch, UID, GID, mode, mtime, nx)
      -A2 = RL6.fmc(M.pr_ps(M.write(M.Ps{W0, fds0}, F, D)), F, ch, UID, GID, mode, mtime, nx)
      -A3 = RL6.fmc(R3.wend(W0, fds0, F, L, MD, u, g, D), F, ch, UID, GID, mode, mtime, nx)
      -A4 = RL6.fmr(M.nset(NS0, L, NR), r, cw, us, gs, u, g, k, t, M.fset(fds0, F, X1), F, L, MD, u, g, D, ch, UID, GID, mode, mtime, nx)
      Equal.trans(M.Ps, A0, A1, A4, e0, Equal.trans(M.Ps, A1, A2, A4, e1, Equal.trans(M.Ps, A2, A3, A4, e2, e3)))

def REG_FDS(+chunks: List<&2, List<&2, U32>>, +w: Fs.World, +fds2: List<&2, M.Fd>, +td: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node},
    +ch: Bool, +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32)
    -> {M.ps_fds(RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), M.flen(fds2)), M.flen(fds2), ch, UID, GID, mode, mtime, nx)) == rfds(fds2, M.nlen(Fs.nodes(w)), List.concat(&2, U32, chunks)) : List<&2, M.Fd>}:
  +P = RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), M.flen(fds2)), M.flen(fds2), ch, UID, GID, mode, mtime, nx)
  +D = List.concat(&2, U32, chunks)
  +Q = RL6.fmr(M.nset(Fs.nodes(F4.mk(w, td, c, Fs.NReg{M.new_meta(w, 384), []})), M.nlen(Fs.nodes(w)), Fs.NReg{Fs.Meta{M.umasked(384, Fs.umask(w)), Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, D}),
             Fs.root(w), Fs.cwd(w), Fs.users(w), Fs.groups(w), Fs.euid(w), Fs.egid(w), Fs.umask(w), Fs.now(w),
             M.fset(M.fadd(fds2, M.FdOpen{M.nlen(Fs.nodes(w)), True{}, 0n}), M.flen(fds2), M.FdOpen{M.nlen(Fs.nodes(w)), True{}, List.length(&2, U32, D)}),
             M.flen(fds2), M.nlen(Fs.nodes(w)), M.umasked(384, Fs.umask(w)), Fs.euid(w), Fs.egid(w), D, ch, UID, GID, mode, mtime, nx)
  Equal.cong(M.Ps, List<&2, M.Fd>, z => M.ps_fds(z), P, Q, REG_P(chunks, w, fds2, td, c, dm, dks, hdn, ch, UID, GID, mode, mtime, nx))

# the world: fs_apply's, the metadata set as fmeta_x does
def REG_W(+chunks: List<&2, List<&2, U32>>, w: Fs.World, +fds2: List<&2, M.Fd>, +td: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node},
    +R: Bool, +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hu: {M.pick_u32(R, UID, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, GID, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32})
    -> {M.ps_w(RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), M.flen(fds2)), M.flen(fds2), Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx))
        == F4.mk(w, td, c, Fs.NReg{F4.xm(w, Fs.Meta{mode, mtime, nx, u0, g0}, un, gn, True{}, M.new_meta(w, 384)), List.concat(&2, U32, chunks)}) : Fs.World}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      +w = {Fs.World{ns, r, cw, us, gs, u, g, k, t} : Fs.World}
      +m = {Fs.Meta{mode, mtime, nx, u0, g0} : Fs.Meta}
      +hd = F4.HDL(ns, td, dm, dks, hdn)
      +N0 = {Fs.NReg{M.new_meta(w, 384), []} : Fs.Node}
      +W0 = F4.mk(w, td, c, N0)
      +L = M.nlen(ns)
      +F = M.flen(fds2)
      +X0 = {M.FdOpen{L, True{}, 0n} : M.Fd}
      +fds0 = M.fadd(fds2, X0)
      +D = List.concat(&2, U32, chunks)
      +MD = M.umasked(384, k)
      +NS0 = Fs.nodes(W0)
      +X1 = {M.FdOpen{L, True{}, List.length(&2, U32, D)} : M.Fd}
      +NR = {Fs.NReg{Fs.Meta{MD, t, 0, u, g}, D} : Fs.Node}
      +NS1 = M.nset(NS0, L, NR)
      +FD1 = M.fset(fds0, F, X1)
      +ch = Tar.u_nz(Ustar.b2u(R))
      +rt = U32.is_eq(u, 0)
      +XU = M.x_uid(w, un, m)
      +XG = M.x_gid(w, gn, m)
      +hf = F3.FGA_EQ(fds2, X0)
      +hn = F4.MK_GL(w, td, c, N0, hd)
      +hf1 = R3.FGE(fds0, F, X1, R3.FO(fds0, F, L, True{}, 0n, hf))
      +hn1 = R3.NGE(NS0, L, NR, R3.NF(NS0, L, Fs.Meta{MD, t, 0, u, g}, [], hn))
      +e2 = R3.W1(W0, fds0, F, L, MD, t, 0, u, g, [], D, hf, hn)
      +eP = Equal.cong(M.Ps, Fs.World, z => M.ps_w(z), RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), F), F, ch, UID, GID, mode, mtime, nx), RL6.fmr(NS1, r, cw, us, gs, u, g, k, t, FD1, F, L, MD, u, g, D, ch, UID, GID, mode, mtime, nx),
        REG_P(chunks, w, fds2, td, c, dm, dks, hdn, ch, UID, GID, mode, mtime, nx))
      +eM = Equal.cong(Fs.Meta, Fs.World, z => Fs.World{M.nset(NS1, L, Fs.NReg{z, D}), r, cw, us, gs, u, g, k, t},
        M.meta_set(Fs.Meta{MD, mtime, nx, u, g}, rt, ch, UID, GID, True{}, mode, mtime, nx), M.meta_set(Fs.Meta{MD, mtime, nx, u, g}, rt, rt, XU, XG, True{}, mode, mtime, nx),
        RL8.MSET(R, rt, True{}, hr, MD, MD, mtime, mtime, nx, nx, u, g, UID, GID, XU, XG, mode, mtime, nx, {==}, hu, hg))
      +e3 = Equal.cong(M.Ps, Fs.World, z => M.ps_w(z), RL6.fmc(R3.wend(W0, fds0, F, L, MD, u, g, D), F, rt, XU, XG, mode, mtime, nx), RL6.fmr(NS1, r, cw, us, gs, u, g, k, t, FD1, F, L, MD, u, g, D, rt, XU, XG, mode, mtime, nx),
        RL6.FMC(NS1, r, cw, us, gs, u, g, k, t, FD1, F, L, True{}, List.length(&2, U32, D), MD, t, 0, u, g, D, rt, XU, XG, mode, mtime, nx, hf1, hn1))
      +e5 = Equal.cong(M.Ps, Fs.World, z => M.ps_w(RL6.fmc(z, F, M.is_root(M.ps_w(z)), M.x_uid(M.ps_w(z), un, m), M.x_gid(M.ps_w(z), gn, m), mode, mtime, nx)), M.pr_ps(M.write(M.Ps{W0, fds0}, F, D)), R3.wend(W0, fds0, F, L, MD, u, g, D), e2)
      +e6 = F4.EREG.w(ns, r, cw, us, gs, u, g, k, t, fds2, td, c, m, D, un, gn, hd)
      -A0 = M.ps_w(RL6.fmc(R3.wr_all(chunks, RL10.reg_ps(w, fds2, td, c), F), F, ch, UID, GID, mode, mtime, nx))
      -A4 = M.ps_w(RL6.fmr(NS1, r, cw, us, gs, u, g, k, t, FD1, F, L, MD, u, g, D, ch, UID, GID, mode, mtime, nx))
      -A5 = M.ps_w(RL6.fmr(NS1, r, cw, us, gs, u, g, k, t, FD1, F, L, MD, u, g, D, rt, XU, XG, mode, mtime, nx))
      -A6 = M.ps_w(RL6.fmc(R3.wend(W0, fds0, F, L, MD, u, g, D), F, rt, XU, XG, mode, mtime, nx))
      -A7 = F4.RG(W0, fds0, F, D, m, un, gn)
      -A8 = F4.mk(w, td, c, Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), D})
      Equal.trans(Fs.World, A0, A4, A8, eP, Equal.trans(Fs.World, A4, A5, A8, eM,
        Equal.trans(Fs.World, A5, A6, A8, Equal.sym(Fs.World, A6, A5, e3),
        Equal.trans(Fs.World, A6, A7, A8, Equal.sym(Fs.World, A7, A6, e5), e6))))
