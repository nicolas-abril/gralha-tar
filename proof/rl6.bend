# bridge-real, layer 6: FMETA_ABS. A regular file's data, then fchown/
# fchmod/futimens on its descriptor, then close. fmeta sets the mode, mtime
# and ns whatever they were, so a write that leaves the bytes as they are
# (an empty one) is invisible after it: the machine may write no chunk
# where fs_apply writes [] (FMETA_ABS), and any chunk list then metadata
# and close is fs_apply's one write then metadata and close (CHUNKS_FM).
# QFMeta's chown flag u_nz(b2u(root)) is root (U_NZ).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl3.bend as R3
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

def U_NZ(b: Bool) -> {Tar.u_nz(Ustar.b2u(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# fmeta then close on descriptor fd
def fmc(+ps: M.Ps, +fd: Nat, +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32) -> M.Ps:
  M.pr_ps(M.close(M.pr_ps(M.fmeta(ps, fd, ch, U, G, mo, mt, nx)), fd))

# the state fmc reaches from a regular file i of data d, its descriptor fd
def fmr(+ns: List<&2, Fs.Node>, +r: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +k: U32, +tn: U64.U64,
    +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +u: U32, +g: U32, +d: List<&2, U32>,
    +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32) -> M.Ps:
  +ms = M.meta_set(Fs.Meta{md, mt, nx, u, g}, U32.is_eq(eu, 0), ch, U, G, True{}, mo, mt, nx)
  M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, d}), r, c, us, gs, eu, eg, k, tn}, M.fset(fds, fd, M.FdNone{})}

# fmc on a regular file: fmr (the old mtime/ns do not matter)
def FMC(+ns: List<&2, Fs.Node>, +r: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +k: U32, +tn: U64.U64,
    +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +wr: Bool, +off: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +d: List<&2, U32>,
    +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, wr, off} : M.Fd},
    +hn: {M.nget(ns, i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, d} : Fs.Node})
    -> {fmc(M.Ps{Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds}, fd, ch, U, G, mo, mt, nx) == fmr(ns, r, c, us, gs, eu, eg, k, tn, fds, fd, i, md, u, g, d, ch, U, G, mo, mt, nx) : M.Ps}:
  +R = fmr(ns, r, c, us, gs, eu, eg, k, tn, fds, fd, i, md, u, g, d, ch, U, G, mo, mt, nx)
  %Equal.sym(M.Fd, M.fget(fds, fd), M.FdOpen{i, wr, off}, hf) : {M.pr_ps(M.close(M.pr_ps(M.fm_fd(_, M.Ps{Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds}, ch, U, G, mo, mt, nx)), fd)) == R : M.Ps}
  %Equal.sym(Fs.Node, M.nget(ns, i), Fs.NReg{Fs.Meta{md, t, x, u, g}, d}, hn) : {M.pr_ps(M.close(M.pr_ps(M.Pr{M.ps_set(M.Ps{Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds}, M.w_nodes(Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, M.nset(ns, i, M.with_meta(_, M.meta_set(M.meta_of(_), U32.is_eq(eu, 0), ch, U, G, Bool.and(True{}, Bool.not(M.is_sym(_))), mo, mt, nx))))), M.meta_rs(U32.is_eq(eu, 0), ch)}), fd)) == R : M.Ps}
  {==}

# a write of nothing at the end of a regular file is invisible after fmc
def FMETA_ABS(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +data: List<&2, U32>,
    +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, data} : Fs.Node})
    -> {fmc(M.pr_ps(M.write(M.Ps{w, fds}, fd, [])), fd, ch, U, G, mo, mt, nx) == fmc(M.Ps{w, fds}, fd, ch, U, G, mo, mt, nx) : M.Ps}:
  match w:
    case Fs.World{+ns, +r, +c, +us, +gs, +eu, +eg, +k, +tn}:
          +d0 = List.append(&2, U32, data, [])
      +N1 = R3.nreg0(Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, md, u, g, d0)
      +F1 = R3.fdw(i, d0)
      +X = M.nset(ns, i, N1)
      +Y = M.fset(fds, fd, F1)
      +hf1 = R3.FGE(fds, fd, F1, R3.FO(fds, fd, i, True{}, List.length(&2, U32, data), hf))
      +hn1 = R3.NGE(ns, i, N1, R3.NF(ns, i, Fs.Meta{md, t, x, u, g}, data, hn))
      +ms = M.meta_set(Fs.Meta{md, mt, nx, u, g}, U32.is_eq(eu, 0), ch, U, G, True{}, mo, mt, nx)
      +R = fmc(M.Ps{Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds}, fd, ch, U, G, mo, mt, nx)
      %Equal.sym(M.Ps, M.pr_ps(M.write(M.Ps{Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds}, fd, [])), R3.wend(Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds, fd, i, md, u, g, d0), R3.W1(Fs.World{ns, r, c, us, gs, eu, eg, k, tn}, fds, fd, i, md, t, x, u, g, data, [], hf, hn)) : {fmc(_, fd, ch, U, G, mo, mt, nx) == R : M.Ps}
      %Equal.sym(M.Ps, fmc(M.Ps{Fs.World{X, r, c, us, gs, eu, eg, k, tn}, Y}, fd, ch, U, G, mo, mt, nx), fmr(X, r, c, us, gs, eu, eg, k, tn, Y, fd, i, md, u, g, d0, ch, U, G, mo, mt, nx), FMC(X, r, c, us, gs, eu, eg, k, tn, Y, fd, i, True{}, List.length(&2, U32, d0), md, tn, 0, u, g, d0, ch, U, G, mo, mt, nx, hf1, hn1)) : {_ == R : M.Ps}
      %Equal.sym(M.Ps, R, fmr(ns, r, c, us, gs, eu, eg, k, tn, fds, fd, i, md, u, g, data, ch, U, G, mo, mt, nx), FMC(ns, r, c, us, gs, eu, eg, k, tn, fds, fd, i, True{}, List.length(&2, U32, data), md, t, x, u, g, data, ch, U, G, mo, mt, nx, hf, hn)) : {fmr(X, r, c, us, gs, eu, eg, k, tn, Y, fd, i, md, u, g, d0, ch, U, G, mo, mt, nx) == _ : M.Ps}
      %Equal.sym(List<&2, Fs.Node>, M.nset(X, i, Fs.NReg{ms, d0}), M.nset(ns, i, Fs.NReg{ms, d0}), R3.NSS(ns, i, N1, Fs.NReg{ms, d0})) : {M.Ps{Fs.World{_, r, c, us, gs, eu, eg, k, tn}, M.fset(Y, fd, M.FdNone{})} == M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, data}), r, c, us, gs, eu, eg, k, tn}, M.fset(fds, fd, M.FdNone{})} : M.Ps}
      %Equal.sym(List<&2, M.Fd>, M.fset(Y, fd, M.FdNone{}), M.fset(fds, fd, M.FdNone{}), R3.FSS(fds, fd, F1, M.FdNone{})) : {M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, d0}), r, c, us, gs, eu, eg, k, tn}, _} == M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, data}), r, c, us, gs, eu, eg, k, tn}, M.fset(fds, fd, M.FdNone{})} : M.Ps}
      %Equal.sym(List<&2, U32>, d0, data, R3.AN(data)) : {M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, _}), r, c, us, gs, eu, eg, k, tn}, M.fset(fds, fd, M.FdNone{})} == M.Ps{Fs.World{M.nset(ns, i, Fs.NReg{ms, data}), r, c, us, gs, eu, eg, k, tn}, M.fset(fds, fd, M.FdNone{})} : M.Ps}
      {==}

# the machine's chunks, then fmc == fs_apply's one write, then fmc
def CHUNKS_FM(cs: List<&2, List<&2, U32>>, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +data: List<&2, U32>,
    +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, data} : Fs.Node})
    -> {fmc(R3.wr_all(cs, M.Ps{w, fds}, fd), fd, ch, U, G, mo, mt, nx) == fmc(M.pr_ps(M.write(M.Ps{w, fds}, fd, List.concat(&2, U32, cs))), fd, ch, U, G, mo, mt, nx) : M.Ps}:
  match cs:
    case Nil{}:
      Equal.sym(M.Ps, fmc(M.pr_ps(M.write(M.Ps{w, fds}, fd, [])), fd, ch, U, G, mo, mt, nx), fmc(M.Ps{w, fds}, fd, ch, U, G, mo, mt, nx), FMETA_ABS(w, fds, fd, i, md, t, x, u, g, data, ch, U, G, mo, mt, nx, hf, hn))
    case Con{+a, +r}:
      +K = List.concat(&2, U32, r)
      %Equal.sym(M.Ps, R3.wr_all(r, M.pr_ps(M.write(M.Ps{w, fds}, fd, a)), fd), M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, a, K))), R3.WRITE_CHUNKS(r, w, fds, fd, i, md, t, x, u, g, data, a, hf, hn)) : {fmc(_, fd, ch, U, G, mo, mt, nx) == fmc(M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, a, K))), fd, ch, U, G, mo, mt, nx) : M.Ps}
      {==}
