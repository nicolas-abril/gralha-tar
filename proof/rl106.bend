# bridge-real, layer 106 (bridge-real 28): a REGULAR member's fs layer ends
# at x_out(FxData{x2, fd, mh}) (rl24 MEM_REG_U / MEM_REG_R's RR) -- the shape
# rl58 DATA starts from, with DATA's premises.
#   FSRD(h48's fields, d, a, src, f, o, x, off, n, g, kv, ps, .., X, Fk, G):
#     N + 1 steps from m_turn(XQE(h48, ..), Mw{OqM, ps, ..}) reach
#     m_turn(x_out(FxData{x2, fd, mh(path, 48, mode & 4095, U2, G2, size,
#     mtime, NX, uname, gname, link, PMAJ, PMIN)}, CxWalk{a, src, ksf(N, f,
#     o), kso(N, f, o), False, off, size, n}), Mw{OqM, Ps{w2, fds2}, ..}),
#     with fd open at 0 on the empty regular node i of w2 (DATA's hf / hn),
#     RX(x2, RL58.PSF(w2, fds2, fd, d, x2, U2, G2, ..), x_ent(rd(Mm{h48, d}),
#     X)) (the state after DATA wrote d and closed fd), xq(x2), the
#     descriptor step at PSF, fc grown by at most G, N <= Fk, lw(f, o) <= N +
#     lw(ksf, kso).  (U2, G2: the header's ids, or as root the owner lookups.)
#   PSE: a Ps is Ps{ps_w, ps_fds}.   RN / FDO: DATA's hn / hf for rl24 RR.
#   RXD: rl25 REG_W / REG_FDS + rl23 RX_POST + fsm6 ENT_REG give RX at PSF.
#   FLR: flen(ps_fds(PSF)) == 1 + flen(fds2) (the data descriptor, closed).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl3.bend as R3
import ./rl4.bend as RL4
import ./rl6.bend as RL6
import ./rl7.bend as RL7
import ./rl10.bend as RL10
import ./rl13.bend as RL13
import ./rl17.bend as RL17
import ./rl18.bend as RL18
import ./rl21.bend as RL21
import ./rl23.bend as RL23
import ./rl25.bend as RL25
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl34.bend as RL34
import ./rl51.bend as RL51
import ./rl53.bend as RL53
import ./rl58.bend as RL58
import ./sx9.bend as SX9
import ./ce1.bend as CE1
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

def FSRD(+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +X: M.Xs, +Fk: Nat, +G: Nat) -> Type:
  Sigma<&1, &1, Nat, N => Sigma<&1, &1, Tar.Xs, x2 => Sigma<&1, &1, Fs.World, w2 => Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, U32, fd =>
  Sigma<&1, &1, Nat, i => Sigma<&1, &1, U32, md => Sigma<&1, &1, U64.U64, t0 => Sigma<&1, &1, U32, x0 => Sigma<&1, &1, U32, u0 => Sigma<&1, &1, U32, g0 =>
  Sigma<&1, &1, U32, U2 => Sigma<&1, &1, U32, G2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(Nat.add(1n, N), Tar.m_turn(RL51.XQE(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
    == Tar.m_turn(Tar.x_out(Tar.FxData{x2, fd, RL34.mh(path, 48, (mode .&. 4095 : U32), U2, G2, size, mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0), uname, gname, link, Hd.pick(Hd.is_dev(48), maj, 0), Hd.pick(Hd.is_dev(48), min, 0))},
         Tar.CxWalk{a, src, RL28.ksf(N, f, o), RL28.kso(N, f, o), False{}, off, size, n}), Tar.Mw{Tar.OqM{}, M.Ps{w2, fds2}, inp, out, th, tr2, ms2, log2}) : Tar.Mt}, e =>
  Sigma<&1, &1, {M.fget(fds2, U32.to_nat(fd)) == M.FdOpen{i, True{}, 0n} : M.Fd}, hf =>
  Sigma<&1, &1, {M.nget(Fs.nodes(w2), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, []} : Fs.Node}, hn =>
  Sigma<&1, &1, RL4.RX(x2, RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0)), M.x_ent(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), X)), rx =>
  Sigma<&1, &1, {RL53.xq(x2) == True{} : Bool}, hx =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(M.flen(M.ps_fds(RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0)))), RL53.dresX(M.x_ent(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), X))),
      1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d})), RL53.dresX(X)))) == True{} : Bool}, fb =>
  Sigma<&1, &1, {Nat.is_lt(RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2))), 1n+Nat.add(RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x))), G)) == True{} : Bool}, hc =>
  Sigma<&1, &1, {Nat.is_lt(N, 1n+Fk) == True{} : Bool}, hN =>
  {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(N, RL29.lw(RL28.ksf(N, f, o), RL28.kso(N, f, o)))) == True{} : Bool}>>>>>>>>>>>>>>>>>>>>>>>>

# Helpers
# -------

def PSE(p: M.Ps) -> {p == M.Ps{M.ps_w(p), M.ps_fds(p)} : M.Ps}:
  match p:
    case M.Ps{+w, +fds}:
      {==}

# the new node of rl10 reg_ps: empty, regular, at nlen(nodes w)
def RN(+w: Fs.World, +td: Nat, +c: String, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node})
    -> {M.nget(Fs.nodes(M.mknode(w, td, c, Fs.NReg{M.new_meta(w, 384), []})), M.nlen(Fs.nodes(w))) == Fs.NReg{M.new_meta(w, 384), []} : Fs.Node}:
  +N0 : Fs.Node = Fs.NReg{M.new_meta(w, 384), []}
  +hd = F4.HDL(Fs.nodes(w), td, dm, dks, hdn)
  Equal.trans(Fs.Node, M.nget(Fs.nodes(M.mknode(w, td, c, N0)), M.nlen(Fs.nodes(w))), M.nget(Fs.nodes(F4.mk(w, td, c, N0)), M.nlen(Fs.nodes(w))), N0,
    Equal.cong(Fs.World, Fs.Node, z => M.nget(Fs.nodes(z), M.nlen(Fs.nodes(w))), M.mknode(w, td, c, N0), F4.mk(w, td, c, N0), F4.MK(w, td, c, N0, hd)),
    F4.MK_GL(w, td, c, N0, hd))

# the data descriptor: open at 0 on that node
def FDO(+fds2: List<&2, M.Fd>, +L: Nat, +hft: {Tar.fd_fits(M.flen(fds2)) == True{} : Bool})
    -> {M.fget(M.fadd(fds2, M.FdOpen{L, True{}, 0n}), U32.to_nat(U32.from_nat(M.flen(fds2)))) == M.FdOpen{L, True{}, 0n} : M.Fd}:
  +X0 : M.Fd = M.FdOpen{L, True{}, 0n}
  Equal.trans(M.Fd, M.fget(M.fadd(fds2, X0), U32.to_nat(U32.from_nat(M.flen(fds2)))), M.fget(M.fadd(fds2, X0), M.flen(fds2)), X0,
    Equal.cong(Nat, M.Fd, z => M.fget(M.fadd(fds2, X0), z), U32.to_nat(U32.from_nat(M.flen(fds2))), M.flen(fds2), SX9.FIT_TN(M.flen(fds2), hft)),
    F3.FGA_EQ(fds2, X0))

# PSF on rl24's RR state is rl25's fmc(wr_all([d], reg_ps, F), F, ..)
def PSQ(+w: Fs.World, +fds2: List<&2, M.Fd>, +td: Nat, +c: String, +d: List<&2, U32>, +x2: Tar.Xs, +R: Bool, +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32,
    +hft: {Tar.fd_fits(M.flen(fds2)) == True{} : Bool}, +hR: {Tar.xs_root(x2) == R : Bool})
    -> {RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, c)), M.ps_fds(RL10.reg_ps(w, fds2, td, c)), U32.from_nat(M.flen(fds2)), d, x2, UID, GID, mode, mtime, nx)
        == RL6.fmc(R3.wr_all([d], RL10.reg_ps(w, fds2, td, c), M.flen(fds2)), M.flen(fds2), Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx) : M.Ps}:
  +P = RL10.reg_ps(w, fds2, td, c)
  +F = M.flen(fds2)
  +e1 = Equal.cong(Nat, M.Ps, z => RL6.fmc(M.pr_ps(M.write(P, z, d)), z, Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), UID, GID, mode, mtime, nx), U32.to_nat(U32.from_nat(F)), F, SX9.FIT_TN(F, hft))
  +e2 = Equal.cong(Bool, M.Ps, z => RL6.fmc(M.pr_ps(M.write(P, F, d)), F, Tar.u_nz(Ustar.b2u(z)), UID, GID, mode, mtime, nx), Tar.xs_root(x2), R, hR)
  Equal.trans(M.Ps, RL6.fmc(M.pr_ps(M.write(P, U32.to_nat(U32.from_nat(F)), d)), U32.to_nat(U32.from_nat(F)), Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), UID, GID, mode, mtime, nx),
    RL6.fmc(M.pr_ps(M.write(P, F, d)), F, Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), UID, GID, mode, mtime, nx),
    RL6.fmc(M.pr_ps(M.write(P, F, d)), F, Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx), e1, e2)

# a Ps whose parts are known
def PEQ(+Q: M.Ps, P: M.Ps, +W: Fs.World, +RF: List<&2, M.Fd>, +e0: {Q == P : M.Ps}, +eW: {M.ps_w(P) == W : Fs.World}, +eD: {M.ps_fds(P) == RF : List<&2, M.Fd>})
    -> {Q == M.Ps{W, RF} : M.Ps}:
  match P:
    case M.Ps{+pw, +pf}:
      +e1 = Equal.cong(Fs.World, M.Ps, z => M.Ps{z, pf}, pw, W, eW)
      +e2 = Equal.cong(List<&2, M.Fd>, M.Ps, z => M.Ps{W, z}, pf, RF, eD)
      Equal.trans(M.Ps, Q, M.Ps{pw, pf}, M.Ps{W, RF}, e0, Equal.trans(M.Ps, M.Ps{pw, pf}, M.Ps{W, pf}, M.Ps{W, RF}, e1, e2))

# the descriptors after DATA: one more, the data descriptor closed
def FLR(+fds2: List<&2, M.Fd>, +L: Nat, +D: List<&2, U32>) -> {M.flen(RL25.rfds(fds2, L, D)) == 1n+M.flen(fds2) : Nat}:
  +X0 : M.Fd = M.FdOpen{L, True{}, 0n}
  +A = M.fadd(fds2, X0)
  +B = M.fset(A, M.flen(fds2), M.FdOpen{L, True{}, List.length(&2, U32, D)})
  Equal.trans(Nat, M.flen(M.fset(B, M.flen(fds2), M.FdNone{})), M.flen(B), 1n+M.flen(fds2), F3.FLS(B, M.flen(fds2), M.FdNone{}),
    Equal.trans(Nat, M.flen(B), M.flen(A), 1n+M.flen(fds2), F3.FLS(A, M.flen(fds2), M.FdOpen{L, True{}, List.length(&2, U32, D)}), F3.FLA(fds2, X0)))

# RX after the data: the state rl58 DATA ends in is fs_apply's ENT_REG
def RXD(+S: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>, +R: Bool,
    +w: Fs.World, +fds2: List<&2, M.Fd>, +fdsM: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +pe: String, +cs: List<&2, String>, +d: List<&2, U32>,
    +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +hp: {M.clean(pe) == Some{cs} : Maybe<&2, List<&2, String>>}, +htd: {F16.tres(M.sinit(cs), Fs.nodes(w), Fs.cwd(w)) == Some{td} : Maybe<&2, Nat>},
    +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hu: {M.pick_u32(R, UID, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, GID, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mtime, nx, u0, g0}), 0) : U32},
    +h3: {RL4.stk_d(S, M.fadd(fds2, M.FdOpen{M.nlen(Fs.nodes(w)), True{}, 0n}), Fs.nodes(w), Fs.cwd(w)) == Some{td} : Maybe<&2, Nat>},
    +h4: {RL4.sdec(S, M.flen(fds2)) == True{} : Bool},
    +hd: {RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool}, +hcu: {RL4.ic_ok(cu, Fs.users(w)) == True{} : Bool}, +hcg: {RL4.ic_ok(cg, Fs.groups(w)) == True{} : Bool},
    +hft: {Tar.fd_fits(M.flen(fds2)) == True{} : Bool})
    -> RL4.RX(RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk),
         RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, Tar.lst(cs))), M.ps_fds(RL10.reg_ps(w, fds2, td, Tar.lst(cs))), U32.from_nat(M.flen(fds2)), d, RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), UID, GID, mode, mtime, nx),
         M.x_ent(Fs.Xe{Fs.Ent{pe, Fs.EReg{Fs.Meta{mode, mtime, nx, u0, g0}, d}}, un, gn}, M.Xs{M.Ps{w, fdsM}, dfs})):
  +x2 = RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)
  +c = Tar.lst(cs)
  +sc = M.slast(cs)
  +m : Fs.Meta = Fs.Meta{mode, mtime, nx, u0, g0}
  +F = M.flen(fds2)
  +L = M.nlen(Fs.nodes(w))
  +NR : Fs.Node = Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), d}
  +RF = RL25.rfds(fds2, L, d)
  +P1 = RL6.fmc(R3.wr_all([d], RL10.reg_ps(w, fds2, td, c), F), F, Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx)
  +XE = M.x_ent(Fs.Xe{Fs.Ent{pe, Fs.EReg{m, d}}, un, gn}, M.Xs{M.Ps{w, fdsM}, dfs})
  +eW0 = RL25.REG_W([d], w, fds2, td, c, dm, dks, hdn, R, UID, GID, mode, mtime, nx, u0, g0, un, gn, hr, hu, hg)
  +eW1 = Equal.cong(List<&2, U32>, Fs.World, z => F4.mk(w, td, c, Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), z}), List.concat(&2, U32, [d]), d, F4.APP_NIL(d))
  +eW2 = Equal.cong(String, Fs.World, z => F4.mk(w, td, z, NR), c, sc, RL17.LST_EQ(cs))
  +eW = Equal.trans(Fs.World, M.ps_w(P1), F4.mk(w, td, c, Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), List.concat(&2, U32, [d])}), F4.mk(w, td, sc, NR), eW0,
    Equal.trans(Fs.World, F4.mk(w, td, c, Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), List.concat(&2, U32, [d])}), F4.mk(w, td, c, NR), F4.mk(w, td, sc, NR), eW1, eW2))
  +eD0 = RL25.REG_FDS([d], w, fds2, td, c, dm, dks, hdn, Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx)
  +eD1 = Equal.cong(List<&2, U32>, List<&2, M.Fd>, z => RL25.rfds(fds2, L, z), List.concat(&2, U32, [d]), d, F4.APP_NIL(d))
  +eD = Equal.trans(List<&2, M.Fd>, M.ps_fds(P1), RL25.rfds(fds2, L, List.concat(&2, U32, [d])), RF, eD0, eD1)
  +eP0 = PSQ(w, fds2, td, c, d, x2, R, UID, GID, mode, mtime, nx, hft, {==})
  +eP = PEQ(RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, c)), M.ps_fds(RL10.reg_ps(w, fds2, td, c)), U32.from_nat(F), d, x2, UID, GID, mode, mtime, nx), P1, F4.mk(w, td, sc, NR), RF, eP0, eW, eD)
  +hcb = F16.TRES_CPB(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), td, htd)
  hcp = F11.CPB_CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), td, hcb)
  hx = F6.ENT_REG(pe, m, d, un, gn, w, fdsM, dfs, cs, td, dm, dks, hp, hcp, hdn, hk, hcn)
  +hgr = F11.GROWS_MK(w, td, sc, NR)
  +hgrow = RL21.DFR_GROW(defer, dfs, Fs.nodes(w), Fs.nodes(F4.mk(w, td, sc, NR)), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w), hgr, hd)
  +X1 : M.Fd = M.FdOpen{L, True{}, List.length(&2, U32, d)}
  +A0 = M.fadd(fds2, M.FdOpen{L, True{}, 0n})
  +A1 = M.fset(A0, F, X1)
  +hs1 = RL18.STK_FR_SET(S, A1, F, M.FdNone{}, Fs.nodes(w), Fs.cwd(w), F, h4, F3.NLT_REFL(F))
  +hs2 = RL18.STK_FR_SET(S, A0, F, X1, Fs.nodes(w), Fs.cwd(w), F, h4, F3.NLT_REFL(F))
  +hs = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(S, RF, Fs.nodes(w), Fs.cwd(w)), RL4.stk_d(S, A1, Fs.nodes(w), Fs.cwd(w)), Some{td}, hs1,
    Equal.trans(Maybe<&2, Nat>, RL4.stk_d(S, A1, Fs.nodes(w), Fs.cwd(w)), RL4.stk_d(S, A0, Fs.nodes(w), Fs.cwd(w)), Some{td}, hs2, h3))
  +hq = RL18.SDEC_MONO(S, F, M.flen(RF), h4, F3.NLT_RW(M.flen(RF), 1n+F, F, FLR(fds2, L, d), F3.NLT_S(F, F, F3.NLT_REFL(F))))
  rx0 = RL23.RX_POST(S, defer, bad, slash, at, kv, cu, cg, uw, gw, gk, R, w, F4.mk(w, td, sc, NR), RF, XE, dfs, td, hx, hgr,
    RL21.CWD_MK(w, td, sc, NR), RL21.ROOT_MK(w, td, sc, NR), RL21.USERS_MK(w, td, sc, NR), RL21.GROUPS_MK(w, td, sc, NR),
    hr, hs, hq, hgrow, hcu, hcg)
  %Equal.sym(M.Ps, RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, c)), M.ps_fds(RL10.reg_ps(w, fds2, td, c)), U32.from_nat(F), d, x2, UID, GID, mode, mtime, nx), M.Ps{F4.mk(w, td, sc, NR), RF}, eP) : RL4.RX(x2, _, XE)
  rx0

# the descriptor count after DATA (rl58 PSF on rl24's RR state)
def FLP(+w: Fs.World, +fds2: List<&2, M.Fd>, +td: Nat, +c: String, +d: List<&2, U32>, +x2: Tar.Xs, +R: Bool, +UID: U32, +GID: U32, +mode: U32, +mtime: U64.U64, +nx: U32,
    +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node},
    +hft: {Tar.fd_fits(M.flen(fds2)) == True{} : Bool}, +hR: {Tar.xs_root(x2) == R : Bool})
    -> {M.flen(M.ps_fds(RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, c)), M.ps_fds(RL10.reg_ps(w, fds2, td, c)), U32.from_nat(M.flen(fds2)), d, x2, UID, GID, mode, mtime, nx))) == 1n+M.flen(fds2) : Nat}:
  +F = M.flen(fds2)
  +L = M.nlen(Fs.nodes(w))
  +PS = RL58.PSF(M.ps_w(RL10.reg_ps(w, fds2, td, c)), M.ps_fds(RL10.reg_ps(w, fds2, td, c)), U32.from_nat(F), d, x2, UID, GID, mode, mtime, nx)
  +P1 = RL6.fmc(R3.wr_all([d], RL10.reg_ps(w, fds2, td, c), F), F, Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx)
  +e0 = Equal.cong(M.Ps, Nat, z => M.flen(M.ps_fds(z)), PS, P1, PSQ(w, fds2, td, c, d, x2, R, UID, GID, mode, mtime, nx, hft, hR))
  +e1 = Equal.cong(List<&2, M.Fd>, Nat, z => M.flen(z), M.ps_fds(P1), RL25.rfds(fds2, L, List.concat(&2, U32, [d])), RL25.REG_FDS([d], w, fds2, td, c, dm, dks, hdn, Tar.u_nz(Ustar.b2u(R)), UID, GID, mode, mtime, nx))
  Equal.trans(Nat, M.flen(M.ps_fds(PS)), M.flen(M.ps_fds(P1)), 1n+F, e0,
    Equal.trans(Nat, M.flen(M.ps_fds(P1)), M.flen(RL25.rfds(fds2, L, List.concat(&2, U32, [d]))), 1n+F, e1, FLR(fds2, L, List.concat(&2, U32, [d]))))
