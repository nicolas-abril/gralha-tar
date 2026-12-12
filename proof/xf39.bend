# bridge-xfile, layer 39: the regular member's fs layer as the archive
# FILE's walk needs it (types only): bridge-real 28's RL106.FSRD / RL109.FSPD /
# FKD (v = False) made v-generic and given the write-descriptor fact, in
# xf33's shape (RL120's FSRW pattern):
#   FSRDW(h48's fields, d, a, src, f, o, x, off, n, g, kv, ps, .., X, v, Fk, G, iF):
#     FSRD's chain with v in XQE / CxWalk, N <= vn(v, Fk), and the last field
#     paired with fdw_ok(fds2, iF) (fds2: the descriptors before the data;
#     with xf38 FXR this gives xf30 DATAF's FX at Ps{w2, fds2}).
#   FSPDW(.., x, ps, X, v, Fk, G, iF)  (hf: vn(v, Fk) <= lw(f, o))
#   FKDW(.., X, U, v, Fk, G, iF)        (x, ps, rx, hx, fb, hw: fdw_ok(ps_fds ps, iF), hu: iF < nlen)
# xf35's provider type for the regular member: FKDW at Fk = RL100.Fk48(U, path), G = fcq(U, ini comps path).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl34.bend as RL34
import ./rl51.bend as RL51
import ./rl53.bend as RL53
import ./rl58.bend as RL58
import ./rl75.bend as RL75
import ./ce1.bend as CE1
import ./xf8.bend as XF8
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# RL106.FSRD at v, with fdw_ok on the descriptors before the data
def FSRDW(+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +X: M.Xs, +v: Bool, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  Sigma<&1, &1, Nat, N => Sigma<&1, &1, Tar.Xs, x2 => Sigma<&1, &1, Fs.World, w2 => Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, U32, fd =>
  Sigma<&1, &1, Nat, i => Sigma<&1, &1, U32, md => Sigma<&1, &1, U64.U64, t0 => Sigma<&1, &1, U32, x0 => Sigma<&1, &1, U32, u0 => Sigma<&1, &1, U32, g0 =>
  Sigma<&1, &1, U32, U2 => Sigma<&1, &1, U32, G2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(Nat.add(1n, N), Tar.m_turn(RL51.XQE(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, a, src, f, o, x, v, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
    == Tar.m_turn(Tar.x_out(Tar.FxData{x2, fd, RL34.mh(path, 48, (mode .&. 4095 : U32), U2, G2, size, mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0), uname, gname, link, Hd.pick(Hd.is_dev(48), maj, 0), Hd.pick(Hd.is_dev(48), min, 0))},
         Tar.CxWalk{a, src, RL28.ksf(N, f, o), RL28.kso(N, f, o), v, off, size, n}), Tar.Mw{Tar.OqM{}, M.Ps{w2, fds2}, inp, out, th, tr2, ms2, log2}) : Tar.Mt}, e =>
  Sigma<&1, &1, {M.fget(fds2, U32.to_nat(fd)) == M.FdOpen{i, True{}, 0n} : M.Fd}, hf =>
  Sigma<&1, &1, {M.nget(Fs.nodes(w2), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, []} : Fs.Node}, hn =>
  Sigma<&1, &1, RL4.RX(x2, RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0)), M.x_ent(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), X)), rx =>
  Sigma<&1, &1, {RL53.xq(x2) == True{} : Bool}, hx =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(M.flen(M.ps_fds(RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0)))), RL53.dresX(M.x_ent(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), X))),
      1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d})), RL53.dresX(X)))) == True{} : Bool}, fb =>
  Sigma<&1, &1, {Nat.is_lt(RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2))), 1n+Nat.add(RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x))), G)) == True{} : Bool}, hc =>
  Sigma<&1, &1, {Nat.is_lt(N, 1n+RL75.vn(v, Fk)) == True{} : Bool}, hN =>
  Sigma<&1, &1, {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(N, RL29.lw(RL28.ksf(N, f, o), RL28.kso(N, f, o)))) == True{} : Bool}, lw =>
  {XF8.fdw_ok(fds2, iF) == True{} : Bool}>>>>>>>>>>>>>>>>>>>>>>>>>

# the fs layer at a state (RL109.FSPD at v, with the fact)
def FSPDW(+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +x: Tar.Xs, +ps: M.Ps, +X: M.Xs, +v: Bool, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  @a: Array<U32> -> @src: Tar.Src -> @+f: Nat -> @+o: U64.U64 -> @+off: U32 -> @+n: U32 -> @+g: U32 -> @+kv: List<&2, Tar.Kv> ->
  @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> ->
  @+hf: {Nat.is_lt(RL75.vn(v, Fk), 1n+RL29.lw(f, o)) == True{} : Bool} ->
  FSRDW(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, v, Fk, G, iF)

# FSPDW at every state related to X with no write descriptor on iF, a node in use (RL109.FKD's twin)
def FKDW(+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +X: M.Xs, +U: Nat, +v: Bool, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  @+x: Tar.Xs -> @+ps: M.Ps -> @rx: RL4.RX(x, ps, X) -> @+hx: {RL53.xq(x) == True{} : Bool} ->
  @+fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d})), RL53.dresX(X))), U) == True{} : Bool} ->
  @+hw: {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool} ->
  @+hu: {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool} ->
  FSPDW(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, x, ps, X, v, Fk, G, iF)
