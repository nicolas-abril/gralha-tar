# bridge-real, layer 55: a member's entry and fs layer at run level (tar
# x, OqM), from rl51's XQE turn to the fs layer's end, for ANY kind, root
# or not (one generic lemma; the kind's work is rl24's MEM_<K>_U/R).
#   XPK: x_pick(False, False, False, mc, x) is a request (x_q is x_out
#     there), for any plan mc and state x: root (x_ou / x_og lookups, then
#     x_go), non-root (x_udev: a device's skip notice, or x_go); x_go's
#     first move is a close, an open, a mkdir, the fstatat (fin) or
#     x_self's notice / unlink. (XSELF, XFIN, XGO, XOGC/XOG, XOUC/XOU, XUD,
#     XOWN.)
#   XPL: the same at x_pick(e, u, False, ..) once e and u are False (the
#     name is not empty and has no ".."; rl22 CS_LNIL / CS_HASDD give them
#     from M.clean(pe) == Some{cs}).
#   xpl(h, x, off, g, kv): XQE's x_pick move; z0(..., ps) = rl7 FzX{xpl,
#     ps}, the fs layer's driver start (= rl24 MEM's z0 once h and x are
#     constructors: xm(h) is rl7 mh_k(path, x_kind K, mode & 4095, ..),
#     xk(x, g, kv) is rl7 xs_of(on, stk, .., g, kv, ..)).
#   XEQ(h, .., F, r2, ps2, hl, hd, hz: rl28 kzn(fxn(F, z0), f, o) false,
#     he: fxr(F, z0) == FzX{r2, ps2}) : XER = Sigma tr2 ms2 log2.
#     m_steps(1 + fxn(F, z0), m_turn(XQE(h, .., x, False, off, n, g, kv),
#     Mw{OqM, ps, ..})) == m_turn(x_out(r2, CxWalk{a, src, ksf(fxn, f, o),
#     kso(fxn, f, o), False, off, mh_size h, n}), Mw{OqM, ps2, .., tr2, ms2,
#     log2}): one step answers QEntry (the log gains xe_of(xm h)), then
#     rl28 GX_W / GXE_W over the driver.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl7.bend as RL7
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl51.bend as RL51
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# The fs layer's first move is a request
# -------------------------------------

def XSELF(b: Bool, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_self(b, mc, x), k) == Tar.x_out(Tar.x_self(b, mc, x), k) : Tar.Go}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def XFIN(fin: Bool, dir: Bool, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_final(fin, dir, mc, x), k) == Tar.x_out(Tar.x_final(fin, dir, mc, x), k) : Tar.Go}:
  match fin, dir:
    case True{}, d:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      XSELF(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 49) && M.seq(Tar.comps(Tar.mh_link(Tar.mc_m(mc))), Tar.mc_comps(mc)), mc, x, k)

def XGO.t(+m: Hd.Mh, todo: List<&2, String>, +last: String, +cs: List<&2, String>, pops: Nat, +off: U32, +fin: Bool, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_go(Tar.Mc{m, todo, last, cs, pops, off, fin, raw, dev, ino}, x), k) == Tar.x_out(Tar.x_go(Tar.Mc{m, todo, last, cs, pops, off, fin, raw, dev, ino}, x), k) : Tar.Go}:
  match todo, pops:
    case td, 1n+p:
      {==}
    case Con{c, t}, 0n:
      {==}
    case Nil{}, 0n:
      XFIN(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, cs, 0n, off, fin, raw, dev, ino}, x, k)

def XGO(+mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_go(mc, x), k) == Tar.x_out(Tar.x_go(mc, x), k) : Tar.Go}:
  match mc:
    case Tar.Mc{+m, todo, +last, +cs, pops, +off, +fin, +raw, +dev, +ino}:
      XGO.t(m, todo, last, cs, pops, off, fin, raw, dev, ino, x, k)

def XOGC(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_og_c(none, hit, n, c, mc, x), k) == Tar.x_out(Tar.x_og_c(none, hit, n, c, mc, x), k) : Tar.Go}:
  match none, hit:
    case True{}, h:
      XGO(mc, x, k)
    case False{}, True{}:
      XGO(Tar.mc_own(False{}, c, mc), x, k)
    case False{}, False{}:
      {==}

def XOG(+mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_og(mc, x), k) == Tar.x_out(Tar.x_og(mc, x), k) : Tar.Go}:
  XOGC(String.eq(Tar.mh_gname(Tar.mc_m(mc)), ""), String.eq(Tar.mh_gname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cg(x))), Tar.mh_gname(Tar.mc_m(mc)), Tar.xs_cg(x), mc, x, k)

def XOUC(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_ou_c(none, hit, n, c, mc, x), k) == Tar.x_out(Tar.x_ou_c(none, hit, n, c, mc, x), k) : Tar.Go}:
  match none, hit:
    case True{}, h:
      XOG(mc, x, k)
    case False{}, True{}:
      XOG(Tar.mc_own(True{}, c, mc), x, k)
    case False{}, False{}:
      {==}

def XOU(+mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_ou(mc, x), k) == Tar.x_out(Tar.x_ou(mc, x), k) : Tar.Go}:
  XOUC(String.eq(Tar.mh_uname(Tar.mc_m(mc)), ""), String.eq(Tar.mh_uname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cu(x))), Tar.mh_uname(Tar.mc_m(mc)), Tar.xs_cu(x), mc, x, k)

def XUD(dev: Bool, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_udev(dev, mc, x), k) == Tar.x_out(Tar.x_udev(dev, mc, x), k) : Tar.Go}:
  match dev:
    case True{}:
      {==}
    case False{}:
      XGO(mc, x, k)

def XOWN(root: Bool, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_own(root, mc, x), k) == Tar.x_out(Tar.x_own(root, mc, x), k) : Tar.Go}:
  match root:
    case True{}:
      XOU(mc, x, k)
    case False{}:
      XUD(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52), mc, x, k)

def XPK(+mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_pick(False{}, False{}, False{}, mc, x), k) == Tar.x_out(Tar.x_pick(False{}, False{}, False{}, mc, x), k) : Tar.Go}:
  XOWN(Tar.xs_root(x), mc, x, k)

def XPL(+e: Bool, +u: Bool, +he: {e == False{} : Bool}, +hu: {u == False{} : Bool}, +mc: Tar.Mc, +x: Tar.Xs, -k: Tar.Cx)
    -> {Tar.x_q(Tar.x_pick(e, u, False{}, mc, x), k) == Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k) : Tar.Go}:
  +a1 = Equal.cong(Bool, Tar.Go, z => Tar.x_q(Tar.x_pick(z, u, False{}, mc, x), k), e, False{}, he)
  +a2 = Equal.cong(Bool, Tar.Go, z => Tar.x_q(Tar.x_pick(False{}, z, False{}, mc, x), k), u, False{}, hu)
  +b1 = Equal.cong(Bool, Tar.Go, z => Tar.x_out(Tar.x_pick(z, u, False{}, mc, x), k), e, False{}, he)
  +b2 = Equal.cong(Bool, Tar.Go, z => Tar.x_out(Tar.x_pick(False{}, z, False{}, mc, x), k), u, False{}, hu)
  +bb = Equal.trans(Tar.Go, Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k), Tar.x_out(Tar.x_pick(False{}, u, False{}, mc, x), k), Tar.x_out(Tar.x_pick(False{}, False{}, False{}, mc, x), k), b1, b2)
  Equal.trans(Tar.Go, Tar.x_q(Tar.x_pick(e, u, False{}, mc, x), k), Tar.x_q(Tar.x_pick(False{}, u, False{}, mc, x), k), Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k), a1,
    Equal.trans(Tar.Go, Tar.x_q(Tar.x_pick(False{}, u, False{}, mc, x), k), Tar.x_q(Tar.x_pick(False{}, False{}, False{}, mc, x), k), Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k), a2,
      Equal.trans(Tar.Go, Tar.x_q(Tar.x_pick(False{}, False{}, False{}, mc, x), k), Tar.x_out(Tar.x_pick(False{}, False{}, False{}, mc, x), k), Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k), XPK(mc, x, k),
        Equal.sym(Tar.Go, Tar.x_out(Tar.x_pick(e, u, False{}, mc, x), k), Tar.x_out(Tar.x_pick(False{}, False{}, False{}, mc, x), k), bb))))

# The entry and the fs layer
# --------------------------

# XQE's x_pick move
def xpl(+h: Hd.Mh, +x: Tar.Xs, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>) -> Tar.Fx:
  +P = UT.mh_path(h)
  +cs = Tar.comps(P)
  Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), False{}, Tar.mc_plan(RL51.xm(h), cs, Tar.ini(cs), Tar.lst(cs), off, False{}, P, Tar.xs_stk(x), U64.zero(), U64.zero()), RL51.xk(x, g, kv))

# the fs layer's driver start
def z0(+h: Hd.Mh, +x: Tar.Xs, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps) -> RL7.Fz:
  RL7.FzX{xpl(h, x, off, g, kv), ps}

def XER(+h: Hd.Mh, -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +F: Nat, -r2: Tar.Fx, +ps2: M.Ps) -> Type:
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
    {Tar.m_steps(Nat.add(1n, RL28.fxn(F, z0(h, x, off, g, kv, ps))), Tar.m_turn(RL51.XQE(h, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
      == Tar.m_turn(Tar.x_out(r2, Tar.CxWalk{a, src, RL28.ksf(RL28.fxn(F, z0(h, x, off, g, kv, ps)), f, o), RL28.kso(RL28.fxn(F, z0(h, x, off, g, kv, ps)), f, o), False{}, off, UT.mh_size(h), n}), Tar.Mw{Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2}) : Tar.Mt}>>>

# the driver's run after the entry's step
def XEQ.g(+h: Hd.Mh, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +F: Nat, -r2: Tar.Fx, +ps2: M.Ps,
    +e12: {Tar.m_steps(1n, Tar.m_turn(RL51.XQE(h, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})) == RL28.vw(z0(h, x, off, g, kv, ps), Tar.CxWalk{a, src, f, o, False{}, off, UT.mh_size(h), n}, inp, out, th, tr, ms, Con{Tar.xe_of(RL51.xm(h)), log}) : Tar.Mt},
    gg: RL28.GXER_W(F, z0(h, x, off, g, kv, ps), r2, ps2, a, src, f, o, False{}, off, UT.mh_size(h), n, inp, out, th, tr, ms, Con{Tar.xe_of(RL51.xm(h)), log}))
    -> XER(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, F, r2, ps2):
  match gg:
    case (+tr2, g1):
      match g1:
        case (+ms2, g2):
          match g2:
            case (+log2, +e3):
              -Z = z0(h, x, off, g, kv, ps)
              +N = RL28.fxn(F, z0(h, x, off, g, kv, ps))
              -KW = {Tar.CxWalk{a, src, f, o, False{}, off, UT.mh_size(h), n} : Tar.Cx}
              -L1 = {Con{Tar.xe_of(RL51.xm(h)), log} : List<&2, Fs.Xe>}
              -S0 = Tar.m_turn(RL51.XQE(h, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
              -R = Tar.m_turn(Tar.x_out(r2, Tar.CxWalk{a, src, RL28.ksf(N, f, o), RL28.kso(N, f, o), False{}, off, UT.mh_size(h), n}), Tar.Mw{Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2})
              +e4 = Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(N, y), Tar.m_steps(1n, S0), RL28.vw(Z, KW, inp, out, th, tr, ms, L1), e12)
              (tr2, (ms2, (log2, Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(1n, N), S0), Tar.m_steps(N, Tar.m_steps(1n, S0)), R, RL29.MS_ADD(1n, N, Tar.m_turn(RL51.XQE(h, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})),
                Equal.trans(Tar.Mt, Tar.m_steps(N, Tar.m_steps(1n, S0)), Tar.m_steps(N, RL28.vw(Z, KW, inp, out, th, tr, ms, L1)), R, e4, e3)))))

def XEQ(+h: Hd.Mh, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +F: Nat, -r2: Tar.Fx, +ps2: M.Ps,
    +hl: {Tar.lnil(Tar.comps(UT.mh_path(h))) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(UT.mh_path(h))) == False{} : Bool},
    +hz: {RL28.kzn(RL28.fxn(F, z0(h, x, off, g, kv, ps)), f, o) == False{} : Bool},
    +he: {RL7.fxr(F, z0(h, x, off, g, kv, ps)) == RL7.FzX{r2, ps2} : RL7.Fz})
    -> XER(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, F, r2, ps2):
  +P = UT.mh_path(h)
  +cs = Tar.comps(P)
  +MC = Tar.mc_plan(RL51.xm(h), cs, Tar.ini(cs), Tar.lst(cs), off, False{}, P, Tar.xs_stk(x), U64.zero(), U64.zero())
  +X = RL51.xk(x, g, kv)
  -Z = z0(h, x, off, g, kv, ps)
  +N = RL28.fxn(F, z0(h, x, off, g, kv, ps))
  -KW = {Tar.CxWalk{a, src, f, o, False{}, off, UT.mh_size(h), n} : Tar.Cx}
  +L1 = {Con{Tar.xe_of(RL51.xm(h)), log} : List<&2, Fs.Xe>}
  -S0 = Tar.m_turn(RL51.XQE(h, a, src, f, o, x, False{}, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
  -MW1 = {Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, L1} : Tar.Mw}
  +eq = XPL(Tar.lnil(cs), Tar.has_dd(cs), hl, hd, MC, X, KW)
  +e1 : {Tar.m_steps(1n, S0) == Tar.m_turn(Tar.x_q(xpl(h, x, off, g, kv), KW), MW1) : Tar.Mt} = {==}
  +e2 = Equal.cong(Tar.Go, Tar.Mt, y => Tar.m_turn(y, MW1), Tar.x_q(xpl(h, x, off, g, kv), KW), Tar.x_out(xpl(h, x, off, g, kv), KW), eq)
  +e12 = Equal.trans(Tar.Mt, Tar.m_steps(1n, S0), Tar.m_turn(Tar.x_q(xpl(h, x, off, g, kv), KW), MW1), RL28.vw(Z, KW, inp, out, th, tr, ms, L1), e1, e2)
  XEQ.g(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, F, r2, ps2, e12,
    RL28.GXE_W(F, Z, r2, ps2, a, src, f, o, False{}, off, UT.mh_size(h), n, inp, out, th, tr, ms, L1, he, RL28.GX_W(F, z0(h, x, off, g, kv, ps), a, src, f, o, False{}, off, UT.mh_size(h), n, inp, out, th, tr, ms, L1, hz)))
