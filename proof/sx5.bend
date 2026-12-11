# tar_safe_any on the real machine, layer 5: x_go, the member's next
# move (close the parents it does not share, open the ones it needs, then
# make it).
#
# The close asks QClose{xs_top(x)}; with an empty stack that is
# 4294967295, and a goal holding U32.to_nat(4294967295) is too large for
# the checker. So the closed descriptor is a variable fd with xs_top(x) ==
# fd (XR_POP, CLOSE): with an empty stack nothing tracked is lost (the
# tracked list is empty), with a parent on top fd is its descriptor and
# the close drops it (S.SUB_HRM). No bound on pops is needed.
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst1.bend as S1
import ./fst4.bend as G
import ./sx1.bend as S
import ./sx2.bend as X
import ./sx4.bend as XM

# the innermost parent popped, its descriptor fd closed
def XR_POP(x: Tar.Xs, +fd: U32, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +e: {Tar.xs_top(x) == fd : U32})
    -> {XM.xr(Tar.xs_pop(x), T.hrm(H, U32.to_nat(fd))) == True{} : Bool}:
  match x:
    case Tar.Xs{+on, stk, +defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match stk:
        case Nil{}:
          G.AND(S.sub(T.hrm(H, U32.to_nat(fd)), []), Bool.and(on, X.dms_ok(defer)), XM.SUB_NIL(T.hrm(H, U32.to_nat(fd))),
            F1.andr(S.sub(H, []), Bool.and(on, X.dms_ok(defer)), hr))
        case Con{p, +t}:
          match p:
            case Tar.Pd{n, +fd0}:
              %e : {XM.xr(Tar.Xs{on, t, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}, T.hrm(H, U32.to_nat(_))) == True{} : Bool}
              G.AND(S.sub(T.hrm(H, U32.to_nat(fd0)), X.hpd(t)), Bool.and(on, X.dms_ok(defer)),
                S.SUB_HRM(H, U32.to_nat(fd0), True{}, False{}, X.hpd(t), F1.andl(S.sub(H, T.Hd{U32.to_nat(fd0), True{}, False{}} <> X.hpd(t)), Bool.and(on, X.dms_ok(defer)), hr)),
                F1.andr(S.sub(H, T.Hd{U32.to_nat(fd0), True{}, False{}} <> X.hpd(t)), Bool.and(on, X.dms_ok(defer)), hr))

# x_go's close: the state after it holds the invariant
def CLOSE(+x: Tar.Xs, +fd: U32, +mc: Tar.Mc, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +e: {Tar.xs_top(x) == fd : U32}) -> X.gx(Tar.QClose{fd}, mc, Tar.XoClose{}, Tar.xs_pop(x), k, H):
  +v => XM.SBP(Tar.xs_pop(x), T.hrm(H, U32.to_nat(fd)), X.mok(mc), X.cxok(k), XR_POP(x, fd, H, hr, e), hm, hk)

# x_go: each move keeps the trace safe and its next state's invariant
def XGO(mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_go(mc, x), k, H):
  match mc:
    case Tar.Mc{+m, todo, +last, +comps, pops, +off, +fin, +raw}:
      match todo, pops:
        case td, 1n+p:
          CLOSE(x, Tar.xs_top(x), Tar.Mc{m, td, last, comps, p, off, fin, raw}, k, H, hr, hk, hm, {==})
        case Con{+c, +t}, 0n:
          +hs = F1.andl(M.all_safe(Con{c, t}), Bool.and(M.safe_c(last), M.cs_ok(comps)), hm)
          +v => XM.NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49))), T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), Tar.SX{Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw}, Tar.XoOpenP{False{}}, x, k}, v,
            G.AND(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49)), S1.ATOK(Tar.m_dir(Tar.xs_top(x)), c, H, XM.DTOP(x, H, XM.XRS(x, H, hr)), F1.andl(M.safe_c(c), M.all_safe(t), hs)), {==}),
            XM.AND4(S.sub(T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hk(True{}, v), X.hx(x))), X.mok(Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw}), X.xok(x), X.cxok(k),
              XM.HO49(v, H, X.hx(x), XM.XRS(x, H, hr)), hm, XM.XRO(x, H, hr), hk))
        case Nil{}, 0n:
          XM.XFINAL(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, comps, 0n, off, fin, raw}, x, k, H, hr, hk, hm)
