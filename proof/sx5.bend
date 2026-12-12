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
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst1.bend as S1
import ./fst4.bend as G
import ./sx1.bend as S
import ./sx2.bend as X
import ./sx4.bend as XM
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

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
    case Tar.Mc{+m, todo, +last, +comps, pops, +off, +fin, +raw, +dev, +ino}:
      match todo, pops:
        case td, 1n+p:
          CLOSE(x, Tar.xs_top(x), Tar.Mc{m, td, last, comps, p, off, fin, raw, dev, ino}, k, H, hr, hk, hm, {==})
        case Con{+c, +t}, 0n:
          +hs = F1.andl(M.all_safe(Con{c, t}), Bool.and(M.safe_c(last), M.cs_ok(comps)), hm)
          +v => XM.NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49))), T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw, dev, ino}, Tar.XoOpenP{False{}}, x, X.cxok(k), v,
            G.AND(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49)), S1.ATOK(Tar.m_dir(Tar.xs_top(x)), c, H, XM.DTOP(x, H, XM.XRS(x, H, hr)), F1.andl(M.safe_c(c), M.all_safe(t), hs)), {==}),
            XM.AND4(S.sub(T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hk(True{}, v), X.hx(x))), Bool.and(X.mok(Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw, dev, ino}), M.safe_c(c)), X.xok(x), X.cxok(k),
              XM.HO49(v, H, X.hx(x), XM.XRS(x, H, hr)), G.AND(X.mok(Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw, dev, ino}), M.safe_c(c), hm, F1.andl(M.safe_c(c), M.all_safe(t), hs)), XM.XRO(x, H, hr), hk))
        case Nil{}, 0n:
          XM.XFINAL(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, comps, 0n, off, fin, raw, dev, ino}, x, k, H, hr, hk, hm, {==})

# Answer moves
# ------------

def MOK_NEXT(mc: Tar.Mc, +hm: {X.mok(mc) == True{} : Bool}) -> {X.mok(Tar.mc_next(mc)) == True{} : Bool}:
  match mc:
    case Tar.Mc{m, todo, +last, +comps, pops, off, fin, raw, dev, ino}:
      match todo:
        case Nil{}:
          hm
        case Con{+h, +t}:
          +rest = Bool.and(M.safe_c(last), M.cs_ok(comps))
          G.AND(M.all_safe(t), rest, F1.andr(M.safe_c(h), M.all_safe(t), F1.andl(M.all_safe(Con{h, t}), rest, hm)), F1.andr(M.all_safe(Con{h, t}), rest, hm))

def MOK_OWN(+u: Bool, +c: Tar.Ic, mc: Tar.Mc, +hm: {X.mok(mc) == True{} : Bool}) -> {X.mok(Tar.mc_own(u, c, mc)) == True{} : Bool}:
  match mc:
    case Tar.Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      hm

# a directory made: its deferred entry has safe components
def MCS(mc: Tar.Mc, +dv: U64.U64, +in: U64.U64, +hm: {X.mok(mc) == True{} : Bool}) -> {X.dms_ok([Tar.Dm{Tar.mc_comps(mc), Tar.mc_m(mc), dv, in}]) == True{} : Bool}:
  match mc:
    case Tar.Mc{m, todo, +last, +comps, pops, off, fin, raw, dev, ino}:
      G.AND(M.cs_ok(comps), True{}, F1.andr(M.safe_c(last), M.cs_ok(comps), F1.andr(M.all_safe(todo), Bool.and(M.safe_c(last), M.cs_ok(comps)), hm)), {==})

def XRA(+x: Tar.Xs, +H: List<&2, T.Hd>, +A: List<&2, T.Hd>, +hs: {S.sub(H, List.append(&2, T.Hd, A, X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}) -> {XM.xr(x, H) == True{} : Bool}:
  G.AND(S.sub(H, X.hx(x)), X.xok(x), S.SUB_APP(A, X.hx(x), H, hs), ho)

# an unexpected answer: a message, the member skipped
def DFLT(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.FxQ{Tar.QSay{"tar: internal: an unexpected answer"}, Tar.XoSkip{}, mc, Tar.xs_bad(x)}, k, H):
  +v => XM.SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XM.XR_BAD(x, H, hr), {==}, hk)

# a parent's open asked (again: after its mkdir)
def OPEN(+again: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hh: {M.safe_c(Tar.mc_head(mc)) == True{} : Bool}) -> X.gx(Tar.QOpenAt{Tar.xs_top(x), Tar.mc_head(mc), 49, 0}, mc, Tar.XoOpenP{again}, x, k, H):
  +c = Tar.mc_head(mc)
  +v => XM.NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49))), T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), mc, Tar.XoOpenP{again}, x, X.cxok(k), v,
    G.AND(T.at_ok(Tar.m_dir(Tar.xs_top(x)), c, H), T.fl_nf(Tar.m_fl(49)), S1.ATOK(Tar.m_dir(Tar.xs_top(x)), c, H, XM.DTOP(x, H, XM.XRS(x, H, hr)), hh), {==}),
    XM.AND4(S.sub(T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hk(True{}, v), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(c)), X.xok(x), X.cxok(k),
      XM.HO49(v, H, X.hx(x), XM.XRS(x, H, hr)), G.AND(X.mok(mc), M.safe_c(c), hm, hh), XM.XRO(x, H, hr), hk))

def OPENP(ok: Bool, noent: Bool, again: Bool, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hs: {S.sub(H, List.append(&2, T.Hd, X.hk0(ok, v, True{}), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hh: {M.safe_c(Tar.mc_head(mc)) == True{} : Bool}) -> X.fxk(Tar.x_open_p(ok, noent, again, v, mc, x), k, H):
  match ok, noent, again:
    case True{}, n, a:
      XGO(Tar.mc_next(mc), Tar.xs_push(x, Tar.mc_head(mc), v), k, H, XM.XR_PUSH(x, Tar.mc_head(mc), v, H, G.AND(S.sub(H, T.Hd{U32.to_nat(v), True{}, False{}} <> X.hx(x)), X.xok(x), hs, ho)), hk, MOK_NEXT(mc, hm))
    case False{}, True{}, False{}:
      +v2 => XM.NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_head(mc), H), H, mc, Tar.XoMkdirP{}, x, X.cxok(k), v2,
        S1.ATOK(Tar.m_dir(Tar.xs_top(x)), Tar.mc_head(mc), H, XM.DTOP(x, H, hs), hh),
        XM.SBP(x, H, Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), X.cxok(k), G.AND(S.sub(H, X.hx(x)), X.xok(x), hs, ho), G.AND(X.mok(mc), M.safe_c(Tar.mc_head(mc)), hm, hh), hk))
    case False{}, True{}, True{}:
      XM.XFAIL(mc, x, "Cannot open " ++ Tar.mc_head(mc), v, k, H, G.AND(S.sub(H, X.hx(x)), X.xok(x), hs, ho), hk)
    case False{}, False{}, True{}:
      XM.XFAIL(mc, x, "Cannot open " ++ Tar.mc_head(mc), v, k, H, G.AND(S.sub(H, X.hx(x)), X.xok(x), hs, ho), hk)
    case False{}, False{}, False{}:
      XM.XFAIL(mc, x, "Cannot open " ++ Tar.mc_head(mc), v, k, H, G.AND(S.sub(H, X.hx(x)), X.xok(x), hs, ho), hk)

def MKDIRP(ok: Bool, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hh: {M.safe_c(Tar.mc_head(mc)) == True{} : Bool}) -> X.fxk(Tar.x_mkdir_p(ok, v, mc, x), k, H):
  match ok:
    case True{}:
      OPEN(True{}, mc, x, k, H, hr, hk, hm, hh)
    case False{}:
      XM.XFAIL(mc, x, "Cannot mkdir " ++ Tar.mc_head(mc), v, k, H, hr, hk)

# a regular file's create answered: its descriptor, written to
def REG(z: Bool, +v: U32, +m: Hd.Mh, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hz: {z == True{} : Bool},
    +hs: {S.sub(H, List.append(&2, T.Hd, X.hk0(z, v, False{}), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}) -> X.fxd(x, v, m, k, H):
  match z:
    case True{}:
      match k:
        case Tar.CxWalk{y, src, f, o, vb, off, size, n}:
          G.AND(S.sub(H, T.Hd{U32.to_nat(v), False{}, True{}} <> X.hx(x)), X.xok(x), hs, ho)
        case Tar.CxFin{rest, code, line, f, o}:
          Unit{}
    case False{}:
      Arr.C1.Bool.clash.ft(X.fxd(x, v, m, k, H), hz)

def MADE(d: Bool, s: Bool, r: Bool, +kk: U32, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hok: {U32.is_eq(kk, 0) == True{} : Bool},
    +hs: {S.sub(H, List.append(&2, T.Hd, X.hreg(r, Tar.VKv{kk, v}), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_made(d, s, r, v, mc, x), k, H):
  match d, s, r:
    case True{}, s1, r1:
      +v2 => XM.SBP(x, H, X.mok(mc), X.cxok(k), XRA(x, H, X.hreg(r1, Tar.VKv{kk, v}), hs, ho), hm, hk)
    case False{}, True{}, r1:
      XM.XLMETA(mc, x, 0, k, H, XRA(x, H, X.hreg(r1, Tar.VKv{kk, v}), hs, ho), hk, hm)
    case False{}, False{}, True{}:
      REG(U32.is_eq(kk, 0), v, Tar.mc_m(mc), x, k, H, hok, hs, ho)
    case False{}, False{}, False{}:
      XM.XLMETA(mc, x, 1, k, H, XRA(x, H, [], hs, ho), hk, hm)

def FINAL_ANS(ok: Bool, +kk: U32, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hok: {U32.is_eq(kk, 0) == ok : Bool},
    +hs: {S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{kk, v}), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_final_ans(ok, v, mc, x), k, H):
  match ok:
    case True{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      MADE(U32.is_eq(kd, 53), U32.is_eq(kd, 50), U32.is_eq(kd, 48), kk, v, mc, x, k, H, hok, hs, ho, hk, hm)
    case False{}:
      XM.XFAIL(mc, x, "Cannot create", v, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{kk, v}), hs, ho), hk)

# a directory's mkdir failed: EEXIST stats the name (x_final_ex)
def FINAL_EX(ok: Bool, ex: Bool, +kk: U32, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hok: {U32.is_eq(kk, 0) == ok : Bool},
    +hs: {S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{kk, v}), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_final_ex(ok, ex, v, mc, x), k, H):
  match ok, ex:
    case True{}, e:
      FINAL_ANS(True{}, kk, v, mc, x, k, H, hok, hs, ho, hk, hm)
    case False{}, True{}:
      +v2 => XM.SBP(x, H, X.mok(mc), X.cxok(k), XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{kk, v}), hs, ho), hm, hk)
    case False{}, False{}:
      FINAL_ANS(False{}, kk, v, mc, x, k, H, hok, hs, ho, hk, hm)

# the name's stat after a directory's mkdir (x_dir_st): a directory is
# deferred with its dev/ino; else skipped, or its old file unlinked
def DIR_ST(made: Bool, dir: Bool, +st: Tar.Stt, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_dir_st(made, dir, st, mc, x), k, H):
  match made, dir:
    case m, True{}:
      XM.FXSKIP(Tar.xs_defer(x, Tar.Dm{Tar.mc_comps(mc), Tar.mc_m(mc), Tar.stt_dev(st), Tar.stt_ino(st)}), k, H,
        XM.XR_DEFER(x, Tar.Dm{Tar.mc_comps(mc), Tar.mc_m(mc), Tar.stt_dev(st), Tar.stt_ino(st)}, H, hr, MCS(mc, Tar.stt_dev(st), Tar.stt_ino(st), hm)), hk)
    case True{}, False{}:
      XM.FXSKIP(x, k, H, hr, hk)
    case False{}, False{}:
      +v => XM.NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoUnlink{False{}}, x, X.cxok(k), v, XM.ATX(x, mc, H, hr, hm), XM.SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk))

# the end pass's stat: the same directory gets its metadata (x_fin_st)
def FIN_ST(same: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_fin_st(same, mc, x), k, H):
  match same:
    case True{}:
      XM.XLMETA(mc, x, 1, k, H, hr, hk, hm)
    case False{}:
      XM.FXSKIP(x, k, H, hr, hk)

def UNLINKED(gone: Bool, rmdir: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_unlinked(gone, rmdir, mc, x), k, H):
  match gone, rmdir:
    case True{}, True{}:
      XM.XCREATE(mc, x, k, H, hr, hk, hm)
    case True{}, False{}:
      XM.XCREATE(mc, x, k, H, hr, hk, hm)
    case False{}, False{}:
      +v => XM.NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoUnlink{True{}}, x, X.cxok(k), v, XM.ATX(x, mc, H, hr, hm), XM.SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk))
    case False{}, True{}:
      XM.XCREATE(mc, x, k, H, hr, hk, hm)

def META_ANS(ok: Bool, +e: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_meta_ans(ok, e, mc, x), k, H):
  match ok:
    case True{}:
      XM.FXSKIP(x, k, H, hr, hk)
    case False{}:
      XM.XFAIL(mc, x, "Cannot change metadata", e, k, H, hr, hk)

def LINKT(ok: Bool, +v: U32, +todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hT: {S.sub(H, List.append(&2, T.Hd, X.hk0(ok, v, True{}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +ht: {M.all_safe(todo) == True{} : Bool}, +hl: {M.safe_c(tlast) == True{} : Bool}) -> X.fxk(Tar.x_linkt(ok, v, todo, tfds, tlast, mc, x), k, H):
  match ok:
    case True{}:
      XM.XLINK_GO(todo, v <> tfds, tlast, mc, x, k, H, hT, ho, hk, hm, ht, hl)
    case False{}:
      XM.XTCLOSE(tfds, False{}, v, mc, x, k, H, hT, ho, hk, hm)

# Owners
# ------

def XOG_C(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_og_c(none, hit, n, c, mc, x), k, H):
  match none, hit:
    case True{}, True{}:
      XGO(mc, x, k, H, hr, hk, hm)
    case True{}, False{}:
      XGO(mc, x, k, H, hr, hk, hm)
    case False{}, True{}:
      XGO(Tar.mc_own(False{}, c, mc), x, k, H, hr, hk, MOK_OWN(False{}, c, mc, hm))
    case False{}, False{}:
      +v => XM.SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk)

def XOG(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}) -> X.fxk(Tar.x_og(mc, x), k, H):
  +n = Tar.mh_gname(Tar.mc_m(mc))
  +c = Tar.xs_cg(x)
  XOG_C(String.eq(n, ""), String.eq(n, Tar.ic_name(c)), n, c, mc, x, k, H, hr, hk, hm)

def XOU_C(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_ou_c(none, hit, n, c, mc, x), k, H):
  match none, hit:
    case True{}, True{}:
      XOG(mc, x, k, H, hr, hk, hm)
    case True{}, False{}:
      XOG(mc, x, k, H, hr, hk, hm)
    case False{}, True{}:
      XOG(Tar.mc_own(True{}, c, mc), x, k, H, hr, hk, MOK_OWN(True{}, c, mc, hm))
    case False{}, False{}:
      +v => XM.SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk)

def XOU(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}) -> X.fxk(Tar.x_ou(mc, x), k, H):
  +n = Tar.mh_uname(Tar.mc_m(mc))
  +c = Tar.xs_cu(x)
  XOU_C(String.eq(n, ""), String.eq(n, Tar.ic_name(c)), n, c, mc, x, k, H, hr, hk, hm)

def XUID(+kk: U32, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_uid_ans(kk, v, mc, x), k, H):
  +c = Tar.ic_new(Tar.mh_uname(Tar.mc_m(mc)), U32.is_eq(kk, 1), v)
  XOG(Tar.mc_own(True{}, c, mc), Tar.xs_set_cu(x, c), k, H, XM.XR_CU(x, c, H, hr), hk, MOK_OWN(True{}, c, mc, hm))

def XGID(+kk: U32, +v: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_gid_ans(kk, v, mc, x), k, H):
  +c = Tar.ic_new(Tar.mh_gname(Tar.mc_m(mc)), U32.is_eq(kk, 1), v)
  XGO(Tar.mc_own(False{}, c, mc), Tar.xs_set_cg(x, c), k, H, XM.XR_CG(x, c, H, hr), hk, MOK_OWN(False{}, c, mc, hm))

def XUDEV(dev: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_udev(dev, mc, x), k, H):
  match dev:
    case True{}:
      +v => XM.SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XM.XR_BAD(x, H, hr), {==}, hk)
    case False{}:
      XGO(mc, x, k, H, hr, hk, hm)

def XOWN(root: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_own(root, mc, x), k, H):
  match root:
    case True{}:
      XOU(mc, x, k, H, hr, hk, hm)
    case False{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      XUDEV(U32.is_eq(kd, 51) || U32.is_eq(kd, 52), mc, x, k, H, hr, hk, hm)

# x_ans: an fs-layer state's answer, its invariant given (hs: its sbx
# with the answer as the trace reads it, ho, hk), gives a fine move
def XANS(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_ans(mc, xo, x, ans), k, H):
  match xo:
    case Tar.XoSay{}:
      XOWN(Tar.xs_root(x), mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
    case Tar.XoClose{}:
      XGO(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
    case Tar.XoSkip{}:
      XM.FXSKIP(x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
    case Tar.XoTClose{+tfds, +ok, +err}:
      XM.XTCLOSE(tfds, ok, err, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs))
    case Tar.XoOpenP{+again}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          OPENP(Tar.is_ok(a1), U32.is_eq(a1, 1), again, a2, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho, hk, F1.andl(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)), F1.andr(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
    case Tar.XoMkdirP{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          MKDIRP(Tar.is_ok(a1) || U32.is_eq(a1, 2), a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk, F1.andl(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)), F1.andr(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)
    case Tar.XoFinal{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          FINAL_EX(Tar.is_ok(a1), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(a1, 2), a1, a2, mc, x, k, H, {==}, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoDir2{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          FINAL_ANS(Tar.is_ok(a1), a1, a2, mc, x, k, H, {==}, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoDirSt{+made}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStat{+a1, +a2, a3}:
          +st = Tar.stt_of(a3)
          DIR_ST(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoFinSt{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStat{+a1, +a2, a3}:
          +st = Tar.stt_of(a3)
          FIN_ST(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoUnlink{+rmdir}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          UNLINKED(Tar.is_ok(a1) || U32.is_eq(a1, 1), rmdir, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoMeta{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          META_ANS(Tar.is_ok(a1), a1, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoErr{+line}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AKv{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AStr{+a1, +a2}:
          (+v => XM.SBP(x, H, True{}, X.cxok(k), XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), {==}, hk))
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)
    case Tar.XoLinkT{+todo, +tfds, +tlast}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AKv{+a1, +a2}:
          LINKT(Tar.is_ok(a1), a2, todo, tfds, tlast, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs), ho, hk, F1.andl(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), F1.andl(M.all_safe(todo), M.safe_c(tlast), F1.andr(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs))), F1.andr(M.all_safe(todo), M.safe_c(tlast), F1.andr(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs))))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)
    case Tar.XoLink{+tfds}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          XM.XTCLOSE(tfds, Tar.is_ok(a1), a2, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoUid{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          XUID(a1, a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
    case Tar.XoGid{}:
      match ans:
        case Tar.AGo{}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArgs{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AEnv{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANum{+a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ASize{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AData{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AArr{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AKv{+a1, +a2}:
          XGID(a1, a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))
        case Tar.AStat{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ANames{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AStr{a1, a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.ARead{a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWr{a1, +a2}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWho{+a1, a2, a3}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)
        case Tar.AWords{a1}:
          DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)

def FXP(-r0: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  Sigma<&1, &1, Tar.Fx, r => Sigma<&1, &1, {r0 == r : Tar.Fx}, _ => X.fxk(r, k, H)>>

def XANSP(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> FXP(Tar.x_ans(mc, xo, x, ans), k, H):
  match xo:
    case Tar.XoSay{}:
      (Tar.x_ans(mc, Tar.XoSay{}, x, ans), ({==}, XOWN(Tar.xs_root(x), mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
    case Tar.XoClose{}:
      (Tar.x_ans(mc, Tar.XoClose{}, x, ans), ({==}, XGO(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
    case Tar.XoSkip{}:
      (Tar.x_ans(mc, Tar.XoSkip{}, x, ans), ({==}, XM.FXSKIP(x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
    case Tar.XoTClose{+tfds, +ok, +err}:
      (Tar.x_ans(mc, Tar.XoTClose{tfds, ok, err}, x, ans), ({==}, XM.XTCLOSE(tfds, ok, err, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs))))
    case Tar.XoOpenP{+again}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AKv{a1, a2}), ({==}, OPENP(Tar.is_ok(a1), U32.is_eq(a1, 1), again, a2, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho, hk, F1.andl(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)), F1.andr(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoOpenP{again}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
    case Tar.XoMkdirP{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AKv{a1, a2}), ({==}, MKDIRP(Tar.is_ok(a1) || U32.is_eq(a1, 2), a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk, F1.andl(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)), F1.andr(X.mok(mc), M.safe_c(Tar.mc_head(mc)), F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs)))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoMkdirP{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc))), hs), ho), hk)))
    case Tar.XoFinal{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AKv{a1, a2}), ({==}, FINAL_EX(Tar.is_ok(a1), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(a1, 2), a1, a2, mc, x, k, H, {==}, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoFinal{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoDir2{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNum{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AKv{a1, a2}), ({==}, FINAL_ANS(Tar.is_ok(a1), a1, a2, mc, x, k, H, {==}, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VKv{a1, a2}), X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWr{a2}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VWho{a1}), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoDir2{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), F1.andl(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), Tar.VNo{}), X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoDirSt{+made}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{a1, a2}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AKv{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStat{+a1, +a2, a3}:
          +st = Tar.stt_of(a3)
          (Tar.x_dir_st(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x), ({==}, DIR_ST(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoFinSt{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{a1, a2}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AKv{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStat{+a1, +a2, a3}:
          +st = Tar.stt_of(a3)
          (Tar.x_fin_st(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x), ({==}, FIN_ST(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoUnlink{+rmdir}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AKv{a1, a2}), ({==}, UNLINKED(Tar.is_ok(a1) || U32.is_eq(a1, 1), rmdir, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoUnlink{rmdir}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoMeta{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.ANum{a1}), ({==}, META_ANS(Tar.is_ok(a1), a1, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{a1, a2}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AKv{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoMeta{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoErr{+line}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AKv{a1, a2}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AKv{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AStr{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AStr{a1, a2}), ({==}, (+v => XM.SBP(x, H, True{}, X.cxok(k), XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), {==}, hk))))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoErr{line}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), True{}, hs), ho), hk)))
    case Tar.XoLinkT{+todo, +tfds, +tlast}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AKv{a1, a2}), ({==}, LINKT(Tar.is_ok(a1), a2, todo, tfds, tlast, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs), ho, hk, F1.andl(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), F1.andl(M.all_safe(todo), M.safe_c(tlast), F1.andr(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs))), F1.andr(M.all_safe(todo), M.safe_c(tlast), F1.andr(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)), F1.andr(S.sub(H, List.append(&2, T.Hd, X.hk(True{}, Tar.VKv{a1, a2}), List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs))))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoLinkT{todo, tfds, tlast}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), S.SUB_APP([], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)), H, F1.andl(S.sub(H, List.append(&2, T.Hd, [], List.append(&2, T.Hd, X.htf(tfds), X.hx(x)))), Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))), hs)), ho), hk)))
    case Tar.XoLink{+tfds}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AKv{a1, a2}), ({==}, XM.XTCLOSE(tfds, Tar.is_ok(a1), a2, mc, x, k, H, F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho, hk, F1.andr(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoLink{tfds}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, X.htf(tfds), F1.andl(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoUid{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AKv{a1, a2}), ({==}, XUID(a1, a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoUid{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
    case Tar.XoGid{}:
      match ans:
        case Tar.AGo{}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AGo{}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArgs{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AArgs{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AEnv{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AEnv{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANum{+a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.ANum{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ASize{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.ASize{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AData{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AData{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AArr{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AArr{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AKv{+a1, +a2}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AKv{a1, a2}), ({==}, XGID(a1, a2, mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk, F1.andr(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs))))
        case Tar.AStat{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AStat{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ANames{a1, a2}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.ANames{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AStr{a1, a2}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AStr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.ARead{a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.ARead{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWr{a1, +a2}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AWr{a1, a2}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWho{+a1, a2, a3}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AWho{a1, a2, a3}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
        case Tar.AWords{a1}:
          (Tar.x_ans(mc, Tar.XoGid{}, x, Tar.AWords{a1}), ({==}, DFLT(mc, x, k, H, XRA(x, H, [], F1.andl(S.sub(H, List.append(&2, T.Hd, [], X.hx(x))), X.mok(mc), hs), ho), hk)))
