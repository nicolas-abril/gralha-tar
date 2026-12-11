# tar_safe_any on the real machine, the reader layer (session 2b), part 3:
# a member's start (x_pick, as x_begin plans it): an empty name's no-op
# request, an unsafe name's message (both skip the member), the verbose
# line, or the member made (sx5's XOWN); its names are safe (sx3) when the
# name is neither empty nor has a ".." component. XPICK is sxr1.XPT.
import Base
import ../fst.bend as T
import ../core.bend as Tar
import ../hdr.bend as Hd
import ../fsm.bend as M
import ./fst4.bend as G
import ./sx2.bend as X
import ./sx3.bend as N
import ./sx4.bend as R
import ./sx5.bend as X5

def MOK(+name: String, +m: Hd.Mh, +off: U32, +stk: List<&2, Tar.Pd>, +hn: {Tar.lnil(Tar.comps(name)) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(name)) == False{} : Bool})
    -> {X.mok(Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, stk)) == True{} : Bool}:
  +cs = Tar.comps(name)
  +ok = N.NAME(name, hn, hd)
  +all = N.SAFE_ALL(cs, N.COMPS(name), hd)
  +c = Tar.common(Tar.pd_names(stk, []), Tar.ini(cs))
  G.AND(M.all_safe(Tar.ldrop(c, Tar.ini(cs))), Bool.and(M.safe_c(Tar.lst(cs)), M.cs_ok(cs)),
    N.ALL_DROP(c, Tar.ini(cs), N.ALL_INI(cs, all)),
    G.AND(M.safe_c(Tar.lst(cs)), M.cs_ok(cs), N.LST(cs, ok), ok))

def XPK(empty: Bool, unsafe: Bool, v: Bool, +name: String, +m: Hd.Mh, +off: U32, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool},
    +he: {Tar.lnil(Tar.comps(name)) == empty : Bool}, +hu: {Tar.has_dd(Tar.comps(name)) == unsafe : Bool})
    -> X.fxk(Tar.x_pick(empty, unsafe, v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x)), x), k, H):
  match empty:
    case True{}:
      +u => R.SBP(x, H, True{}, X.cxok(k), hr, {==}, hk)
    case False{}:
      match unsafe:
        case True{}:
          +u => R.SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), R.XR_BAD(x, H, hr), {==}, hk)
        case False{}:
          match v:
            case True{}:
              +u => R.SBP(x, H, X.mok(Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x))), X.cxok(k), hr,
                MOK(name, m, off, Tar.xs_stk(x), he, hu), hk)
            case False{}:
              X5.XOWN(Tar.xs_root(x), Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x)), x, k, H, hr, hk,
                MOK(name, m, off, Tar.xs_stk(x), he, hu))

def XPICK(+name: String, +m: Hd.Mh, +off: U32, +v: Bool, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {R.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_pick(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x)), x), k, H):
  XPK(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, name, m, off, x, k, H, hr, hk, {==}, {==})
