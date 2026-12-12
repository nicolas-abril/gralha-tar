# tar_safe on the real machine, layer 17: the fs layer's ends and start on
# sx11's invariant (sx6 ported): the end (x_end), the deferred
# directories' pass (x_fin_next, x_fin), a stop inside a member's data
# (x_stop: its descriptor closed, then x_fin), a member's start (x_pick),
# and the deferred pass's steps (x_out / x_park / x_spend on CxFin). Every
# move is handed on with its Go (X11.GQ). A death (x_end's failures, the
# step limit, data at the end) needs the replay's log inside (ai: hai,
# from J before the move; TXA takes it from an SX state's invariant).
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./fst6.bend as X6
import ./sx2.bend as X
import ./sx3.bend as N
import ./sx6.bend as Q6
import ./sx8.bend as S8
import ./sx11.bend as X11
import ./sx18.bend as B
import ./sx13.bend as X13
import ./sx14.bend as JJ
import ./sx15.bend as F
import ./sx16.bend as A
import ../../bend2-libs/u64/u64.bend as U64

# The log inside, taken from J (J kept)
# -------------------------------------

def AIJ(+stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.J(stk, xr)>

def JAI2(+stk: List<&2, Tar.Pd>, +xr: T.Xr, h: X11.J(stk, xr)) -> AIJ(stk, xr):
  match xr:
    case T.Xr{+ps, +gs, +ms}:
      match h:
        case (+hx, r):
          (F1.andl(T.all_inside(ms), T.gw(S8.sg(stk), ps), hx), (hx, r))

def AIT(xo: Tar.Xo, +mc: Tar.Mc, +v: Tar.Av, +stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  Sigma<&1, &1, Tar.Xo, y => Sigma<&1, &1, {xo == y : Tar.Xo}, _ => Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.tx(y, mc, v, stk, xr)>>>

def JBA.go(+b: Bool, +stk: List<&2, Tar.Pd>, +xr: T.Xr, +e: {b == True{} : Bool}, p: AIJ(stk, xr)) -> Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.JB(b, stk, xr)>:
  match p:
    case (+a, j):
      (a, (e, j))

def JBA(+b: Bool, +stk: List<&2, Tar.Pd>, +xr: T.Xr, h: X11.JB(b, stk, xr)) -> Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.JB(b, stk, xr)>:
  match h:
    case (+e, j):
      JBA.go(b, stk, xr, e, JAI2(stk, xr, j))

def JO0A(b: Bool, +n: String, +fd: U32, +stk: List<&2, Tar.Pd>, +xr: T.Xr, h: X11.jo0(b, n, fd, stk, xr)) -> Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.jo0(b, n, fd, stk, xr)>:
  match b:
    case True{}:
      JAI2(Tar.Pd{n, fd} <> stk, xr, h)
    case False{}:
      JAI2(stk, xr, h)

def JOA(v: Tar.Av, +n: String, +stk: List<&2, Tar.Pd>, +xr: T.Xr, h: X11.jo(v, n, stk, xr)) -> Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.jo(v, n, stk, xr)>:
  match v:
    case Tar.VKv{+k, +fd}:
      JO0A(U32.is_eq(k, 0), n, fd, stk, xr, h)
    case Tar.VNum{e}:
      JAI2(stk, xr, h)
    case Tar.VWho{u}:
      JAI2(stk, xr, h)
    case Tar.VWr{e}:
      JAI2(stk, xr, h)
    case Tar.VNo{}:
      JAI2(stk, xr, h)

def AIT.p(xo: Tar.Xo, +mc: Tar.Mc, +v: Tar.Av, +stk: List<&2, Tar.Pd>, +xr: T.Xr, p: Sigma<&1, &1, {T.all_inside(X6.xms(xr)) == True{} : Bool}, _ => X11.tx(xo, mc, v, stk, xr)>) -> AIT(xo, mc, v, stk, xr):
  (xo, ({==}, p))

# an fs-layer state's invariant: the log inside, and its Xo handed back
def TXA(xo: Tar.Xo, +mc: Tar.Mc, +v: Tar.Av, +stk: List<&2, Tar.Pd>, +xr: T.Xr, t: X11.tx(xo, mc, v, stk, xr)) -> AIT(xo, mc, v, stk, xr):
  match xo:
    case Tar.XoSay{}:
      AIT.p(Tar.XoSay{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoClose{}:
      AIT.p(Tar.XoClose{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoOpenP{+again}:
      AIT.p(Tar.XoOpenP{again}, mc, v, stk, xr, JOA(v, Tar.mc_head(mc), stk, xr, t))
    case Tar.XoMkdirP{}:
      AIT.p(Tar.XoMkdirP{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoFinal{}:
      AIT.p(Tar.XoFinal{}, mc, v, stk, xr, JBA(X11.jr(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v, stk), stk, xr, t))
    case Tar.XoDirSt{+made}:
      AIT.p(Tar.XoDirSt{made}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoDir2{}:
      AIT.p(Tar.XoDir2{}, mc, v, stk, xr, JBA(X11.jr(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v, stk), stk, xr, t))
    case Tar.XoFinSt{}:
      AIT.p(Tar.XoFinSt{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoUnlink{+rmdir}:
      AIT.p(Tar.XoUnlink{rmdir}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoMeta{}:
      AIT.p(Tar.XoMeta{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoErr{+line}:
      AIT.p(Tar.XoErr{line}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoSkip{}:
      AIT.p(Tar.XoSkip{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoLinkT{+todo, +tfds, +tlast}:
      AIT.p(Tar.XoLinkT{todo, tfds, tlast}, mc, v, stk, xr, JBA(Bool.and(X11.ntf(stk, tfds), X11.jf(v, stk)), stk, xr, t))
    case Tar.XoLink{+tfds}:
      AIT.p(Tar.XoLink{tfds}, mc, v, stk, xr, JBA(X11.ntf(stk, tfds), stk, xr, t))
    case Tar.XoTClose{+tfds, +ok, +err}:
      AIT.p(Tar.XoTClose{tfds, ok, err}, mc, v, stk, xr, JBA(X11.ntf(stk, tfds), stk, xr, t))
    case Tar.XoUid{}:
      AIT.p(Tar.XoUid{}, mc, v, stk, xr, JAI2(stk, xr, t))
    case Tar.XoGid{}:
      AIT.p(Tar.XoGid{}, mc, v, stk, xr, JAI2(stk, xr, t))

# Gos
# ---

def GQ2G(-g0: Tar.Go, +xr: T.Xr, c: X11.GQ(g0, xr)) -> X11.gok(g0, xr):
  match c:
    case (g, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Go, g0, g, e) : X11.gok(_, xr)
          h

def DIEQ(+line: String, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool}) -> X11.GQ(Tar.die(line), xr):
  (Tar.die(line), ({==}, (Unit{}, +v => a => hai)))

# an fs move as a member's start sees it
def FXW(r: Tar.Fx, k: Tar.Cx, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool}, h: X11.fxk(r, k, xr)) -> X11.fxw(r, k, xr):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      h
    case Tar.FxSkip{x}:
      hai
    case Tar.FxData{x, fd, m}:
      hai

# The end
# -------

def XEND(ok: Bool, bad: Bool, +line: String, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool}) -> X11.GQ(Tar.x_end(ok, bad, line), xr):
  match ok, bad:
    case True{}, False{}:
      (Tar.finish(), ({==}, (Unit{}, +v => a => hai)))
    case True{}, True{}:
      (Tar.x_end(True{}, True{}, line), ({==}, (Unit{}, +v => a => hai)))
    case False{}, b:
      DIEQ(line, xr, hai)

def XFIN_NEXTQ.go(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hd: {X.dms_ok(rest) == True{} : Bool},
    p: AIJ(Tar.xs_stk(x), xr)) -> X11.GQ(Tar.x_fin_next(rest, x, line, f, o), xr):
  match rest:
    case Nil{}:
      match p:
        case (+hai, j):
          XEND(String.eq(line, ""), Tar.xs_is_bad(x), line, xr, hai)
    case Con{d, +t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          match p:
            case (+hai, j):
              +hcs = F1.andl(M.cs_ok(cs), X.dms_ok(t), hd)
              +ht = F1.andr(M.cs_ok(cs), X.dms_ok(t), hd)
              +mc = Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino)
              X13.XQ(Tar.x_go(mc, x), Tar.CxFin{t, 0, line, f, o}, xr,
                FXW(Tar.x_go(mc, x), Tar.CxFin{t, 0, line, f, o}, xr, hai,
                  F.XGO(mc, x, Tar.CxFin{t, 0, line, f, o}, xr, ho, ht, Q6.MPLAN(m, cs, 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino, hcs), j)))

def XFIN_NEXTQ(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hd: {X.dms_ok(rest) == True{} : Bool},
    h: X11.J(Tar.xs_stk(x), xr)) -> X11.GQ(Tar.x_fin_next(rest, x, line, f, o), xr):
  XFIN_NEXTQ.go(rest, x, line, f, o, xr, ho, hd, JAI2(Tar.xs_stk(x), xr, h))

# the same from sx18's Bool
def XFIN_NEXTB(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +hd: {X.dms_ok(rest) == True{} : Bool},
    +h: {B.xrb(x, xr) == True{} : Bool}) -> X11.GQ(Tar.x_fin_next(rest, x, line, f, o), xr):
  XFIN_NEXTQ(rest, x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), hd, X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))

# tar x stopped (or at the archive's end): the deferred directories
def XFINQ(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.GQ(Tar.x_fin(x, line, f, o), xr):
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      XFIN_NEXTQ(defer, Tar.Xs{on, stk, [], root, bad, slash, at, kv, cu, cg, uw, gw, gk}, line, f, o, xr,
        G.AND(on, True{}, F1.andl(on, X.dms_ok(defer), ho), {==}), F1.andr(on, X.dms_ok(defer), ho), h)

# a stop: a member's data descriptor (no stack word) closed first
def XSTOPQ(w: Tar.Want, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +h: {B.rdb(w, x, xr) == True{} : Bool}) -> X11.GQ(Tar.x_stop(w, x, line, f, o), xr):
  match w:
    case Tar.WData{+fd, m, left, t, pad}:
      +stk = Tar.xs_stk(x)
      +g = T.gnot(S8.sg(stk), U32.to_nat(fd))
      +hx = F1.andr(g, B.xrb(x, xr), h)
      +ho = F1.andl(X.xok(x), B.jb(stk, xr), hx)
      +r = {T.QClose{U32.to_nat(fd)} : T.Rq}
      (Tar.Go{Tar.QClose{fd}, Tar.SXStop{x, line, f, o}}, ({==}, (Unit{}, +v => a => G.AND(X.xok(x), B.jb(stk, T.xstep(xr, r)), ho,
        X11.J2JB(stk, T.xstep(xr, r), JJ.JCLOSEN(stk, xr, U32.to_nat(fd), F1.andl(g, B.xrb(x, xr), h), X11.JB2J(stk, xr, F1.andr(X.xok(x), B.jb(stk, xr), hx))))))))
    case Tar.WHead{t}:
      XFINQ(x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))
    case Tar.WSkip{left, t, pad}:
      XFINQ(x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))
    case Tar.WEnd{}:
      XFINQ(x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))
    case Tar.WMeta{m, t}:
      XFINQ(x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))

# A member's start
# ----------------

def PICK(empty: Bool, unsafe: Bool, v: Bool, +name: String, +m: Hd.Mh, +off: U32, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr,
    +he: {Tar.lnil(Tar.comps(name)) == empty : Bool}, +hu: {Tar.has_dd(Tar.comps(name)) == unsafe : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool},
    h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_pick(empty, unsafe, v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x), k, xr):
  match empty, unsafe, v:
    case True{}, u, w:
      (Unit{}, +v2 => a => (F.B3(True{}, X.xok(x), X.cxok(k), {==}, ho, hk), JJ.JWHO(Tar.xs_stk(x), xr, h)))
    case False{}, True{}, w:
      +cs = Tar.comps(name)
      F.SKIPB("tar: skipping unsafe name " ++ Tar.mc_raw(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero())),
        Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x, k, xr, ho, hk, h)
    case False{}, False{}, True{}:
      +cs = Tar.comps(name)
      +hm = Q6.MPLAN(m, cs, off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero(), N.NAME(name, he, hu))
      (Unit{}, +v2 => a => (F.B3(X.mok(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero())), X.xok(x), X.cxok(k), hm, ho, hk), h))
    case False{}, False{}, False{}:
      +cs = Tar.comps(name)
      A.XOWN(Tar.xs_root(x), Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x, k, xr, ho, hk,
        Q6.MPLAN(m, cs, off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero(), N.NAME(name, he, hu)), h)

# the member's start in x_begin
def XPICK(+name: String, +m: Hd.Mh, +off: U32, v: Bool, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_pick(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x), k, xr):
  PICK(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, name, m, off, x, k, xr, {==}, {==}, ho, hk, h)

# Steps of the deferred pass
# --------------------------

# x_out in the deferred pass: a request (its SX state), the next deferred
# directory, or (data at the end) death
def XOUTFQ(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool},
    h: X11.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, xr)) -> X11.GQ(Tar.x_out(r, Tar.CxFin{rest, code, line, f, o}), xr):
  match r:
    case Tar.FxQ{q, xo, +mc, +x}:
      X13.GXQ(q, mc, xo, x, Tar.CxFin{rest, code, line, f, o}, xr, h)
    case Tar.FxSkip{+x}:
      match h:
        case (+hd, p):
          XFIN_NEXTB(rest, x, line, f, o, xr, hd, p)
    case Tar.FxData{x, fd, m}:
      (Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxFin{rest, code, line, f, o}), ({==}, (Unit{}, +v => a => hai)))

def XPARKFQ(z: Bool, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool},
    h: X11.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, xr)) -> X11.GQ(Tar.x_park(z, r, Tar.CxFin{rest, code, line, f, o}), xr):
  match z:
    case True{}:
      DIEQ("tar: step limit", xr, hai)
    case False{}:
      XOUTFQ(r, rest, code, line, f, o, f0, o0, xr, hai, h)

def XSPFQ(+f: Nat, +o: U64.U64, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +xr: T.Xr, -f0: Nat, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool}, h: X11.fxk(r, Tar.CxFin{rest, code, line, f0, o}, xr))
    -> X11.GQ(Tar.x_spend_f(f, o, r, rest, code, line), xr):
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      XPARKFQ(U64.is_zero(o), r, rest, code, line, Tar.xinner(o2), o2, f0, o, xr, hai, h)
    case 1n+p:
      XOUTFQ(r, rest, code, line, p, o, f0, o, xr, hai, h)

def XSPENDFPQ(-r0: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool}, c: A.FXP(r0, Tar.CxFin{rest, code, line, f, o}, xr))
    -> X11.GQ(Tar.x_spend(r0, Tar.CxFin{rest, code, line, f, o}), xr):
  match c:
    case (r, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Fx, r0, r, e) : X11.GQ(Tar.x_spend(_, Tar.CxFin{rest, code, line, f, o}), xr)
          XSPFQ(f, o, r, rest, code, line, xr, f, hai, h)

# an SX state of the deferred pass answered
def STEP_SXFQ(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +xr: T.Xr, +hai: {T.all_inside(X6.xms(xr)) == True{} : Bool},
    +hn: {X11.nb(xo, mc) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.dms_ok(rest) == True{} : Bool}, t: X11.tx(xo, mc, X.view(ans), Tar.xs_stk(x), xr))
    -> X11.GQ(Tar.step(Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}, ans), xr):
  XSPENDFPQ(Tar.x_ans(mc, xo, x, ans), rest, code, line, f, o, xr, hai, A.XANSP(mc, xo, x, ans, Tar.CxFin{rest, code, line, f, o}, xr, hn, ho, hk, t))

# the stop's close answered: the deferred pass (any other answer: death)
def STEP_STOPQ(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +xr: T.Xr, +h: {B.rdb(Tar.WEnd{}, x, xr) == True{} : Bool})
    -> X11.GQ(Tar.step(Tar.SXStop{x, line, f, o}, ans), xr):
  match ans:
    case Tar.AGo{}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AGo{}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AArgs{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AArgs{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AEnv{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AEnv{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.ANum{a1}:
      XFINQ(x, line, f, o, xr, F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))
    case Tar.ASize{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ASize{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AData{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AData{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AArr{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AArr{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AKv{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AKv{a1, a2}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AStat{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AStat{a1, a2, a3}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.ANames{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ANames{a1, a2}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AStr{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AStr{a1, a2}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.ARead{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ARead{a1, a2, a3}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AWr{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWr{a1, a2}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AWho{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWho{a1, a2, a3}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
    case Tar.AWords{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWords{a1}), ({==}, (Unit{}, +v => a => B.XRB_AI(x, xr, h))))
