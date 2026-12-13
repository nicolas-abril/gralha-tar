# tar_safe_any on the real machine, layer 6: the fs layer's ends and
# start, for the walk (sibling 2b's reader layer calls these): the end
# (x_end), the deferred directories' pass (x_fin_next, x_fin: each
# directory's metadata through x_go, its plan's names safe by MPLAN), a
# stop inside a member's data (x_stop: its descriptor closed, then
# x_fin; XSTOPG for dt_go's cut, which asks the close itself), and a
# member's start (x_pick on mc_plan of its name: XPICK).
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./sx1.bend as S
import ./sx2.bend as X
import ./sx3.bend as N
import ./sx4.bend as XM
import ./sx5.bend as X5
import ../../bend2-libs/u64/u64.bend as U64

# a plan of components cs (all its parents, then its last) has safe names
def MPLAN(+m: Hd.Mh, +cs: List<&2, String>, +off: U32, +fin: Bool, +raw: String, +stk: List<&2, Tar.Pd>, +dev: U64.U64, +ino: U64.U64, +hcs: {M.cs_ok(cs) == True{} : Bool})
    -> {X.mok(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, fin, raw, stk, dev, ino)) == True{} : Bool}:
  +c = Tar.common(Tar.pd_names(stk, []), Tar.ini(cs))
  G.AND(M.all_safe(Tar.ldrop(c, Tar.ini(cs))), Bool.and(M.safe_c(Tar.lst(cs)), M.cs_ok(cs)),
    N.ALL_DROP(c, Tar.ini(cs), N.ALL_INI(cs, F1.andr(Bool.not(List.is_empty(&2, String, cs)), M.all_safe(cs), hcs))),
    G.AND(M.safe_c(Tar.lst(cs)), M.cs_ok(cs), N.LST(cs, hcs), hcs))

# an fs move as a member's start sees it
def FXW(r: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>, h: X.fxk(r, k, H)) -> X.fxw(r, k, H):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      h
    case Tar.FxSkip{x}:
      Unit{}
    case Tar.FxData{x, fd, m}:
      Unit{}

# The end
# -------

def XEND(ok: Bool, bad: Bool, +line: String, +H: List<&2, T.Hd>) -> X.gok(Tar.x_end(ok, bad, line), H):
  match ok, bad:
    case True{}, False{}:
      +v => {==}
    case True{}, True{}:
      +v => {==}
    case False{}, b:
      +v => {==}

def XFIN_NEXT(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hd: {X.dms_ok(rest) == True{} : Bool})
    -> X.gok(Tar.x_fin_next(rest, x, line, f, o), H):
  match rest:
    case Nil{}:
      XEND(String.eq(line, ""), Tar.xs_is_bad(x), line, H)
    case Con{d, +t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          +hcs = F1.andl(M.cs_ok(cs), X.dms_ok(t), hd)
          +ht = F1.andr(M.cs_ok(cs), X.dms_ok(t), hd)
          X.XQ(Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), Tar.CxFin{t, 0, line, f, o}, H,
            FXW(Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), Tar.CxFin{t, 0, line, f, o}, H,
              X5.XGO(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x, Tar.CxFin{t, 0, line, f, o}, H, hr, ht,
                MPLAN(m, cs, 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino, hcs))))

# tar x stopped (or at the archive's end): the deferred directories
def XFIN(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}) -> X.gok(Tar.x_fin(x, line, f, o), H):
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      +P = S.sub(H, X.hpd(stk))
      +Q = Bool.and(on, X.dms_ok(defer))
      +ho = F1.andr(P, Q, hr)
      XFIN_NEXT(defer, Tar.Xs{on, stk, [], root, bad, slash, at, kv, cu, cg, uw, gw, gk}, line, f, o, H,
        G.AND(P, Bool.and(on, True{}), F1.andl(P, Q, hr), G.AND(on, True{}, F1.andl(on, X.dms_ok(defer), ho), {==})),
        F1.andr(on, X.dms_ok(defer), ho))

# a member's data descriptor fd closed, then x_fin (SXStop)
def XSTOPG(+fd: U32, +x: Tar.Xs, +line: String, -f: Nat, -o: U64.U64, +H: List<&2, T.Hd>,
    +hs: {S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> X.hx(x)) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool})
    -> X.gok(Tar.Go{Tar.QClose{fd}, Tar.SXStop{x, line, f, o}}, H):
  +v => G.AND(S.sub(T.hrm(H, U32.to_nat(fd)), X.hx(x)), X.xok(x), S.SUB_HRM(H, U32.to_nat(fd), False{}, True{}, X.hx(x), hs), ho)

def XSTOP(w: Tar.Want, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +h: {X.rd(w, x, H) == True{} : Bool}) -> X.gok(Tar.x_stop(w, x, line, f, o), H):
  match w:
    case Tar.WData{+fd, m, left, t, pad}:
      XSTOPG(fd, x, line, f, o, H, F1.andl(S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> X.hx(x)), X.xok(x), h), F1.andr(S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> X.hx(x)), X.xok(x), h))
    case Tar.WHead{t}:
      XFIN(x, line, f, o, H, h)
    case Tar.WSkip{left, t, pad}:
      XFIN(x, line, f, o, H, h)
    case Tar.WEnd{}:
      XFIN(x, line, f, o, H, h)
    case Tar.WMeta{m, t}:
      XFIN(x, line, f, o, H, h)

# A member's start
# ----------------

def PICK(empty: Bool, unsafe: Bool, v: Bool, +name: String, +m: Hd.Mh, +off: U32, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +he: {Tar.lnil(Tar.comps(name)) == empty : Bool}, +hu: {Tar.has_dd(Tar.comps(name)) == unsafe : Bool}, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_pick(empty, unsafe, v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x), k, H):
  match empty, unsafe, v:
    case True{}, u, w:
      +v2 => XM.SBP(x, H, True{}, X.cxok(k), hr, {==}, hk)
    case False{}, True{}, w:
      +v2 => XM.SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XM.XR_BAD(x, H, hr), {==}, hk)
    case False{}, False{}, True{}:
      +cs = Tar.comps(name)
      +hm = MPLAN(m, cs, off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero(), N.NAME(name, he, hu))
      +v2 => XM.SBP(x, H, X.mok(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero())), X.cxok(k), hr, hm, hk)
    case False{}, False{}, False{}:
      +cs = Tar.comps(name)
      X5.XOWN(Tar.xs_root(x), Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x, k, H, hr, hk,
        MPLAN(m, cs, off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero(), N.NAME(name, he, hu)))

# 2b's interface: the member's start in x_begin
def XPICK(+name: String, +m: Hd.Mh, +off: U32, v: Bool, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_pick(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x), U64.zero(), U64.zero()), x), k, H):
  PICK(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, name, m, off, x, k, H, {==}, {==}, hr, hk)

# Steps of the fs layer's states
# ------------------------------

def SKIPF(+rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +h: {Bool.and(X.rd(Tar.WEnd{}, x, H), X.dms_ok(rest)) == True{} : Bool})
    -> X.gok(Tar.x_fin_next(rest, x, line, f, o), H):
  XFIN_NEXT(rest, x, line, f, o, H, F1.andl(X.rd(Tar.WEnd{}, x, H), X.dms_ok(rest), h), F1.andr(X.rd(Tar.WEnd{}, x, H), X.dms_ok(rest), h))

# x_out in the deferred pass: a request (its SX state), the next deferred
# directory, or (data at the end) death
def XOUTF(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +H: List<&2, T.Hd>, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, H))
    -> X.gok(Tar.x_out(r, Tar.CxFin{rest, code, line, f, o}), H):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      +v => h(v)
    case Tar.FxSkip{+x}:
      SKIPF(rest, x, line, f, o, H, h)
    case Tar.FxData{x, fd, m}:
      +v => {==}

def XOUTFP(-r0: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, c: X5.FXP(r0, Tar.CxFin{rest, code, line, f, o}, H))
    -> X.gok(Tar.x_out(r0, Tar.CxFin{rest, code, line, f, o}), H):
  match c:
    case (r, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Fx, r0, r, e) : X.gok(Tar.x_out(_, Tar.CxFin{rest, code, line, f, o}), H)
          XOUTF(r, rest, code, line, f, o, f, o, H, h)

# an answer spends a unit of walk fuel (x_spend): fxk does not look at the
# continuation's fuel (h's f0, o0)
def XPARKF(z: Bool, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +H: List<&2, T.Hd>, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, H))
    -> X.gok(Tar.x_park(z, r, Tar.CxFin{rest, code, line, f, o}), H):
  match z:
    case True{}:
      +v => {==}
    case False{}:
      XOUTF(r, rest, code, line, f, o, f0, o0, H, h)

def XSPF(f: Nat, +o: U64.U64, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +H: List<&2, T.Hd>, -f0: Nat, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o}, H))
    -> X.gok(Tar.x_spend_f(f, o, r, rest, code, line), H):
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      XPARKF(U64.is_zero(o), r, rest, code, line, Tar.xinner(o2), o2, f0, o, H, h)
    case 1n+p:
      XOUTF(r, rest, code, line, p, o, f0, o, H, h)

def XSPENDFP(-r0: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, c: X5.FXP(r0, Tar.CxFin{rest, code, line, f, o}, H))
    -> X.gok(Tar.x_spend(r0, Tar.CxFin{rest, code, line, f, o}), H):
  match c:
    case (r, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Fx, r0, r, e) : X.gok(Tar.x_spend(_, Tar.CxFin{rest, code, line, f, o}), H)
          XSPF(f, o, r, rest, code, line, H, f, h)

# an SX state of the deferred pass answered
def STEP_SXF(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.dms_ok(rest) == True{} : Bool})
    -> X.gok(Tar.step(Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}, ans), H):
  XSPENDFP(Tar.x_ans(mc, xo, x, ans), rest, code, line, f, o, H, X5.XANSP(mc, xo, x, ans, Tar.CxFin{rest, code, line, f, o}, H, hs, ho, hk))

# the stop's close answered: the deferred pass (any other answer: death)
def STEP_STOP(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +H: List<&2, T.Hd>, +h: {X.sb(Tar.SXStop{x, line, f, o}, X.view(ans), H) == True{} : Bool})
    -> X.gok(Tar.step(Tar.SXStop{x, line, f, o}, ans), H):
  match ans:
    case Tar.AGo{}:
      +v => {==}
    case Tar.AArgs{a1}:
      +v => {==}
    case Tar.AEnv{a1}:
      +v => {==}
    case Tar.ANum{+a1}:
      XFIN(x, line, f, o, H, h)
    case Tar.ASize{a1}:
      +v => {==}
    case Tar.AData{a1}:
      +v => {==}
    case Tar.AArr{a1}:
      +v => {==}
    case Tar.AKv{a1, a2}:
      +v => {==}
    case Tar.AStat{a1, a2, a3}:
      +v => {==}
    case Tar.ANames{a1, a2}:
      +v => {==}
    case Tar.AStr{a1, a2}:
      +v => {==}
    case Tar.ARead{a1, a2, a3}:
      +v => {==}
    case Tar.AWr{a1, a2}:
      +v => {==}
    case Tar.AWho{a1, a2, a3}:
      +v => {==}
    case Tar.AWords{a1}:
      +v => {==}

# The same moves with their Go handed on (X.GQ: the run goes on with it)
# ------------------------------------------------------------------------

def XFINQ(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +hr: {XM.xr(x, H) == True{} : Bool}) -> X.GQ(Tar.x_fin(x, line, f, o), H):
  (Tar.x_fin(x, line, f, o), ({==}, XFIN(x, line, f, o, H, hr)))

def XSTOPQ(w: Tar.Want, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, +h: {X.rd(w, x, H) == True{} : Bool}) -> X.GQ(Tar.x_stop(w, x, line, f, o), H):
  match w:
    case Tar.WData{+fd, m, left, t, pad}:
      (Tar.Go{Tar.QClose{fd}, Tar.SXStop{x, line, f, o}}, ({==}, XSTOPG(fd, x, line, f, o, H, F1.andl(S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> X.hx(x)), X.xok(x), h), F1.andr(S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> X.hx(x)), X.xok(x), h))))
    case Tar.WHead{t}:
      XFINQ(x, line, f, o, H, h)
    case Tar.WSkip{left, t, pad}:
      XFINQ(x, line, f, o, H, h)
    case Tar.WEnd{}:
      XFINQ(x, line, f, o, H, h)
    case Tar.WMeta{m, t}:
      XFINQ(x, line, f, o, H, h)

def XOUTFQ(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +H: List<&2, T.Hd>, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, H))
    -> X.GQ(Tar.x_out(r, Tar.CxFin{rest, code, line, f, o}), H):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}}, ({==}, +v => h(v)))
    case Tar.FxSkip{+x}:
      (Tar.x_fin_next(rest, x, line, f, o), ({==}, SKIPF(rest, x, line, f, o, H, h)))
    case Tar.FxData{x, fd, m}:
      (Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxFin{rest, code, line, f, o}), ({==}, +v => {==}))

def XOUTFPQ(-r0: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, c: X5.FXP(r0, Tar.CxFin{rest, code, line, f, o}, H))
    -> X.GQ(Tar.x_out(r0, Tar.CxFin{rest, code, line, f, o}), H):
  match c:
    case (r, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Fx, r0, r, e) : X.GQ(Tar.x_out(_, Tar.CxFin{rest, code, line, f, o}), H)
          XOUTFQ(r, rest, code, line, f, o, f, o, H, h)

def XPARKFQ(z: Bool, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, -f0: Nat, -o0: U64.U64, +H: List<&2, T.Hd>, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o0}, H))
    -> X.GQ(Tar.x_park(z, r, Tar.CxFin{rest, code, line, f, o}), H):
  match z:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, +v => {==}))
    case False{}:
      XOUTFQ(r, rest, code, line, f, o, f0, o0, H, h)

def XSPFQ(f: Nat, +o: U64.U64, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +H: List<&2, T.Hd>, -f0: Nat, h: X.fxk(r, Tar.CxFin{rest, code, line, f0, o}, H))
    -> X.GQ(Tar.x_spend_f(f, o, r, rest, code, line), H):
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      XPARKFQ(U64.is_zero(o), r, rest, code, line, Tar.xinner(o2), o2, f0, o, H, h)
    case 1n+p:
      XOUTFQ(r, rest, code, line, p, o, f0, o, H, h)

def XSPENDFPQ(-r0: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, c: X5.FXP(r0, Tar.CxFin{rest, code, line, f, o}, H))
    -> X.GQ(Tar.x_spend(r0, Tar.CxFin{rest, code, line, f, o}), H):
  match c:
    case (r, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Fx, r0, r, e) : X.GQ(Tar.x_spend(_, Tar.CxFin{rest, code, line, f, o}), H)
          XSPFQ(f, o, r, rest, code, line, H, f, h)

def STEP_SXFQ(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.dms_ok(rest) == True{} : Bool})
    -> X.GQ(Tar.step(Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}, ans), H):
  XSPENDFPQ(Tar.x_ans(mc, xo, x, ans), rest, code, line, f, o, H, X5.XANSP(mc, xo, x, ans, Tar.CxFin{rest, code, line, f, o}, H, hs, ho, hk))

def STEP_STOPQ(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, ans: Tar.Ans, +H: List<&2, T.Hd>, +h: {X.sb(Tar.SXStop{x, line, f, o}, X.view(ans), H) == True{} : Bool})
    -> X.GQ(Tar.step(Tar.SXStop{x, line, f, o}, ans), H):
  match ans:
    case Tar.AGo{}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AGo{}), ({==}, +v => {==}))
    case Tar.AArgs{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AArgs{a1}), ({==}, +v => {==}))
    case Tar.AEnv{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AEnv{a1}), ({==}, +v => {==}))
    case Tar.ANum{a1}:
      XFINQ(x, line, f, o, H, h)
    case Tar.ASize{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ASize{a1}), ({==}, +v => {==}))
    case Tar.AData{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AData{a1}), ({==}, +v => {==}))
    case Tar.AArr{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AArr{a1}), ({==}, +v => {==}))
    case Tar.AKv{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AKv{a1, a2}), ({==}, +v => {==}))
    case Tar.AStat{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AStat{a1, a2, a3}), ({==}, +v => {==}))
    case Tar.ANames{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ANames{a1, a2}), ({==}, +v => {==}))
    case Tar.AStr{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AStr{a1, a2}), ({==}, +v => {==}))
    case Tar.ARead{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.ARead{a1, a2, a3}), ({==}, +v => {==}))
    case Tar.AWr{a1, a2}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWr{a1, a2}), ({==}, +v => {==}))
    case Tar.AWho{a1, a2, a3}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWho{a1, a2, a3}), ({==}, +v => {==}))
    case Tar.AWords{a1}:
      (Tar.step(Tar.SXStop{x, line, f, o}, Tar.AWords{a1}), ({==}, +v => {==}))
