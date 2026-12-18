# bridge-real, layer 29: tools for the deferred pass at run level.
#   lw(f, o) = f + to_nat(o) xinner(o): the machine's real budget (a park
#   at f = 0 refuels to xinner(o - 1) and spends one o; lw(0, o) <=
#   lw(xinner(o - 1), o - 1), LWP: a park does not lower it), so a spend
#   lowers it by at most 1 (LW1; at f = 0 from XLE: xinner(o) <=
#   xinner(o - 1), both 2^20 by tm2's XIE; at 1 + f by conversion, LWS),
#   and a death needs f = o = 0; so c spends from lw >= c
#   never die (KZB: rl28 kzn false) and leave lw >= lw - c (LWN).
#   xinner(o) stays folded while o is abstract: keep o a variable (with
#   ho: o == u64_max() where needed), never lw(_, u64_max()) in conversion.
#   MS_STOP / MS_ADD: m_steps composes (a stopped run stays).
#   FXN_LE: fxn(F, z) <= F (rl28: answers handed on within F fuel).
#   XGO_Q: the end pass's x_q on x_go with fin True is x_out (x_go's
#   first move is a request: a close, an open or the fstatat).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl7.bend as RL7
import ./rl28.bend as RL28
import ./tm2.bend as T2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# The fuel as a number
# --------------------

# lw(f, o) = f + to_nat(o) xinner(o): a spend lowers it by at most 1 (LW1;
# a park sets f to xinner(o - 1) and o to o - 1: LWP), and a death needs
# f = o = 0
def lw(+f: Nat, +o: U64.U64) -> Nat:
  Nat.add(f, Nat.mul(U64.to_nat(o), Tar.xinner(o)))

# lw(1 + f, o) == 1 + lw(f, o) (by conversion)
def LWS(+f: Nat, +o: U64.U64) -> {lw(1n+f, o) == 1n+lw(f, o) : Nat}:
  {==}

# the inner fuel does not grow with o (both are 2^20: tm2's XIE, rewritten)
def XLE(+a: U64.U64, +b: U64.U64) -> {Nat.is_lt(Tar.xinner(a), 1n+Tar.xinner(b)) == True{} : Bool}:
  +U = U64.up(20n, 1n)
  +e1 = Equal.cong(Nat, Bool, y => Nat.is_lt(y, 1n+Tar.xinner(b)), Tar.xinner(a), U, T2.XIE(a, 20n, {==}))
  +e2 = Equal.cong(Nat, Bool, y => Nat.is_lt(U, 1n+y), Tar.xinner(b), U, T2.XIE(b, 20n, {==}))
  Equal.trans(Bool, Nat.is_lt(Tar.xinner(a), 1n+Tar.xinner(b)), Nat.is_lt(U, 1n+Tar.xinner(b)), True{}, e1,
    Equal.trans(Bool, Nat.is_lt(U, 1n+Tar.xinner(b)), Nat.is_lt(U, 1n+U), True{}, e2, Nt.le.refl(U)))

# 2^20 <= xinner(o)
def XGE(+o: U64.U64, +d: Nat, +e: {d == 20n : Nat}) -> {Nat.is_lt(U64.up(d, 1n), 1n+Tar.xinner(o)) == True{} : Bool}:
  %Equal.sym(Nat, d, 20n, e) : {Nat.is_lt(U64.up(_, 1n), 1n+Tar.xinner(o)) == True{} : Bool}
  +U = U64.up(20n, 1n)
  +e1 = Equal.cong(Nat, Bool, y => Nat.is_lt(U, 1n+y), Tar.xinner(o), U, T2.XIE(o, 20n, {==}))
  Equal.trans(Bool, Nat.is_lt(U, 1n+Tar.xinner(o)), Nat.is_lt(U, 1n+U), True{}, e1, Nt.le.refl(U))

# to_nat(o) 2^20 <= lw(f, o): the budget a run at (f, o) holds
def LWG(+f: Nat, +o: U64.U64) -> {Nat.is_lt(Nat.mul(U64.to_nat(o), U64.up(20n, 1n)), 1n+lw(f, o)) == True{} : Bool}:
  +K = Nat.mul(U64.to_nat(o), Tar.xinner(o))
  Nt.le.trans(Nat.mul(U64.to_nat(o), U64.up(20n, 1n)), K, lw(f, o), Nt.MR(U64.to_nat(o), U64.up(20n, 1n), Tar.xinner(o), XGE(o, 20n, {==})), Nt.le.addl(f, K))

def KZ0.n(t: Nat, +d: Nat, +h: {Nat.is_lt(1n+d, 1n+t) == True{} : Bool}) -> {Nat.is_eq(t, 0n) == False{} : Bool}:
  match t:
    case 0n:
      Nt.lt0.no({Nat.is_eq(0n, 0n) == False{} : Bool}, d, h)
    case 1n+u:
      {==}

def KZ0(o: U64.U64, +d: Nat, +h: {Nat.is_lt(1n+d, 1n+U64.to_nat(o)) == True{} : Bool}) -> {U64.is_zero(o) == False{} : Bool}:
  match o:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), False{}, T2.ISZ(hi, lo), KZ0.n(U64.to_nat(U64.U64{hi, lo}), d, h))

# the same from 1 + d <= t K (K abstract)
def KZM.n(t: Nat, +d: Nat, +K: Nat, +h: {Nat.is_lt(1n+d, 1n+Nat.mul(t, K)) == True{} : Bool}) -> {Nat.is_eq(t, 0n) == False{} : Bool}:
  match t:
    case 0n:
      Nt.lt0.no({Nat.is_eq(0n, 0n) == False{} : Bool}, d, h)
    case 1n+u:
      {==}

# (K stays a variable under the match: o matched would expose a closed xinner)
def KZM.k(o: U64.U64, +d: Nat, +K: Nat, +h: {Nat.is_lt(1n+d, 1n+Nat.mul(U64.to_nat(o), K)) == True{} : Bool}) -> {U64.is_zero(o) == False{} : Bool}:
  match o:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), False{}, T2.ISZ(hi, lo), KZM.n(U64.to_nat(U64.U64{hi, lo}), d, K, h))

def KZM(+o: U64.U64, +d: Nat, +h: {Nat.is_lt(1n+d, 1n+lw(0n, o)) == True{} : Bool}) -> {U64.is_zero(o) == False{} : Bool}:
  KZM.k(o, d, Tar.xinner(o), h)

# a spend is possible when 1 + d <= lw
def KZF(f: Nat, +o: U64.U64, +d: Nat, +h: {Nat.is_lt(1n+d, 1n+lw(f, o)) == True{} : Bool}) -> {RL28.kz(f, o) == False{} : Bool}:
  match f:
    case 0n:
      KZM(o, d, h)
    case 1n+p:
      {==}

# a park does not lower lw: lw(0, o) <= lw(xinner(o - 1), o - 1)
def LWP(+o: U64.U64, +hz: {U64.is_zero(o) == False{} : Bool}) -> {Nat.is_lt(lw(0n, o), 1n+lw(RL28.kf(0n, o), RL28.ko(0n, o))) == True{} : Bool}:
  +o2 = U64.sub_u32(o, 1)
  +t = U64.to_nat(o2)
  +X = Tar.xinner(o)
  +X2 = Tar.xinner(o2)
  +hX = XLE(o, o2)
  %Equal.sym(Nat, U64.to_nat(o), 1n+t, T2.YE(o, hz)) : {Nat.is_lt(Nat.mul(_, X), 1n+lw(X2, o2)) == True{} : Bool}
  Nt.add.le(X, Nat.mul(t, X), X2, Nat.mul(t, X2), hX, Nt.MR(t, X, X2, hX))

# lw(f, o) <= 1 + lw after the spend
def LW1(f: Nat, +o: U64.U64, +hz: {RL28.kz(f, o) == False{} : Bool}) -> {Nat.is_lt(lw(f, o), 2n+lw(RL28.kf(f, o), RL28.ko(f, o))) == True{} : Bool}:
  match f:
    case 0n:
      Nt.lt.succ(lw(0n, o), 1n+lw(RL28.kf(0n, o), RL28.ko(0n, o)), LWP(o, hz))
    case 1n+p:
      Nt.lt.self2(lw(p, o))

def HS(+d: Nat, +f: Nat, +o: U64.U64, +h: {Nat.is_lt(1n+d, 1n+lw(f, o)) == True{} : Bool})
    -> {Nat.is_lt(d, 1n+lw(RL28.kf(f, o), RL28.ko(f, o))) == True{} : Bool}:
  Nt.lt.le(lw(f, o), d, 1n+lw(RL28.kf(f, o), RL28.ko(f, o)), h, LW1(f, o, KZF(f, o, d, h)))

# c spends from lw >= c: none dies
def KZB(c: Nat, +f: Nat, +o: U64.U64, +h: {Nat.is_lt(c, 1n+lw(f, o)) == True{} : Bool}) -> {RL28.kzn(c, f, o) == False{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+(+d):
      +hk = KZF(f, o, d, h)
      %Equal.sym(Bool, RL28.kz(f, o), False{}, hk) : {Bool.or(_, RL28.kzn(d, RL28.kf(f, o), RL28.ko(f, o))) == False{} : Bool}
      KZB(d, RL28.kf(f, o), RL28.ko(f, o), HS(d, f, o, h))

# and leave lw >= lw - c
def LWN(c: Nat, +f: Nat, +o: U64.U64, +h: {Nat.is_lt(c, 1n+lw(f, o)) == True{} : Bool})
    -> {Nat.is_lt(lw(f, o), 1n+Nat.add(c, lw(RL28.ksf(c, f, o), RL28.kso(c, f, o)))) == True{} : Bool}:
  match c:
    case 0n:
      Nt.le.refl(lw(f, o))
    case 1n+(+d):
      +f1 = RL28.kf(f, o)
      +o1 = RL28.ko(f, o)
      +L1 = lw(f1, o1)
      +LA = lw(RL28.ksf(d, f1, o1), RL28.kso(d, f1, o1))
      Nt.le.trans(lw(f, o), 1n+L1, 1n+Nat.add(d, LA), LW1(f, o, KZF(f, o, d, h)), LWN(d, f1, o1, HS(d, f, o, h)))

# Runs compose
# -----------

def MS_STOP(b: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw) -> {Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) == Tar.Mt{st, Tar.Mr{ans, mw, True{}}} : Tar.Mt}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      {==}

def MS_ADD(a: Nat, +b: Nat, t: Tar.Mt) -> {Tar.m_steps(Nat.add(a, b), t) == Tar.m_steps(b, Tar.m_steps(a, t)) : Tar.Mt}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      match t:
        case Tar.Mt{st, r}:
          match r:
            case Tar.Mr{ans, mw, stop}:
              match stop:
                case True{}:
                  Equal.sym(Tar.Mt, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, MS_STOP(b, st, ans, mw))
                case False{}:
                  MS_ADD(p, b, Tar.m_turn(Tar.step(st, ans), mw))

# fxn(F, z) <= F
def FXN_LE(F: Nat, z: RL7.Fz, +B: Nat, +h: {Nat.is_lt(F, 1n+B) == True{} : Bool}) -> {Nat.is_lt(RL28.fxn(F, z), 1n+B) == True{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+p):
      match z:
        case RL7.FzX{r, +ps}:
          match r:
            case Tar.FxQ{q, xo, +mc, +x}:
              FXN_LE(p, RL7.FzA{RL7.ma_of(Tar.fs_rq(q), ps), xo, mc, x}, B, Nt.lt.succ(p, B, h))
            case Tar.FxSkip{+x}:
              {==}
            case Tar.FxData{+x, +fd, +m}:
              {==}
        case RL7.FzA{m, xo, +mc, +x}:
          match m:
            case RL7.Ma{ans, +ps2}:
              match B:
                case 0n:
                  Nt.lt0.no({Nat.is_lt(RL28.fxn(1n+p, RL7.FzA{RL7.Ma{ans, ps2}, xo, mc, x}), 1n) == True{} : Bool}, p, h)
                case 1n+(+b):
                  FXN_LE(p, RL7.FzX{Tar.x_ans(mc, xo, x, ans), ps2}, b, h)
            case RL7.MaBad{q, +ps2}:
              {==}

# The end pass's first move is a request
def XGO_Q(+m: Hd.Mh, todo: List<&2, String>, +last: String, +cs: List<&2, String>, pops: Nat, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs,
    +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64)
    -> {Tar.x_q(Tar.x_go(Tar.Mc{m, todo, last, cs, pops, off, True{}, raw, dev, ino}, x), Tar.CxFin{rest, code, line, f, o}) == Tar.x_out(Tar.x_go(Tar.Mc{m, todo, last, cs, pops, off, True{}, raw, dev, ino}, x), Tar.CxFin{rest, code, line, f, o}) : Tar.Go}:
  match todo, pops:
    case td, 1n+p:
      {==}
    case Con{c, t}, 0n:
      {==}
    case Nil{}, 0n:
      {==}
