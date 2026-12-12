# bridge-real, layer 29: tools for the deferred pass at run level.
#   lw(f, o) = f + o: a spend lowers it by at most 1 (LW1: at f = 0 the
#   park sets f = xinner(o - 1) and o - 1), and a death needs f = o = 0;
#   so c spends from lw >= c never die (KZB: rl28 kzn false) and leave
#   lw >= lw - c (LWN). (An exact measure f + (1 + 2^20) o would need
#   xinner(o) == xinner(o - 1): the checker expands the closed 2^20.)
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

# lw(f, o) = f + o: a spend lowers it by at most 1 (LW1; a park sets f to
# xinner(o - 1) >= 0 and o to o - 1), and a death needs f = o = 0
def lw(+f: Nat, +o: U64.U64) -> Nat:
  Nat.add(f, U64.to_nat(o))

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

# a spend is possible when 1 + d <= lw
def KZF(f: Nat, +o: U64.U64, +d: Nat, +h: {Nat.is_lt(1n+d, 1n+lw(f, o)) == True{} : Bool}) -> {RL28.kz(f, o) == False{} : Bool}:
  match f:
    case 0n:
      KZ0(o, d, h)
    case 1n+p:
      {==}

# lw(f, o) <= 1 + lw after the spend
def LW1(f: Nat, +o: U64.U64, +hz: {RL28.kz(f, o) == False{} : Bool}) -> {Nat.is_lt(lw(f, o), 2n+lw(RL28.kf(f, o), RL28.ko(f, o))) == True{} : Bool}:
  match f:
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +t = U64.to_nat(o2)
      %Equal.sym(Nat, U64.to_nat(o), 1n+t, T2.YE(o, hz)) : {Nat.is_lt(_, 2n+Nat.add(Tar.xinner(o2), t)) == True{} : Bool}
      Nt.le.addl(Tar.xinner(o2), t)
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
