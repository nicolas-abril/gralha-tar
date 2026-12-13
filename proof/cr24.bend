# tar_dies' run lemma (phase 3: termination): tm1's run lemma with the
# invariant a Type family I (the create run's invariant is C8.Q, a Type,
# with a Bool part next to it), the potential P handed on as a Nat n with
# {P(y) == n}. RF (fine: n, its equation, I(y), 2^d + n <= B), RQ (stopped
# or RF), RP (a run equal to one with RQ), LIFT / R.b / R.c / R.k / STAY /
# STOPQ / STOPS.c as in tm1. The step lemma is written into the generated
# R / RUN next to its use (a function argument is used once).
import Base
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as N
import ../../bend2-libs/proof-kit/array.bend as Arr

def pw(d: Nat) -> Nat:
  U64.up(d, 1n)

# a running y: fine, its potential n with 2^d + n <= B
def RF(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, d: Nat, B: Nat, y: Tar.Mt) -> Type:
  Sigma<&1, &1, Nat, n => Sigma<&1, &1, {P(y) == n : Nat}, _ => Sigma<&1, &1, I(y), _ => {Nat.is_lt(Nat.add(pw(d), n), 1n+B) == True{} : Bool}>>>

# a run y reached from a run of potential B within 2^d steps: stopped, or
# running and fine 2^d below B
def RQ(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, d: Nat, B: Nat, y: Tar.Mt) -> Type:
  match y:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          Unit
        case False{}:
          RF(I, P, d, B, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})

def RP(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, d: Nat, B: Nat, t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.Mt, y => Sigma<&1, &1, {t == y : Tar.Mt}, _ => RQ(I, P, d, B, y)>>

# x + (x + z) <= B gives 2x + z <= B
def L2(+x: Nat, +z: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(x, Nat.add(x, z)), 1n+B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.double(x), z), 1n+B) == True{} : Bool}:
  +e1 = Arr.C4.Nat.add_assoc(x, x, z)
  +e2 = N.dbl.add(x)
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), e2) : {Nat.is_lt(Nat.add(_, z), 1n+B) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(x, x), z), Nat.add(x, Nat.add(x, z)), e1) : {Nat.is_lt(_, 1n+B) == True{} : Bool}
  h

def LIFT.f(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +Py: Nat, +B: Nat, -z: Tar.Mt, q: RF(I, P, p, Py, z), +hP: {Nat.is_lt(Nat.add(pw(p), Py), 1n+B) == True{} : Bool}) -> RF(I, P, 1n+p, B, z):
  match q:
    case (+n, r):
      match r:
        case (en, r2):
          match r2:
            case (hI, hz):
              +a1 = N.add.le.r(pw(p), Nat.add(pw(p), n), Py, hz)
              +a2 = N.le.trans(Nat.add(pw(p), Nat.add(pw(p), n)), Nat.add(pw(p), Py), B, a1, hP)
              (n, (en, (hI, L2(pw(p), n, B, a2))))

# 2^p + 2^p + P(z) <= B from 2^p + P(z) <= Py and 2^p + Py <= B
def LIFT(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +Py: Nat, +B: Nat, z: Tar.Mt, q: RQ(I, P, p, Py, z), +hP: {Nat.is_lt(Nat.add(pw(p), Py), 1n+B) == True{} : Bool}) -> RP(I, P, 1n+p, B, z):
  match z:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, q))
        case False{}:
          (Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, ({==}, LIFT.f(I, P, p, Py, B, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, q, hP)))

def R.b(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +B: Nat, -T: Tar.Mt, c: RP(I, P, p, B, Tar.m_run(p, T)), k: @y: Tar.Mt -> RQ(I, P, p, B, y) -> RP(I, P, 1n+p, B, Tar.m_run(p, y))) -> RP(I, P, 1n+p, B, Tar.m_run(p, Tar.m_run(p, T))):
  match c:
    case (y, r):
      match r:
        case (e, q):
          %Equal.sym(Tar.Mt, Tar.m_run(p, T), y, e) : RP(I, P, 1n+p, B, Tar.m_run(p, _))
          k(y, q)

# a stopped run stays
def STAY(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw) -> {Tar.m_run(p, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) == Tar.Mt{st, Tar.Mr{ans, mw, True{}}} : Tar.Mt}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def R.c(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +Py: Nat, +B: Nat, -t: Tar.Mt, c: RP(I, P, p, Py, Tar.m_run(p, t)), +hP: {Nat.is_lt(Nat.add(pw(p), Py), 1n+B) == True{} : Bool}) -> RP(I, P, 1n+p, B, Tar.m_run(p, t)):
  match c:
    case (z, r2):
      match r2:
        case (e2, q2):
          %Equal.sym(Tar.Mt, Tar.m_run(p, t), z, e2) : RP(I, P, 1n+p, B, _)
          LIFT(I, P, p, Py, B, z, q2, hP)

# the type of R at depth p, for the recursion
def RT(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, p: Nat) -> Type:
  @t: Tar.Mt -> @B: Nat -> {P(t) == B : Nat} -> I(t) -> RP(I, P, p, B, Tar.m_run(p, t))

def R.f(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +B: Nat, y: Tar.Mt, q: RF(I, P, p, B, y), rec: RT(I, P, p)) -> RP(I, P, 1n+p, B, Tar.m_run(p, y)):
  match q:
    case (+n, r):
      match r:
        case (en, r2):
          match r2:
            case (hI, hP):
              R.c(I, P, p, n, B, y, rec(y, n, en, hI), hP)

# the second half: from y (stopped, or fine and 2^p below B), 2^p more steps
def R.k(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +p: Nat, +B: Nat, y: Tar.Mt, q: RQ(I, P, p, B, y), rec: RT(I, P, p)) -> RP(I, P, 1n+p, B, Tar.m_run(p, y)):
  match y:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          %Equal.sym(Tar.Mt, Tar.m_run(p, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, STAY(p, st, ans, mw)) : RP(I, P, 1n+p, B, _)
          (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, Unit{}))
        case False{}:
          R.f(I, P, p, B, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, q, rec)

def STOPQ.f(-A: Type, -I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +d: Nat, +B: Nat, -y: Tar.Mt, q: RF(I, P, d, B, y), +hb: {Nat.is_lt(B, pw(d)) == True{} : Bool}) -> A:
  match q:
    case (+n, r):
      match r:
        case (en, r2):
          match r2:
            case (hI, hP):
              +a1 = N.le.trans(pw(d), Nat.add(pw(d), n), B, N.le.addr(pw(d), n), hP)
              +f = N.le.flip(pw(d), B, a1)
              N.clash.ft(A, Equal.trans(Bool, False{}, Nat.is_lt(B, pw(d)), True{}, Equal.sym(Bool, Nat.is_lt(B, pw(d)), False{}, f), hb))

def STOPQ(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +d: Nat, +B: Nat, y: Tar.Mt, q: RQ(I, P, d, B, y), +hb: {Nat.is_lt(B, pw(d)) == True{} : Bool}) -> {Tar.mt_stop(y) == True{} : Bool}:
  match y:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          {==}
        case False{}:
          STOPQ.f({Tar.mt_stop(Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == True{} : Bool}, I, P, d, B, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, q, hb)

def STOPS.c(-I: Tar.Mt -> Type, -P: Tar.Mt -> Nat, +d: Nat, +B: Nat, -t: Tar.Mt, c: RP(I, P, d, B, Tar.m_run(d, t)), +hb: {Nat.is_lt(B, pw(d)) == True{} : Bool}) -> {Tar.mt_stop(Tar.m_run(d, t)) == True{} : Bool}:
  match c:
    case (y, r):
      match r:
        case (e, q):
          %Equal.sym(Tar.Mt, Tar.m_run(d, t), y, e) : {Tar.mt_stop(_) == True{} : Bool}
          STOPQ(I, P, d, B, y, q, hb)
