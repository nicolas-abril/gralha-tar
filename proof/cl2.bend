# bridge-cli, layer 2: the model's runs, generically. A run at depth d
# reaches y (REC's RS package: m_run(d, t) == y) and 2^d + b single steps
# are b steps from y (pw(d) = 2^d); a stopped run stays (STAY). So a run
# that stopped within its depth gives the same final state when started
# one step later (SHIFT): tar c from the command line starts one step
# (its QThreads answer) before Tar.create_run does. (Mt is a Type, used
# once: the runs' states travel in packages, as tm1's RP.)
import Base
import ../core.bend as Tar
import ../../bend2-libs/proof-kit/array.bend as Arr

# 2^d
def pw(+d: Nat) -> Nat:
  match d:
    case 0n:
      1n
    case 1n+(+p):
      Nat.add(pw(p), pw(p))

# 2^d is 1 + something
def PW1.k(+p: Nat, r: Sigma<&1, &1, Nat, m => {pw(p) == 1n+m : Nat}>) -> Sigma<&1, &1, Nat, m => {Nat.add(pw(p), pw(p)) == 1n+m : Nat}>:
  match r:
    case (+m, e):
      %Equal.sym(Nat, pw(p), 1n+m, e) : Sigma<&1, &1, Nat, m2 => {Nat.add(_, pw(p)) == 1n+m2 : Nat}>
      (Nat.add(m, pw(p)), {==})

def PW1(+d: Nat) -> Sigma<&1, &1, Nat, m => {pw(d) == 1n+m : Nat}>:
  match d:
    case 0n:
      (0n, {==})
    case 1n+(+p):
      PW1.k(p, PW1(p))

# a stopped run stays
def STAY(n: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw) -> {Tar.m_steps(n, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) == Tar.Mt{st, Tar.Mr{ans, mw, True{}}} : Tar.Mt}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a run at depth d from t reaches y, and 2^d + b steps from t are b from y
def RS(+d: Nat, -t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.Mt, y => Sigma<&1, &1, {Tar.m_run(d, t) == y : Tar.Mt}, _ => @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), t) == Tar.m_steps(b, y) : Tar.Mt}>>

# depth 1 + p, a running t: depth p twice
def REC.E(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -y1: Tar.Mt, -y2: Tar.Mt, e1: {Tar.m_run(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == y1 : Tar.Mt}, e2: {Tar.m_run(p, y1) == y2 : Tar.Mt}) -> {Tar.m_run(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == y2 : Tar.Mt}:
  %Equal.sym(Tar.Mt, Tar.m_run(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), y1, e1) : {Tar.m_run(p, _) == y2 : Tar.Mt}
  e2

def REC.G(+p: Nat, -t: Tar.Mt, -y1: Tar.Mt, -y2: Tar.Mt, g1: @b: Nat -> {Tar.m_steps(Nat.add(pw(p), b), t) == Tar.m_steps(b, y1) : Tar.Mt}, g2: @b: Nat -> {Tar.m_steps(Nat.add(pw(p), b), y1) == Tar.m_steps(b, y2) : Tar.Mt}, +b: Nat) -> {Tar.m_steps(Nat.add(Nat.add(pw(p), pw(p)), b), t) == Tar.m_steps(b, y2) : Tar.Mt}:
  %Equal.sym(Nat, Nat.add(Nat.add(pw(p), pw(p)), b), Nat.add(pw(p), Nat.add(pw(p), b)), Arr.C4.Nat.add_assoc(pw(p), pw(p), b)) : {Tar.m_steps(_, t) == Tar.m_steps(b, y2) : Tar.Mt}
  Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(pw(p), Nat.add(pw(p), b)), t), Tar.m_steps(Nat.add(pw(p), b), y1), Tar.m_steps(b, y2), g1(Nat.add(pw(p), b)), g2(b))

def REC.k2(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -y1: Tar.Mt, e1: {Tar.m_run(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == y1 : Tar.Mt}, g1: @b: Nat -> {Tar.m_steps(Nat.add(pw(p), b), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.m_steps(b, y1) : Tar.Mt}, c2: RS(p, y1)) -> RS(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}):
  match c2:
    case (y2, r):
      match r:
        case (e2, g2):
          (y2, (REC.E(p, st, ans, mw, y1, y2, e1, e2), b => REC.G(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, y1, y2, g1, g2, b)))

def REC.k1(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, c1: RS(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), rec: @t: Tar.Mt -> RS(p, t)) -> RS(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}):
  match c1:
    case (y1, r):
      match r:
        case (e1, g1):
          REC.k2(p, st, ans, mw, y1, e1, g1, rec(y1))

# a stopped run: 2^d + b steps are b
def STOP.G(+d: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, +b: Nat) -> {Tar.m_steps(Nat.add(pw(d), b), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) == Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) : Tar.Mt}:
  %Equal.sym(Tar.Mt, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, STAY(b, st, ans, mw)) : {Tar.m_steps(Nat.add(pw(d), b), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}) == _ : Tar.Mt}
  STAY(Nat.add(pw(d), b), st, ans, mw)

def REC(+d: Nat, t: Tar.Mt) -> RS(d, t):
  match d:
    case 0n:
      match t:
        case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
          match s:
            case True{}:
              (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, b => STOP.G(0n, st, ans, mw, b)))
            case False{}:
              (Tar.m_turn(Tar.step(st, ans), mw), ({==}, b => {==}))
    case 1n+(+p):
      match t:
        case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
          match s:
            case True{}:
              (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, b => STOP.G(1n+p, st, ans, mw, b)))
            case False{}:
              REC.k1(p, st, ans, mw, REC(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), t2 => REC(p, t2))

# a stopped state, one step: itself
def STOP1(y: Tar.Mt, h: {Tar.mt_stop(y) == True{} : Bool}) -> {Tar.m_steps(1n, y) == y : Tar.Mt}:
  match y:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          {==}
        case False{}:
          Arr.C1.Bool.clash.ft({Tar.m_steps(1n, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.Mt{st, Tar.Mr{ans, mw, False{}}} : Tar.Mt}, h)

# 2^d = 1 + m steps from T1 are 2^d + 1 from T0
def SHIFT.n(+d: Nat, +m: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, +pe: {pw(d) == 1n+m : Nat}) -> {Tar.m_steps(pw(d), Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(Nat.add(pw(d), 1n), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}:
  %Equal.sym(Nat, pw(d), 1n+m, pe) : {Tar.m_steps(_, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(Nat.add(pw(d), 1n), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}
  %Equal.sym(Nat, pw(d), 1n+m, pe) : {Tar.m_steps(1n+m, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(Nat.add(_, 1n), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}
  %Equal.sym(Nat, Nat.add(m, 1n), 1n+Nat.add(m, 0n), Arr.C4.Nat.add_succ(m, 0n)) : {Tar.m_steps(1n+m, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(_, Tar.m_turn(Tar.step(st, ans), mw)) : Tar.Mt}
  %Equal.sym(Nat, Nat.add(m, 0n), m, Arr.C4.Nat.add_zero(m)) : {Tar.m_steps(1n+m, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(1n+_, Tar.m_turn(Tar.step(st, ans), mw)) : Tar.Mt}
  {==}

# 2^d steps from T1 reach y1
def SHIFT.a(+d: Nat, -t: Tar.Mt, -y1: Tar.Mt, g1: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), t) == Tar.m_steps(b, y1) : Tar.Mt}) -> {Tar.m_steps(pw(d), t) == y1 : Tar.Mt}:
  %Arr.C4.Nat.add_zero(pw(d)) : {Tar.m_steps(_, t) == y1 : Tar.Mt}
  g1(0n)

def SHIFT.k(+d: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -y0: Tar.Mt, -y1: Tar.Mt, g0: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.m_steps(b, y0) : Tar.Mt}, g1: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(b, y1) : Tar.Mt}, h0: {Tar.m_steps(1n, y0) == y0 : Tar.Mt}, pr: Sigma<&1, &1, Nat, m => {pw(d) == 1n+m : Nat}>) -> {y1 == y0 : Tar.Mt}:
  match pr:
    case (+m, +pe):
      +a1 = SHIFT.a(d, Tar.m_turn(Tar.step(st, ans), mw), y1, g1)
      +a2 = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(pw(d), 1n), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), Tar.m_steps(1n, y0), y0, g0(1n), h0)
      +a3 = Equal.trans(Tar.Mt, Tar.m_steps(pw(d), Tar.m_turn(Tar.step(st, ans), mw)), Tar.m_steps(Nat.add(pw(d), 1n), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), y0, SHIFT.n(d, m, st, ans, mw, pe), a2)
      Equal.trans(Tar.Mt, y1, Tar.m_steps(pw(d), Tar.m_turn(Tar.step(st, ans), mw)), y0, Equal.sym(Tar.Mt, Tar.m_steps(pw(d), Tar.m_turn(Tar.step(st, ans), mw)), y1, a1), a3)

# a run from T0 that stopped within depth d: from T0's next state T1, the same
def SHIFT.f(+d: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, y0: Tar.Mt, +e0: {Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == y0 : Tar.Mt}, g0: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.m_steps(b, y0) : Tar.Mt}, -y1: Tar.Mt, +e1: {Tar.m_run(d, Tar.m_turn(Tar.step(st, ans), mw)) == y1 : Tar.Mt}, g1: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_steps(b, y1) : Tar.Mt}, hs: {Tar.mt_stop(Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})) == True{} : Bool}) -> {Tar.m_run(d, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}:
  +hs0 = Equal.trans(Bool, Tar.mt_stop(y0), Tar.mt_stop(Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})), True{}, Equal.cong(Tar.Mt, Bool, x => Tar.mt_stop(x), y0, Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), Equal.sym(Tar.Mt, Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), y0, e0)), hs)
  +k = SHIFT.k(d, st, ans, mw, y0, y1, g0, g1, STOP1(y0, hs0), PW1(d))
  Equal.trans(Tar.Mt, Tar.m_run(d, Tar.m_turn(Tar.step(st, ans), mw)), y1, Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), e1, Equal.trans(Tar.Mt, y1, y0, Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), k, Equal.sym(Tar.Mt, Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), y0, e0)))

def SHIFT.g(+d: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, y0: Tar.Mt, +e0: {Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == y0 : Tar.Mt}, g0: @b: Nat -> {Tar.m_steps(Nat.add(pw(d), b), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.m_steps(b, y0) : Tar.Mt}, r1: RS(d, Tar.m_turn(Tar.step(st, ans), mw)), hs: {Tar.mt_stop(Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})) == True{} : Bool}) -> {Tar.m_run(d, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}:
  match r1:
    case (y1, r):
      match r:
        case (+e1, g1):
          SHIFT.f(d, st, ans, mw, y0, e0, g0, y1, e1, g1, hs)

def SHIFT(+d: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, r0: RS(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}), r1: RS(d, Tar.m_turn(Tar.step(st, ans), mw)), hs: {Tar.mt_stop(Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})) == True{} : Bool}) -> {Tar.m_run(d, Tar.m_turn(Tar.step(st, ans), mw)) == Tar.m_run(d, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) : Tar.Mt}:
  match r0:
    case (y0, r):
      match r:
        case (+e0, g0):
          SHIFT.g(d, st, ans, mw, y0, e0, g0, r1, hs)
