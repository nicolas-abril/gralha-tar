# bridge-cli L8 (c), part 2: the pieces of a lockstep with an exit, for
# any relation. LK(n, tf, ts): the states after n steps are related (Rel),
# or some k with n == k + j steps reached an exit pair Tl (EX). LKK: one
# running step's outcome (Rel or Tl) and the rest (rec) give LK at 1 + n.
# The induction itself (LOCK) is written per relation: its step lemma is
# a def (a function parameter is linear: it cannot be applied twice).
# Used with tf the file run of tar c, ts the stdout run, Tl the tail pair
# (cl17 TL: the end's zero blocks).
import Base
import ../core.bend as Tar
import ../../bend2-libs/proof-kit/array.bend as Arr

def EX(+n: Nat, -tf: Tar.Mt, -ts: Tar.Mt, -Tl: Tar.Mt -> Tar.Mt -> Type) -> Type:
  Sigma<&1, &1, Nat, k => Sigma<&1, &1, Nat, j => Sigma<&1, &1, {n == Nat.add(k, j) : Nat}, _ => Tl(Tar.m_steps(k, tf), Tar.m_steps(k, ts))>>>

def LK(+n: Nat, -tf: Tar.Mt, -ts: Tar.Mt, -Rel: Tar.Mt -> Tar.Mt -> Type, -Tl: Tar.Mt -> Tar.Mt -> Type) -> Type:
  Either<&1, &1, Rel(Tar.m_steps(n, tf), Tar.m_steps(n, ts)), EX(n, tf, ts, Tl)>

# one step more in front of an exit found later
def EXS(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -st2: Tar.St, -ans2: Tar.Ans, -mw2: Tar.Mw, -Tl: Tar.Mt -> Tar.Mt -> Type,
    x: EX(p, Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2), Tl))
    -> EX(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, Tar.Mt{st2, Tar.Mr{ans2, mw2, False{}}}, Tl):
  match x:
    case (k, x1):
      match x1:
        case (j, x2):
          match x2:
            case (e, tl):
              (1n+k, (j, (Equal.cong(Nat, Nat, y => 1n+y, p, Nat.add(k, j), e), tl)))

def LKS(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -st2: Tar.St, -ans2: Tar.Ans, -mw2: Tar.Mw, -Rel: Tar.Mt -> Tar.Mt -> Type, -Tl: Tar.Mt -> Tar.Mt -> Type,
    l: LK(p, Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2), Rel, Tl))
    -> LK(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, Tar.Mt{st2, Tar.Mr{ans2, mw2, False{}}}, Rel, Tl):
  match l:
    case Inl{r}:
      Inl{r}
    case Inr{x}:
      Inr{EXS(p, st, ans, mw, st2, ans2, mw2, Tl, x)}

# the step's two outcomes
def LKK(+p: Nat, -st: Tar.St, -ans: Tar.Ans, -mw: Tar.Mw, -st2: Tar.St, -ans2: Tar.Ans, -mw2: Tar.Mw, -Rel: Tar.Mt -> Tar.Mt -> Type, -Tl: Tar.Mt -> Tar.Mt -> Type,
    e: Either<&1, &1, Rel(Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2)), Tl(Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2))>,
    rec: @r1: Rel(Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2)) -> LK(p, Tar.m_turn(Tar.step(st, ans), mw), Tar.m_turn(Tar.step(st2, ans2), mw2), Rel, Tl))
    -> LK(1n+p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, Tar.Mt{st2, Tar.Mr{ans2, mw2, False{}}}, Rel, Tl):
  match e:
    case Inl{r1}:
      LKS(p, st, ans, mw, st2, ans2, mw2, Rel, Tl, rec(r1))
    case Inr{tl}:
      Inr{(1n, (p, ({==}, tl)))}
