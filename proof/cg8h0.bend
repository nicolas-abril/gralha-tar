# tar_entries, create half, gzip (bridge-gzo 18), step 8h0: the run's
# induction over m_run's tree (cg6 IRUN's), for ANY state invariant P:
# RP1, m_run(1 + p)'s step (stopped: the state stays; running: twice p).
import Base
import ../core.bend as Tar
import ./cg6.bend as CG6

# m_run(1 + p, y): y if stopped, else m_run(p, m_run(p, y)) (k)
def RP1(+p: Nat, y: Tar.Mt, -T: Tar.Mt, +e: {T == y : Tar.Mt}, -P: Tar.Mt -> Type, hi: P(T),
    k: @x: P(T) -> P(Tar.m_run(p, Tar.m_run(p, T)))) -> P(Tar.m_run(1n+p, T)):
  match y:
    case Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      CG6.TRM(Tar.Mt{st, Tar.Mr{a, mw, True{}}}, T, Equal.sym(Tar.Mt, T, Tar.Mt{st, Tar.Mr{a, mw, True{}}}, e), z => P(Tar.m_run(1n+p, z)),
        CG6.TRM(T, Tar.Mt{st, Tar.Mr{a, mw, True{}}}, e, z => P(z), hi))
    case Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      CG6.TRM(Tar.Mt{st, Tar.Mr{a, mw, False{}}}, T, Equal.sym(Tar.Mt, T, Tar.Mt{st, Tar.Mr{a, mw, False{}}}, e), z => P(Tar.m_run(1n+p, z)),
        CG6.TRM(T, Tar.Mt{st, Tar.Mr{a, mw, False{}}}, e, z => P(Tar.m_run(p, Tar.m_run(p, z))), k(hi)))
