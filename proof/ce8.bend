# tar_entries, list half: tar x's fs layer as a driver over the RUN's own
# answers, for any oracle (OqY for tar t's run_list, OqM as well). rl7's
# fxr answers with the model (ma_of) and rl28 relates it to the run per
# request kind; here the driver state carries the machine's Mw and each
# request is answered by m_answer itself, so the run relation needs no
# case split on the request (GY_WS / GY_F below), and an oracle's per-kind
# traces (MEM_Y) are computed on fyr alone.
#   fyr(n, z): FyX{r, mw} (an Fx to send at mw) / FyA{xo, mc, x, R} (R the
#     run's answer to hand to x_ans), one fuel unit per request and per
#     answer; an answer that stops the run, FxSkip and FxData end it.
#   vwy(z, k): the run's state for z under continuation k (rl28's vw).
#   fyn(n, z): the answers handed on (= m_steps taken).
#   GY_WS / GY_F (+kzn(fyn(F, z), f, o) == False, rl28's step budget):
#     m_steps(fyn(F, z) + J, vwy(z, K(f, o))) == m_steps(J, vwy(fyr(F, z), K(ksf(..), kso(..))))
#     for K = CxWalk{a, src, f, o, v, off, size, n} (any J more steps: an xg4
#     SE piece) / m_steps(fyn(F, z), ..) == vwy(..) for CxFin{rest, code, line, f, o}.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl28.bend as RL28
import ../../bend2-libs/u64/u64.bend as U64

# The driver
# ----------

type Fy is Type:
  FyX{r: Tar.Fx, mw: Tar.Mw}
  FyA{xo: Tar.Xo, mc: Tar.Mc, x: Tar.Xs, R: Tar.Mr}

def fyr(n: Nat, z: Fy) -> Fy:
  match n, z:
    case 1n+p, FyX{Tar.FxQ{q, xo, mc, x}, mw}:
      fyr(p, FyA{xo, mc, x, Tar.m_answer(q, mw)})
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, False{}}}:
      fyr(p, FyX{Tar.x_ans(mc, xo, x, ans), mw})
    case n2, z2:
      z2

def fyn(n: Nat, z: Fy) -> Nat:
  match n, z:
    case 1n+p, FyX{Tar.FxQ{q, xo, mc, x}, mw}:
      fyn(p, FyA{xo, mc, x, Tar.m_answer(q, mw)})
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, False{}}}:
      1n+fyn(p, FyX{Tar.x_ans(mc, xo, x, ans), mw})
    case n2, z2:
      0n

def vwy(z: Fy, k: Tar.Cx) -> Tar.Mt:
  match z:
    case FyX{r, mw}:
      Tar.m_turn(Tar.x_out(r, k), mw)
    case FyA{xo, mc, x, R}:
      Tar.Mt{Tar.SX{mc, xo, x, k}, R}

# The continuation's spend
# ------------------------

def SPW(f: Nat, +o: U64.U64, -r: Tar.Fx, -a: Array<U32>, -src: Tar.Src, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +hz: {RL28.kz(f, o) == False{} : Bool})
    -> {Tar.x_out(r, Tar.CxWalk{a, src, RL28.kf(f, o), RL28.ko(f, o), v, off, size, n}) == Tar.x_spend_w(f, o, r, a, src, v, off, size, n) : Tar.Go}:
  match f:
    case 0n:
      %Equal.sym(Bool, RL28.kz(0n, o), False{}, hz) : {Tar.x_out(r, Tar.CxWalk{a, src, RL28.kf(0n, o), RL28.ko(0n, o), v, off, size, n}) == Tar.x_park(_, r, Tar.CxWalk{a, src, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), v, off, size, n}) : Tar.Go}
      {==}
    case 1n+p:
      {==}

def SPF(f: Nat, +o: U64.U64, -r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +hz: {RL28.kz(f, o) == False{} : Bool})
    -> {Tar.x_out(r, Tar.CxFin{rest, code, line, RL28.kf(f, o), RL28.ko(f, o)}) == Tar.x_spend_f(f, o, r, rest, code, line) : Tar.Go}:
  match f:
    case 0n:
      %Equal.sym(Bool, RL28.kz(0n, o), False{}, hz) : {Tar.x_out(r, Tar.CxFin{rest, code, line, RL28.kf(0n, o), RL28.ko(0n, o)}) == Tar.x_park(_, r, Tar.CxFin{rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1)}) : Tar.Go}
      {==}
    case 1n+p:
      {==}

# The run
# -------

def GY_WS(F: Nat, z: Fy, -a: Array<U32>, -src: Tar.Src, +fu: Nat, +ou: U64.U64, +v: Bool, +off: U32, +size: U64.U64, +n: U32,
    +hk: {RL28.kzn(fyn(F, z), fu, ou) == False{} : Bool}, +J: Nat)
    -> {Tar.m_steps(Nat.add(fyn(F, z), J), vwy(z, Tar.CxWalk{a, src, fu, ou, v, off, size, n})) == Tar.m_steps(J, vwy(fyr(F, z), Tar.CxWalk{a, src, RL28.ksf(fyn(F, z), fu, ou), RL28.kso(fyn(F, z), fu, ou), v, off, size, n})) : Tar.Mt}:
  match F, z:
    case 0n, z2:
      {==}
    case 1n+p, FyX{Tar.FxQ{q, xo, mc, x}, mw}:
      GY_WS(p, FyA{xo, mc, x, Tar.m_answer(q, mw)}, a, src, fu, ou, v, off, size, n, hk, J)
    case 1n+p, FyX{Tar.FxSkip{x}, mw}:
      {==}
    case 1n+p, FyX{Tar.FxData{x, fd, m}, mw}:
      {==}
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, True{}}}:
      {==}
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, False{}}}:
      -r = Tar.x_ans(mc, xo, x, ans)
      -c = fyn(p, FyX{r, mw})
      +h1 = RL28.ORF1(RL28.kz(fu, ou), RL28.kzn(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), hk)
      +h2 = RL28.ORF2(RL28.kz(fu, ou), RL28.kzn(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), hk)
      %SPW(fu, ou, r, a, src, v, off, size, n, h1) : {Tar.m_steps(Nat.add(c, J), Tar.m_turn(_, mw)) == Tar.m_steps(J, vwy(fyr(p, FyX{r, mw}), Tar.CxWalk{a, src, RL28.ksf(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), RL28.kso(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), v, off, size, n})) : Tar.Mt}
      GY_WS(p, FyX{Tar.x_ans(mc, xo, x, ans), mw}, a, src, RL28.kf(fu, ou), RL28.ko(fu, ou), v, off, size, n, h2, J)

def GY_F(F: Nat, z: Fy, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +fu: Nat, +ou: U64.U64,
    +hk: {RL28.kzn(fyn(F, z), fu, ou) == False{} : Bool})
    -> {Tar.m_steps(fyn(F, z), vwy(z, Tar.CxFin{rest, code, line, fu, ou})) == vwy(fyr(F, z), Tar.CxFin{rest, code, line, RL28.ksf(fyn(F, z), fu, ou), RL28.kso(fyn(F, z), fu, ou)}) : Tar.Mt}:
  match F, z:
    case 0n, z2:
      {==}
    case 1n+p, FyX{Tar.FxQ{q, xo, mc, x}, mw}:
      GY_F(p, FyA{xo, mc, x, Tar.m_answer(q, mw)}, rest, code, line, fu, ou, hk)
    case 1n+p, FyX{Tar.FxSkip{x}, mw}:
      {==}
    case 1n+p, FyX{Tar.FxData{x, fd, m}, mw}:
      {==}
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, True{}}}:
      {==}
    case 1n+p, FyA{xo, mc, x, Tar.Mr{ans, mw, False{}}}:
      -r = Tar.x_ans(mc, xo, x, ans)
      -c = fyn(p, FyX{r, mw})
      +h1 = RL28.ORF1(RL28.kz(fu, ou), RL28.kzn(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), hk)
      +h2 = RL28.ORF2(RL28.kz(fu, ou), RL28.kzn(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), hk)
      %SPF(fu, ou, r, rest, code, line, h1) : {Tar.m_steps(c, Tar.m_turn(_, mw)) == vwy(fyr(p, FyX{r, mw}), Tar.CxFin{rest, code, line, RL28.ksf(c, RL28.kf(fu, ou), RL28.ko(fu, ou)), RL28.kso(c, RL28.kf(fu, ou), RL28.ko(fu, ou))}) : Tar.Mt}
      GY_F(p, FyX{Tar.x_ans(mc, xo, x, ans), mw}, rest, code, line, RL28.kf(fu, ou), RL28.ko(fu, ou), h2)
