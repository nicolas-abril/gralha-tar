# tar t (run_list), part 1: the run's glue, for any oracle. run_list's
# run starts at S0(B, gz) (QWho, SXWho{gz, False, "-"}, OqY, w_empty, stdin
# B). LSTOP: it stops within its depth (tm3's STOPS: the potential reads
# the state only, so tar_total's step lemma covers OqY's answers too;
# SXWho's potential 2 + 4 yq(gz) is below 4 + 4 yq(gz) < 2^xdepth). RUNEQ:
# a run that stops within depth d ends at any stopped state some number
# of single steps reaches (cl2's REC: 2^d + C steps are C steps after the
# run's end, a stopped state stays). LIST: so run_list(B, gz) is the log
# of any stopped T with m_steps(C, S0(B, gz)) == T: the lockstep proofs
# name C, never 2^112.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ./tm1.bend as T1
import ./tm2.bend as W
import ./tm3.bend as Tm
import ./cl2.bend as C2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# run_list's first state
def S0(+B: List<&2, U32>, +gz: Bool) -> Tar.Mt:
  Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, False{}, "-"}}, Tar.mw_new(Tar.OqY{0}, Tar.w_empty(), B, 1))

# it stops within xdepth_in(B)
def LSTOP(+B: List<&2, U32>, +gz: Bool) -> {Tar.mt_stop(Tar.m_run(Tar.xdepth_in(B), S0(B, gz))) == True{} : Bool}:
  +G = T1.pw(Tar.xdepth_in(B))
  +h4 = Tm.HB(B, gz)
  +h3 = W.LTP(3n+W.qd(W.yq(gz)), G, h4)
  +h2 = W.LTP(2n+W.qd(W.yq(gz)), G, h3)
  Tm.STOPS(Tar.xdepth_in(B), S0(B, gz), 2n+W.qd(W.yq(gz)), {==}, {==}, h2)

# a stopped state stays, any number of steps
def MSY(n: Nat, y: Tar.Mt, h: {Tar.mt_stop(y) == True{} : Bool}) -> {Tar.m_steps(n, y) == y : Tar.Mt}:
  match y:
    case Tar.Mt{st, Tar.Mr{ans, mw, s}}:
      match s:
        case True{}:
          C2.STAY(n, st, ans, mw)
        case False{}:
          Arr.C1.Bool.clash.ft({Tar.m_steps(n, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == Tar.Mt{st, Tar.Mr{ans, mw, False{}}} : Tar.Mt}, h)

# a + b steps are b steps after a (rl29's, copied: rl29 imports the fs driver)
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
                  Equal.sym(Tar.Mt, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, C2.STAY(b, st, ans, mw))
                case False{}:
                  MS_ADD(p, b, Tar.m_turn(Tar.step(st, ans), mw))

def HY(+d: Nat, -t: Tar.Mt, -y: Tar.Mt, +e1: {Tar.m_run(d, t) == y : Tar.Mt}, hs: {Tar.mt_stop(Tar.m_run(d, t)) == True{} : Bool}) -> {Tar.mt_stop(y) == True{} : Bool}:
  %e1 : {Tar.mt_stop(_) == True{} : Bool}
  hs

# y == T, from y's C steps (itself, y stopped) and T's 2^d (itself)
def YT(+d: Nat, -t: Tar.Mt, +C: Nat, T: Tar.Mt, -y: Tar.Mt, +sy: {Tar.m_steps(C, y) == y : Tar.Mt}, +gc: {Tar.m_steps(Nat.add(C2.pw(d), C), t) == Tar.m_steps(C, y) : Tar.Mt}, ma: {Tar.m_steps(Nat.add(C, C2.pw(d)), t) == Tar.m_steps(C2.pw(d), Tar.m_steps(C, t)) : Tar.Mt}, +e: {Tar.m_steps(C, t) == T : Tar.Mt}, hT: {Tar.mt_stop(T) == True{} : Bool}) -> {y == T : Tar.Mt}:
  %sy : {_ == T : Tar.Mt}
  %gc : {_ == T : Tar.Mt}
  %Nt.add.comm(C, C2.pw(d)) : {Tar.m_steps(_, t) == T : Tar.Mt}
  %Equal.sym(Tar.Mt, Tar.m_steps(Nat.add(C, C2.pw(d)), t), Tar.m_steps(C2.pw(d), Tar.m_steps(C, t)), ma) : {_ == T : Tar.Mt}
  %Equal.sym(Tar.Mt, Tar.m_steps(C, t), T, e) : {Tar.m_steps(C2.pw(d), _) == T : Tar.Mt}
  MSY(C2.pw(d), T, hT)

def RUNEQ.k(+d: Nat, -t: Tar.Mt, +C: Nat, T: Tar.Mt, y: Tar.Mt, +e1: {Tar.m_run(d, t) == y : Tar.Mt}, g: @b: Nat -> {Tar.m_steps(Nat.add(C2.pw(d), b), t) == Tar.m_steps(b, y) : Tar.Mt}, ma: {Tar.m_steps(Nat.add(C, C2.pw(d)), t) == Tar.m_steps(C2.pw(d), Tar.m_steps(C, t)) : Tar.Mt}, +e: {Tar.m_steps(C, t) == T : Tar.Mt}, hT: {Tar.mt_stop(T) == True{} : Bool}, hs: {Tar.mt_stop(Tar.m_run(d, t)) == True{} : Bool}) -> {Tar.m_run(d, t) == T : Tar.Mt}:
  +sy = MSY(C, y, HY(d, t, y, e1, hs))
  %Equal.sym(Tar.Mt, Tar.m_run(d, t), y, e1) : {_ == T : Tar.Mt}
  YT(d, t, C, T, y, sy, g(C), ma, e, hT)

# a run that stops within depth d ends at the stopped state T its C
# single steps reach
def RUNEQ(+d: Nat, -t: Tar.Mt, +C: Nat, T: Tar.Mt, r: C2.RS(d, t), ma: {Tar.m_steps(Nat.add(C, C2.pw(d)), t) == Tar.m_steps(C2.pw(d), Tar.m_steps(C, t)) : Tar.Mt}, +e: {Tar.m_steps(C, t) == T : Tar.Mt}, hT: {Tar.mt_stop(T) == True{} : Bool}, hs: {Tar.mt_stop(Tar.m_run(d, t)) == True{} : Bool}) -> {Tar.m_run(d, t) == T : Tar.Mt}:
  match r:
    case (y, r2):
      match r2:
        case (+e1, g):
          RUNEQ.k(d, t, C, T, y, e1, g, ma, e, hT, hs)

def LOGEQ(-a: Tar.Mt, -b: Tar.Mt, e: {a == b : Tar.Mt}) -> {Tar.mt_log(a) == Tar.mt_log(b) : List<&2, Fs.Xe>}:
  %Equal.sym(Tar.Mt, a, b, e) : {Tar.mt_log(_) == Tar.mt_log(b) : List<&2, Fs.Xe>}
  {==}

# tar t's list is the log of any stopped state its run reaches
def LIST(+B: List<&2, U32>, +gz: Bool, +C: Nat, T: Tar.Mt, +e: {Tar.m_steps(C, S0(B, gz)) == T : Tar.Mt}, hT: {Tar.mt_stop(T) == True{} : Bool}) -> {Tar.run_list(B, gz) == Tar.mt_log(T) : List<&2, Fs.Xe>}:
  +d = Tar.xdepth_in(B)
  LOGEQ(Tar.m_run(d, S0(B, gz)), T, RUNEQ(d, S0(B, gz), C, T, C2.REC(d, S0(B, gz)), MS_ADD(C, C2.pw(d), S0(B, gz)), e, hT, LSTOP(B, gz)))
