# bridge-real, layer 79: rl53 RUN with the world's frame threaded. The
# root branch's member steps need the model world's accounts (ids_ok's "no
# account named ''") and every member step needs to know whether the world
# is root; rl53 MS's X is arbitrary, so neither is known there. The frame
# fr(W) = (users, groups, is_root) is the same at every state of the run
# (each tame member only mk's / addkid's: rl21 *_MK / *_ADD).
#   Fr / fr(W): the frame.  FRMK / FRADD: mk and addkid keep it.
#   MSF(m, t, z, c, U, F0, ..): rl53 MS with hw: fr(xw X) == F0.
#   PRS(m): fr(xw(x_ent(rd m, X))) == fr(xw X) for X with rd m tame there.
#   HYPF(ms, cs, z, U, F0, ..): one (MSF, PRS) per member.
#   RUNF: rl53 RUN over HYPF with hw at the start: RL53.RT.
#   MSFM(ms): rl53 MS gives MSF (a step that needs no frame).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl21.bend as RL21
import ./rl53.bend as RL53
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ../small.bend as SM
import ../../bend2-libs/proof-kit/array.bend as Arr

type Fr is Data:
  Fr{us: List<&2, Fs.Acct>, gs: List<&2, Fs.Acct>, r: Bool}

def fr(+W: Fs.World) -> Fr:
  Fr{Fs.users(W), Fs.groups(W), M.is_root(W)}

def fr_us(f: Fr) -> List<&2, Fs.Acct>:
  match f:
    case Fr{us, gs, r}:
      us

def fr_gs(f: Fr) -> List<&2, Fs.Acct>:
  match f:
    case Fr{us, gs, r}:
      gs

def fr_r(f: Fr) -> Bool:
  match f:
    case Fr{us, gs, r}:
      r

# three equalities give the frame's
def FR3(+W: Fs.World, +V: Fs.World, +eu: {Fs.users(W) == Fs.users(V) : List<&2, Fs.Acct>}, +eg: {Fs.groups(W) == Fs.groups(V) : List<&2, Fs.Acct>},
    +er: {M.is_root(W) == M.is_root(V) : Bool}) -> {fr(W) == fr(V) : Fr}:
  +e1 = Equal.cong(List<&2, Fs.Acct>, Fr, y => Fr{y, Fs.groups(W), M.is_root(W)}, Fs.users(W), Fs.users(V), eu)
  +e2 = Equal.cong(List<&2, Fs.Acct>, Fr, y => Fr{Fs.users(V), y, M.is_root(W)}, Fs.groups(W), Fs.groups(V), eg)
  +e3 = Equal.cong(Bool, Fr, y => Fr{Fs.users(V), Fs.groups(V), y}, M.is_root(W), M.is_root(V), er)
  Equal.trans(Fr, fr(W), Fr{Fs.users(V), Fs.groups(W), M.is_root(W)}, fr(V), e1,
    Equal.trans(Fr, Fr{Fs.users(V), Fs.groups(W), M.is_root(W)}, Fr{Fs.users(V), Fs.groups(V), M.is_root(W)}, fr(V), e2, e3))

def FRMK(+w: Fs.World, +d: Nat, +c: String, +n: Fs.Node) -> {fr(F4.mk(w, d, c, n)) == fr(w) : Fr}:
  FR3(F4.mk(w, d, c, n), w, RL21.USERS_MK(w, d, c, n), RL21.GROUPS_MK(w, d, c, n), RL21.ROOT_MK(w, d, c, n))

def FRADD(+w: Fs.World, +d: Nat, +c: String, +i: Nat) -> {fr(M.addkid(w, d, c, i)) == fr(w) : Fr}:
  FR3(M.addkid(w, d, c, i), w, RL21.USERS_ADD(w, d, c, i), RL21.GROUPS_ADD(w, d, c, i), RL21.ROOT_ADD(w, d, c, i))

# the frame's parts
def FRU(+W: Fs.World, +F0: Fr, +h: {fr(W) == F0 : Fr}) -> {Fs.users(W) == fr_us(F0) : List<&2, Fs.Acct>}:
  Equal.cong(Fr, List<&2, Fs.Acct>, y => fr_us(y), fr(W), F0, h)

def FRG(+W: Fs.World, +F0: Fr, +h: {fr(W) == F0 : Fr}) -> {Fs.groups(W) == fr_gs(F0) : List<&2, Fs.Acct>}:
  Equal.cong(Fr, List<&2, Fs.Acct>, y => fr_gs(y), fr(W), F0, h)

def FRR(+W: Fs.World, +F0: Fr, +h: {fr(W) == F0 : Fr}) -> {M.is_root(W) == fr_r(F0) : Bool}:
  Equal.cong(Fr, Bool, y => fr_r(y), fr(W), F0, h)

# The run with the frame
# ----------------------

def MSF(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +U: Nat, +F0: Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  @+q: RL53.Lx -> @+X: M.Xs -> @i: RL53.INV(q, inp, CE2.plain(Con{m, t}, z), X) ->
  @+tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool} ->
  @+fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.x_one(CE1.rd(m)), RL53.dresX(X))), U) == True{} : Bool} ->
  @+hf: {Nat.is_lt(c, RL53.qlw(q)) == True{} : Bool} ->
  @+hw: {fr(F6.xw(X)) == F0 : Fr} -> RL53.MST(m, t, z, c, q, X, inp, out, th)

def PRS(+m: CE1.Mm) -> Type:
  @+X: M.Xs -> @+tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool} -> {fr(F6.xw(M.x_ent(CE1.rd(m), X))) == fr(F6.xw(X)) : Fr}

def HYPF(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +U: Nat, +F0: Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MSF(m, t, z, c, U, F0, inp, out, th), s => Sigma<&1, &1, PRS(m), p => HYPF(t, r, z, U, F0, inp, out, th)>>

# a step that needs no frame
def MSFM(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +U: Nat, +F0: Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    s: RL53.MS(m, t, z, c, U, inp, out, th)) -> MSF(m, t, z, c, U, F0, inp, out, th):
  q => X => i => tm => fb => hf => hw => s(q, X, i, tm, fb, hf)

def RUNF(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +U: Nat, +F0: Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +q: RL53.Lx, +X: M.Xs, H: HYPF(ms, cs, z, U, F0, inp, out, th), es: RL53.ES(z, U, inp, out, th),
    i: RL53.INV(q, inp, CE2.plain(ms, z), X), +ta: {F39.tame_all(CE2.rdall(ms), X) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(RL53.fs(cs, 8n), RL53.qfc(q)), RL53.qlw(q)) == True{} : Bool},
    +hw: {fr(F6.xw(X)) == F0 : Fr}) -> RL53.RT(ms, q, X, inp, out, th):
  match ms, cs:
    case Nil{}, Nil{}:
      es(q, X, i, fb, hf)
    case Nil{}, Con{c, r}:
      match H:
    case Con{m, t}, Nil{}:
      match H:
    case Con{+m, +t}, Con{+c, +r}:
      match H:
        case (s, h1):
          match h1:
            case (p, hr):
              +tm = Arr.BP.and.l(F39.tame_e(CE1.rd(m), F6.xw(X)), F39.tame_all(CE2.rdall(t), M.x_ent(CE1.rd(m), X)), ta)
              +tr = Arr.BP.and.r(F39.tame_e(CE1.rd(m), F6.xw(X)), F39.tame_all(CE2.rdall(t), M.x_ent(CE1.rd(m), X)), ta)
              +hw2 = Equal.trans(Fr, fr(F6.xw(M.x_ent(CE1.rd(m), X))), fr(F6.xw(X)), F0, p(X, tm), hw)
              RL53.STEP(m, t, z, c, RL53.fs(r, 8n), U, q, X, inp, out, th,
                s(q, X, i, tm, RL53.FB1(RL53.qfl(q), SM.x_one(CE1.rd(m)), SM.xfd_go(CE2.rdall(t)), RL53.dresX(X), U, fb), RL53.FST3(c, RL53.fs(r, 8n), RL53.qfc(q), RL53.qlw(q), hf), hw), hf, fb,
                q2 => i2 => fb2 => hf2 => RUNF(t, r, z, U, F0, inp, out, th, q2, M.x_ent(CE1.rd(m), X), hr, es, i2, tr, fb2, hf2, hw2))

# XR's world
def XRW(+X: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, r: F6.XR(X, W, dfs)) -> {F6.xw(X) == W : Fs.World}:
  match r:
    case (+hw, +hd):
      hw
