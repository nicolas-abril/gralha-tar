# bridge-real, layer 53: tar x's run over the archive's members, by
# induction on ms, from a look at a member's head (WHead{t}) on the
# standard input (OqM) to the stop, against the model's fs_apply. The
# member step and the end are named hypothesis-shaped types (MS, ES):
# their proofs (rl52 DIRECT / bridge-pax's streamed path -> rl51 XQE, the
# fs layer per kind (rl24 MEM_* via rl28 GXE_W), rl36 FIRST + rl46 DL,
# rl48 SJ_WJ / SJ_PAD for MS; rl48 HEAD + rl49 HENDM + the end pass rl32
# FIN_L for ES) are separate; RUN only threads them (ls13's twin for tar t).
#   Lx:   the look's data (fuel f, o; window T, t, n, base, eof; x; the
#         Mw's ps, trace, mutations and log). look(q, inp, out, th) is the
#         Mt at WHead{t} under OqM, the standard input.
#   INV(q, inp, S, X): rl48 SJ for the stream left S, t < 512 + n (HEAD's
#         ht), 4 | t, na: the input ended or the window is full (n ==
#         wcap; bridge-pax's BAD case needs it), rl4 RX(x, ps, X) (x and the world match the model
#         state X), and xq(x): extraction on, no global records.
#   MS(m, t, z, c): from any look with INV for plain(m <> t, z) at X and
#         lw > c, C steps to a look with INV for plain(t, z) at
#         M.x_ent(rd(m), X), lw down by at most c.
#   ES(z, E): from any look with INV for zeros(z) at X and lw > E, the run
#         stops with the world ps_w(xs_fin(X)).
#   HYP(ms, cs): one MS per member, member i costing cs[i].
#   RUN: with lw > fs(cs, E), C steps reach a stopped Mt whose world is
#         M.ps_w(M.xs_fin(M.x_all(rdall(ms), X))) (fs_apply's fold).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl4.bend as RL4
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

type Lx is Data:
  Lx{f: Nat, o: U64.U64, T: Arr.D.BT, t: U32, n: U32, base: U64.U64, eof: Bool, x: Tar.Xs, ps: M.Ps, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>}

def look(q: Lx, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Tar.Mt:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x, False{}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})

def qlw(q: Lx) -> Nat:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      RL29.lw(f, o)

# extraction on, no global records
def xq(+x: Tar.Xs) -> Bool:
  Bool.and(Tar.xs_on(x), List.is_empty(&2, Tar.Kv, Tar.xs_gk(x)))

def INV(q: Lx, +inp: List<&2, U32>, +S: List<&2, U32>, +X: M.Xs) -> Type:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      Sigma<&1, &1, RL48.SJ(T, t, n, base, eof, inp, S), j =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}, ht =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qt => {U32.to_nat(t) == RL41.dd(qt) : Nat}>, hq =>
      Sigma<&1, &1, {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, na =>
      Sigma<&1, &1, RL4.RX(x, ps, X), rx =>
      {xq(x) == True{} : Bool}>>>>>

# the world tar x leaves: fs_apply's, from X on over the entries
def xw(+es: List<&2, Fs.Xe>, +X: M.Xs) -> Fs.World:
  M.ps_w(M.xs_fin(M.x_all(es, X)))

# the run from a look: C steps to a stopped Mt with the model's world
def RT(+ms: List<&2, CE1.Mm>, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  Sigma<&1, &1, Nat, C =>
  Sigma<&1, &1, {Tar.mt_world(Tar.m_steps(C, look(q, inp, out, th))) == xw(CE2.rdall(ms), X) : Fs.World}, w =>
  {Tar.mt_stop(Tar.m_steps(C, look(q, inp, out, th))) == True{} : Bool}>>

# one member's step from a look to the next
def MST(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Lx, q2 =>
  Sigma<&1, &1, {Tar.m_steps(C, look(q, inp, out, th)) == look(q2, inp, out, th) : Tar.Mt}, e =>
  Sigma<&1, &1, INV(q2, inp, CE2.plain(t, z), M.x_ent(CE1.rd(m), X)), i2 =>
  {Nat.is_lt(qlw(q), 1n+Nat.add(c, qlw(q2))) == True{} : Bool}>>>>

def MS(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  @+q: Lx -> @+X: M.Xs -> @i: INV(q, inp, CE2.plain(Con{m, t}, z), X) -> @+hf: {Nat.is_lt(c, qlw(q)) == True{} : Bool} -> MST(m, t, z, c, q, X, inp, out, th)

def ES(+z: Nat, +E: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  @+q: Lx -> @+X: M.Xs -> @i: INV(q, inp, CE2.plain([], z), X) -> @+hf: {Nat.is_lt(E, qlw(q)) == True{} : Bool} -> RT([], q, X, inp, out, th)

def HYP(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MS(m, t, z, c, inp, out, th), s => HYP(t, r, z, inp, out, th)>

# the fuel the run needs: the members' costs, then E
def fs(cs: List<&2, Nat>, +E: Nat) -> Nat:
  match cs:
    case Nil{}:
      E
    case Con{c, r}:
      Nat.add(c, fs(r, E))

# c + R < L gives c < L
def FST(+c: Nat, +R: Nat, +L: Nat, +h: {Nat.is_lt(Nat.add(c, R), L) == True{} : Bool}) -> {Nat.is_lt(c, L) == True{} : Bool}:
  Nt.lt.k(R, c, L, Nt.lt.sub(Nat.add(R, c), Nat.add(c, R), L, Nt.add.comm(R, c), h))

# c + R < L <= c + L2 gives R < L2
def SND(+c: Nat, +R: Nat, +L: Nat, +L2: Nat, +h: {Nat.is_lt(Nat.add(c, R), L) == True{} : Bool}, +d: {Nat.is_lt(L, 1n+Nat.add(c, L2)) == True{} : Bool}) -> {Nat.is_lt(R, L2) == True{} : Bool}:
  Nt.lt.addl.inv(c, R, L2, Nt.lt.le(L, Nat.add(c, R), Nat.add(c, L2), h, d))

# the member's steps, then the rest's run
def STEP2(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +C1: Nat, +q2: Lx, +e: {Tar.m_steps(C1, look(q, inp, out, th)) == look(q2, inp, out, th) : Tar.Mt},
    r: RT(t, q2, M.x_ent(CE1.rd(m), X), inp, out, th)) -> RT(Con{m, t}, q, X, inp, out, th):
  match r:
    case (+C2, r1):
      match r1:
        case (+ew, +es):
          +eS = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, Tar.m_steps(C1, look(q, inp, out, th))), Tar.m_steps(C2, look(q2, inp, out, th)),
            RL29.MS_ADD(C1, C2, look(q, inp, out, th)),
            Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C2, y), Tar.m_steps(C1, look(q, inp, out, th)), look(q2, inp, out, th), e))
          +ew2 = Equal.trans(Fs.World, Tar.mt_world(Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th))), Tar.mt_world(Tar.m_steps(C2, look(q2, inp, out, th))), xw(CE2.rdall(t), M.x_ent(CE1.rd(m), X)),
            Equal.cong(Tar.Mt, Fs.World, y => Tar.mt_world(y), Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, look(q2, inp, out, th)), eS), ew)
          +es2 = Equal.trans(Bool, Tar.mt_stop(Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th))), Tar.mt_stop(Tar.m_steps(C2, look(q2, inp, out, th))), True{},
            Equal.cong(Tar.Mt, Bool, y => Tar.mt_stop(y), Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, look(q2, inp, out, th)), eS), es)
          (Nat.add(C1, C2), (ew2, es2))

def STEP(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +R: Nat, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    mst: MST(m, t, z, c, q, X, inp, out, th), +hf: {Nat.is_lt(Nat.add(c, R), qlw(q)) == True{} : Bool},
    k: @+q2: Lx -> @i2: INV(q2, inp, CE2.plain(t, z), M.x_ent(CE1.rd(m), X)) -> @+hf2: {Nat.is_lt(R, qlw(q2)) == True{} : Bool} -> RT(t, q2, M.x_ent(CE1.rd(m), X), inp, out, th))
    -> RT(Con{m, t}, q, X, inp, out, th):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (+e, m3):
              match m3:
                case (i2, +d):
                  STEP2(m, t, q, X, inp, out, th, C1, q2, e, k(q2, i2, SND(c, R, qlw(q), qlw(q2), hf, d)))

def RUN(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +E: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +q: Lx, +X: M.Xs, H: HYP(ms, cs, z, inp, out, th), es: ES(z, E, inp, out, th),
    i: INV(q, inp, CE2.plain(ms, z), X), +hf: {Nat.is_lt(fs(cs, E), qlw(q)) == True{} : Bool}) -> RT(ms, q, X, inp, out, th):
  match ms, cs:
    case Nil{}, Nil{}:
      es(q, X, i, hf)
    case Nil{}, Con{c, r}:
      match H:
    case Con{m, t}, Nil{}:
      match H:
    case Con{+m, +t}, Con{+c, +r}:
      match H:
        case (s, hr):
          STEP(m, t, z, c, fs(r, E), q, X, inp, out, th,
            s(q, X, i, FST(c, fs(r, E), qlw(q), hf)), hf,
            q2 => i2 => hf2 => RUN(t, r, z, E, inp, out, th, q2, M.x_ent(CE1.rd(m), X), hr, es, i2, hf2))
