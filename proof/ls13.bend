# tar t (run_list), part 13: the run over the archive's members, by
# induction on ms, from a look at a member's head (WHead{t}) to the stop.
# The member step and the end are named hypothesis-shaped types (MS, ES):
# their proofs (rl49 header read + rx chain -> ls9/ls10 tails + ls12
# DEFER0 + rl48 SJ_PAD for MS; rl48 HEAD + rl49 HENDM + ls11 ENDR for ES)
# are separate; RUN only threads them.
#   Lq:   the look's data (fuel f, o; window T, t, n, base, eof; x; OqY's
#         counter k). look(q, .., log) is the Mt at WHead{t} under OqY,
#         ps0 = Ps{w_empty, []}, the standard input.
#   INV(q, inp, S, B):  rl48 SJ of the window for the stream left, t < 512 + n
#         (HEAD's ht), 4 | t (HENDM / MEMB's q), x not root, nothing
#         deferred, na: the input ended or the window is full (n == wcap;
#         bridge-pax's streamed read needs it, as rl53/rl54), extraction on, no global records (rl52 DIRECT's hon/hg),
#         at most B open parents (the member's walk cost is bounded by B).
#   MS(m, t, z, c): from any look with INV for plain(m <> t, z) and lw > c,
#         C steps to a look with INV for plain(t, z), the log grown by
#         rd(m) (QEntry + the data), lw down by at most c.
#   ES(z, E): from any look with INV for plain([], z) = zeros(z) and lw > E,
#         the run stops with the log kept.
#   HYP(ms, cs): one MS per member, member i costing cs[i].
#   RUN: with lw > fs(cs, E) = sum(cs) + E, C steps reach a stopped Mt
#        whose log is reverse(rdall(ms)) ++ log (List.reverse.go): rd per
#        member in archive order, last first (mt_log's order).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls1.bend as L1
import ./ls11.bend as L11
import ./ls12.bend as L12
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

type Lq is Data:
  Lq{f: Nat, o: U64.U64, T: Arr.D.BT, t: U32, n: U32, base: U64.U64, eof: Bool, x: Tar.Xs, k: U32}

def look(q: Lq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  match q:
    case Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x, False{}), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log))

def qlw(q: Lq) -> Nat:
  match q:
    case Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      RL29.lw(f, o)

# x not root, nothing deferred
def xq(+x: Tar.Xs) -> Bool:
  Bool.and(Bool.not(Tar.xs_root(x)), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)))

# on, no global records, at most B open parents
def xv(+x: Tar.Xs, +B: Nat) -> Type:
  Sigma<&1, &1, {Tar.xs_on(x) == True{} : Bool}, hon =>
  Sigma<&1, &1, {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, hg =>
  {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}>>

def INV(q: Lq, +inp: List<&2, U32>, +S: List<&2, U32>, +B: Nat) -> Type:
  match q:
    case Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      Sigma<&1, &1, RL48.SJ(T, t, n, base, eof, inp, S), j =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}, ht =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qt => {U32.to_nat(t) == RL41.dd(qt) : Nat}>, hq =>
      Sigma<&1, &1, {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, na =>
      Sigma<&1, &1, {xq(x) == True{} : Bool}, hx =>
      xv(x, B)>>>>>

# the run from a look: C steps to a stopped Mt, the log
def RT(+ms: List<&2, CE1.Mm>, +q: Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, U32, k2 =>
    L11.STT(k2, L12.ps0(), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), log), Tar.m_steps(C, look(q, inp, out, th, tr, mss, log)))>>

# one member's step from a look to the next
def MST(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +q: Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Lq, q2 =>
  Sigma<&1, &1, {Tar.m_steps(C, look(q, inp, out, th, tr, mss, log)) == look(q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt}, e =>
  Sigma<&1, &1, INV(q2, inp, CE2.plain(t, z), B), i2 =>
  {Nat.is_lt(qlw(q), 1n+Nat.add(c, qlw(q2))) == True{} : Bool}>>>>

def MS(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: Lq -> @+log: List<&2, Fs.Xe> -> @i: INV(q, inp, CE2.plain(Con{m, t}, z), B) -> @+hf: {Nat.is_lt(c, qlw(q)) == True{} : Bool} -> MST(m, t, z, c, B, q, log, inp, out, th, tr, mss)

def ES(+z: Nat, +E: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: Lq -> @+log: List<&2, Fs.Xe> -> @i: INV(q, inp, CE2.plain([], z), B) -> @+hf: {Nat.is_lt(E, qlw(q)) == True{} : Bool} -> RT([], q, log, inp, out, th, tr, mss)

def HYP(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MS(m, t, z, c, B, inp, out, th, tr, mss), s => HYP(t, r, z, B, inp, out, th, tr, mss)>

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
def STEP2(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +C1: Nat, +q2: Lq, +e: {Tar.m_steps(C1, look(q, inp, out, th, tr, mss, log)) == look(q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt},
    r: RT(t, q2, Con{CE1.rd(m), log}, inp, out, th, tr, mss)) -> RT(Con{m, t}, q, log, inp, out, th, tr, mss):
  match r:
    case (+C2, r1):
      match r1:
        case (+k2, s):
          (Nat.add(C1, C2), (k2, L11.END.a(Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th, tr, mss, log)), Tar.m_steps(C2, look(q2, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
            k2, L12.ps0(), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(t), Con{CE1.rd(m), log}),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th, tr, mss, log)), Tar.m_steps(C2, Tar.m_steps(C1, look(q, inp, out, th, tr, mss, log))), Tar.m_steps(C2, look(q2, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
              L1.MS_ADD(C1, C2, look(q, inp, out, th, tr, mss, log)),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C2, y), Tar.m_steps(C1, look(q, inp, out, th, tr, mss, log)), look(q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}), e)),
            s)))

def STEP(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +R: Nat, +q: Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    mst: MST(m, t, z, c, B, q, log, inp, out, th, tr, mss), +hf: {Nat.is_lt(Nat.add(c, R), qlw(q)) == True{} : Bool},
    k: @+q2: Lq -> @+log2: List<&2, Fs.Xe> -> @i2: INV(q2, inp, CE2.plain(t, z), B) -> @+hf2: {Nat.is_lt(R, qlw(q2)) == True{} : Bool} -> RT(t, q2, log2, inp, out, th, tr, mss))
    -> RT(Con{m, t}, q, log, inp, out, th, tr, mss):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (+e, m3):
              match m3:
                case (i2, +d):
                  STEP2(m, t, q, log, inp, out, th, tr, mss, C1, q2, e,
                    k(q2, Con{CE1.rd(m), log}, i2, SND(c, R, qlw(q), qlw(q2), hf, d)))

def RUN(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +E: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +q: Lq, +log: List<&2, Fs.Xe>, H: HYP(ms, cs, z, B, inp, out, th, tr, mss), es: ES(z, E, B, inp, out, th, tr, mss),
    i: INV(q, inp, CE2.plain(ms, z), B), +hf: {Nat.is_lt(fs(cs, E), qlw(q)) == True{} : Bool}) -> RT(ms, q, log, inp, out, th, tr, mss):
  match ms, cs:
    case Nil{}, Nil{}:
      es(q, log, i, hf)
    case Nil{}, Con{c, r}:
      match H:
    case Con{m, t}, Nil{}:
      match H:
    case Con{+m, +t}, Con{+c, +r}:
      match H:
        case (s, hr):
          STEP(m, t, z, c, B, fs(r, E), q, log, inp, out, th, tr, mss,
            s(q, log, i, FST(c, fs(r, E), qlw(q), hf)), hf,
            q2 => log2 => i2 => hf2 => RUN(t, r, z, E, B, inp, out, th, tr, mss, q2, log2, hr, es, i2, hf2))
