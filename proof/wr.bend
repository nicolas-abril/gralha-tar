# walk run: ls13's run over the members (RT, MST, MS, ES, HYP, STEP2,
# STEP, RUN) proved once for either plain source rs (as wk0's sink and wks'
# source: a closed Data sum, a function-typed kit being linear):
#   RsI{}            the standard input: the look and INV are ls13's (look,
#                    INV), the world ls12 ps0();
#   RsF{F, AB, ip}   the archive file F holding AB, read by QPreadIn: lf13's
#                    (lookF, INVF), the world lf12 ps0F(F, AB).
# look / INV / ps dispatch on rs (so at an instance they ARE the instance's
# by computation, at any q). The rest is ls13's text over rs (the window
# source src(rs, base, eof) as a wks Sr is wkr's).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ls1.bend as L1
import ./ls11.bend as L11
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./lf12.bend as LF12
import ./lf13.bend as LF13

# The run's source
# ----------------

type Rs is Data:
  RsI{}
  RsF{F: String, AB: List<&2, U32>, ip: U32}

def look(+rs: Rs, q: L13.Lq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  match rs:
    case RsI{}:
      L13.look(q, inp, out, th, tr, mss, log)
    case RsF{F, AB, ip}:
      LF13.lookF(q, F, AB, ip, inp, out, th, tr, mss, log)

def INV(+rs: Rs, q: L13.Lq, +inp: List<&2, U32>, +S: List<&2, U32>, +B: Nat) -> Type:
  match rs:
    case RsI{}:
      L13.INV(q, inp, S, B)
    case RsF{F, AB, ip}:
      LF13.INVF(q, F, AB, ip, inp, S, B)

def ps(+rs: Rs) -> M.Ps:
  match rs:
    case RsI{}:
      L12.ps0()
    case RsF{F, AB, ip}:
      LF12.ps0F(F, AB)


# The run
# -------

# the run from a look: C steps to a stopped Mt, the log
def RT(+rs: Rs, +ms: List<&2, CE1.Mm>, +q: L13.Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, U32, k2 =>
    L11.STT(k2, ps(rs), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), log), Tar.m_steps(C, look(rs, q, inp, out, th, tr, mss, log)))>>

# one member's step from a look to the next
def MST(+rs: Rs, +m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, L13.Lq, q2 =>
  Sigma<&1, &1, {Tar.m_steps(C, look(rs, q, inp, out, th, tr, mss, log)) == look(rs, q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt}, e =>
  Sigma<&1, &1, INV(rs, q2, inp, CE2.plain(t, z), B), i2 =>
  {Nat.is_lt(L13.qlw(q), 1n+Nat.add(c, L13.qlw(q2))) == True{} : Bool}>>>>

def MS(+rs: Rs, +m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: L13.Lq -> @+log: List<&2, Fs.Xe> -> @i: INV(rs, q, inp, CE2.plain(Con{m, t}, z), B) -> @+hf: {Nat.is_lt(c, L13.qlw(q)) == True{} : Bool} -> MST(rs, m, t, z, c, B, q, log, inp, out, th, tr, mss)

def ES(+rs: Rs, +z: Nat, +E: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: L13.Lq -> @+log: List<&2, Fs.Xe> -> @i: INV(rs, q, inp, CE2.plain([], z), B) -> @+hf: {Nat.is_lt(E, L13.qlw(q)) == True{} : Bool} -> RT(rs, [], q, log, inp, out, th, tr, mss)

def HYP(+rs: Rs, ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MS(rs, m, t, z, c, B, inp, out, th, tr, mss), s => HYP(rs, t, r, z, B, inp, out, th, tr, mss)>

# the member's steps, then the rest's run
def STEP2(+rs: Rs, +m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: L13.Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +C1: Nat, +q2: L13.Lq, +e: {Tar.m_steps(C1, look(rs, q, inp, out, th, tr, mss, log)) == look(rs, q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt},
    r: RT(rs, t, q2, Con{CE1.rd(m), log}, inp, out, th, tr, mss)) -> RT(rs, Con{m, t}, q, log, inp, out, th, tr, mss):
  match r:
    case (+C2, r1):
      match r1:
        case (+k2, s):
          (Nat.add(C1, C2), (k2, L11.END.a(Tar.m_steps(Nat.add(C1, C2), look(rs, q, inp, out, th, tr, mss, log)), Tar.m_steps(C2, look(rs, q2, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
            k2, ps(rs), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(t), Con{CE1.rd(m), log}),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), look(rs, q, inp, out, th, tr, mss, log)), Tar.m_steps(C2, Tar.m_steps(C1, look(rs, q, inp, out, th, tr, mss, log))), Tar.m_steps(C2, look(rs, q2, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
              L1.MS_ADD(C1, C2, look(rs, q, inp, out, th, tr, mss, log)),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C2, y), Tar.m_steps(C1, look(rs, q, inp, out, th, tr, mss, log)), look(rs, q2, inp, out, th, tr, mss, Con{CE1.rd(m), log}), e)),
            s)))

def STEP(+rs: Rs, +m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +R: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    mst: MST(rs, m, t, z, c, B, q, log, inp, out, th, tr, mss), +hf: {Nat.is_lt(Nat.add(c, R), L13.qlw(q)) == True{} : Bool},
    k: @+q2: L13.Lq -> @+log2: List<&2, Fs.Xe> -> @i2: INV(rs, q2, inp, CE2.plain(t, z), B) -> @+hf2: {Nat.is_lt(R, L13.qlw(q2)) == True{} : Bool} -> RT(rs, t, q2, log2, inp, out, th, tr, mss))
    -> RT(rs, Con{m, t}, q, log, inp, out, th, tr, mss):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (+e, m3):
              match m3:
                case (i2, +d):
                  STEP2(rs, m, t, q, log, inp, out, th, tr, mss, C1, q2, e,
                    k(q2, Con{CE1.rd(m), log}, i2, L13.SND(c, R, L13.qlw(q), L13.qlw(q2), hf, d)))

def RUN(+rs: Rs, ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +E: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +q: L13.Lq, +log: List<&2, Fs.Xe>, H: HYP(rs, ms, cs, z, B, inp, out, th, tr, mss), es: ES(rs, z, E, B, inp, out, th, tr, mss),
    i: INV(rs, q, inp, CE2.plain(ms, z), B), +hf: {Nat.is_lt(L13.fs(cs, E), L13.qlw(q)) == True{} : Bool}) -> RT(rs, ms, q, log, inp, out, th, tr, mss):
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
          STEP(rs, m, t, z, c, B, L13.fs(r, E), q, log, inp, out, th, tr, mss,
            s(q, log, i, L13.FST(c, L13.fs(r, E), L13.qlw(q), hf)), hf,
            q2 => log2 => i2 => hf2 => RUN(rs, t, r, z, E, B, inp, out, th, tr, mss, q2, log2, hr, es, i2, hf2))
