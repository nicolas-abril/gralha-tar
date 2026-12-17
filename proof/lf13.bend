# tar t of an archive FILE, part 13: ls13's run over the members for the
# file source under OqY: the look reads CFile{n, base, fsize(AB), ip} (the
# archive file F holding the bytes AB, read by QPreadIn from inp, which
# INVF pins to AB) in the world LF12.ps0F(F, AB). RT/MST/MS/ES/HYP/STEP2/
# STEP/RUN are ls13's text (made by x6's mk_lf13.py) with the file context
# (F, AB, ip) before inp, out, th; ls13's Lq, qlw, xq, xv, fs, FST, SND are
# reused (q's eof field is pinned to XF4.eof(fsize AB, base, n)).
#   lookF(q, F, AB, ip, inp, ..): the Mt at WHead{t} over CFile{n, base,
#     fsize(AB), ip}, Mw{OqY{k}, ps0F(F, AB), inp, ..}.
#   INVF(q, F, AB, ip, inp, S, B): xf12 SJF(T, t, n, base, fsize AB, AB, S)
#     (it carries na), eof == XF4.eof, t < 512 + n, 4 | t, xq(x), xv(x, B),
#     inp == AB.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls1.bend as L1
import ./ls11.bend as L11
import ./ls13.bend as L13
import ./lf12.bend as LF12
import ./xf4.bend as XF4
import ./xf12.bend as XF12
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

def lookF(q: L13.Lq, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  match q:
    case L13.Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.len64(AB, U64.U64{0, 0}), ip}}, x, False{}), CE3.mwy(k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log))

def INVF(q: L13.Lq, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +S: List<&2, U32>, +B: Nat) -> Type:
  match q:
    case L13.Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      Sigma<&1, &1, XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, S), j =>
      Sigma<&1, &1, {eof == XF4.eof(Tar.len64(AB, U64.U64{0, 0}), base, n) : Bool}, he =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}, ht =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qt => {U32.to_nat(t) == RL41.dd(qt) : Nat}>, hq =>
      Sigma<&1, &1, {L13.xq(x) == True{} : Bool}, hx =>
      Sigma<&1, &1, L13.xv(x, B), hv =>
      {inp == AB : List<&2, U32>}>>>>>>

# the run from a look: C steps to a stopped Mt, the log
def RT(+ms: List<&2, CE1.Mm>, +q: L13.Lq, +log: List<&2, Fs.Xe>, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, U32, k2 =>
    L11.STT(k2, LF12.ps0F(F, AB), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), log), Tar.m_steps(C, lookF(q, F, AB, ip, inp, out, th, tr, mss, log)))>>

# one member's step from a look to the next
def MST(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, L13.Lq, q2 =>
  Sigma<&1, &1, {Tar.m_steps(C, lookF(q, F, AB, ip, inp, out, th, tr, mss, log)) == lookF(q2, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt}, e =>
  Sigma<&1, &1, INVF(q2, F, AB, ip, inp, CE2.plain(t, z), B), i2 =>
  {Nat.is_lt(L13.qlw(q), 1n+Nat.add(c, L13.qlw(q2))) == True{} : Bool}>>>>

def MS(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: L13.Lq -> @+log: List<&2, Fs.Xe> -> @i: INVF(q, F, AB, ip, inp, CE2.plain(Con{m, t}, z), B) -> @+hf: {Nat.is_lt(c, L13.qlw(q)) == True{} : Bool} -> MST(m, t, z, c, B, q, log, F, AB, ip, inp, out, th, tr, mss)

def ES(+z: Nat, +E: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: L13.Lq -> @+log: List<&2, Fs.Xe> -> @i: INVF(q, F, AB, ip, inp, CE2.plain([], z), B) -> @+hf: {Nat.is_lt(E, L13.qlw(q)) == True{} : Bool} -> RT([], q, log, F, AB, ip, inp, out, th, tr, mss)

def HYP(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MS(m, t, z, c, B, F, AB, ip, inp, out, th, tr, mss), s => HYP(t, r, z, B, F, AB, ip, inp, out, th, tr, mss)>

# the member's steps, then the rest's run
def STEP2(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: L13.Lq, +log: List<&2, Fs.Xe>, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +C1: Nat, +q2: L13.Lq, +e: {Tar.m_steps(C1, lookF(q, F, AB, ip, inp, out, th, tr, mss, log)) == lookF(q2, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(m), log}) : Tar.Mt},
    r: RT(t, q2, Con{CE1.rd(m), log}, F, AB, ip, inp, out, th, tr, mss)) -> RT(Con{m, t}, q, log, F, AB, ip, inp, out, th, tr, mss):
  match r:
    case (+C2, r1):
      match r1:
        case (+k2, s):
          (Nat.add(C1, C2), (k2, L11.END.a(Tar.m_steps(Nat.add(C1, C2), lookF(q, F, AB, ip, inp, out, th, tr, mss, log)), Tar.m_steps(C2, lookF(q2, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
            k2, LF12.ps0F(F, AB), inp, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(t), Con{CE1.rd(m), log}),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), lookF(q, F, AB, ip, inp, out, th, tr, mss, log)), Tar.m_steps(C2, Tar.m_steps(C1, lookF(q, F, AB, ip, inp, out, th, tr, mss, log))), Tar.m_steps(C2, lookF(q2, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(m), log})),
              L1.MS_ADD(C1, C2, lookF(q, F, AB, ip, inp, out, th, tr, mss, log)),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C2, y), Tar.m_steps(C1, lookF(q, F, AB, ip, inp, out, th, tr, mss, log)), lookF(q2, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(m), log}), e)),
            s)))

def STEP(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +B: Nat, +R: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    mst: MST(m, t, z, c, B, q, log, F, AB, ip, inp, out, th, tr, mss), +hf: {Nat.is_lt(Nat.add(c, R), L13.qlw(q)) == True{} : Bool},
    k: @+q2: L13.Lq -> @+log2: List<&2, Fs.Xe> -> @i2: INVF(q2, F, AB, ip, inp, CE2.plain(t, z), B) -> @+hf2: {Nat.is_lt(R, L13.qlw(q2)) == True{} : Bool} -> RT(t, q2, log2, F, AB, ip, inp, out, th, tr, mss))
    -> RT(Con{m, t}, q, log, F, AB, ip, inp, out, th, tr, mss):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (+e, m3):
              match m3:
                case (i2, +d):
                  STEP2(m, t, q, log, F, AB, ip, inp, out, th, tr, mss, C1, q2, e,
                    k(q2, Con{CE1.rd(m), log}, i2, L13.SND(c, R, L13.qlw(q), L13.qlw(q2), hf, d)))

def RUN(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +E: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +q: L13.Lq, +log: List<&2, Fs.Xe>, H: HYP(ms, cs, z, B, F, AB, ip, inp, out, th, tr, mss), es: ES(z, E, B, F, AB, ip, inp, out, th, tr, mss),
    i: INVF(q, F, AB, ip, inp, CE2.plain(ms, z), B), +hf: {Nat.is_lt(L13.fs(cs, E), L13.qlw(q)) == True{} : Bool}) -> RT(ms, q, log, F, AB, ip, inp, out, th, tr, mss):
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
          STEP(m, t, z, c, B, L13.fs(r, E), q, log, F, AB, ip, inp, out, th, tr, mss,
            s(q, log, i, L13.FST(c, L13.fs(r, E), L13.qlw(q), hf)), hf,
            q2 => log2 => i2 => hf2 => RUN(t, r, z, E, B, F, AB, ip, inp, out, th, tr, mss, q2, log2, hr, es, i2, hf2))
