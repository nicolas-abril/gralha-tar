# tar t of an archive FILE, part 13: ls13's run over the members for the
# file source under OqY: the look reads CFile{n, base, fsize(AB), ip} (the
# archive file F holding the bytes AB, read by QPreadIn from inp, which
# INVF pins to AB) in the world LF12.ps0F(F, AB). The run over the members
# (RT/MST/MS/ES/HYP/STEP2/STEP/RUN) is wr's at RsF{F, AB, ip}; ls13's Lq,
# qlw, xq, xv, fs, FST, SND are reused (q's eof field is pinned to
# XF4.eof(fsize AB, base, n)).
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
