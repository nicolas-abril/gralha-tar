# bridge-xfile, layer 5: tar x of a file, the start (core.bend x_start ->
# x_size -> x_first -> x_gz), plain input. Oracle-free; the file's bytes B
# are a parameter, wfile(ps_w(ps), utf8(path)) == Some B; any fs oracle os.
#   SIZE1:  QSize answered: the walk asks the first window of fsize(B) bytes.
#   FILL1:  QFill at 0 answered: x_first sees is_gzip of the model window
#           toArr(t1(B, K)) (t1 = MS(take(drop(B, 0), K), 18, Zt(18), 0), the
#           bytes written into Array.new), K = clamp(fsize B, wcap()).
#   FIRST_FILE: gz False and no gzip magic in the window (hm): two steps to
#           the walk's first look pl_go(xinner(sz), u64_max(), AcWin{WHead{0},
#           toArr(t1), CFile{k, 0, sz, path}}), sz = fsize(B).
#   FW0:    that window is faithful (xf1 fw) for K bytes from 0 (to_nat(sz)
#           == |B|, m8(B) == B); with xf3 the loop then goes on by refills.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./xf1.bend as XF1
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# the first window's word tree (its size is clamp(sz, wcap()), written out: a
# k0 abbreviation made the checker expand to_nat(wcap()) in a conversion)
def t1(+B: List<&2, U32>, +K: Nat) -> Arr.D.BT:
  RL40.MS(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), 18n, Pk.Zt(18n), 0n)

# clamp(sz, c) <= c and <= sz (c a parameter: no closed wcap() in a conversion)
def CLE(+sz: U64.U64, +c: U32) -> {Nat.is_lt(U32.to_nat(U64.clamp(sz, c)), 1n+U32.to_nat(c)) == True{} : Bool}:
  Nt.le.rw(U32.to_nat(U64.clamp(sz, c)), Nat.min(U64.to_nat(sz), U32.to_nat(c)), U32.to_nat(c), XF2.CLAMP(sz, c), RL36.MINLE(U64.to_nat(sz), U32.to_nat(c)))

def CLS(+sz: U64.U64, +c: U32) -> {Nat.is_lt(U32.to_nat(U64.clamp(sz, c)), 1n+U64.to_nat(sz)) == True{} : Bool}:
  Nt.le.rw(U32.to_nat(U64.clamp(sz, c)), Nat.min(U64.to_nat(sz), U32.to_nat(c)), U64.to_nat(sz), XF2.CLAMP(sz, c), XF3.MINL(U64.to_nat(sz), U32.to_nat(c)))

def K0LE(+sz: U64.U64) -> {Nat.is_lt(U32.to_nat(U64.clamp(sz, Tar.wcap())), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}:
  CLE(sz, Tar.wcap())

def K0LS(+sz: U64.U64) -> {Nat.is_lt(U32.to_nat(U64.clamp(sz, Tar.wcap())), 1n+U64.to_nat(sz)) == True{} : Bool}:
  CLS(sz, Tar.wcap())

# QSize answered
def SIZE1(+gz: Bool, +x: Tar.Xs, +v: Bool, +path: String,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.x_size(gz, x, v, path, Tar.fsize(B)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(Maybe<&2, List<&2, U32>>, Tar.Mt, z => Tar.m_steps(1n, Tar.Mt{Tar.SXSize{gz, x, v, path}, Tar.m_size(z, os, ps, inp, out, th, tr, ms, log)}),
    Tar.wfile(M.ps_w(ps), Hs.utf8(path)), Some{B}, hF)

# the first window's bytes fit
def HB1(+B: List<&2, U32>, +sz: U64.U64) -> {Nat.is_lt(List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap())))), Lk.Bd(18n)) == True{} : Bool}:
  +K = U32.to_nat(U64.clamp(sz, Tar.wcap()))
  +L = List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K))
  Nt.lelt(L, U32.to_nat(Tar.wcap()), Lk.Bd(18n), Nt.le.trans(L, K, U32.to_nat(Tar.wcap()), RL43.TKLE(List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), K0LE(sz)), RL43.WB18())

# the window array
def WIN1(+B: List<&2, U32>, +sz: U64.U64)
    -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))) : Array<U32>}:
  +bs = List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap())))
  Equal.trans(Array<U32>, Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), Tar.wb_go(bs, Arr.AR.toArr(Pk.Zt(18n)), 0), Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))),
    Equal.cong(Array<U32>, Array<U32>, a => Tar.wb_go(bs, a, 0), Array.new(U32, 18n, 0), Arr.AR.toArr(Pk.Zt(18n)), Pk.Zt.new(18n)),
    XF1.ARR0(18n, {==}, {==}, bs, Pk.Zt(18n), Pk.Zt.perf(18n), HB1(B, sz)))

# QFill at 0 answered
def FILL1(+gz: Bool, +x: Tar.Xs, +v: Bool, +path: String, +sz: U64.U64,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +K = U32.to_nat(U64.clamp(sz, Tar.wcap()))
  +eF = Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, m => Tar.mbytes(m), Tar.wfile(M.ps_w(ps), Hs.utf8(path)), Some{B}, hF)
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0)), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, K))), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Equal.cong(List<&2, U32>, Tar.Mt, z => Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0)), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
      XF2.fbytes(ps, path), B, eF),
    Equal.cong(Array<U32>, Tar.Mt, a => Tar.m_turn(Tar.x_first(Gz.is_gzip(a), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
      Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(t1(B, K)), WIN1(B, sz)))

# plain input: the walk's first look
def FIRST_FILE(+x: Tar.Xs, +v: Bool, +path: String,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hm: {Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}) : Array<U32> & Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), Tar.CFile{U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), path}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +sz = Tar.fsize(B)
  +e2 = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(False{}, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), False{}, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.x_first((Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), False{}), False{}, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    FILL1(False{}, x, v, path, sz, os, ps, inp, out, th, tr, ms, log, B, hF),
    Equal.cong(Array<U32> & Bool, Tar.Mt, r => Tar.m_turn(Tar.x_first(r, False{}, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), (Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), False{}), hm))
  RL36.COMP(1n, 1n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.x_size(False{}, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(Tar.xinner(sz), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), Tar.CFile{U64.clamp(sz, Tar.wcap()), U64.zero(), sz, path}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    RL29.MS_ADD(1n, 1n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), SIZE1(False{}, x, v, path, os, ps, inp, out, th, tr, ms, log, B, hF), e2)

# the first window is faithful
def FW0(+B: List<&2, U32>, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> {SK1.LA(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))) : List<&2, U32>}:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  +Z = U64.to_nat(U64.zero())
  +eD = Equal.trans(Nat, List.length(&2, U32, List.drop(&2, U32, B, Z)), List.length(&2, U32, B), U64.to_nat(Tar.fsize(B)),
    Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), List.drop(&2, U32, B, Z), B, XF1.D0(B)),
    Equal.sym(Nat, U64.to_nat(Tar.fsize(B)), List.length(&2, U32, B), hS))
  +hK = RL42.RWL(U64.to_nat(Tar.fsize(B)), List.length(&2, U32, List.drop(&2, U32, B, Z)), K, False{}, Equal.sym(Nat, List.length(&2, U32, List.drop(&2, U32, B, Z)), U64.to_nat(Tar.fsize(B)), eD),
    Nt.le.flip(K, U64.to_nat(Tar.fsize(B)), K0LS(Tar.fsize(B))))
  XF1.FW_NEW(18n, {==}, {==}, Pk.Zt(18n), Pk.Zt.perf(18n), B, Z, K, hK, h8, Nt.lelt(K, U32.to_nat(Tar.wcap()), Lk.Bd(18n), K0LE(Tar.fsize(B)), RL43.WB18()))
