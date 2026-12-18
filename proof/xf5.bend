# bridge-xfile, layer 5: tar x of a file, the start (core.bend x_start ->
# QOpenIn -> x_opened -> QStatIn -> x_sized -> x_size -> QPreadIn ->
# x_first -> x_gz), plain input. The archive's bytes are B: the open makes
# some I == B the model's inp (gzr10 OPXN), fstat tells fsize(B) (gzr10
# SZE), the first read is whole (FR0).
#   OPEN1:  QOpenIn answered: x_opened(True, .., afd()), inp = I.
#   SIZE1:  QStatIn answered: the walk asks the first window of fsize(B).
#   FILL1:  QPreadIn at 0 answered: x_first sees is_gzip of the model window
#           toArr(t1(B, K)) (t1 = MS(take(drop(B, 0), K), 18, Zt(18), 0)),
#           K = clamp(sz, wcap()).
#   FIRST_FILE: gz False and no gzip magic in the window (hm): three steps
#           to the walk's first look pl_go(xinner(sz), u64_max(), AcWin{
#           WHead{0}, toArr(t1), CFile{k, 0, sz, afd()}}), sz = fsize(B).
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
import ./ak.bend as AK
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./xf1.bend as XF1
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ./gzr10.bend as G10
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

# QOpenIn answered: the archive open, inp = I
def OPEN1(+gz: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +I: List<&2, U32>, +e: {Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{Tar.SXOpen{gz, x, v}, r}), Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log), Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}}, e)

# QStatIn answered: fstat's size is fsize(B)
def SIZE0.o(+gz: Bool, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{os, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), G10.SZT(I)), Tar.Mw{os, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  {==}

def SIZE0(+gz: Bool, +x: Tar.Xs, +v: Bool, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), G10.SZT(I)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  SIZE0.o(gz, x, v, Tar.OqM{}, W, fds, I, out, th, tr, ms, log)

def SIZE1(+gz: Bool, +x: Tar.Xs, +v: Bool, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})), Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), G10.SZT(I)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}),
    SIZE0(gz, x, v, W, fds, I, out, th, tr, ms, log),
    Equal.cong(U64.U64, Tar.Mt, u => Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), u), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), G10.SZT(I), Tar.fsize(B), G10.SZE(I, B, eI, hz)))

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

# QPreadIn at 0 answered (FL0), at B (FLI), whole (FLR), the window t1 (FLA)
def FL0.o(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, -os: Tar.Oq, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), sz), Tar.Mw{os, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{os, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  {==}

def FL0(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), sz), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  FL0.o(gz, x, v, sz, Tar.OqM{}, W, fds, I, out, th, tr, ms, log, B, eI, hR)

def FLI(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) == Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(List<&2, U32>, Tar.Mt, z => Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), I, B, eI)

def FLR(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) == Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.rd_full(True{}, Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}),
    Equal.cong(Bool, Tar.Mt, b => Tar.m_turn(Tar.rd_full(b, Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), True{}, hR),
    Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.rd_full(True{}, Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), AK.RFK(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())))))

def FLA(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) == Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(Array<U32>, Tar.Mt, a => Tar.m_turn(Tar.x_first(Gz.is_gzip(a), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), WIN1(B, sz))

def FILL1(+gz: Bool, +x: Tar.Xs, +v: Bool, +sz: U64.U64, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), sz), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), sz), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})), Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), FL0(gz, x, v, sz, W, fds, I, out, th, tr, ms, log, B, eI, hR),
    Equal.trans(Tar.Mt, Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, I, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), FLI(gz, x, v, sz, W, fds, I, out, th, tr, ms, log, B, eI, hR),
      Equal.trans(Tar.Mt, Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), 0), U64.clamp(sz, Tar.wcap())), Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap()))), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_first(Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(sz, Tar.wcap()))), Array.new(U32, 18n, 0), 0)), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, Tar.afd(), sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), FLR(gz, x, v, sz, W, fds, I, out, th, tr, ms, log, B, eI, hR), FLA(gz, x, v, sz, W, fds, I, out, th, tr, ms, log, B, eI, hR))))

# the first read is whole: K = clamp(fsize B, wcap()) <= |B|
def HK0(+B: List<&2, U32>, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat})
    -> {Nat.is_lt(List.length(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero()))), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))) == False{} : Bool}:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  +Z = U64.to_nat(U64.zero())
  +eD = Equal.trans(Nat, List.length(&2, U32, List.drop(&2, U32, B, Z)), List.length(&2, U32, B), U64.to_nat(Tar.fsize(B)),
    Equal.cong(List<&2, U32>, Nat, l => List.length(&2, U32, l), List.drop(&2, U32, B, Z), B, XF1.D0(B)),
    Equal.sym(Nat, U64.to_nat(Tar.fsize(B)), List.length(&2, U32, B), hS))
  RL42.RWL(U64.to_nat(Tar.fsize(B)), List.length(&2, U32, List.drop(&2, U32, B, Z)), K, False{}, Equal.sym(Nat, List.length(&2, U32, List.drop(&2, U32, B, Z)), U64.to_nat(Tar.fsize(B)), eD),
    Nt.le.flip(K, U64.to_nat(Tar.fsize(B)), K0LS(Tar.fsize(B))))

def FR0(+B: List<&2, U32>, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat})
    -> {Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0), U64.clamp(Tar.fsize(B), Tar.wcap())) == True{} : Bool}:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  +bs = List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K)
  +r = XF3.RDK(bs, U64.clamp(Tar.fsize(B), Tar.wcap()), Arr.C4.Nat.up(32n, 1n), {==}, XF1.LTK(List.drop(&2, U32, B, U64.to_nat(U64.zero())), K, HK0(B, hS)))
  %Equal.sym(Bool, U32.is_eq(Tar.llen(bs, 0), U64.clamp(Tar.fsize(B), Tar.wcap())), True{}, r) : {Bool.and(U32.is_eq(0, 0), _) == True{} : Bool}
  {==}

# plain input: the walk's first look, three steps (open, size, first read)
def LOOKF0(+x: Tar.Xs, +v: Bool, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), Tar.CFile{U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), Tar.afd()}}, x, v), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})

def FIRST3(+x: Tar.Xs, +v: Bool, +W: Fs.World, +fds: List<&2, M.Fd>, +I: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}) : Array<U32> & Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_size(False{}, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})) == LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(False{}, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))), False{}, x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}),
    LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B),
    FILL1(False{}, x, v, Tar.fsize(B), W, fds, I, out, th, tr, ms, log, B, eI, FR0(B, hS)),
    Equal.cong(Array<U32> & Bool, Tar.Mt, r => Tar.m_turn(Tar.x_first(r, False{}, x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))), (Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}), hm))

def FIRST_FILE(+x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +I: List<&2, U32>, +e: {Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr},
    +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}) : Array<U32> & Bool})
    -> {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B) : Tar.Mt}:
  RL36.COMP(1n, 2n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.x_opened(True{}, False{}, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B), RL29.MS_ADD(1n, 2n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})), OPEN1(False{}, x, v, path, W, fds, inp, out, th, tr, ms, log, I, e),
    RL36.STN(Nat.add(1n, 1n), 2n, Tar.m_turn(Tar.x_opened(True{}, False{}, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B), {==}, RL36.COMP(1n, 1n, Tar.m_turn(Tar.x_opened(True{}, False{}, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_size(False{}, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), LOOKF0(x, v, W, fds, I, out, th, tr, ms, log, B), RL29.MS_ADD(1n, 1n, Tar.m_turn(Tar.x_opened(True{}, False{}, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})), SIZE1(False{}, x, v, W, fds, I, out, th, tr, ms, log, B, eI, hz),
      FIRST3(x, v, W, fds, I, out, th, tr, ms, log, B, eI, hS, hm))))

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
