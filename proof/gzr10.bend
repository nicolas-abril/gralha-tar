# tar_gz_bad, layer 10: the archive FILE at tar x's start and its reads
# (hand-written). The model keeps the archive out of the descriptor table
# (core.bend m_open_in): QOpenIn answers the fixed afd() and puts the file's
# bytes in Mw's inp, read by QPread and QStatAt on afd():
#   PC0 / PC1: the run before the archive's open: the probe of "." (fd 0)
#     answered, then closed (fds = [FdNone]), the world W the run started
#     with, whose file F holds z (arch_has).
#   OPNG / OPN: QOpenIn{F} answers AKv{0, afd()}, leaves ps, sets inp = z.
#   OPXN: the same as an equation of the answer (some I == z the new inp).
#   LRF / FISR: lists_eq reflexive; wfile(W, F) == Some z gives file_is z.
#   SZE: fstat's size for inp = B (SZT) is fsize(B) (ES: |B| < 2^64).
#   STI: fstat of afd() (in_stat) tells |z| (SZA).
#   PRF: a pread of afd() that comes back with all k bytes holds z's k
#     bytes at off (FULL).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# Small facts
# -----------

def isS(m: Maybe<&2, List<&2, U32>>) -> Bool:
  match m:
    case Some{d}:
      True{}
    case None{}:
      False{}

def NER(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      NER(p)

# lists_eq is equality
def LEQ(xs: List<&2, U32>, ys: List<&2, U32>, +h: {Tar.lists_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs, ys:
    case Nil{}, Nil{}:
      {==}
    case Con{+x, +s}, Con{+y, +t}:
      +hx = Nt.ueq(x, y, Arr.BP.and.l(U32.is_eq(x, y), Tar.lists_eq(s, t), h))
      +ht = LEQ(s, t, Arr.BP.and.r(U32.is_eq(x, y), Tar.lists_eq(s, t), h))
      Equal.trans(List<&2, U32>, Con{x, s}, Con{y, s}, Con{y, t}, Equal.cong(U32, List<&2, U32>, u => Con{u, s}, x, y, hx), Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{y, l}, s, t, ht))
    case Nil{}, Con{y, t}:
      Arr.C1.Bool.clash.ft({Nil{} == Con{y, t} : List<&2, U32>}, h)
    case Con{x, s}, Nil{}:
      Arr.C1.Bool.clash.ft({Con{x, s} == Nil{} : List<&2, U32>}, h)

# lists_eq is reflexive; a file holding z is file_is z
def LRF(xs: List<&2, U32>) -> {Tar.lists_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, Nt.ueqr(x)) : {Bool.and(_, Tar.lists_eq(t, t)) == True{} : Bool}
      LRF(t)

def FISR(-m: Maybe<&2, List<&2, U32>>, +z: List<&2, U32>, +h: {m == Some{z} : Maybe<&2, List<&2, U32>>}) -> {Tar.file_is(m, z) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, U32>>, m, Some{z}, h) : {Tar.file_is(_, z) == True{} : Bool}
  LRF(z)

# file_is: the file is there with these bytes
def FIS(m: Maybe<&2, List<&2, U32>>, +z: List<&2, U32>, +h: {Tar.file_is(m, z) == True{} : Bool}) -> {m == Some{z} : Maybe<&2, List<&2, U32>>}:
  match m:
    case Some{d}:
      Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, l => Some{l}, d, z, LEQ(d, z, h))
    case None{}:
      Arr.C1.Bool.clash.ft({None{} == Some{z} : Maybe<&2, List<&2, U32>>}, h)

# a node with bytes is a regular file with them
def DOB(n: Fs.Node, +B: List<&2, U32>, +h: {Tar.node_bytes(n) == Some{B} : Maybe<&2, List<&2, U32>>}) -> {M.data_of(n) == B : List<&2, U32>}:
  match n:
    case Fs.NReg{m, d}:
      Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, y => Tar.mbytes(y), Some{d}, Some{B}, h)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.data_of(Fs.NDir{m, ks}) == B : List<&2, U32>}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, y => isS(y), None{}, Some{B}, h))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.data_of(Fs.NSym{m, t}) == B : List<&2, U32>}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, y => isS(y), None{}, Some{B}, h))
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.data_of(Fs.NFifo{m}) == B : List<&2, U32>}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, y => isS(y), None{}, Some{B}, h))
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({M.data_of(Fs.NDev{m, b, x, y}) == B : List<&2, U32>}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, u => isS(u), None{}, Some{B}, h))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.data_of(Fs.NFree{}) == B : List<&2, U32>}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, y => isS(y), None{}, Some{B}, h))

# Reads of the archive
# --------------------

def FULLB(+z: List<&2, U32>, +off: U64.U64, +k: U32, bs: List<&2, U32>, full: Bool) -> Type:
  match full:
    case True{}:
      {bs == Sc.fill(z, off, k) : List<&2, U32>}
    case False{}:
      Unit

# a read of k bytes at off that came back whole holds z's bytes there
def FULL(+z: List<&2, U32>, +off: U64.U64, +k: U32, +bs: List<&2, U32>) -> Type:
  FULLB(z, off, k, bs, U32.is_eq(Tar.llen(bs, 0), k))

# a pread's answer into a, from start
def RDA(+z: List<&2, U32>, ans: Tar.Ans, +off: U64.U64, +k: U32, a: Array<U32>, +start: U32) -> Type:
  Sigma<&1, &1, List<&2, U32>, bs => Pair({ans == Tar.ARead{Tar.wb_go(bs, a, start), 0, Tar.llen(bs, 0)} : Tar.Ans}, FULL(z, off, k, bs))>

def TK0(l: List<&2, U32>) -> {List.take(&2, U32, l, 0n) == [] : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{x, t}:
      {==}

def FB(+z: List<&2, U32>, +off: U64.U64, +k: U32, +bs: List<&2, U32>, +e: {bs == Sc.fill(z, off, k) : List<&2, U32>}, b: Bool) -> FULLB(z, off, k, bs, b):
  match b:
    case True{}:
      e
    case False{}:
      Unit{}

def FZ(+z: List<&2, U32>, +off: U64.U64, +k: U32, b: Bool, +hb: {U32.is_eq(0, k) == b : Bool}) -> FULLB(z, off, k, [], b):
  match b:
    case True{}:
      +ek = Nt.ueq(0, k, hb)
      %ek : {[] == Sc.fill(z, off, _) : List<&2, U32>}
      Equal.sym(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), 0n), [], TK0(List.drop(&2, U32, z, U64.to_nat(off))))
    case False{}:
      Unit{}

# Exported: what a pread of afd() hands back (inp = z)
def PRF(+inp: List<&2, U32>, +z: List<&2, U32>, +ei: {inp == z : List<&2, U32>}, +off: U64.U64, +k: U32)
    -> FULL(z, off, k, List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(off)), U32.to_nat(k))):
  %Equal.sym(List<&2, U32>, inp, z, ei) : FULL(z, off, k, List.take(&2, U32, List.drop(&2, U32, _, U64.to_nat(off)), U32.to_nat(k)))
  FB(z, off, k, Sc.fill(z, off, k), {==}, U32.is_eq(Tar.llen(Sc.fill(z, off, k), 0), k))

# The archive's size (fstat of afd())
# -----------------------------------

def ssize(st: Tar.Stt) -> U64.U64:
  match st:
    case Tar.Stt{t, m, u, g, size, mtime, ns, dev, ino, nl, ma, mi}:
      size

def SZK(+z: List<&2, U32>, ok: Bool, ws: List<U32>) -> Type:
  match ok:
    case True{}:
      {U64.to_nat(ssize(Tar.stt_of(ws))) == Pk.lenn(z) : Nat}
    case False{}:
      Unit

# an fstat's answer: when it succeeds, the size is |z|
def SZA(+z: List<&2, U32>, ans: Tar.Ans) -> Type:
  match ans:
    case Tar.AStat{k, e, ws}:
      SZK(z, U32.is_eq(k, 0), ws)
    case _:
      Unit

def U64E(x: U64.U64) -> {U64.U64{U64.high(x), U64.low(x)} == x : U64.U64}:
  match x:
    case U64.U64{h, l}:
      {==}

def LENL(xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, t), Pk.lenn(t), LENL(t))

# Exported: in_stat's size is |z| (inp = z)
def STI(+inp: List<&2, U32>, +z: List<&2, U32>, +ei: {inp == z : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool})
    -> SZA(z, Tar.in_stat(inp)):
  %Equal.sym(List<&2, U32>, inp, z, ei) : SZA(z, Tar.in_stat(_))
  +L = List.length(&2, U32, z)
  +eL = LENL(z)
  +hL = Equal.trans(Bool, Nat.is_lt(L, U64.up(64n, 1n)), Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, n => Nat.is_lt(n, U64.up(64n, 1n)), L, Pk.lenn(z), eL), hz)
  +e1 = Equal.cong(U64.U64, Nat, y => U64.to_nat(y), U64.U64{U64.high(U64.from_nat(L)), U64.low(U64.from_nat(L))}, U64.from_nat(L), U64E(U64.from_nat(L)))
  Equal.trans(Nat, U64.to_nat(U64.U64{U64.high(U64.from_nat(L)), U64.low(U64.from_nat(L))}), U64.to_nat(U64.from_nat(L)), Pk.lenn(z), e1, Equal.trans(Nat, U64.to_nat(U64.from_nat(L)), L, Pk.lenn(z), UP.FROMNAT(L, hL), eL))

# fsize(z) is |z| below 2^64 (copies of rl66's CFg / LEX / ES)
def CFg(+x: U64.U64, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(Nat.add(U64.to_nat(x), 1n), B) == True{} : Bool}) -> {U64.carry(x, U64.from_u32(1)) == False{} : Bool}:
  +P = Nat.add(U64.to_nat(x), U64.to_nat(U64.from_u32(1)))
  +e0 = UP.CARRY(x, U64.from_u32(1))
  +e1 = Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(P, z)), U64.up(64n, 1n), B, eB)
  +e2 = Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(P, B), True{}, h)
  Equal.trans(Bool, U64.carry(x, U64.from_u32(1)), Bool.not(Nat.is_lt(P, B)), False{}, Equal.trans(Bool, U64.carry(x, U64.from_u32(1)), Bool.not(Nat.is_lt(P, U64.up(64n, 1n))), Bool.not(Nat.is_lt(P, B)), e0, e1), e2)

def LEX(xs: List<&2, U32>, +acc: U64.U64, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(Nat.add(U64.to_nat(acc), Pk.lenn(xs)), B) == True{} : Bool}) -> {U64.to_nat(Tar.len64(xs, acc)) == Nat.add(U64.to_nat(acc), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U64.to_nat(acc), 0n), U64.to_nat(acc), Arr.C4.Nat.add_zero(U64.to_nat(acc)))
    case Con{hd, +t}:
      +A = U64.to_nat(acc)
      +L = Pk.lenn(t)
      +le = Nt.le.rwb(Nat.add(A, 1n), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), Arr.C4.Nat.add_assoc(A, 1n, L), Nt.le.addr(Nat.add(A, 1n), L))
      +h1 = Nt.le.lt(Nat.add(A, 1n), Nat.add(A, 1n+L), B, le, h)
      +c0 = CFg(acc, B, eB, h1)
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), False{}, c0) : {U64.to_nat(Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1))))) == Nat.add(A, 1n+L) : Nat}
      +a1 = U64.add(acc, U64.from_u32(1))
      +ea = Equal.cong(Nat, Nat, z => Nat.add(z, L), U64.to_nat(a1), Nat.add(A, 1n), UP.ADDNC(acc, U64.from_u32(1), c0))
      +e = Equal.trans(Nat, Nat.add(U64.to_nat(a1), L), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), ea, Arr.C4.Nat.add_assoc(A, 1n, L))
      +ih = LEX(t, a1, B, eB, Nt.lt.rw(Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), B, e, h))
      Equal.trans(Nat, U64.to_nat(Tar.len64(t, a1)), Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), ih, e)

# z's size is |z|
def ES(+z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(Tar.fsize(z)) == Pk.lenn(z) : Nat}:
  +B = U64.up(64n, 1n)
  LEX(z, U64.zero(), B, {==}, Nt.lt.rw(Nat.add(U64.to_nat(U64.zero()), Pk.lenn(z)), Pk.lenn(z), B, {==}, hz))


# the size fstat gives for inp = B is fsize(B)
def SZT(+I: List<&2, U32>) -> U64.U64:
  U64.U64{U64.high(U64.from_nat(List.length(&2, U32, I))), U64.low(U64.from_nat(List.length(&2, U32, I)))}

def STZ(+I: List<&2, U32>, +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(SZT(I)) == Pk.lenn(B) : Nat}:
  STI(I, B, eI, hz)

def SZE(+I: List<&2, U32>, +B: List<&2, U32>, +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}) -> {SZT(I) == Tar.fsize(B) : U64.U64}:
  UP.INJ(SZT(I), Tar.fsize(B), Equal.trans(Nat, U64.to_nat(SZT(I)), Pk.lenn(B), U64.to_nat(Tar.fsize(B)), STZ(I, B, eI, hz), Equal.sym(Nat, U64.to_nat(Tar.fsize(B)), Pk.lenn(B), ES(B, hz))))

# Before the archive's open
# -------------------------

def mwos(mw: Tar.Mw) -> Tar.Oq:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      os

def mwin(mw: Tar.Mw) -> List<&2, U32>:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      inp

def mwps(mw: Tar.Mw) -> M.Ps:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      ps

# the run's world, the file F in it holding z, F not "-", and gzip is
# asked for or z has gzip's magic
def PW(+z: List<&2, U32>, +gz: Bool, +file: String, +W: Fs.World) -> Type:
  Pair({Tar.file_is(Tar.wfile(W, Hs.utf8(file)), z) == True{} : Bool}, Pair({String.eq(file, "-") == False{} : Bool}, {(gz || G.ids_ok(z)) == True{} : Bool}))

def CKB(+W: Fs.World, ok: Bool, +fd: U32, mw: Tar.Mw) -> Type:
  match ok:
    case True{}:
      Pair({fd == 0 : U32}, {mwps(mw) == M.Ps{W, [M.FdOpen{Fs.cwd(W), False{}, 0n}]} : M.Ps})
    case False{}:
      Unit

def CKA(+W: Fs.World, ans: Tar.Ans, mw: Tar.Mw) -> Type:
  match ans:
    case Tar.AKv{k, fd}:
      CKB(W, U32.is_eq(k, 0), fd, mw)
    case _:
      Unit

# the probe answered (SXChk)
def PC0(+z: List<&2, U32>, +gz: Bool, +file: String, ans: Tar.Ans, mw: Tar.Mw) -> Type:
  Sigma<&1, &1, Fs.World, W => Pair(PW(z, gz, file, W), Pair({mwos(mw) == Tar.OqM{} : Tar.Oq}, CKA(W, ans, mw)))>

# the probe closed (SXChk2), the QWho answered (SXWho)
def PC1(+z: List<&2, U32>, +gz: Bool, +file: String, mw: Tar.Mw) -> Type:
  Sigma<&1, &1, Fs.World, W => Pair(PW(z, gz, file, W), Pair({mwos(mw) == Tar.OqM{} : Tar.Oq}, {mwps(mw) == M.Ps{W, [M.FdNone{}]} : M.Ps}))>

# The open
# --------

# the descriptor fadd appended is at flen
def FGA(fds: List<&2, M.Fd>, +x: M.Fd) -> {M.fget(M.fadd(fds, x), M.flen(fds)) == x : M.Fd}:
  match fds:
    case Nil{}:
      {==}
    case Con{h, t}:
      FGA(t, x)

# QOpenIn{F} on Ps{W, fds}: the answer afd(), ps kept, inp = z
def OPG(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, -os: Tar.Oq, mr: Tar.Mr) -> Type:
  match mr:
    case Tar.Mr{ans, mw, s}:
      Pair({s == False{} : Bool}, Pair({ans == Tar.AKv{0, Tar.afd()} : Tar.Ans}, Pair({mwos(mw) == os : Tar.Oq}, Pair({mwps(mw) == M.Ps{W, fds} : M.Ps}, {mwin(mw) == z : List<&2, U32>}))))

def OPGV(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, rv: M.Rv, +h: {Tar.file_is(Tar.wf_rv(rv, Fs.nodes(W)), z) == True{} : Bool}, os: Tar.Oq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> OPG(z, W, fds, os, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, rv, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)):
  match rv:
    case M.VHit{d, n, +i}:
      +hb = FIS(Tar.node_bytes(M.nget(Fs.nodes(W), i)), z, h)
      +eg = FGA(fds, M.FdOpen{i, False{}, 0n})
      %Equal.sym(M.Fd, M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.FdOpen{i, False{}, 0n}, eg) : OPG(z, W, fds, os, Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{os, M.Ps{W, fds}, Tar.in_bytes(_, M.Ps{W, M.fadd(fds, M.FdOpen{i, False{}, 0n})}), out, th, tr, ms, log}, False{}})
      ({==}, ({==}, ({==}, ({==}, DOB(M.nget(Fs.nodes(W), i), z, hb)))))
    case M.VMiss{d, n}:
      Arr.C1.Bool.clash.ft(OPG(z, W, fds, os, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, M.VMiss{d, n}, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)), h)
    case M.VErr{e}:
      Arr.C1.Bool.clash.ft(OPG(z, W, fds, os, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, M.VErr{e}, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)), h)

# Exported: QOpenIn{F} answered on any Ps{W, fds}, F holding z
def OPNG(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {Tar.file_is(Tar.wfile(W, F), z) == True{} : Bool}, os: Tar.Oq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> OPG(z, W, fds, os, Tar.m_other(Tar.QOpenIn{F}, os, M.Ps{W, fds}, inp, out, th, tr, ms, log)):
  OPGV(z, W, fds, M.res(W, Fs.cwd(W), F, True{}), h, os, inp, out, th, tr, ms, log)

# QOpenIn{F} on Ps{W, fds}, exactly: some I == z is the new inp, the rest kept
def OPX(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, -os: Tar.Oq, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -mr: Tar.Mr) -> Type:
  Sigma<&1, &1, List<&2, U32>, I => Pair({I == z : List<&2, U32>}, {mr == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{os, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr})>

def OPXV(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, rv: M.Rv, +h: {Tar.file_is(Tar.wf_rv(rv, Fs.nodes(W)), z) == True{} : Bool}, -os: Tar.Oq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> OPX(z, W, fds, os, out, th, tr, ms, log, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, rv, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)):
  match rv:
    case M.VHit{d, n, +i}:
      +hb = FIS(Tar.node_bytes(M.nget(Fs.nodes(W), i)), z, h)
      +e1 = Equal.cong(M.Fd, List<&2, U32>, y => Tar.in_bytes(y, M.Ps{W, M.fadd(fds, M.FdOpen{i, False{}, 0n})}), M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.FdOpen{i, False{}, 0n}, FGA(fds, M.FdOpen{i, False{}, 0n}))
      (Tar.in_bytes(M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.Ps{W, M.fadd(fds, M.FdOpen{i, False{}, 0n})}), (Equal.trans(List<&2, U32>, Tar.in_bytes(M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.Ps{W, M.fadd(fds, M.FdOpen{i, False{}, 0n})}), M.data_of(M.nget(Fs.nodes(W), i)), z, e1, DOB(M.nget(Fs.nodes(W), i), z, hb)), {==}))
    case M.VMiss{d, n}:
      Arr.C1.Bool.clash.ft(OPX(z, W, fds, os, out, th, tr, ms, log, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, M.VMiss{d, n}, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)), h)
    case M.VErr{e}:
      Arr.C1.Bool.clash.ft(OPX(z, W, fds, os, out, th, tr, ms, log, Tar.m_open_in(M.op_rv(M.Ps{W, fds}, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, M.VErr{e}, 0), os, M.Ps{W, fds}, inp, out, th, tr, ms, log)), h)

# Exported: QOpenIn{F} answered exactly, F holding z
def OPXN(+z: List<&2, U32>, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {Tar.file_is(Tar.wfile(W, F), z) == True{} : Bool}, -os: Tar.Oq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> OPX(z, W, fds, os, out, th, tr, ms, log, Tar.m_other(Tar.QOpenIn{F}, os, M.Ps{W, fds}, inp, out, th, tr, ms, log)):
  OPXV(z, W, fds, M.res(W, Fs.cwd(W), F, True{}), h, os, inp, out, th, tr, ms, log)

# QOpenIn{F} on Ps{W, [FdNone]} (tar x's start, after the probe)
def OPA(+z: List<&2, U32>, +W: Fs.World, -os: Tar.Oq, mr: Tar.Mr) -> Type:
  OPG(z, W, [M.FdNone{}], os, mr)

def OPN(+z: List<&2, U32>, +W: Fs.World, +F: String, +h: {Tar.file_is(Tar.wfile(W, F), z) == True{} : Bool}, os: Tar.Oq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> OPA(z, W, os, Tar.m_other(Tar.QOpenIn{F}, os, M.Ps{W, [M.FdNone{}]}, inp, out, th, tr, ms, log)):
  OPNG(z, W, [M.FdNone{}], F, h, os, inp, out, th, tr, ms, log)
