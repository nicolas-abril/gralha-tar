# bridge-xfile, layer 2: the file window's refill at Go level (core.bend
# refill, CFile{n, base, size, fd}): ss = clamp(size - base, s), b2 = base
# + ss, k = clamp(size - b2, c) (c the cap, wcap()); the walk asks
# QPreadIn{fd, b2, a, 0, k}; the model answers from the archive's bytes inp
# (m_other: k bytes of inp from b2, written by wb_go from byte 0, and
# their count); SOArr goes on (rd_full) if the count is k, at the window
# CFile{k, b2, size, fd}.
#   GO_FILE:   one model step from the refill to rd_full (definitional).
#   STEP_FILE: with inp == B (hI) and the read whole (hR: rd_ok; xf3
#              FULLR: |B| = size, base <= size), the walk's next look at the
#              model window toArr(ntf(d, c, T, B, ..)) = MS(bsf, d, T, 0), d a
#              parameter; STEP18F at tar's window (d = 18, c = wcap()).
# The model's fs oracle os is a parameter (QPreadIn is m_other's for any os).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl36.bend as RL36
import ./rl40.bend as RL40
import ./rl43.bend as RL43
import ./xf1.bend as XF1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# the bytes skipped, the new window's offset and size, the bytes read
def ssf(+sz: U64.U64, +base: U64.U64, +s: U32) -> U32:
  U64.clamp(U64.sub(sz, base), s)

def b2f(+sz: U64.U64, +base: U64.U64, +s: U32) -> U64.U64:
  U64.add_u32(base, ssf(sz, base, s))

def kf(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32) -> U32:
  U64.clamp(U64.sub(sz, b2f(sz, base, s)), c)

def bsf(+c: U32, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(b2f(sz, base, s))), U32.to_nat(kf(c, sz, base, s)))

# the model window after the refill
def ntf(+d: Nat, +c: U32, +T: Arr.D.BT, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32) -> Arr.D.BT:
  RL40.MS(bsf(c, B, sz, base, s), d, T, 0n)

# clamp is the smaller (u64 Laws.clamp, typed; rl35's CLAMP)
def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# the window's size is at most the cap
def KLE(+c: U32, +sz: U64.U64, +base: U64.U64, +s: U32) -> {Nat.is_lt(U32.to_nat(kf(c, sz, base, s)), 1n+U32.to_nat(c)) == True{} : Bool}:
  +X = U64.to_nat(U64.sub(sz, b2f(sz, base, s)))
  +C = U32.to_nat(c)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(kf(c, sz, base, s)), 1n+C), Nat.is_lt(Nat.min(X, C), 1n+C), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+C), U32.to_nat(kf(c, sz, base, s)), Nat.min(X, C), CLAMP(U64.sub(sz, b2f(sz, base, s)), c)),
    RL36.MINLE(X, C))

# the bytes read fit the model window
def BSB(+d: Nat, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool}, +B: List<&2, U32>, +sz: U64.U64, +base: U64.U64, +s: U32)
    -> {Nat.is_lt(List.length(&2, U32, bsf(c, B, sz, base, s)), Lk.Bd(d)) == True{} : Bool}:
  +K = U32.to_nat(kf(c, sz, base, s))
  +L = List.length(&2, U32, bsf(c, B, sz, base, s))
  Nt.lelt(L, U32.to_nat(c), Lk.Bd(d), Nt.le.trans(L, K, U32.to_nat(c), RL43.TKLE(List.drop(&2, U32, B, U64.to_nat(b2f(sz, base, s))), K), KLE(c, sz, base, s)), hc)

# the refill, answered: the model reads the archive's bytes inp (QPreadIn),
# and tar goes on if the read was whole (rd_ok)
def GO_FILE(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, -a: Array<U32>, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, a, Tar.CFile{n, base, sz, fd}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), inp, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)),
               Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)),
               Tar.wb_go(bsf(Tar.wcap(), inp, sz, base, s), a, 0),
               Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the answered read: inp is B (RDI), the read whole (RDT), the window
# array (RDA); RDW: all three
def RDI(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    -f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), inp, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), inp, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) == Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(List<&2, U32>, Tar.Mt, z => Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), z, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), z, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), inp, B, hI)

def RDT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    -f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(Bool, Tar.Mt, b => Tar.m_turn(Tar.rd_full(b, Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), True{}, hR)

def RDA(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    -f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.cong(Array<U32>, Tar.Mt, z => Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), z, Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)),
    XF1.ARR0(d, hd, h2, bsf(Tar.wcap(), B, sz, base, s), T, h, BSB(d, Tar.wcap(), hc, B, sz, base, s)))

# the answered read, at B, whole: the walk's look
def RDW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    -f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), inp, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), inp, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log})
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), inp, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), inp, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), RDI(d, hd, h2, hc, f, o, w, s, T, h, n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log, B, hI, hR),
    Equal.trans(Tar.Mt, Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), B, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), RDT(d, hd, h2, hc, f, o, w, s, T, h, n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log, B, hI, hR), RDA(d, hd, h2, hc, f, o, w, s, T, h, n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log, B, hI, hR)))

# the step: the walk looks at the model window ntf (inp holds the file's
# bytes B, hI; the read was whole, hR)
def STEP_FILE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CFile{n, base, sz, fd}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CFile{n, base, sz, fd}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), inp, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)), Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Tar.wb_go(bsf(Tar.wcap(), inp, sz, base, s), Arr.AR.toArr(T), 0), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(d, Tar.wcap(), T, B, sz, base, s)), Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    GO_FILE(f, o, w, s, Arr.AR.toArr(T), n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log),
    RDW(d, hd, h2, hc, f, o, w, s, T, h, n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log, B, hI, hR))

# at tar's window
def STEP18F(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +n: U32, +base: U64.U64, +sz: U64.U64, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(bsf(Tar.wcap(), B, sz, base, s), 0), kf(Tar.wcap(), sz, base, s)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CFile{n, base, sz, fd}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, ssf(sz, base, s)), Arr.AR.toArr(ntf(18n, Tar.wcap(), T, B, sz, base, s)),
               Tar.CFile{kf(Tar.wcap(), sz, base, s), b2f(sz, base, s), sz, fd}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  STEP_FILE(18n, {==}, {==}, RL43.WB18(), f, o, w, s, T, h, n, base, sz, fd, x, v, os, ps, inp, out, th, tr, ms, log, B, hI, hR)
