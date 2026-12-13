# bridge-cli 13, FTAIL part 3: the file run's tail at fuel 1 + p (cl30
# SIM0E is fuel 0). The end's 1024 zeros (a file is not padded) go into
# the batch at pos: take = min(1024, L - pos) (ce4 PTc). Whole (1024 <
# L - pos, or L - pos = 1024): one batch out (QAppend A[0..pos + take]),
# then cr_finish. Split (L - pos < 1024): the batch goes out full (pos +
# take = L, so the fill stops: more = False), then a fresh batch takes the
# nl = 1024 - take zeros left (nl < L) and goes out, then cr_finish.
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ce4.bend as CE4
import ./cl23.bend as C23
import ./cl29.bend as C29
import ./cl30.bend as C30

# a done source fills nothing
def CGD(f: Nat, m: Bool, -out: Words.Sink, +lim: U32) -> {Tar.cf_go(f, m, Tar.CsDone{}, out, lim) == Tar.CfFull{Tar.CsDone{}, out, True{}} : Tar.Cf}:
  match f m:
    case 0n True{}:
      {==}
    case 0n False{}:
      {==}
    case 1n+q True{}:
      {==}
    case 1n+q False{}:
      {==}

# a stopped fill ends the batch
def CGF(f: Nat, -out: Words.Sink, +nl: U32, +lim: U32) -> {Tar.cf_go(f, False{}, Tar.CsZero{nl}, out, lim) == Tar.CfFull{Tar.CsZero{nl}, out, False{}} : Tar.Cf}:
  match f:
    case 0n:
      {==}
    case 1n+q:
      {==}

# a word of nonzero value tests unequal to 0
def UNE0(+x: U32, +k: Nat, +h: {U32.to_nat(x) == 1n+k : Nat}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  +e1 = Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(0)), U32.cmp(x, 0), Arr.BP.U.cmp(x, 0))
  +e2 = Equal.cong(Nat, Cmp, z => Nat.cmp(z, U32.to_nat(0)), U32.to_nat(x), 1n+k, h)
  +e3 = Equal.cong(Nat, Cmp, z => Nat.cmp(1n+k, z), U32.to_nat(0), 0n, Arr.BP.U.zero())
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(x, 0), Nat.cmp(1n+k, 0n),
    Equal.trans(Cmp, U32.cmp(x, 0), Nat.cmp(U32.to_nat(x), U32.to_nat(0)), Nat.cmp(1n+k, 0n), e1,
      Equal.trans(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(0)), Nat.cmp(1n+k, U32.to_nat(0)), Nat.cmp(1n+k, 0n), e2, e3)))

def SUBN(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      SUBN(m)

# the fill's first round, as a function of the test is_lt(1024, L - pos)
def CFX(+x: Bool, +p: Nat, A: Array<U32>, +cap: U32, +pos: U32, +L: U32) -> Tar.Cf:
  Tar.cf_go(p, U32.is_lt((pos + Tar.pick(x, 1024, (L - pos : U32)) : U32), L),
    Bool.pick(Tar.Cs, U32.is_eq((1024 - Tar.pick(x, 1024, (L - pos : U32)) : U32), 0), Tar.CsDone{}, Tar.CsZero{(1024 - Tar.pick(x, 1024, (L - pos : U32)) : U32)}),
    Words.Sink{A, cap, (pos + Tar.pick(x, 1024, (L - pos : U32)) : U32)}, L)

def CFY(y: Bool, +p: Nat, A: Array<U32>, +cap: U32, +pos: U32, +L: U32) -> Tar.Cf:
  Tar.cf_go(p, U32.is_lt((pos + (L - pos : U32) : U32), L), Bool.pick(Tar.Cs, y, Tar.CsDone{}, Tar.CsZero{(1024 - (L - pos : U32) : U32)}), Words.Sink{A, cap, (pos + (L - pos : U32) : U32)}, L)

def CFZ(m: Bool, +p: Nat, A: Array<U32>, +cap: U32, +pos: U32, +L: U32) -> Tar.Cf:
  Tar.cf_go(p, m, Tar.CsZero{(1024 - (L - pos : U32) : U32)}, Words.Sink{A, cap, (pos + (L - pos : U32) : U32)}, L)

# the fresh batch's round (nl zeros, nl < L)
def CFW(+x: Bool, +nl: U32, +dp: U32, +cp: U32, +L: U32) -> Tar.Cf:
  Tar.cf_go(16383n, U32.is_lt((0 + Tar.pick(x, nl, (L - 0 : U32)) : U32), L),
    Bool.pick(Tar.Cs, U32.is_eq((nl - Tar.pick(x, nl, (L - 0 : U32)) : U32), 0), Tar.CsDone{}, Tar.CsZero{(nl - Tar.pick(x, nl, (L - 0 : U32)) : U32)}),
    Words.Sink{C30.NB(dp), cp, (0 + Tar.pick(x, nl, (L - 0 : U32)) : U32)}, L)

def CFV(y: Bool, +nl: U32, +dp: U32, +cp: U32, +L: U32) -> Tar.Cf:
  Tar.cf_go(16383n, U32.is_lt((0 + nl : U32), L), Bool.pick(Tar.Cs, y, Tar.CsDone{}, Tar.CsZero{(nl - nl : U32)}), Words.Sink{C30.NB(dp), cp, (0 + nl : U32)}, L)


# Whole: the zeros fit; one batch out at P1, then cr_finish
def FIN1(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, ha: C30.HAPP(mf, Fo), +t: Arr.D.BT, +cap: U32, +P1: U32, +sc: Tar.Sc, +o: List<&2, U32>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}}, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)))
        == Tar.m_turn(Tar.cr_finish(Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1)), mf(C30.YO(Arr.AR.toArr(t), dp, P1, 0, o))) : Tar.Mt}:
  Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{Tar.SCPlain{Tar.CsDone{}, True{}, sc, Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1)}, r}),
    Tar.m_answer(Tar.QAppend{Fo, Arr.AR.toArr(t), 0, P1}, mf(o)), Tar.Mr{Tar.AArr{C30.rba(C30.RB(P1, Arr.AR.toArr(t)))}, mf(List.append(&2, U32, C30.rbo(C30.RB(P1, Arr.AR.toArr(t))), o)), False{}}, ha(Arr.AR.toArr(t), P1, o))

# Split: the batch out full at L1, a fresh batch takes nl, out, cr_finish
def FIN2(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +t: Arr.D.BT, +cap: U32, +L1: U32, +nl: U32, +sc: Tar.Sc, +o: List<&2, U32>,
    +hx: {U32.is_lt(nl, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hy: {U32.is_eq((nl - nl : U32), 0) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsZero{nl}, Words.Sink{Arr.AR.toArr(t), cap, L1}, False{}}, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)))
        == Tar.m_turn(Tar.cr_finish(Tar.bx_after(Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, L1), cc, (0 + nl : U32))), mf(C30.YO(Arr.AR.toArr(t), dp, L1, (0 + nl : U32), o))) : Tar.Mt}:
  -B1 = Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, L1)
  -B2 = Tar.bx_after(B1, cc, (0 + nl : U32))
  +o1 = List.append(&2, U32, C30.rbo(C30.RB(L1, Arr.AR.toArr(t))), o)
  +o2 = C30.YO(Arr.AR.toArr(t), dp, L1, (0 + nl : U32), o)
  -st1 = {Tar.SCPlain{Tar.CsZero{nl}, False{}, sc, B1} : Tar.St}
  -st2 = {Tar.SCPlain{Tar.CsDone{}, True{}, sc, B2} : Tar.St}
  -G = {Tar.Mw : Type}
  +e1 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(2n, Tar.Mt{st1, r}), Tar.m_answer(Tar.QAppend{Fo, Arr.AR.toArr(t), 0, L1}, mf(o)), Tar.Mr{Tar.AArr{C30.rba(C30.RB(L1, Arr.AR.toArr(t)))}, mf(o1), False{}}, ha1(Arr.AR.toArr(t), L1, o))
  +e2 = Equal.cong(Bool, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFW(x, nl, dp, cp, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_lt(nl, ((dd + pl : U32) - 0 : U32)), True{}, hx)
  +e3 = Equal.cong(Bool, Tar.Mt, y => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(y, nl, dp, cp, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_eq((nl - nl : U32), 0), True{}, hy)
  +e4 = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(x, sc, B1, Tar.sc_done(sc)), mf(o1))), CFV(True{}, nl, dp, cp, (dd + pl : U32)), Tar.CfFull{Tar.CsDone{}, Words.Sink{C30.NB(dp), cp, (0 + nl : U32)}, True{}},
    CGD(16383n, U32.is_lt((0 + nl : U32), (dd + pl : U32)), Words.Sink{C30.NB(dp), cp, (0 + nl : U32)}, (dd + pl : U32)))
  +e5 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{st2, r}), Tar.m_answer(Tar.QAppend{Fo, C30.NB(dp), 0, (0 + nl : U32)}, mf(o1)), Tar.Mr{Tar.AArr{C30.rba(C30.RB((0 + nl : U32), C30.NB(dp)))}, mf(o2), False{}}, ha2(C30.NB(dp), (0 + nl : U32), o1))
  -X0 = {Tar.m_steps(2n, Tar.Mt{st1, Tar.m_answer(Tar.QAppend{Fo, Arr.AR.toArr(t), 0, L1}, mf(o))}) : Tar.Mt}
  -X1 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFW(U32.is_lt(nl, ((dd + pl : U32) - 0 : U32)), nl, dp, cp, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X2 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(U32.is_eq((nl - nl : U32), 0), nl, dp, cp, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X3 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(True{}, nl, dp, cp, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X4 = {Tar.m_steps(1n, Tar.Mt{st2, Tar.m_answer(Tar.QAppend{Fo, C30.NB(dp), 0, (0 + nl : U32)}, mf(o1))}) : Tar.Mt}
  -Y = {Tar.m_turn(Tar.cr_finish(B2), mf(o2)) : Tar.Mt}
  Equal.trans(Tar.Mt, X0, X1, Y, e1,
    Equal.trans(Tar.Mt, X1, X2, Y, e2,
      Equal.trans(Tar.Mt, X2, X3, Y, e3,
        Equal.trans(Tar.Mt, X3, X4, Y, e4, e5))))


# Whole (1024 < L - pos): one batch out at pos + 1024
def SIMT(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == True{} : Bool},
    +f3: {U32.to_nat((pos + 1024 : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(1024)) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(1024)), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  +P1 = (pos + 1024 : U32)
  +eCF = Equal.trans(Tar.Cf, Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), CFX(True{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}},
    Equal.cong(Bool, Tar.Cf, x => CFX(x, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_lt(1024, ((dd + pl : U32) - pos : U32)), True{}, hc),
    CGD(p, U32.is_lt(P1, (dd + pl : U32)), Words.Sink{Arr.AR.toArr(t), cap, P1}, (dd + pl : U32)))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(x, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}}, eCF)
  +eS = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}}, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_turn(Tar.cr_finish(Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1)), mf(C30.YO(Arr.AR.toArr(t), dp, P1, 0, o))),
    eM, FIN1(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, ha, t, cap, P1, sc, o))
  +eP = Equal.trans(Nat, U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(1024)), Nat.add(U32.to_nat(1024), U32.to_nat(pos)), f3, Nt.add.comm(U32.to_nat(pos), U32.to_nat(1024)))
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(P1), 1n+U32.to_nat((dd + pl : U32))), Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(1024)), 1n+U32.to_nat((dd + pl : U32))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat((dd + pl : U32))), U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(1024)), f3), f4)
  +eK = Equal.trans(Nat, Nat.add(U32.to_nat(1024), U32.to_nat(0)), Nat.add(U32.to_nat(1024), 0n), U32.to_nat(1024),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(1024), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Equal.sym(Nat, U32.to_nat(1024), Nat.add(U32.to_nat(1024), 0n), C23.ADD0(U32.to_nat(1024))))
  (1n, (P1, (0, (Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1), (U32.to_nat(1024), ({==}, (eS, (eP, (eK, hle)))))))))

# L - pos = 1024: one batch out at pos + (L - pos)
def SIMD(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == False{} : Bool}, +hy: {U32.is_eq((1024 - ((dd + pl : U32) - pos : U32) : U32), 0) == True{} : Bool},
    +f3: {U32.to_nat((pos + ((dd + pl : U32) - pos : U32) : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool},
    +eR: {U32.to_nat(((dd + pl : U32) - pos : U32)) == U32.to_nat(1024) : Nat})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  +P1 = (pos + ((dd + pl : U32) - pos : U32) : U32)
  +eCF = Equal.trans(Tar.Cf, Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), CFY(True{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}},
    Equal.trans(Tar.Cf, CFX(U32.is_lt(1024, ((dd + pl : U32) - pos : U32)), p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFY(U32.is_eq((1024 - ((dd + pl : U32) - pos : U32) : U32), 0), p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFY(True{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)),
      Equal.cong(Bool, Tar.Cf, x => CFX(x, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_lt(1024, ((dd + pl : U32) - pos : U32)), False{}, hc),
      Equal.cong(Bool, Tar.Cf, y => CFY(y, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_eq((1024 - ((dd + pl : U32) - pos : U32) : U32), 0), True{}, hy)),
    CGD(p, U32.is_lt(P1, (dd + pl : U32)), Words.Sink{Arr.AR.toArr(t), cap, P1}, (dd + pl : U32)))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(x, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}}, eCF)
  +eS = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(t), cap, P1}, True{}}, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_turn(Tar.cr_finish(Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1)), mf(C30.YO(Arr.AR.toArr(t), dp, P1, 0, o))),
    eM, FIN1(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, ha, t, cap, P1, sc, o))
  +eP = Equal.trans(Nat, U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), U32.to_nat(pos)), f3, Nt.add.comm(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))))
  +eK = Equal.trans(Nat, Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), U32.to_nat(0)), Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), 0n), U32.to_nat(1024), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Equal.trans(Nat, Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), 0n), U32.to_nat(((dd + pl : U32) - pos : U32)), U32.to_nat(1024), Equal.sym(Nat, U32.to_nat(((dd + pl : U32) - pos : U32)), Nat.add(U32.to_nat(((dd + pl : U32) - pos : U32)), 0n), C23.ADD0(U32.to_nat(((dd + pl : U32) - pos : U32)))), eR))
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(P1), 1n+U32.to_nat((dd + pl : U32))), Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), 1n+U32.to_nat((dd + pl : U32))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat((dd + pl : U32))), U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), f3), f4)
  (1n, (P1, (0, (Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, P1), (U32.to_nat(((dd + pl : U32) - pos : U32)), ({==}, (eS, (eP, (eK, hle)))))))))


# the batch fills to L: the fill stops
def SLM(+L: U32, +pos: U32, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool},
    +f3: {U32.to_nat((pos + (L - pos : U32) : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat((L - pos : U32))) : Nat})
    -> {U32.is_lt((pos + (L - pos : U32) : U32), L) == False{} : Bool}:
  +L1 = (pos + (L - pos : U32) : U32)
  +RN = U32.to_nat((L - pos : U32))
  +LN = U32.to_nat(L)
  +PN = U32.to_nat(pos)
  +eRs = Arr.BP.U.sub(L, pos, Nt.le.flip(PN, LN, hpl))
  +eL1 = Equal.trans(Nat, U32.to_nat(L1), Nat.add(PN, RN), LN, f3,
    Equal.trans(Nat, Nat.add(PN, RN), Nat.add(PN, Nat.sub(LN, PN)), LN, Equal.cong(Nat, Nat, z => Nat.add(PN, z), RN, Nat.sub(LN, PN), eRs), CE4.AS(PN, LN, hpl)))
  Equal.trans(Bool, U32.is_lt(L1, L), Nat.is_lt(U32.to_nat(L1), LN), False{}, Arr.AR.u32.lt(L1, L),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(L1), LN), Nat.is_lt(LN, LN), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, LN), U32.to_nat(L1), LN, eL1), Pk.lt.irrefl(LN)))

# the zeros left fit a fresh batch
def SLX(+R: U32, +L: U32, +h0: {U32.is_lt(1024, (L - 0 : U32)) == True{} : Bool},
    +f1: {U32.to_nat((1024 - R : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat(R)) : Nat}, +f2: {Nat.is_lt(U32.to_nat(R), 1n+U32.to_nat(1024)) == True{} : Bool})
    -> {U32.is_lt((1024 - R : U32), (L - 0 : U32)) == True{} : Bool}:
  +nl = (1024 - R : U32)
  +RN = U32.to_nat(R)
  +eS = Equal.trans(Nat, Nat.add(RN, U32.to_nat(nl)), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024),
    Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat(nl), Nat.sub(U32.to_nat(1024), RN), f1), CE4.AS(RN, U32.to_nat(1024), f2))
  +hnl = Nt.le.rwb(U32.to_nat(nl), Nat.add(RN, U32.to_nat(nl)), U32.to_nat(1024), eS, Nt.le.addl(RN, U32.to_nat(nl)))
  +h0N = Equal.trans(Bool, Nat.is_lt(U32.to_nat(1024), U32.to_nat((L - 0 : U32))), U32.is_lt(1024, (L - 0 : U32)), True{}, Equal.sym(Bool, U32.is_lt(1024, (L - 0 : U32)), Nat.is_lt(U32.to_nat(1024), U32.to_nat((L - 0 : U32))), Arr.AR.u32.lt(1024, (L - 0 : U32))), h0)
  +hxN = Nt.lt.le2(U32.to_nat(nl), 1n+U32.to_nat(1024), U32.to_nat((L - 0 : U32)), hnl, h0N)
  Equal.trans(Bool, U32.is_lt(nl, (L - 0 : U32)), Nat.is_lt(U32.to_nat(nl), U32.to_nat((L - 0 : U32))), True{}, Arr.AR.u32.lt(nl, (L - 0 : U32)), hxN)

# 0 + n is n
def SLA(+nl: U32) -> {U32.to_nat((0 + nl : U32)) == U32.to_nat(nl) : Nat}:
  +UP = Arr.C4.Nat.up(32n, 1n)
  +NL = U32.to_nat(nl)
  +eZ = Equal.cong(Nat, Nat, z => Nat.add(z, NL), U32.to_nat(0), 0n, Arr.BP.U.zero())
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(0), NL), UP), Nat.is_lt(NL, UP), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, UP), Nat.add(U32.to_nat(0), NL), NL, eZ), Nt.u.val(nl))
  Equal.trans(Nat, U32.to_nat((0 + nl : U32)), Nat.add(U32.to_nat(0), NL), NL, Arr.BP.U.add(0, nl, h), eZ)

# n - n tests equal to 0
def SLY(+nl: U32) -> {U32.is_eq((nl - nl : U32), 0) == True{} : Bool}:
  C29.UEQ0((nl - nl : U32), Equal.trans(Nat, U32.to_nat((nl - nl : U32)), Nat.sub(U32.to_nat(nl), U32.to_nat(nl)), 0n, Arr.BP.U.sub(nl, nl, Pk.lt.irrefl(U32.to_nat(nl))), SUBN(U32.to_nat(nl))))

# Split (L - pos < 1024): the batch out full at L, nl = 1024 - (L - pos) zeros in a fresh batch
def SIMS(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == False{} : Bool}, +k: Nat, +hn: {U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)) == 1n+k : Nat},
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool},
    +f1: {U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat(((dd + pl : U32) - pos : U32))) : Nat}, +f2: {Nat.is_lt(U32.to_nat(((dd + pl : U32) - pos : U32)), 1n+U32.to_nat(1024)) == True{} : Bool},
    +f3: {U32.to_nat((pos + ((dd + pl : U32) - pos : U32) : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  +nl = (1024 - ((dd + pl : U32) - pos : U32) : U32)
  +L1 = (pos + ((dd + pl : U32) - pos : U32) : U32)
  +RN = U32.to_nat(((dd + pl : U32) - pos : U32))
  +LN = U32.to_nat((dd + pl : U32))
  +PN = U32.to_nat(pos)
  +hy0 = UNE0(nl, k, hn)
  +hm = SLM((dd + pl : U32), pos, hpl, f3)
  -CF0 = {Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)) : Tar.Cf}
  -CFE = {Tar.CfFull{Tar.CsZero{nl}, Words.Sink{Arr.AR.toArr(t), cap, L1}, False{}} : Tar.Cf}
  +eCF = Equal.trans(Tar.Cf, CF0, CFX(False{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFE,
    Equal.cong(Bool, Tar.Cf, x => CFX(x, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_lt(1024, ((dd + pl : U32) - pos : U32)), False{}, hc),
    Equal.trans(Tar.Cf, CFY(U32.is_eq(nl, 0), p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFY(False{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFE,
      Equal.cong(Bool, Tar.Cf, y => CFY(y, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_eq(nl, 0), False{}, hy0),
      Equal.trans(Tar.Cf, CFZ(U32.is_lt(L1, (dd + pl : U32)), p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFZ(False{}, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), CFE,
        Equal.cong(Bool, Tar.Cf, m => CFZ(m, p, Arr.AR.toArr(t), cap, pos, (dd + pl : U32)), U32.is_lt(L1, (dd + pl : U32)), False{}, hm),
        CGF(p, Words.Sink{Arr.AR.toArr(t), cap, L1}, nl, (dd + pl : U32)))))
  +eS = Equal.trans(Nat, Nat.add(RN, U32.to_nat(nl)), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024),
    Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat(nl), Nat.sub(U32.to_nat(1024), RN), f1), CE4.AS(RN, U32.to_nat(1024), f2))
  +hx = SLX(((dd + pl : U32) - pos : U32), (dd + pl : U32), h0, f1, f2)
  +hy2 = SLY(nl)
  +B2 = Tar.bx_after(Tar.bx_after(C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, L1), cc, (0 + nl : U32))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(x, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), CF0, CFE, eCF)
  +eT = Equal.trans(Tar.Mt, Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(CFE, sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))), Tar.m_turn(Tar.cr_finish(B2), mf(C30.YO(Arr.AR.toArr(t), dp, L1, (0 + nl : U32), o))),
    eM, FIN2(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, ha1, ha2, t, cap, L1, nl, sc, o, hx, hy2))
  +eP = Equal.trans(Nat, U32.to_nat(L1), Nat.add(PN, RN), Nat.add(RN, PN), f3, Nt.add.comm(PN, RN))
  +eA0 = SLA(nl)
  +eK = Equal.trans(Nat, Nat.add(RN, U32.to_nat((0 + nl : U32))), Nat.add(RN, U32.to_nat(nl)), U32.to_nat(1024), Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat((0 + nl : U32)), U32.to_nat(nl), eA0), eS)
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(L1), 1n+LN), Nat.is_lt(Nat.add(PN, RN), 1n+LN), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+LN), U32.to_nat(L1), Nat.add(PN, RN), f3), f4)
  (2n, (L1, ((0 + nl : U32), (B2, (RN, ({==}, (eT, (eP, (eK, hle)))))))))

# L - pos <= 1024: by the zeros left (0: SIMD, else SIMS)
def SIMN(n: Nat, mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == False{} : Bool}, +hn: {U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)) == n : Nat},
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool},
    +f1: {U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat(((dd + pl : U32) - pos : U32))) : Nat}, +f2: {Nat.is_lt(U32.to_nat(((dd + pl : U32) - pos : U32)), 1n+U32.to_nat(1024)) == True{} : Bool},
    +f3: {U32.to_nat((pos + ((dd + pl : U32) - pos : U32) : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(((dd + pl : U32) - pos : U32))), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  match n:
    case 0n:
      +RN = U32.to_nat(((dd + pl : U32) - pos : U32))
      +es = Equal.trans(Nat, Nat.sub(U32.to_nat(1024), RN), U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)), 0n, Equal.sym(Nat, U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)), Nat.sub(U32.to_nat(1024), RN), f1), hn)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(RN, z), Nat.sub(U32.to_nat(1024), RN), 0n, es)
      +eR = Equal.trans(Nat, RN, Nat.add(RN, 0n), U32.to_nat(1024), C23.ADD0(RN), Equal.trans(Nat, Nat.add(RN, 0n), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024), Equal.sym(Nat, Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), Nat.add(RN, 0n), e1), CE4.AS(RN, U32.to_nat(1024), f2)))
      SIMD(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, hc, C29.UEQ0((1024 - ((dd + pl : U32) - pos : U32) : U32), hn), f3, f4, eR)
    case 1n+k:
      SIMS(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, ha2, hc, k, hn, h0, hpl, f1, f2, f3, f4)

def SIMTP(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == True{} : Bool}, pt: CE4.PTF(1024, pos, (dd + pl : U32), 1024))
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  match pt:
    case (f1, r1):
      match r1:
        case (f2, r2):
          match r2:
            case (f3, f4):
              SIMT(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, hc, f3, f4)

def SIMNP(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == False{} : Bool},
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool}, pt: CE4.PTF(1024, pos, (dd + pl : U32), ((dd + pl : U32) - pos : U32)))
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  match pt:
    case (f1, r1):
      match r1:
        case (f2, r2):
          match r2:
            case (f3, f4):
              SIMN(U32.to_nat((1024 - ((dd + pl : U32) - pos : U32) : U32)), mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, ha2, hc, {==}, h0, hpl, f1, f2, f3, f4)

def SIMC(c: Bool, mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, ((dd + pl : U32) - pos : U32)) == c : Bool},
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  match c:
    case True{}:
      SIMTP(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, hc, CE4.PTc(True{}, 1024, pos, (dd + pl : U32), hc, hpl))
    case False{}:
      SIMNP(mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, ha2, hc, h0, hpl, CE4.PTc(False{}, 1024, pos, (dd + pl : U32), hc, hpl))

# the tail at fuel 1 + p, given 1024 < L and pos <= L
def SIM1(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo),
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat((dd + pl : U32))) == True{} : Bool})
    -> C30.SR(mf, Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)), bad, Arr.AR.toArr(t), dp, pos, (dd + pl : U32), o):
  SIMC(U32.is_lt(1024, ((dd + pl : U32) - pos : U32)), mf, dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch, t, cap, pos, sc, o, p, ha1, ha2, {==}, h0, hpl)

