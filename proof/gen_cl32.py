#!/usr/bin/env python3
# python3 proof/gen_cl32.py > proof/cl32.bend  (the head is proof/cl32_head.bend.in)
import os
HERE = os.path.dirname(os.path.abspath(__file__))
M = {
 '@BP@': '+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool',
 '@BA@': 'dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch',
 '@B@': 'C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)',
 '@L@': '(dd + pl : U32)',
 '@A@': 'Arr.AR.toArr(t)',
 '@S0@': 'Tar.m_turn(Tar.cf_end(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, C30.BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o))',
 '@R@': '((dd + pl : U32) - pos : U32)',
}
def sub(s):
  for _ in range(3):
    for k, v in M.items():
      s = s.replace(k, v)
  return s
out = [open(os.path.join(HERE, "cl32_head.bend.in")).read()]
P = lambda s: out.append(sub(s))

P('''
# Whole: the zeros fit; one batch out at P1, then cr_finish
def FIN1(mf: List<&2, U32> -> Tar.Mw, @BP@, ha: C30.HAPP(mf, Fo), +t: Arr.D.BT, +cap: U32, +P1: U32, +sc: Tar.Sc, +o: List<&2, U32>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}}, sc, @B@), mf(o)))
        == Tar.m_turn(Tar.cr_finish(Tar.bx_after(@B@, cc, P1)), mf(C30.YO(@A@, dp, P1, 0, o))) : Tar.Mt}:
  Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{Tar.SCPlain{Tar.CsDone{}, True{}, sc, Tar.bx_after(@B@, cc, P1)}, r}),
    Tar.m_answer(Tar.QAppend{Fo, @A@, 0, P1}, mf(o)), Tar.Mr{Tar.AArr{C30.rba(C30.RB(P1, @A@))}, mf(List.append(&2, U32, C30.rbo(C30.RB(P1, @A@)), o)), False{}}, ha(@A@, P1, o))

# Split: the batch out full at L1, a fresh batch takes nl, out, cr_finish
def FIN2(mf: List<&2, U32> -> Tar.Mw, @BP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +t: Arr.D.BT, +cap: U32, +L1: U32, +nl: U32, +sc: Tar.Sc, +o: List<&2, U32>,
    +hx: {U32.is_lt(nl, (@L@ - 0 : U32)) == True{} : Bool}, +hy: {U32.is_eq((nl - nl : U32), 0) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsZero{nl}, Words.Sink{@A@, cap, L1}, False{}}, sc, @B@), mf(o)))
        == Tar.m_turn(Tar.cr_finish(Tar.bx_after(Tar.bx_after(@B@, cc, L1), cc, (0 + nl : U32))), mf(C30.YO(@A@, dp, L1, (0 + nl : U32), o))) : Tar.Mt}:
  -B1 = Tar.bx_after(@B@, cc, L1)
  -B2 = Tar.bx_after(B1, cc, (0 + nl : U32))
  +o1 = List.append(&2, U32, C30.rbo(C30.RB(L1, @A@)), o)
  +o2 = C30.YO(@A@, dp, L1, (0 + nl : U32), o)
  -st1 = {Tar.SCPlain{Tar.CsZero{nl}, False{}, sc, B1} : Tar.St}
  -st2 = {Tar.SCPlain{Tar.CsDone{}, True{}, sc, B2} : Tar.St}
  -G = {Tar.Mw : Type}
  +e1 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(2n, Tar.Mt{st1, r}), Tar.m_answer(Tar.QAppend{Fo, @A@, 0, L1}, mf(o)), Tar.Mr{Tar.AArr{C30.rba(C30.RB(L1, @A@))}, mf(o1), False{}}, ha1(@A@, L1, o))
  +e2 = Equal.cong(Bool, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFW(x, nl, dp, cp, @L@), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_lt(nl, (@L@ - 0 : U32)), True{}, hx)
  +e3 = Equal.cong(Bool, Tar.Mt, y => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(y, nl, dp, cp, @L@), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_eq((nl - nl : U32), 0), True{}, hy)
  +e4 = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(x, sc, B1, Tar.sc_done(sc)), mf(o1))), CFV(True{}, nl, dp, cp, @L@), Tar.CfFull{Tar.CsDone{}, Words.Sink{C30.NB(dp), cp, (0 + nl : U32)}, True{}},
    CGD(16383n, U32.is_lt((0 + nl : U32), @L@), Words.Sink{C30.NB(dp), cp, (0 + nl : U32)}, @L@))
  +e5 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{st2, r}), Tar.m_answer(Tar.QAppend{Fo, C30.NB(dp), 0, (0 + nl : U32)}, mf(o1)), Tar.Mr{Tar.AArr{C30.rba(C30.RB((0 + nl : U32), C30.NB(dp)))}, mf(o2), False{}}, ha2(C30.NB(dp), (0 + nl : U32), o1))
  -X0 = {Tar.m_steps(2n, Tar.Mt{st1, Tar.m_answer(Tar.QAppend{Fo, @A@, 0, L1}, mf(o))}) : Tar.Mt}
  -X1 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFW(U32.is_lt(nl, (@L@ - 0 : U32)), nl, dp, cp, @L@), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X2 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(U32.is_eq((nl - nl : U32), 0), nl, dp, cp, @L@), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X3 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(CFV(True{}, nl, dp, cp, @L@), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  -X4 = {Tar.m_steps(1n, Tar.Mt{st2, Tar.m_answer(Tar.QAppend{Fo, C30.NB(dp), 0, (0 + nl : U32)}, mf(o1))}) : Tar.Mt}
  -Y = {Tar.m_turn(Tar.cr_finish(B2), mf(o2)) : Tar.Mt}
  Equal.trans(Tar.Mt, X0, X1, Y, e1,
    Equal.trans(Tar.Mt, X1, X2, Y, e2,
      Equal.trans(Tar.Mt, X2, X3, Y, e3,
        Equal.trans(Tar.Mt, X3, X4, Y, e4, e5))))
''')
M.update({'@CP@': 'mf: List<&2, U32> -> Tar.Mw, @BP@, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>, +p: Nat', '@CA@': 'mf, @BA@, t, cap, pos, sc, o, p', '@SR@': 'C30.SR(mf, @S0@, bad, @A@, dp, pos, @L@, o)', '@PT@': 'CE4.PTF(1024, pos, @L@, Tar.pick(c, 1024, @R@))'})

P('''
# Whole (1024 < L - pos): one batch out at pos + 1024
def SIMT(@CP@, ha: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == True{} : Bool},
    +f3: {U32.to_nat((pos + 1024 : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(1024)) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(1024)), 1n+U32.to_nat(@L@)) == True{} : Bool})
    -> @SR@:
  +P1 = (pos + 1024 : U32)
  +eCF = Equal.trans(Tar.Cf, Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{@A@, cap, pos}, @L@), CFX(True{}, p, @A@, cap, pos, @L@), Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}},
    Equal.cong(Bool, Tar.Cf, x => CFX(x, p, @A@, cap, pos, @L@), U32.is_lt(1024, @R@), True{}, hc),
    CGD(p, U32.is_lt(P1, @L@), Words.Sink{@A@, cap, P1}, @L@))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(x, sc, @B@), mf(o))), Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{@A@, cap, pos}, @L@), Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}}, eCF)
  +eS = Equal.trans(Tar.Mt, Tar.m_steps(1n, @S0@), Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}}, sc, @B@), mf(o))), Tar.m_turn(Tar.cr_finish(Tar.bx_after(@B@, cc, P1)), mf(C30.YO(@A@, dp, P1, 0, o))),
    eM, FIN1(mf, @BA@, ha, t, cap, P1, sc, o))
  +eP = Equal.trans(Nat, U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(1024)), Nat.add(U32.to_nat(1024), U32.to_nat(pos)), f3, Nt.add.comm(U32.to_nat(pos), U32.to_nat(1024)))
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(P1), 1n+U32.to_nat(@L@)), Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(1024)), 1n+U32.to_nat(@L@)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat(@L@)), U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(1024)), f3), f4)
  +eK = Equal.trans(Nat, Nat.add(U32.to_nat(1024), U32.to_nat(0)), Nat.add(U32.to_nat(1024), 0n), U32.to_nat(1024),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(1024), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Equal.sym(Nat, U32.to_nat(1024), Nat.add(U32.to_nat(1024), 0n), C23.ADD0(U32.to_nat(1024))))
  (1n, (P1, (0, (Tar.bx_after(@B@, cc, P1), (U32.to_nat(1024), ({==}, (eS, (eP, (eK, hle)))))))))

# L - pos = 1024: one batch out at pos + (L - pos)
def SIMD(@CP@, ha: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == False{} : Bool}, +hy: {U32.is_eq((1024 - @R@ : U32), 0) == True{} : Bool},
    +f3: {U32.to_nat((pos + @R@ : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(@R@)) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), 1n+U32.to_nat(@L@)) == True{} : Bool},
    +eR: {U32.to_nat(@R@) == U32.to_nat(1024) : Nat})
    -> @SR@:
  +P1 = (pos + @R@ : U32)
  +eCF = Equal.trans(Tar.Cf, Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{@A@, cap, pos}, @L@), CFY(True{}, p, @A@, cap, pos, @L@), Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}},
    Equal.trans(Tar.Cf, CFX(U32.is_lt(1024, @R@), p, @A@, cap, pos, @L@), CFY(U32.is_eq((1024 - @R@ : U32), 0), p, @A@, cap, pos, @L@), CFY(True{}, p, @A@, cap, pos, @L@),
      Equal.cong(Bool, Tar.Cf, x => CFX(x, p, @A@, cap, pos, @L@), U32.is_lt(1024, @R@), False{}, hc),
      Equal.cong(Bool, Tar.Cf, y => CFY(y, p, @A@, cap, pos, @L@), U32.is_eq((1024 - @R@ : U32), 0), True{}, hy)),
    CGD(p, U32.is_lt(P1, @L@), Words.Sink{@A@, cap, P1}, @L@))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(x, sc, @B@), mf(o))), Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{@A@, cap, pos}, @L@), Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}}, eCF)
  +eS = Equal.trans(Tar.Mt, Tar.m_steps(1n, @S0@), Tar.m_steps(1n, Tar.m_turn(Tar.cf_end(Tar.CfFull{Tar.CsDone{}, Words.Sink{@A@, cap, P1}, True{}}, sc, @B@), mf(o))), Tar.m_turn(Tar.cr_finish(Tar.bx_after(@B@, cc, P1)), mf(C30.YO(@A@, dp, P1, 0, o))),
    eM, FIN1(mf, @BA@, ha, t, cap, P1, sc, o))
  +eP = Equal.trans(Nat, U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), Nat.add(U32.to_nat(@R@), U32.to_nat(pos)), f3, Nt.add.comm(U32.to_nat(pos), U32.to_nat(@R@)))
  +eK = Equal.trans(Nat, Nat.add(U32.to_nat(@R@), U32.to_nat(0)), Nat.add(U32.to_nat(@R@), 0n), U32.to_nat(1024), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(@R@), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), Equal.trans(Nat, Nat.add(U32.to_nat(@R@), 0n), U32.to_nat(@R@), U32.to_nat(1024), Equal.sym(Nat, U32.to_nat(@R@), Nat.add(U32.to_nat(@R@), 0n), C23.ADD0(U32.to_nat(@R@))), eR))
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(P1), 1n+U32.to_nat(@L@)), Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), 1n+U32.to_nat(@L@)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U32.to_nat(@L@)), U32.to_nat(P1), Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), f3), f4)
  (1n, (P1, (0, (Tar.bx_after(@B@, cc, P1), (U32.to_nat(@R@), ({==}, (eS, (eP, (eK, hle)))))))))
''')

P('''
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
def SIMS(@CP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == False{} : Bool}, +k: Nat, +hn: {U32.to_nat((1024 - @R@ : U32)) == 1n+k : Nat},
    +h0: {U32.is_lt(1024, (@L@ - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(@L@)) == True{} : Bool},
    +f1: {U32.to_nat((1024 - @R@ : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat(@R@)) : Nat}, +f2: {Nat.is_lt(U32.to_nat(@R@), 1n+U32.to_nat(1024)) == True{} : Bool},
    +f3: {U32.to_nat((pos + @R@ : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(@R@)) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), 1n+U32.to_nat(@L@)) == True{} : Bool})
    -> @SR@:
  +nl = (1024 - @R@ : U32)
  +L1 = (pos + @R@ : U32)
  +RN = U32.to_nat(@R@)
  +LN = U32.to_nat(@L@)
  +PN = U32.to_nat(pos)
  +hy0 = UNE0(nl, k, hn)
  +hm = SLM(@L@, pos, hpl, f3)
  -CF0 = {Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{@A@, cap, pos}, @L@) : Tar.Cf}
  -CFE = {Tar.CfFull{Tar.CsZero{nl}, Words.Sink{@A@, cap, L1}, False{}} : Tar.Cf}
  +eCF = Equal.trans(Tar.Cf, CF0, CFX(False{}, p, @A@, cap, pos, @L@), CFE,
    Equal.cong(Bool, Tar.Cf, x => CFX(x, p, @A@, cap, pos, @L@), U32.is_lt(1024, @R@), False{}, hc),
    Equal.trans(Tar.Cf, CFY(U32.is_eq(nl, 0), p, @A@, cap, pos, @L@), CFY(False{}, p, @A@, cap, pos, @L@), CFE,
      Equal.cong(Bool, Tar.Cf, y => CFY(y, p, @A@, cap, pos, @L@), U32.is_eq(nl, 0), False{}, hy0),
      Equal.trans(Tar.Cf, CFZ(U32.is_lt(L1, @L@), p, @A@, cap, pos, @L@), CFZ(False{}, p, @A@, cap, pos, @L@), CFE,
        Equal.cong(Bool, Tar.Cf, m => CFZ(m, p, @A@, cap, pos, @L@), U32.is_lt(L1, @L@), False{}, hm),
        CGF(p, Words.Sink{@A@, cap, L1}, nl, @L@))))
  +eS = Equal.trans(Nat, Nat.add(RN, U32.to_nat(nl)), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024),
    Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat(nl), Nat.sub(U32.to_nat(1024), RN), f1), CE4.AS(RN, U32.to_nat(1024), f2))
  +hx = SLX(@R@, @L@, h0, f1, f2)
  +hy2 = SLY(nl)
  +B2 = Tar.bx_after(Tar.bx_after(@B@, cc, L1), cc, (0 + nl : U32))
  +eM = Equal.cong(Tar.Cf, Tar.Mt, x => Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(x, sc, @B@), mf(o))), CF0, CFE, eCF)
  +eT = Equal.trans(Tar.Mt, Tar.m_steps(2n, @S0@), Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(CFE, sc, @B@), mf(o))), Tar.m_turn(Tar.cr_finish(B2), mf(C30.YO(@A@, dp, L1, (0 + nl : U32), o))),
    eM, FIN2(mf, @BA@, ha1, ha2, t, cap, L1, nl, sc, o, hx, hy2))
  +eP = Equal.trans(Nat, U32.to_nat(L1), Nat.add(PN, RN), Nat.add(RN, PN), f3, Nt.add.comm(PN, RN))
  +eA0 = SLA(nl)
  +eK = Equal.trans(Nat, Nat.add(RN, U32.to_nat((0 + nl : U32))), Nat.add(RN, U32.to_nat(nl)), U32.to_nat(1024), Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat((0 + nl : U32)), U32.to_nat(nl), eA0), eS)
  +hle = Equal.trans(Bool, Nat.is_lt(U32.to_nat(L1), 1n+LN), Nat.is_lt(Nat.add(PN, RN), 1n+LN), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+LN), U32.to_nat(L1), Nat.add(PN, RN), f3), f4)
  (2n, (L1, ((0 + nl : U32), (B2, (RN, ({==}, (eT, (eP, (eK, hle)))))))))

# L - pos <= 1024: by the zeros left (0: SIMD, else SIMS)
def SIMN(n: Nat, @CP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == False{} : Bool}, +hn: {U32.to_nat((1024 - @R@ : U32)) == n : Nat},
    +h0: {U32.is_lt(1024, (@L@ - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(@L@)) == True{} : Bool},
    +f1: {U32.to_nat((1024 - @R@ : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat(@R@)) : Nat}, +f2: {Nat.is_lt(U32.to_nat(@R@), 1n+U32.to_nat(1024)) == True{} : Bool},
    +f3: {U32.to_nat((pos + @R@ : U32)) == Nat.add(U32.to_nat(pos), U32.to_nat(@R@)) : Nat},
    +f4: {Nat.is_lt(Nat.add(U32.to_nat(pos), U32.to_nat(@R@)), 1n+U32.to_nat(@L@)) == True{} : Bool})
    -> @SR@:
  match n:
    case 0n:
      +RN = U32.to_nat(@R@)
      +es = Equal.trans(Nat, Nat.sub(U32.to_nat(1024), RN), U32.to_nat((1024 - @R@ : U32)), 0n, Equal.sym(Nat, U32.to_nat((1024 - @R@ : U32)), Nat.sub(U32.to_nat(1024), RN), f1), hn)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(RN, z), Nat.sub(U32.to_nat(1024), RN), 0n, es)
      +eR = Equal.trans(Nat, RN, Nat.add(RN, 0n), U32.to_nat(1024), C23.ADD0(RN), Equal.trans(Nat, Nat.add(RN, 0n), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024), Equal.sym(Nat, Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), Nat.add(RN, 0n), e1), CE4.AS(RN, U32.to_nat(1024), f2)))
      SIMD(@CA@, ha1, hc, C29.UEQ0((1024 - @R@ : U32), hn), f3, f4, eR)
    case 1n+k:
      SIMS(@CA@, ha1, ha2, hc, k, hn, h0, hpl, f1, f2, f3, f4)

def SIMTP(@CP@, ha1: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == True{} : Bool}, pt: CE4.PTF(1024, pos, @L@, 1024))
    -> @SR@:
  match pt:
    case (f1, r1):
      match r1:
        case (f2, r2):
          match r2:
            case (f3, f4):
              SIMT(@CA@, ha1, hc, f3, f4)

def SIMNP(@CP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == False{} : Bool},
    +h0: {U32.is_lt(1024, (@L@ - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(@L@)) == True{} : Bool}, pt: CE4.PTF(1024, pos, @L@, @R@))
    -> @SR@:
  match pt:
    case (f1, r1):
      match r1:
        case (f2, r2):
          match r2:
            case (f3, f4):
              SIMN(U32.to_nat((1024 - @R@ : U32)), @CA@, ha1, ha2, hc, {==}, h0, hpl, f1, f2, f3, f4)

def SIMC(c: Bool, @CP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo), +hc: {U32.is_lt(1024, @R@) == c : Bool},
    +h0: {U32.is_lt(1024, (@L@ - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(@L@)) == True{} : Bool})
    -> @SR@:
  match c:
    case True{}:
      SIMTP(@CA@, ha1, hc, CE4.PTc(True{}, 1024, pos, @L@, hc, hpl))
    case False{}:
      SIMNP(@CA@, ha1, ha2, hc, h0, hpl, CE4.PTc(False{}, 1024, pos, @L@, hc, hpl))

# the tail at fuel 1 + p, given 1024 < L and pos <= L
def SIM1(@CP@, ha1: C30.HAPP(mf, Fo), ha2: C30.HAPP(mf, Fo),
    +h0: {U32.is_lt(1024, (@L@ - 0 : U32)) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(@L@)) == True{} : Bool})
    -> @SR@:
  SIMC(U32.is_lt(1024, @R@), @CA@, ha1, ha2, {==}, h0, hpl)
''')

print("\n".join(out))
