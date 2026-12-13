#!/usr/bin/env python3
# python3 proof/gen_rl54.py > proof/rl54.bend   (bridge-real 19)
import os
D = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(D, 'rl48.bend')).read().split('\n')
# rl48 ROOMA's lines from eK to eN2 (generic in d, h2, c, hc)
i0 = next(i for i, l in enumerate(src) if l.startswith('  +eK = RL42.KEEP'))
i1 = next(i for i, l in enumerate(src) if l.startswith('  +eN2 = '))
rooma = '\n'.join(src[i0:i1 + 1]).replace('LEQ(', 'RL48.LEQ(')
hand1 = open(os.path.join(D, 'rl54_head.bend.in')).read()
hand2 = open(os.path.join(D, 'rl54_mid.bend.in')).read()

SI = '"/dev/stdin"'
MW = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'
SHQ = 'BL.app(BL.str_bytes(Hd.head(h)), Q)'
def LOOK(f, o, T, t, n, b, e):
    return f'Tar.m_turn(Tar.pl_go({f}, {o}, Tar.AcWin{{Tar.WHead{{{t}}}, Arr.AR.toArr({T}), Tar.CIn{{{n}, {b}, {e}, {SI}}}}}, x, False{{}}), {MW})'
def lw(f, o): return f'RL29.lw({f}, {o})'
P0 = ('+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +ps: M.Ps, '
      '+inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, '
      '+h: Hd.Mh, +Q: List<&2, U32>, +pc: Nat')
A0 = 'f, o, T, t, n, base, eof, x, ps, inp, out, th, tr, ms, log, h, Q, pc'
PF = ('+hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, '
      '+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool}, '
      '+hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}, '
      '+kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, '
      '+hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, '
      '+U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, sp: SPH(h, Q, pc, inp, out, th)')
AF = 'hon, hg, N, eN, ok, mok, hm, hl, kb, hI, h8, U, eU, sp'
HF = '+hf: {Nat.is_lt(3n+pc, RL29.lw(f, o)) == True{} : Bool}'
L0 = LOOK('f', 'o', 'T', 't', 'n', 'base', 'eof')
L1 = LOOK('1n+f1', 'o1', 'T', 't', 'n', 'base', 'eof')
L2 = LOOK('f2', 'o1', 'T2', 't2', 'n2', 'base2', 'eof2')
L3 = LOOK('1n+f3', 'o3', 'T2', 't2', 'n2', 'base2', 'eof2')
XT = f'Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T5), Tar.CIn{{n5, base5, eof5, {SI}}}, f5, o5, x, False{{}}, off, n5, g, kv), {MW})'
P1 = (f'+c1: Nat, +f1: Nat, +o1: U64.U64, +e1: {{Tar.m_steps(c1, {L0}) == {L1} : Tar.Mt}}, '
      f'+d1: {{Nat.is_lt({lw("f","o")}, 2n+{lw("1n+f1","o1")}) == True{{}} : Bool}}')
A1 = 'c1, f1, o1, e1, d1'
P2 = (f'+C2: Nat, +f2: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool, '
      f'+e2: {{Tar.m_steps(C2, {L1}) == {L2} : Tar.Mt}}, +d2: {{Nat.is_lt(f1, 1n+f2) == True{{}} : Bool}}')
A2 = 'C2, f2, T2, t2, n2, base2, eof2, e2, d2'
P3 = (f'+c3: Nat, +f3: Nat, +o3: U64.U64, +e3: {{Tar.m_steps(c3, {L2}) == {L3} : Tar.Mt}}, '
      f'+d3: {{Nat.is_lt({lw("f2","o1")}, 2n+{lw("1n+f3","o3")}) == True{{}} : Bool}}')
A3 = 'c3, f3, o3, e3, d3'
HLT = f'HL(f, o, T, t, n, base, eof, x, ps, inp, out, th, tr, ms, log, h, Q, 4n+pc)'
def RDYQ(f, o, T, t, n, b, e):
    return f'RL48.RDYq({f}, {o}, Tar.WHead{{{t}}}, Arr.AR.toArr({T}), Tar.CIn{{{n}, {b}, {e}, {SI}}}, x, False{{}}, Tar.OqM{{}}, ps, inp, out, th, tr, ms, log)'
def READYQ(f, o, T, t, n, b, e, kz):
    return f'RL48.READYq({f}, {o}, Tar.WHead{{{t}}}, Arr.AR.toArr({T}), Tar.CIn{{{n}, {b}, {e}, {SI}}}, x, False{{}}, Tar.OqM{{}}, ps, inp, out, th, tr, ms, log, {kz})'

def nest(var, names, body, ind):
    out = []
    cur = var
    for k, nm in enumerate(names[:-1]):
        rest = f'r{var}{k}'
        out.append(' ' * ind + f'match {cur}:')
        out.append(' ' * (ind + 2) + f'case ({nm}, {rest}):')
        ind += 4
        cur = rest
    # last: bind the last name
    out.append(' ' * ind + f'match {cur}:')
    # cur is a pair of the last two? no: the last element is the tail itself
    return out, ind, cur

def unpack(var, names, ind, sub={}):
    # names: list of patterns for a right-nested tuple (a, (b, (c, d)));
    # sub[name] = (p1, p2): match that element at once
    lines = []
    cur = var
    for k in range(len(names) - 2):
        rest = f'{var}_{k}'
        lines.append(' ' * ind + f'match {cur}:')
        lines.append(' ' * (ind + 2) + f'case ({names[k]}, {rest}):')
        ind += 4
        if names[k] in sub:
            a, b = sub[names[k]]
            lines.append(' ' * ind + f'match {names[k]}:')
            lines.append(' ' * (ind + 2) + f'case ({a}, {b}):')
            ind += 4
        cur = rest
    lines.append(' ' * ind + f'match {cur}:')
    lines.append(' ' * (ind + 2) + f'case ({names[-2]}, {names[-1]}):')
    return lines, ind + 4

o = []
o.append(hand1.replace('@@ROOMA@@', rooma))
o.append(hand2)
o.append('''
# The head read, composed
# -----------------------
''')
# HDR4
hxn = ['+C4', '+f5', '+o5', '+T5', '+n5', '+base5', '+eof5', '+off', '+g', '+kv', '+e4', 'w', '+ho', '+na5', 'hq', 'hqo', '+hc']
o.append(f'def HDR4({P0}, {P1}, {P2}, {P3},\n    r: RL51.HX(f3, o3, T2, t2, n2, base2, eof2, {SI}, x, False{{}}, Tar.OqM{{}}, ps, inp, out, th, tr, ms, log, h, Q, 1n+pc))\n    -> {HLT}:')
ls, ind = unpack('r', hxn, 2)
o += ls
I = ' ' * ind
comp = f'RL36.COMP4(c1, C2, c3, C4, {L0}, {L1}, {L2}, {L3}, {XT}, RL36.MS4(c1, C2, c3, C4, {L0}), e1, e2, e3, e4)'
cost = f'COST({lw("f","o")}, {lw("f1","o1")}, {lw("f2","o1")}, {lw("1n+f3","o3")}, pc, {lw("f5","o5")}, d1, Nt.add.le.l(f1, f2, Nat.mul(U64.to_nat(o1), Tar.xinner(o1)), d2), d3, hc)'
o.append(I + f'(Nat.add(c1, Nat.add(C2, Nat.add(c3, C4))), (f5, (o5, (T5, (n5, (base5, (eof5, (off, (g, (kv, ({comp}, (w, (ho, (na5, (hq, (hqo, {cost}))))))))))))))))')
o.append('')
# HDR3
o.append(f'def HDR3({P0}, {PF}, {P1}, {P2},\n    j2: RL48.SJ(T2, t2, n2, base2, eof2, inp, {SHQ}), r2: RL48.RDYH(eof2, t2, n2), +qt2: Nat, +eq2: {{U32.to_nat(t2) == RL41.dd(qt2) : Nat}},\n    +na2: {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, +h2: {{Nat.is_lt(1n+pc, {lw("f2","o1")}) == True{{}} : Bool}},\n    r3: {RDYQ("f2", "o1", "T2", "t2", "n2", "base2", "eof2")})\n    -> {HLT}:')
ls, ind = unpack('r3', ['+c3', '+f3', '+o3', '+e3', '+d3'], 2)
o += ls
I = ' ' * ind
o.append(I + f'HDR4({A0}, {A1}, {A2}, {A3},')
o.append(I + f'  SPL(f3, o3, T2, t2, n2, base2, eof2, x, ps, inp, out, th, tr, ms, log, h, Q, pc, j2, r2, qt2, eq2, na2, hon, hg, N, eN, ok, mok, hm, hl, kb, U, eU, sp,')
o.append(I + f'    SND(1n, pc, {lw("f2","o1")}, {lw("1n+f3","o3")}, h2, d3)))')
o.append('')
# HDR2
o.append(f'def HDR2({P0}, {PF}, {HF}, {P1},\n    hd: HDTN(f1, o1, T, t, n, base, eof, {SI}, x, False{{}}, Tar.OqM{{}}, ps, inp, out, th, tr, ms, log, {SHQ}))\n    -> {HLT}:')
ls, ind = unpack('hd', ['+C2', '+f2', '+T2', '+t2', '+n2', '+base2', '+eof2', '+e2', 'j2', 'r2', 'a2', '+na2', '+d2'], 2, {'a2': ('+qt2', '+eq2')})
o += ls
I = ' ' * ind
o.append(I + f'+h1 = SND(1n, 2n+pc, {lw("f","o")}, {lw("1n+f1","o1")}, hf, d1)')
o.append(I + f'+h2 = Nt.lt.le2(1n+pc, {lw("f1","o1")}, {lw("f2","o1")}, h1, Nt.add.le.l(f1, f2, Nat.mul(U64.to_nat(o1), Tar.xinner(o1)), d2))')
kz2 = f'RL29.KZF(f2, o1, 0n, Nt.lt.succ(1n, {lw("f2","o1")}, Nt.le.lt(1n, 1n+pc, {lw("f2","o1")}, {{==}}, h2)))'
o.append(I + f'HDR3({A0}, {AF}, {A1}, {A2}, j2, r2, qt2, eq2, na2, h2,')
o.append(I + f'  {READYQ("f2", "o1", "T2", "t2", "n2", "base2", "eof2", kz2)})')
o.append('')
# HDR1
PJ = (f'j: RL48.SJ(T, t, n, base, eof, inp, {SHQ}), +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}}, '
      f'+qt: Nat, +eqt: {{U32.to_nat(t) == RL41.dd(qt) : Nat}}, +na: {{Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{{}} : Bool}}')
AJ = 'j, ht, qt, eqt, na'
o.append(f'def HDR1({P0}, {PJ}, {PF}, {HF},\n    r1: {RDYQ("f", "o", "T", "t", "n", "base", "eof")})\n    -> {HLT}:')
ls, ind = unpack('r1', ['+c1', '+f1', '+o1', '+e1', '+d1'], 2)
o += ls
I = ' ' * ind
o.append(I + f'HDR2({A0}, {AF}, hf, {A1},')
o.append(I + f'  HEADN(f1, o1, T, t, n, base, eof, {SI}, x, False{{}}, Tar.OqM{{}}, ps, inp, out, th, tr, ms, log, {SHQ}, hI, h8, qt, eqt, ht, na, j))')
o.append('')
kz1 = f'RL29.KZF(f, o, 0n, Nt.lt.succ(1n, {lw("f","o")}, Nt.le.lt(1n, 1n+pc, {lw("f","o")}, {{==}}, Nt.lt.k(2n, 1n+pc, {lw("f","o")}, hf))))'
o.append(f'# the head read from a look on stdin with rl53 INV\'s facts, to XQE\ndef HDR({P0}, {PJ}, {PF}, {HF})\n    -> {HLT}:')
o.append(f'  HDR1({A0}, {AJ}, {AF}, hf, {READYQ("f", "o", "T", "t", "n", "base", "eof", kz1)})')
o.append('')
print('\n'.join(o))
