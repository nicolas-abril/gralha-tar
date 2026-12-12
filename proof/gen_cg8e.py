#!/usr/bin/env python3
# python3 proof/gen_cg8e.py > proof/cg8e.bend   (bridge-gzo 15)
# cg8e.bend.in with its abbreviations expanded and @FSTEPB@ replaced by its
# cases: one per constructor of core's St.
import os, re
here = os.path.dirname(os.path.abspath(__file__))
core = open(os.path.join(here, '..', 'core.bend')).read().split('\n')

def ctors(tname):
    i = core.index('type %s is Type:' % tname)
    cs = []
    for l in core[i+1:]:
        if not l.startswith('  '):
            break
        m = re.match(r'  (\w+)\{(.*)\}\s*$', l)
        if not m:
            continue
        name, fs = m.group(1), m.group(2).strip()
        n = 0 if fs == '' else len([f for f in re.split(r',(?![^<]*>)', fs)])
        cs.append((name, n))
    return cs

def pat(name, n, pre='f'):
    return 'Tar.%s{%s}' % (name, ', '.join('%s%d' % (pre, k) for k in range(n)))

DD = 'U32.to_nat(Tar.cfg_depth(C))'
ZP = ('+out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, '
      '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat')
ZA = 'out, vo, w, roots0, C, L, T0, w0, B, U'
FH = ('+hd: {Nat.is_lt(%s, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+%s, 32n) == True{} : Bool}, '
      '+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(%s)) == True{} : Bool}') % (DD, DD, DD)
G = (ZP + ', +B40: Nat, +B64: Nat, +eUA: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, ' + FH +
     ', +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, '
     '+hcap: {Tar.cfg_cap(C) == U32.shln(1, %s) : U32}' % DD)
GA = ZA + ', B40, B64, eUA, hd, h2, hBL, hg, hout, hcap'
KARGS = 'w, roots0, C, %s, L, U, B40, B64' % DD
KS = ('ke: CE15.KE(%s), kel: CE15.KEL(%s), keb: KEB0.KEBT(%s), kelb: KEB0.KELBT(%s)' % (KARGS, KARGS, KARGS, KARGS))
KA = 'ke, kel, keb, kelb'
MWO1 = 'Tar.Mw{Tar.OqM{}, ps, inp, out1, th, tr, ms, log}'
T1 = 'Tar.Mt{st1, Tar.Mr{a1, %s, False{}}}' % MWO1
ZB = (G + ', st1: Tar.St, a1: Tar.Ans, +ps: M.Ps, +inp: List<&2, U32>, +out1: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
      '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -T: Tar.Mt, +e1: {T == %s : Tar.Mt}' % T1)
ZBA = GA + ', st1, a1, ps, inp, out1, th, tr, ms, log, T, e1'
ZC = ('+hs: {CG5.vs0b(st1) == True{} : Bool}, +er: {Tar.Mr{a1, %s, False{}} == CG4.vmr(Tar.Mr{a1, %s, False{}}, out) : Tar.Mr}, '
      'om: CE9.OM(w, roots0, C, %s, L, CG4.imt(%s, vo)), j: C8.J(w, roots0, U, B40, B64, st1, a1, %s), '
      'm3: C8.MQ(w, roots0, U, B40, B64, T), +hi1: {C30.im(st1) == True{} : Bool}, %s') % (MWO1, MWO1, DD, T1, MWO1, KS)
ZCA = 'hs, er, om, j, m3, hi1, ' + KA
QPZ = 'CG6.QPZ(ds, w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hkb)'

PFX = 'D, T0, w0, L, U, B, eU, hd, h2, hB'
def res(st):
    return 'Sigma<&1, &1, CG3F.FG(Tar.step(CG3.cs(%s), a), D, T0, w0, L, B, U), _ => CG5D.lim(%s, L)>' % (st, st)

out = []
for name, n in ctors('St'):
    if name == 'SScan':
        s = 'Tar.SScan{k, sc, fuel, ob, bx}'
        out += ['    case %s:' % s, '      (CG8B.FSTEP(%s, %s, a, {==}, hi, fsi, ah), Unit{})' % (PFX, s)]
    elif name == 'SCRd':
        s = 'Tar.SCRd{fuel, more, src, ar, cap, pos, sc, bx}'
        out += ['    case %s:' % s, '      (CG8B.FSTEP(%s, %s, a, {==}, hi, fsi, ah), Unit{})' % (PFX, s)]
    elif name == 'SDie':
        out += ['    case Tar.SDie{}:', '      (CG8B.FSTEP(%s, Tar.SDie{}, a, {==}, hi, fsi, ah), Unit{})' % PFX]
    elif name == 'SCRead':
        s = 'Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}'
        out += ['    case Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, +bx}:', '      match fsi:',
                '        case (+eK, (+eL, +ec)):',
                '          (CG8B.FSTEP(%s, %s, a, {==}, hi, (eK, (eL, ec)), ah), LIMN(bx, L, eL))' % (PFX, s)]
    else:
        p = pat(name, n)
        out += ['    case %s:' % p, '      Arr.C1.Bool.clash.ft(%s, hs)' % res(p)]
fstepb = '\n'.join(out) + '\n'

src = open(os.path.join(here, 'cg8e.bend.in')).read()
src = src.replace('@FSTEPB@\n', fstepb)
for k, v in [('@ZBA@', ZBA), ('@ZB@', ZB), ('@ZCA@', ZCA), ('@ZC@', ZC), ('@GA@', GA), ('@G@', G), ('@ZP@', ZP), ('@ZA@', ZA),
             ('@FH@', FH), ('@KS@', KS), ('@KA@', KA), ('@MWO1@', MWO1), ('@T1@', T1), ('@QPZ@', QPZ), ('@DD@', DD)]:
    src = src.replace(k, v)
assert '@' not in src.replace('@unsafe', ''), [l for l in src.split('\n') if '@' in l][:3]
print(src, end='')
