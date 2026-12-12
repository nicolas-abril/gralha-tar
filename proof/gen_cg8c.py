#!/usr/bin/env python3
# python3 proof/gen_cg8c.py > proof/cg8c.bend   (bridge-gzo 14)
# cg8c.bend.in with its abbreviations expanded and @ZRR@ / @ZRN2@ replaced
# by their cases: one per constructor of core's Req / St.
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
CTX = ('+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
       '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32')
CTXA = 'ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L'
FRM = '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat'
FRMA = 'T0, w0, B, U'
FH = ('+hd: {Nat.is_lt(%s, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+%s, 32n) == True{} : Bool}, '
      '+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(%s)) == True{} : Bool}') % (DD, DD, DD)
FHA = 'hd, h2, hBL'
MWO = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'
MWV = 'Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log}'

def res(go):
    return ('Sigma<&1, &1, CG5.LXS(False{}, Tar.m_turn(%s, %s), %s), _ => CG8B.FI(Tar.m_turn(%s, %s), %s, T0, w0, L, B, U)>'
            % (go, MWO, CTXA, go, MWO, DD))

# ZRR: the request at a read state is a pread
out = []
st = 'Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}'
for name, n in ctors('Req'):
    if name == 'QPread':
        out += ['    case Tar.QPread{+fd, +at, a, +start, +n2}:', '      match h:', '        case (hq, hb):',
                '          (CG5.LRN2(%s, Tar.QPread{fd, at, a, start, n2}, %s, gn, eg, hw, hv, om),' % (CTXA, st),
                '           (hb, CG8B.AHR(%s, T0, w0, L, hd, h2, hBL, fd, at, a, start, n2, cap, pos, ps, hq)))' % DD]
    else:
        p = pat(name, n)
        out += ['    case %s:' % p, '      match h:', '        case (hq, hb):',
                '          Empty.absurd(%s, hq)' % res('Tar.Go{%s, %s}' % (p, st))]
zrr = '\n'.join(out) + '\n'

# ZRN2: per state
out = []
for name, n in ctors('St'):
    if name == 'SScan':
        s = 'Tar.SScan{k, sc, fuel, ob, bx}'
        out += ['    case %s:' % s, '      (CG5.LRN2(%s, q, %s, gn, eg, hw, hv, om), (h, Unit{}))' % (CTXA, s)]
    elif name == 'SCRd':
        s = 'Tar.SCRd{fuel, more, src, a, cap, pos, sc, bx}'
        out += ['    case %s:' % s, '      (CG5.LRN2(%s, q, %s, gn, eg, hw, hv, om), (h, Unit{}))' % (CTXA, s)]
    elif name == 'SDie':
        out += ['    case Tar.SDie{}:', '      (CG5.LRN2(%s, q, Tar.SDie{}, gn, eg, hw, hv, om), (Unit{}, Unit{}))' % CTXA]
    elif name == 'SCRead':
        out += ['    case Tar.SCRead{+fuel, +more, src, +cap, +pos, +n, +path, +sc, +bx}:',
                '      ZRR(%s, %s, %s, q, fuel, more, src, cap, pos, n, path, sc, bx, gn, eg, hw, hv, om, h)' % (CTXA, FRMA, FHA)]
    else:
        p = pat(name, n)
        out += ['    case %s:' % p, '      Empty.absurd(%s, hv)' % res('Tar.Go{q, %s}' % p)]
zrn2 = '\n'.join(out) + '\n'

src = open(os.path.join(here, 'cg8c.bend.in')).read()
src = src.replace('@ZRR@\n', zrr).replace('@ZRN2@\n', zrn2)
for k, v in [('@CTXA@', CTXA), ('@CTX@', CTX), ('@FRMA@', FRMA), ('@FRM@', FRM), ('@FHA@', FHA), ('@FH@', FH),
             ('@DD@', DD), ('@MWO@', MWO), ('@MWV@', MWV)]:
    src = src.replace(k, v)
print(src, end='')
