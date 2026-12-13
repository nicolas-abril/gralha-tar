#!/usr/bin/env python3
# python3 proof/gen_cg8b.py > proof/cg8b.bend   (bridge-gzo 14)
# cg8b.bend.in with @FSTEP@ replaced by its cases: one per constructor of
# core's St (and of Cs at a read state).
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

PFX = 'D, T0, w0, L, U, B, eU, hd, h2, hB'
FR = 'D, T0, w0, L, B, U'
MW = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'

# FSTEP
out = []
for name, n in ctors('St'):
    p = pat(name, n)
    if name == 'SScan':
        out += ['    case Tar.SScan{k, sc, fuel, ob, bx}:',
                '      CG3F.STEPF(%s, Tar.SScan{k, sc, fuel, ob, bx}, a, hv, fsi, ah)' % PFX]
    elif name in ('SCRead', 'SCRd'):
        if name == 'SCRead':
            flds = 'fuel, more, %s, cap, pos, n, path, sc, bx'
            irs = 'IRS(fuel, more, %s, cap, pos, n, path, sc, bx, hi)'
        else:
            flds = 'fuel, more, %s, a2, cap, pos, sc, bx'
            irs = 'IRD(fuel, more, %s, a2, cap, pos, sc, bx, hi)'
        out += ['    case Tar.%s{%s}:' % (name, flds % 'src'), '      match src:']
        for cn, cnn in ctors('Cs'):
            cp = pat(cn, cnn, 'c')
            st = 'Tar.%s{%s}' % (name, flds % cp)
            out.append('        case %s:' % cp)
            if cn in ('CsPad', 'CsData'):
                if name == 'SCRead':
                    out.append('          CG3F.STEPF(%s, %s, a, hv, ({==}, fsi), ah)' % (PFX, st))
                else:
                    out += ['          match fsi:', '            case (fw, hb):',
                            '              CG3F.STEPF(%s, %s, a, hv, (fw, ({==}, hb)), ah)' % (PFX, st)]
            else:
                out.append('          Arr.C1.Bool.clash.ft(CG3F.FG(Tar.step(CG3.cs(%s), a), %s), %s)' % (st, FR, irs % cp))
    elif name == 'SDie':
        out.append('    case Tar.SDie{}:')
        out.append('      CG3F.STEPF(%s, Tar.SDie{}, a, hv, Unit{}, ah)' % PFX)
    else:
        out.append('    case %s:' % p)
        out.append('      Empty.absurd(CG3F.FG(Tar.step(CG3.cs(%s), a), %s), hv)' % (p, FR))
fstep = '\n'.join(out) + '\n'

src = open(os.path.join(here, 'cg8b.bend.in')).read()
src = src.replace('@FSTEP@\n', fstep)
print(src, end='')
