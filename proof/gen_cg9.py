#!/usr/bin/env python3
# python3 proof/gen_cg9.py > proof/cg9.bend   (bridge-gzo 18)
# cg9.bend.in with gen_cg8h1.py's parameter macros expanded and @VSE@
# replaced by its cases: one per constructor of core's St.
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
core = open(os.path.join(here, '..', 'core.bend')).read().split('\n')
sys.path.insert(0, here)
import importlib.util
spec = importlib.util.spec_from_file_location('g8h1', os.path.join(here, 'gen_cg8h1.py'))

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

vse = []
for name, n in ctors('St'):
    vse.append('        case %s:' % pat(name, n))
    vse.append('          Arr.C1.Bool.clash.ft(R, %s)' % ('hv' if name == 'SEnd' else 'he'))

# the macros of gen_cg8h1.py (without running its main part)
src8 = open(os.path.join(here, 'gen_cg8h1.py')).read().split('src = open(')[0]
g = {}
exec(src8, g)
M = dict(g['M'])
M['@VSE@'] = '\n'.join(vse)
src = open(os.path.join(here, 'cg9.bend.in')).read()
for k in sorted(M, key=len, reverse=True):
    src = src.replace(k, M[k])
sys.stdout.write(src)
