#!/usr/bin/env python3
# python3 proof/gen_cg6.py > proof/cg6.bend   (bridge-gzo 9)
# cg6.bend.in with @TIS@ replaced by TIS's cases: one per constructor of
# core's St (a stop, SDie / SEnd, is {==}; any other clashes term == True).
import os, re
here = os.path.dirname(os.path.abspath(__file__))
core = open(os.path.join(here, '..', 'core.bend')).read().split('\n')
i = core.index('type St is Type:')
ctors = []
for l in core[i+1:]:
    if not l.startswith('  '):
        break
    m = re.match(r'  (\w+)\{(.*)\}\s*$', l)
    if not m:
        continue
    name, fs = m.group(1), m.group(2).strip()
    n = 0 if fs == '' else len([f for f in re.split(r',(?![^<]*>)', fs)])
    ctors.append((name, n))
out = []
for name, n in ctors:
    args = ', '.join('f%d' % k for k in range(n))
    pat = 'Tar.%s{%s}' % (name, args)
    out.append('    case %s:' % pat)
    if name in ('SDie', 'SEnd'):
        out.append('      {==}')
    else:
        out.append('      Arr.C1.Bool.clash.ft({C30.im(%s) == True{} : Bool}, h)' % pat)
src = open(os.path.join(here, 'cg6.bend.in')).read()
print(src.replace('@TIS@\n', '\n'.join(out) + '\n'), end='')
