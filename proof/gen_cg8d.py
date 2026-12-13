#!/usr/bin/env python3
# python3 proof/gen_cg8d.py > proof/cg8d.bend   (bridge-gzo 14)
# cg8d.bend.in with cg8c's abbreviations expanded and @GEN@ replaced by
# GSTARTF / SEEDF / PSEEDF: cg5b GSTART / cg5c SEED / PSEED's text with
#   CG5.LX(..) -> CG8C.LXF(.., T0, w0, B, U) (the start's frame),
#   LRG(..)    -> LRGF(.., T0, w0, B, U, hd, h2, hBL, <the start's FG>),
#   SEED(..)   -> SEEDF(.., N, hN, U, eU),
# and the parameters N, hN (4 N = |acc|), U, eU (U = 2^32) added.
import os, re
here = os.path.dirname(os.path.abspath(__file__))

def rd(f):
    return open(os.path.join(here, f)).read()

def defn(src, name):
    i = src.index('\ndef %s(' % name) + 1
    j = src.find('\ndef ', i)
    j = len(src) if j < 0 else j
    k = src.rfind('\n#', i, j)          # drop a trailing comment block
    if k > 0 and src[k:j].strip().startswith('#') and all(l.startswith('#') or not l.strip() for l in src[k+1:j].split('\n')):
        j = k
    return src[i:j].rstrip('\n') + '\n'

def close(s, i):
    # s[i] == '(' ; index of its matching ')'
    d = 0
    for k in range(i, len(s)):
        c = s[k]
        if c in '({<':
            d += 1
        elif c in ')}>':
            # '>' only closes a '<' opened by Sigma<..> / List<..>; treat
            # '=>' and '->' as text
            if c == '>' and s[k-1] in '=-':
                continue
            d -= 1
            if d == 0:
                return k
    raise Exception('unbalanced')

def args(s, i, j):
    # top-level comma split of s[i+1:j]
    out, d, st = [], 0, i + 1
    for k in range(i + 1, j):
        c = s[k]
        if c in '({<':
            d += 1
        elif c in ')}>':
            if c == '>' and s[k-1] in '=-':
                continue
            d -= 1
        elif c == ',' and d == 0:
            out.append(s[st:k].strip())
            st = k + 1
    out.append(s[st:j].strip())
    return out

def tcall(s, name, f):
    # rewrite every call name(..) by f(args) -> new text (innermost last)
    out, pos = [], 0
    pat = re.compile(r'(?<![\w.])' + re.escape(name) + r'\(')
    while True:
        m = pat.search(s, pos)
        if not m:
            out.append(s[pos:])
            return ''.join(out)
        i = m.end() - 1
        j = close(s, i)
        out.append(s[pos:m.start()])
        out.append(f(args(s, i, j)))
        pos = j + 1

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
UP = '+U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}'

def addparams(d, extra):
    # before the result arrow of the def's first line block
    i = d.index(') -> ') if ') -> ' in d.split('\n    -> ')[0] else d.index(')\n    -> ')
    return d[:i] + ',\n    ' + extra + d[i:]

def lxf(frame):
    return lambda a: 'CG8C.LXF(%s, %s)' % (', '.join(a), frame)

# GSTART (cg5b): the first batch, batch_new, T0 = Zt(D0), w0 = 0
C0 = 'Tar.m_cfg(False{}, level, threads, True{})'
CZ = 'Tar.m_cfg(True{}, level, threads, True{})'
D0 = 'U32.to_nat(Tar.cfg_depth(%s))' % C0
L0 = 'Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, %s})' % C0
BZ = 'Tar.Bx{0, 0, 0, U64.zero(), False{}, %s}' % CZ
FR0 = 'Pk.Zt(%s), 0n, CG3F.K(CG3.nb(%s)), U' % (D0, BZ)
g = defn(rd('cg5b.bend'), 'GSTART').replace('def GSTART(', 'def GSTARTF(', 1)
g = addparams(g, UP)
g = tcall(g, 'CG5.LX', lxf(FR0))
fg0 = ('BSF0(%s, %s, U, eU, hd, h2, hBL, Tar.cfg_depth(%s), Tar.cfg_cap(%s), {==}, hcap, Tar.sc_new(roots0, U64.zero(), U64.zero()), %s, {==}, {==})'
       % (D0, L0, CZ, CZ, BZ))
g = tcall(g, 'LRG', lambda a: 'LRGF(%s, %s, hd, h2, hBL, %s)' % (', '.join(a), FR0, fg0))

# SEED (cg5c): seeded batch, snk(D, acc, 32768), w0 = N
def q5(s):
    return re.sub(r'(?<![\w.])(OPLS|L1|Cz)\(', r'CG5C.\1(', s)
DS = 'U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))'
L1 = 'CG5C.L1(level, threads)'
BS = 'Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)}'
s = q5(defn(rd('cg5c.bend'), 'SEED')).replace('def SEED(', 'def SEEDF(', 1)
s = addparams(s, '+N: Nat, +hN: {Nat.double(Nat.double(N)) == Pk.lenn(acc) : Nat}, ' + UP)
FRS = 'Pk.packr(%s, acc), N, CG3F.K(CG3.nb(%s)), U' % (DS, BS)
s = tcall(s, 'CG5.LX', lxf(FRS))
# per source case: the src term from the case line
lines = s.split('\n')
cur = None
for k, l in enumerate(lines):
    m = re.match(r'\s+case (Tar\.Cs\w+)\{(.*)\}:', l)
    if m:
        cur = (m.group(1), [x.strip().lstrip('+') for x in m.group(2).split(',') if x.strip()])
        continue
    if 'CG5B.LRG(' in l:
        name, fs = cur
        srct = '%s{%s}' % (name, ', '.join(fs))
        if name == 'Tar.CsHead':
            ho = 'HOH(h, len, fd, size, path, %s, U, eU, x0, x2)' % L1
        else:
            ho = '{==}'
        lines[k] = l.replace('CG5B.LRG(', 'CG5B.LRG@%s@%s@(' % (srct, ho))
s = '\n'.join(lines)
def seedlrg(s):
    out, pos = [], 0
    pat = re.compile(r'CG5B\.LRG@([^@]*)@([^@]*)@\(')
    while True:
        m = pat.search(s, pos)
        if not m:
            out.append(s[pos:])
            return ''.join(out)
        i = m.end() - 1
        j = close(s, i)
        a = args(s, i, j)
        fg = ('BSF(%s, %s, U, eU, hd, h2, hBL, %s, acc, 32768, N, sc, %s, hP, hN, hl, %s, {==}, {==})'
              % (DS, L1, m.group(1), BS, m.group(2)))
        out.append(s[pos:m.start()])
        out.append('LRGF(%s, %s, hd, h2, hBL, %s)' % (', '.join(a), FRS, fg))
        pos = j + 1
s = seedlrg(s)

# PSEED (cg5c): the carry rc, SEEDF
p = q5(defn(rd('cg5c.bend'), 'PSEED')).replace('def PSEED(', 'def PSEEDF(', 1)
p = addparams(p, '+N: Nat, +hN: {Nat.double(Nat.double(N)) == Pk.lenn(rc) : Nat}, ' + UP)
FRP = 'Pk.packr(%s, rc), N, CG3F.K(CG3.nb(%s)), U' % (DS, BS)
p = tcall(p, 'CG5.LX', lxf(FRP))
p = tcall(p, 'SEED', lambda a: 'SEEDF(%s, N, hN, U, eU)' % ', '.join(a))

gen = ('# cg5b GSTART with the frame\n' + g + '\n# cg5c SEED with the frame\n' + s +
       '\n# cg5c PSEED with the frame\n' + p)
src = rd('cg8d.bend.in').replace('@GEN@', gen.rstrip('\n'))
for k, v in [('@CTXA@', CTXA), ('@CTX@', CTX), ('@FRMA@', FRMA), ('@FRM@', FRM), ('@FHA@', FHA), ('@FH@', FH),
             ('@DD@', DD), ('@MWO@', MWO), ('@MWV@', MWV)]:
    src = src.replace(k, v)
print(src)
