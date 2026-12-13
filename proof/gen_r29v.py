# bridge-real 29: lift an rl72-style fs layer family (stages K.x/.m/.s/.t, K)
# to ANY verbose flag v, the way gen_rl76.py lifted rl72 (FSR -> RL76.FSRV,
# XER/XEQ -> RL75.XERV/XEQV with fuel vp(v, FM), N = fxn(vp(v, FM), z0v)
# with rl75 ZVN/ZVR relating it to the v = False run, hN through RL76.VNM).
import re
import gen_r29lib as L

def edit_calls(text, name, fn):
    out = []
    i = 0
    pat = re.compile(r'(?<![\w.])' + re.escape(name) + r'\(')
    while True:
        m = pat.search(text, i)
        if not m:
            out.append(text[i:])
            break
        out.append(text[i:m.start()])
        j = m.end()
        depth = 1
        k = j
        while depth:
            if text[k] in '({[':
                depth += 1
            elif text[k] in ')}]':
                depth -= 1
            k += 1
        args = L.split_top(text[j:k - 1])
        out.append(fn(args))
        i = k
    return ''.join(out)

PE = 'Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")'
CS = 'Tar.comps(path)'

def vlift(src, mod, kinds, stages=None):
    D = L.local_defs(src)
    if stages is None:
        stages = []
        for K in kinds:
            stages += [K + '.x', K + '.m', K + '.s', K + '.t', K]
    defs = []
    for n in stages:
        p, r, b = L.sig(src, n)
        defs.append((n, p, r, b))
    kvi = {}
    out = []
    for n, p, r, b in defs:
        names = L.names(p)
        i = names.index('kv')
        kvi[n] = i
        p2 = p[:i + 1] + ['+v: Bool'] + p[i + 1:]
        out.append([n, p2, r, b])
    res = []
    for n, p, r, b in out:
        txt = 'def ' + n + '(' + ', '.join(p) + ')\n    -> ' + r + ':\n' + b.rstrip('\n')
        # FK from hf
        hf = [x for x in p if L.pname(x) == 'hf'][0]
        mm = re.match(r'\+hf: \{Nat\.is_lt\((.*), 1n\+RL29\.lw\(f, o\)\) == True\{\} : Bool\}$', hf.strip())
        FK = mm.group(1)
        txt = txt.replace(hf.strip(), '+hf: {Nat.is_lt(RL75.vn(v, ' + FK + '), 1n+RL29.lw(f, o)) == True{} : Bool}', 1)
        for h in ('FSR', 'RL72.FSR'):
            txt = edit_calls(txt, h, lambda a: 'RL76.FSRV(' + ', '.join(a[:6] + ['v'] + a[6:]) + ')')
        txt = edit_calls(txt, 'RL55.XER', lambda a: 'RL75.XERV(' + ', '.join(a[:6] + ['v'] + a[6:17] + ['RL75.vp(v, ' + a[17] + ')'] + a[18:]) + ')')
        # N, hN, hNl
        def nline(m):
            ind, rest = m.group(1), m.group(2)
            a = L.split_top(rest)
            FM, Z0 = a
            z = re.match(r'RL55\.z0\((.*)\)$', Z0, re.S)
            za = L.split_top(z.group(1))  # h, x, off, g, kv, ps
            Z0V = 'RL75.z0v(' + ', '.join(za[:5] + ['v', za[5]]) + ')'
            return (ind + '+N0 = RL28.fxn(' + FM + ', ' + Z0 + ')\n' + ind + '+N = RL28.fxn(RL75.vp(v, ' + FM + '), ' + Z0V + ')\n'
                    + ind + '+hlz = RL22.CS_LNIL(' + PE + ', ' + CS + ', hp)\n' + ind + '+hdz = RL22.CS_HASDD(' + PE + ', ' + CS + ', hp)\n'
                    + ind + '+eN = RL75.ZVN(v, ' + FM + ', ' + ', '.join([za[0], za[1], za[2], za[3], za[4], za[5]]) + ', hlz, hdz)\n')
        txt, c1 = re.subn(r'( *)\+N = RL28\.fxn\((.*)\)\n', nline, txt)
        def hnline(m):
            ind, rest = m.group(1), m.group(2)
            a = L.split_top(rest)
            assert a[0] == 'N'
            return (ind + '+hN0 = Nt.le.trans(' + ', '.join(['N0'] + a[1:]) + ')\n'
                    + ind + '+hN = Nt.le.rw(N, RL75.vn(v, N0), RL75.vn(v, ' + FK + '), eN, RL76.VNM(v, N0, ' + FK + ', hN0))\n')
        txt, c2 = re.subn(r'( *)\+hN = Nt\.le\.trans\((.*)\)\n', hnline, txt)
        txt, c3 = re.subn(r'\+hNl = Nt\.le\.trans\(N, ' + re.escape(FK) + r', RL29\.lw\(f, o\), hN, hf\)', '+hNl = Nt.le.trans(N, RL75.vn(v, ' + FK + '), RL29.lw(f, o), hN, hf)', txt)
        assert c1 == c2 == c3, (n, c1, c2, c3)
        # the device form (rl88): +Nn = fxn(FM, z0(..)) with hN = FXN_LE(..)
        # (in .m, which has hp) or hN / hNl as parameters (in .x)
        hasp = 'hp' in L.names(p)
        def fxv(FM, Z0):
            za = L.split_top(re.match(r'RL55\.z0\((.*)\)$', Z0, re.S).group(1))
            return 'RL28.fxn(RL75.vp(v, ' + FM + '), RL75.z0v(' + ', '.join(za[:5] + ['v', za[5]]) + '))', za
        def nnline(m):
            ind, rest = m.group(1), m.group(2)
            FM, Z0 = L.split_top(rest)
            NV, za = fxv(FM, Z0)
            o = ind + '+N0 = RL28.fxn(' + FM + ', ' + Z0 + ')\n' + ind + '+Nn = ' + NV + '\n'
            if hasp:
                o += (ind + '+hlz = RL22.CS_LNIL(' + PE + ', ' + CS + ', hp)\n' + ind + '+hdz = RL22.CS_HASDD(' + PE + ', ' + CS + ', hp)\n'
                      + ind + '+eN = RL75.ZVN(v, ' + FM + ', ' + ', '.join(za) + ', hlz, hdz)\n')
            return o
        txt, d1 = re.subn(r'( *)\+Nn = RL28\.fxn\((.*)\)\n', nnline, txt)
        def hnn(m):
            ind, rest = m.group(1), m.group(2)
            return (ind + '+hN0 = RL29.FXN_LE(' + rest + ')\n'
                    + ind + '+hN = Nt.le.rw(Nn, RL75.vn(v, N0), RL75.vn(v, ' + FK + '), eN, RL76.VNM(v, N0, ' + FK + ', hN0))\n')
        txt, d2 = re.subn(r'( *)\+hN = RL29\.FXN_LE\((.*)\)\n', hnn, txt)
        txt, d3 = re.subn(r'\+hNl = Nt\.le\.trans\(Nn, ' + re.escape(FK) + r', RL29\.lw\(f, o\), hN, hf\)', '+hNl = Nt.le.trans(Nn, RL75.vn(v, ' + FK + '), RL29.lw(f, o), hN, hf)', txt)
        assert d2 == d3 and (d2 == 0 or (d1 == d2 and hasp)), (n, d1, d2, d3)
        for pn in ('hN', 'hNl'):
            hx_ = [x for x in p if L.pname(x) == pn]
            if hx_ and d1:
                t0 = hx_[0].strip()
                mm = re.match(r'\+' + pn + r': \{Nat\.is_lt\(RL28\.fxn\((.*)\), (.*)\) == True\{\} : Bool\}$', t0, re.S)
                FM, Z0 = L.split_top(mm.group(1))
                NV, za = fxv(FM, Z0)
                bound = '1n+RL75.vn(v, ' + FK + ')' if pn == 'hN' else mm.group(2)
                txt = txt.replace(t0, '+' + pn + ': {Nat.is_lt(' + NV + ', ' + bound + ') == True{} : Bool}', 1)
        def xeq(a):
            FM = a[17]
            ps = a[10]
            Z0 = 'RL55.z0(' + ', '.join([a[0], a[5], a[6], a[8], a[9], ps]) + ')'
            Z0V = 'RL75.z0v(' + ', '.join([a[0], a[5], a[6], a[8], a[9], 'v', ps]) + ')'
            FZ = 'RL7.fxr(0n, RL7.FzX{' + a[18] + ', ' + a[19] + '})'
            he = ('Equal.trans(RL7.Fz, RL7.fxr(RL75.vp(v, ' + FM + '), ' + Z0V + '), RL7.fxr(' + FM + ', ' + Z0 + '), ' + FZ + ', RL75.ZVR(v, ' + FM + ', '
                  + ', '.join([a[0], a[5], a[6], a[8], a[9], ps]) + ', hlz, hdz), ' + a[23] + ')')
            return 'RL75.XEQV(' + ', '.join(a[:6] + ['v'] + a[6:17] + ['RL75.vp(v, ' + FM + ')'] + a[18:23] + [he]) + ')'
        txt = edit_calls(txt, 'RL55.XEQ', xeq)
        res.append([n, txt])
    # stage calls get v after kv; names get V
    final = []
    for n, txt in res:
        k = txt.index(':\n')
        hd, rest = txt[:k], txt[k:]
        for s in sorted(stages, key=len, reverse=True):
            rest = edit_calls(rest, s, lambda a, s=s: s + '(' + ', '.join(a[:kvi[s] + 1] + ['v'] + a[kvi[s] + 1:]) + ')')
        final.append(hd + rest)
    body = '\n\n'.join(final)
    for K in kinds:
        body = re.sub(r'(?<![\w.])' + re.escape(K) + r'(?=[.(])', K + 'V', body)
    others = [d for d in D if d not in stages]
    body = L.qualify(body, mod, others)
    return body
