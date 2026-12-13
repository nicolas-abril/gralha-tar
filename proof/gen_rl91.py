# python3 proof/gen_rl91.py > proof/rl91.bend  (bridge-real 26)
# The DIRECTORY member's fs layer (kind 53, size 0), both branches: rl72
# FSL54U / rl81 FSL54R re-instantiated with the directory's node (RL12
# dir_n), entry EDir, the MEM copies rl90 MEMDIRU / MEMDIRR, the parents'
# offset 4 (mkdirat) in place of 6, the deferred list's new Dm / Df, and
# the directory's arithmetic (rl90 GD / G53 for hc, KUD / FBD for fb).
import os, re
here = os.path.dirname(os.path.abspath(__file__))

def stages(fn, pre):
    s = open(os.path.join(here, fn)).read()
    i = s.index('def %s.x(' % pre)
    return s[i:].rstrip() + '\n'

def balanced(t, i):
    # t[i] == '(' ; index after the matching ')'
    d = 0
    for j in range(i, len(t)):
        if t[j] == '(':
            d += 1
        elif t[j] == ')':
            d -= 1
            if d == 0:
                return j + 1
    raise Exception('unbalanced')

C = 'List.length(&2, String, M.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")))'

def inst(t, pre, name, mem_old, mem_new, root):
    t = t.replace('Hd.Mh{path, 54,', 'Hd.Mh{path, 53,').replace('RL7.mh_k(path, 54,', 'RL7.mh_k(path, 53,').replace('Hd.is_dev(54)', 'Hd.is_dev(53)')
    # the node
    n0 = t.count('F5.lmn(w, Fs.NFifo{')
    while 'F5.lmn(w, Fs.NFifo{' in t:
        i = t.index('F5.lmn(w, Fs.NFifo{')
        j = balanced(t, i + len('F5.lmn'))
        t = t[:i] + 'RL12.dir_n(w)' + t[j:]
    assert n0 > 0
    # the entry and its meta
    m = re.search(r'Fs\.EFifo\{(Fs\.Meta\{\(mode \.&\. 4095 : U32\), .*?, uid, gid\})\}', t)
    MD = m.group(1)
    t = t.replace('Fs.EFifo{%s}' % MD, 'Fs.EDir{%s}' % MD)
    assert 'EFifo' not in t and 'NFifo' not in t
    # the parents' offset
    t = t.replace('(6n + 0n : Nat)', '(4n + 0n : Nat)')
    assert mem_old + '(' in t
    t = t.replace(mem_old + '(', mem_new + '(')
    # the header's mh_k (for the Dm)
    i = t.index('RL7.mh_k(path, 53,')
    MHK = t[i:balanced(t, i + len('RL7.mh_k'))]
    if root:
        o = '(mode .&. 4095 : U32), uid, gid, U64.zero(),'
        assert MHK.count(o) == 1
        MHK = MHK.replace(o, '(mode .&. 4095 : U32), M.own_id(M.acct_id(Fs.users(w), uname), uid), M.own_id(M.acct_id(Fs.groups(w), gname), gid), U64.zero(),')
    DM = 'RL12.dm_new(Tar.comps(path), %s, M.nlen(Fs.nodes(w)))' % MHK
    DFL = 'M.Df{Tar.comps(path), %s, uname, gname} <> dfs' % MD
    post = 'RL13.sdrop(RL19.pk(stk, Tar.ini(Tar.comps(path))), stk), M.flen(fds)), defer,'
    assert post in t
    t = t.replace(post, 'RL13.sdrop(RL19.pk(stk, Tar.ini(Tar.comps(path))), stk), M.flen(fds)), %s <> defer,' % DM)
    # hdf: the deferred list grows
    hdf = re.compile(r'(\+hdf: \{F6\.xdf\(M\.x_ent\(CE1\.rd\(CE1\.Mm\{Hd\.Mh\{path, 53, [^}]*\}, \[\]\}\), M\.Xs\{M\.Ps\{w, fdsM\}, dfs\}\)\) == )dfs( : List<&2, M\.Df>\})')
    assert len(hdf.findall(t)) >= 1
    t = hdf.sub(lambda m: m.group(1) + DFL + m.group(2), t)
    mt = 'M.Xs{M.Ps{w, fdsM}, dfs}), RL13.npl(RL19.ptodo(stk, Tar.ini(Tar.comps(path))), M.flen(fds)), dfs)'
    assert t.count(mt) == 1
    t = t.replace(mt, mt[:-len('dfs)')] + DFL + ')')
    # fb after the step
    t = t.replace('Nat.add(NP, RL53.dres(dfs))', 'Nat.add(NP, RL53.dres(%s))' % DFL)
    t = t.replace('F6.xdf(X2), dfs, hdf)', 'F6.xdf(X2), %s, hdf)' % DFL)
    kold = '+K = Nat.add(M.flen(fds), Nat.add(Nat.add(Nat.add(1n+%s, 0n), 0n), RL53.dres(dfs)))' % C
    assert t.count(kold) == 1
    t = t.replace(kold, '+K = Nat.add(M.flen(fds), Nat.add(Nat.add(Nat.add(1n+%s, 0n), 1n+%s), RL53.dres(dfs)))' % (C, C))
    lines = t.split('\n')
    out = []
    for l in lines:
        s = l.lstrip()
        ind = l[:len(l) - len(s)]
        if s.startswith('+hA = Nt.le.lt(Nat.add(NP,'):
            out.append(ind + '+hA = RL90.FBD(NP, List.length(&2, String, Tar.comps(path)), %s, M.flen(fds), RL53.dres(dfs), hnp, hcl)' % C)
        elif s.startswith('+fb2 = Nt.lt.rw('):
            out.append(ind + '+fb2 = Nt.le.rw(Nat.add(M.flen(fds2), RL53.dresX(X2)), Nat.add(NP, RL53.dres(%s)), K, eF, hA)' % DFL)
        else:
            out.append(l)
    t = '\n'.join(out)
    # hc: the directory's Dm on the deferred list (rl90 GD)
    i = t.index('+hc = Nt.le.trans(RL31.fc(defer,')
    ind = t[t.rindex('\n', 0, i) + 1:i]
    j = t.index('\n' + ind + '(N, (', i)
    hSU = 'Nt.le.trans(RL13.slen(stk), M.flen(fds), U, RL70.SDL(stk, M.flen(fds), hQ), Nt.lt.le1(M.flen(fds), U, hfl))'
    t = t[:i] + '+hc = RL90.GD(defer, stk, Tar.comps(path), M.flen(fds), %s, M.nlen(Fs.nodes(w)), U, hdU, %s)' % (MHK, hSU) + t[j:]
    assert 'RL31.fc(defer,' not in t
    t = t.replace('RL70.fcq(U, Tar.ini(Tar.comps(path)))', 'RL90.G53(U, Tar.comps(path))')
    # the budget's form (rl72 KU -> rl90 KUD)
    t = re.sub(r'(?<![.\w])KU\(', 'RL90.KUD(', t).replace('RL72.KU(', 'RL90.KUD(')
    t = t.replace(pre, name)
    return t

U_TXT = stages('rl72.bend', 'FSL54U')
R_TXT = stages('rl81.bend', 'FSL54R')
for nm in ['FSR', 'KL', 'NPC', 'ISS', 'TQ', 'TUQ']:
    U_TXT = re.sub(r'(?<![.\w])%s\(' % nm, 'RL72.%s(' % nm, U_TXT)
R_TXT = re.sub(r'(?<![.\w])OUF\(', 'RL81.OUF(', R_TXT)

print('''# GENERATED by proof/gen_rl91.py (python3 proof/gen_rl91.py > proof/rl91.bend)
# bridge-real, layer 91: a DIRECTORY member's fs layer (kind 53, size 0),
# source-generic: rl72 FSR.
#   FSL53U(.. as rl72 FSL54U) : RL72.FSR(.., Fk = pf2(U, pf(ini(comps path),
#     4)), G = RL90.G53(U, comps path)).
#   FSL53R(.. as rl81 FSL54R) : RL72.FSR(.., Fk = 2 + (2 + pf2(U, pf(ini(comps
#     path), 4))), G = RL90.G53(U, comps path)).
# The FIFO's text with the directory's node (RL12 dir_n), entry EDir, rl90
# MEMDIRU / MEMDIRR (the parents' offset is 4: mkdirat), the new Dm on the
# deferred list (hc by rl90 GD) and the new Df (fb by rl90 FBD / KUD).''')
print(open(os.path.join(here, 'rl86.bend')).read().split('\nimport Base', 1)[1].split('\ndef ')[0].join(['import Base', '']).rstrip()
      .replace('import ./rl84.bend as RL84', 'import ./rl80.bend as RL80\nimport ./rl90.bend as RL90\nimport ./rl12.bend as RL12'))
print()
print(inst(U_TXT, 'FSL54U', 'FSL53U', 'RL71.MEMF', 'RL90.MEMDIRU', False))
print(inst(R_TXT, 'FSL54R', 'FSL53R', 'RL80.MEMFR', 'RL90.MEMDIRR', True))
