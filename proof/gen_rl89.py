# python3 proof/gen_rl89.py > proof/rl89.bend  (bridge-real 26)
# The DEVICE members (kinds 51 / 52, size 0) for rl79's run, both branches:
# rl78's FK54U over rl88 FSL5kU (Fk 2, G 0, widened to the root bound by
# FSPWG), rl82's FK54R / FK54 / MSF54 over rl86 FSL5kR, and PRS5k split on
# is_root (fsm6 ENT_DEV_R mk's a node; ENT_DEV_U keeps the world).
import os, re
here = os.path.dirname(os.path.abspath(__file__))

def body(fn, start, stop=None):
    s = open(os.path.join(here, fn)).read()
    i = s.index(start)
    j = s.index(stop, i) if stop else len(s)
    return s[i:j].rstrip() + '\n'

FKR = 'RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat)))'
GR = 'RL70.fcq(U, Tar.ini(Tar.comps(path)))'
ROOTK = 'Nat.add(2n, Nat.add(2n, %s))' % FKR

def kind(K, B):
    H = 'Hd.Mh{path, %d, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}' % K
    MD = 'Fs.Meta{(mode .&. 4095 : U32), mtime, Hd.pick(M.needm(%s), ns, 0), uid, gid}' % H
    MAJ = 'Hd.pick(Hd.is_dev(%d), maj, 0)' % K
    MIN = 'Hd.pick(Hd.is_dev(%d), min, 0)' % K
    NODE = 'F5.lmn(w, Fs.NDev{M.new_meta(w, 384), %s, %s, %s}, True{}, %s, uname, gname)' % (B, MAJ, MIN, MD)
    T78 = body('rl78.bend', '# The state\'s flags', 'def MS54UZ(')
    T78 = T78.replace('%s, %s' % (FKR, GR), '2n, 0n')
    assert FKR not in T78
    T78 = T78.replace('RL72.FSL54U(', 'RL88.FSL%dU(' % K)
    old = 'U, eU, hcc, hcn, tm, hx, rb, hr0, fb, hf)'
    assert T78.count(old) == 1
    T78 = T78.replace(old, 'U, eU, hcc, tm, hx, rb, hr0, fb, hf)')
    T82 = body('rl82.bend', '# The FIFO as root', '# The frame across')
    T82 = T82.replace('RL81.FSL54R(', 'RL86.FSL%dR(' % K)
    # the non-root branch of FK54.k: FK5kU at (2, 0), widened
    i = T82.index('def FK54.k(')
    i = T82.index('    case False{}:\n', i)
    j = T82.index('    case True{}:\n', i)
    T82 = T82[:i] + ('    case False{}:\n      x => ps => rx => hx => fb => FSPWG(%s, x, ps, X, 2n, %s, 0n, %s, KUD(%s), {==},\n'
        '        FK54U(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, X, tm, hb)(x, ps, rx, hx, fb))\n') % (
        'Hd.Mh{path, 54, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}', ROOTK, GR, FKR) + T82[j:]
    PRS = '''# The frame across the device's model step
# ----------------------------------------

def PRS54.b(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>,
    +hp: {M.clean(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Some{Tar.comps(path)} : Maybe<&2, List<&2, String>>}, +td: Nat, +htd: {F16.tres(M.sinit(Tar.comps(path)), Fs.nodes(w), Fs.cwd(w)) == Some{td} : Maybe<&2, Nat>},
    +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(Fs.nodes(w), td) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(Tar.comps(path))) == None{} : Maybe<&2, Nat>},
    +b: Bool, +hb: {M.is_root(w) == b : Bool})
    -> {RL79.fr(F6.xw(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs}))) == RL79.fr(w) : RL79.Fr}:
  match b:
    case True{}:
      r = F6.ENT_DEV_R(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), MD, BB, MAJ, MIN, uname, gname, w, fds, dfs, Tar.comps(path), td, dm, dks, hb, hp, F11.CPB_CP(M.sinit(Tar.comps(path)), Fs.nodes(w), Fs.cwd(w), td, F16.TRES_CPB(M.sinit(Tar.comps(path)), Fs.nodes(w), Fs.cwd(w), td, htd)), hdn, hk, hcn)
      Equal.trans(RL79.Fr, RL79.fr(F6.xw(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs}))), RL79.fr(F4.mk(w, td, M.slast(Tar.comps(path)), NODE)), RL79.fr(w),
        Equal.cong(Fs.World, RL79.Fr, y => RL79.fr(y), F6.xw(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs})), F4.mk(w, td, M.slast(Tar.comps(path)), NODE), RL79.XRW(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, td, M.slast(Tar.comps(path)), NODE), dfs, r)),
        RL79.FRMK(w, td, M.slast(Tar.comps(path)), NODE))
    case False{}:
      r = F6.ENT_DEV_U(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), MD, BB, MAJ, MIN, uname, gname, w, fds, dfs, Tar.comps(path), td, hb, hp, F11.CPB_CP(M.sinit(Tar.comps(path)), Fs.nodes(w), Fs.cwd(w), td, F16.TRES_CPB(M.sinit(Tar.comps(path)), Fs.nodes(w), Fs.cwd(w), td, htd)))
      Equal.cong(Fs.World, RL79.Fr, y => RL79.fr(y), F6.xw(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs})), w, RL79.XRW(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs}), w, dfs, r))

def PRS54.t(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, tq: RL72.TQ(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), w, Tar.comps(path)))
    -> {RL79.fr(F6.xw(M.x_ent(CE1.rd(CE1.Mm{HH, []}), M.Xs{M.Ps{w, fds}, dfs}))) == RL79.fr(w) : RL79.Fr}:
  match tq:
    case (+hp, tds):
      match tds:
        case (+td, tds1):
          match tds1:
            case (+htd, tdp):
              match tdp:
                case (+dm, tdp1):
                  match tdp1:
                    case (+dks, tdp2):
                      match tdp2:
                        case (+hdn, +hk):
                          PRS54.b(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, hcn, w, fds, dfs, hp, td, htd, dm, dks, hdn, hk, M.is_root(w), {==})

'''
    PRS = PRS.replace('HH', H).replace('MD', MD).replace('BB', B).replace('MAJ', MAJ).replace('MIN', MIN).replace('NODE', NODE)
    T82b = body('rl82.bend', 'def PRS54.x(')
    T82b = T82b.replace('Fs.EFifo{%s}' % MD.replace('%d' % K, '54').replace(H, 'Hd.Mh{path, 54, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}'),
                        'Fs.EDev{%s, %s, %s, %s}' % (MD.replace(H, 'Hd.Mh{path, 54, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}'), B, MAJ, MIN))
    assert 'EFifo' not in T82b
    T = T78 + '\n' + T82 + '\n' + PRS + T82b
    T = T.replace('Hd.Mh{path, 54,', 'Hd.Mh{path, %d,' % K)
    T = T.replace('Tar.meta_kind(54)', 'Tar.meta_kind(%d)' % K).replace('U32.is_eq(54, Ustar.bad_kind())', 'U32.is_eq(%d, Ustar.bad_kind())' % K)
    T = T.replace('RL77.MSZ(path, 54,', 'RL77.MSZ(path, %d,' % K)
    T = re.sub(r'(?<![.\w])FSPW\(', 'RL82.FSPW(', T)
    T = re.sub(r'(?<![.\w])KUR\(', 'RL82.KUR(', T)
    for a in ['FK54U', 'FK54R', 'FK54', 'PRS54', 'MSF54']:
        T = re.sub(r'(?<![.\w])%s(?=[.(])' % a, a.replace('54', str(K)), T)
    T = T.replace('The FIFO as root', 'The device as root (kind %d)' % K)
    bad = [l for l in T.split('\n') if '54' in l.replace('5400', '')]
    assert 'EFifo' not in T and 'NFifo' not in T and not bad, bad[:3]
    return T

HEAD = '''# GENERATED by proof/gen_rl89.py (python3 proof/gen_rl89.py > proof/rl89.bend)
# bridge-real, layer 89: the DEVICE members (kind 51: character, 52:
# block; size 0) for rl79's run, both branches.
#   FSRWG / FSPWG: rl72 FSR / rl77 FSP hold for a larger fs bound Fk' AND a
#     larger G' (rl82 FSRW / FSPW widen Fk only).
#   FK5kU(h's fields, U, hcc, hcn, X, tm, hr: not is_root(xw X))
#     : RL77.FK(h, X, U, 2, 0) (rl88 FSL5kU: as non-root tar x skips it).
#   FK5kR / FK5k: RL77.FK(h, X, U, Fk, G) with the root bound Fk = 2 + (2 +
#     pf2(U, pf(ini(comps path), 6))), G = fcq(U, ini(comps path)) (rl86
#     FSL5kR as root; the non-root branch FK5kU widened by FSPWG).
#   PRS5k(h's fields, hcc, hcn) : RL79.PRS(Mm{h, []}): split on is_root
#     (fsm6 ENT_DEV_R mk's a node: RL79.FRMK; ENT_DEV_U keeps the world).
#   MSF5k(.. as RL82.MSF54) : RL79.MSF(Mm{h, []}, tl, z, cz(pc h, Fk, G), U, F0, ..).'''

def main():
    imps = open(os.path.join(here, 'rl82.bend')).read().split('\n# A larger fs bound')[0].split('\nimport Base', 1)[1]
    print(HEAD)
    print(('import Base' + imps).rstrip())
    print('import ./rl82.bend as RL82\nimport ./rl86.bend as RL86\nimport ./rl88.bend as RL88\n')
    print('''# A larger fs bound and G
# ------------------------

def FSRWG(+h: Hd.Mh, -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +X: M.Xs, +E: Fs.Xe, +Fk: Nat, +Fk2: Nat, +G: Nat, +G2: Nat,
    +hk: {Nat.is_lt(Fk, 1n+Fk2) == True{} : Bool}, +hg: {Nat.is_lt(G, 1n+G2) == True{} : Bool}, r: RL72.FSR(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, E, Fk, G))
    -> RL72.FSR(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, E, Fk2, G2):
  match r:
    case (+N, r1):
      match r1:
        case (+x2, r2):
          match r2:
            case (+ps2, r3):
              match r3:
                case (+tr2, r4):
                  match r4:
                    case (+ms2, r5):
                      match r5:
                        case (+log2, r6):
                          match r6:
                            case (+e, r7):
                              match r7:
                                case (rx, r8):
                                  match r8:
                                    case (+hx, r9):
                                      match r9:
                                        case (+fb, r10):
                                          match r10:
                                            case (+hc, r11):
                                              match r11:
                                                case (+hN, +fu):
                                                  +A = RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2)))
                                                  +B = RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x)))
                                                  (N, (x2, (ps2, (tr2, (ms2, (log2, (e, (rx, (hx, (fb, (Nt.le.trans(A, Nat.add(B, G), Nat.add(B, G2), hc, Nt.add.le.r(B, G, G2, hg)), (Nt.le.trans(N, Fk, Fk2, hN, hk), fu))))))))))))

def FSPWG(+h: Hd.Mh, +x: Tar.Xs, +ps: M.Ps, +X: M.Xs, +Fk: Nat, +Fk2: Nat, +G: Nat, +G2: Nat, +hk: {Nat.is_lt(Fk, 1n+Fk2) == True{} : Bool}, +hg: {Nat.is_lt(G, 1n+G2) == True{} : Bool}, p: RL77.FSP(h, x, ps, X, Fk, G))
    -> RL77.FSP(h, x, ps, X, Fk2, G2):
  a => src => f => o => off => n => g => kv => inp => out => th => tr => ms => log => hf =>
    FSRWG(h, a, src, f, o, x, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, CE1.rd(CE1.Mm{h, []}), Fk, Fk2, G, G2, hk, hg,
      p(a, src, f, o, off, n, g, kv, inp, out, th, tr, ms, log, Nt.le.trans(Fk, Fk2, RL29.lw(f, o), hk, hf)))

# 2 is below the root bound
def KUD(+K: Nat) -> {Nat.is_lt(2n, 1n+Nat.add(2n, Nat.add(2n, K))) == True{} : Bool}:
  Nt.le.addr(2n, Nat.add(2n, K))
''')
    print(kind(51, 'False{}'))
    print('# kind 52\n# -------\n')
    print(kind(52, 'True{}'))

main()
