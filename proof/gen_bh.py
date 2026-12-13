#!/usr/bin/env python3
# gen_bh.py: writes proof/bh.bend = bh_head.bend.in + the splits over core.bend's
# Req, St, Xo and Ans (read off core.bend). Run from bend2-tar-demo.
import re, os
here = os.path.dirname(os.path.abspath(__file__))
core = open(os.path.join(here, '..', 'core.bend')).read()

def ctors(ty):
    m = re.search(r'^type %s is \w+:\n((?:  .*\n)+)' % ty, core, re.M)
    out = []
    for l in m.group(1).splitlines():
        c = re.match(r'  (\w+)\{(.*)\}', l)
        if not c: continue
        fs = [f.split(':')[0].strip() for f in re.split(r',(?![^<]*>)', c.group(2)) if f.strip()]
        out.append((c.group(1), fs))
    return out

def pat(name, fs, pre='g', plus=''):
    return 'Tar.%s{%s}' % (name, ', '.join('%s%s%d' % (plus, pre, i) for i in range(len(fs))))

REQ, ST, XO, ANS = ctors('Req'), ctors('St'), ctors('Xo'), ctors('Ans')
FS = ['QOpenAt', 'QClose', 'QMkdirAt', 'QUnlinkAt', 'QSymlinkAt', 'QLinkAt', 'QMknodAt', 'QFMeta', 'QLMetaAt', 'QWho', 'QUserId', 'QGroupId']
GOES = FS + ['QSay', 'QErrText', 'QStatAt']
ENDS = ['QDie', 'QDone', 'QExit']
o = [open(os.path.join(here, 'bh_head.bend.in')).read()]
w = o.append
GOAL_EQ = '{ginv(%s) == True{} : Bool}'

w('''
# the invariant from its parts
# ----------------------------

def LQ(q: Tar.Req, -st: Tar.St, +h1: {lq(q) == True{} : Bool}, +h2: {sx_fin(st) == True{} : Bool}) -> {gq(q, st) == True{} : Bool}:
  match q:
''')
for c, fs in REQ:
    w('    case %s:\n' % pat(c, fs))
    if c in ENDS: w('      {==}\n')
    elif c in GOES: w('      h2\n')
    else: w('      Arr.C1.Bool.clash.ft({gq(%s, st) == True{} : Bool}, h1)\n' % pat(c, fs))

w('''
# the pass's end, and its next directory
def XE(ok: Bool, bad: Bool, +line: String) -> {ginv(Tar.x_end(ok, bad, line)) == True{} : Bool}:
  match ok, bad:
    case True{}, False{}:
      {==}
    case True{}, True{}:
      {==}
    case False{}, b:
      {==}

def XQ(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +line: String, f: Nat, +o: U64.U64, +h: {fx_lg(r) == True{} : Bool}) -> {ginv(Tar.x_q(r, Tar.CxFin{rest, 0, line, f, o})) == True{} : Bool}:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      LQ(q, Tar.SX{mc, xo, x, Tar.CxFin{rest, 0, line, f, o}}, h, {==})
    case Tar.FxSkip{x}:
      {==}
    case Tar.FxData{x, fd, m}:
      {==}

def FN(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, f: Nat, +o: U64.U64) -> {ginv(Tar.x_fin_next(rest, x, line, f, o)) == True{} : Bool}:
  match rest:
    case Nil{}:
      XE(String.eq(line, ""), Tar.xs_is_bad(x), line)
    case Con{d, t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          XQ(Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), t, line, f, o, GO(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x))

# the fs layer's move, taken in the pass
def XO(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, f: Nat, +o: U64.U64, +h: {fx_lg(r) == True{} : Bool}) -> {ginv(Tar.x_out(r, Tar.CxFin{rest, code, line, f, o})) == True{} : Bool}:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      LQ(q, Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}, h, {==})
    case Tar.FxSkip{x}:
      FN(rest, x, line, f, o)
    case Tar.FxData{x, fd, m}:
      {==}

# an fs answer spends a unit of fuel (x_spend), or dies at the step limit
def PK(z: Bool, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, f: Nat, +o: U64.U64, +h: {fx_lg(r) == True{} : Bool}) -> {ginv(Tar.x_park(z, r, Tar.CxFin{rest, code, line, f, o})) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      XO(r, rest, code, line, f, o, h)

def SPF(r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, f: Nat, +o: U64.U64, +h: {fx_lg(r) == True{} : Bool}) -> {ginv(Tar.x_spend(r, Tar.CxFin{rest, code, line, f, o})) == True{} : Bool}:
  match f:
    case 0n:
      PK(U64.is_zero(o), r, rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), h)
    case 1n+p:
      XO(r, rest, code, line, p, o, h)

# every answer to every request of the fs layer, in the pass: the move
# (a Go, not Data) handed on as a value with its equation and fact
def GP(g0: Tar.Go) -> Type:
  Sigma<&1, &1, Tar.Go, y => Sigma<&1, &1, {g0 == y : Tar.Go}, _ => {ginv(y) == True{} : Bool}>>

def ANSX(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +f: Nat, +o: U64.U64) -> GP(Tar.x_spend(Tar.x_ans(mc, xo, x, ans), Tar.CxFin{rest, code, line, f, o})):
  match xo:
''')
NEED = {
 'XoOpenP': ('AKv', 'OP(Tar.is_ok(k), U32.is_eq(k, 1), again, v, mc, x)'),
 'XoMkdirP': ('AKv', 'MP(Tar.is_ok(k) || U32.is_eq(k, 2), v, mc, x)'),
 'XoFinal': ('AKv', 'FEX(Tar.is_ok(k), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(k, 2), v, mc, x)'),
 'XoDirSt': ('AStat', 'DST(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)'),
 'XoDir2': ('AKv', 'FA(Tar.is_ok(k), v, mc, x)'),
 'XoFinSt': ('AStat', 'FST(Tar.is_ok(k) && Tar.mc_same(st, mc), mc, x)'),
 'XoUnlink': ('AKv', 'UL(Tar.is_ok(k) || U32.is_eq(k, 1), rmdir, mc, x)'),
 'XoMeta': ('ANum', 'MA(Tar.is_ok(e), e, mc, x)'),
 'XoErr': ('AStr', '{==}'),
 'XoLinkT': ('AKv', 'LT(Tar.is_ok(k), v, todo, tfds, tlast, mc, x)'),
 'XoLink': ('AKv', 'TC(tfds, Tar.is_ok(k), v, mc, x)'),
 'XoUid': ('AKv', 'UIA(k, v, mc, x)'),
 'XoGid': ('AKv', 'GIA(k, v, mc, x)'),
}
ANYB = {'XoSay': ('Tar.x_own(Tar.xs_root(x), mc, x)', 'OWN(Tar.xs_root(x), mc, x)'), 'XoClose': ('Tar.x_go(mc, x)', 'GO(mc, x)'), 'XoSkip': ('Tar.FxSkip{x}', '{==}'), 'XoTClose': ('Tar.x_tclose(tfds, ok, err, mc, x)', 'TC(tfds, ok, err, mc, x)')}
APAT = {'AKv': 'Tar.AKv{+k, +v}', 'ANum': 'Tar.ANum{+e}', 'AStr': 'Tar.AStr{+e, +s}', 'AStat': 'Tar.AStat{+k, +v, ws}'}
# x_ans's move for an AStat answer, the stat words read once (st)
STF = {'XoDirSt': 'Tar.x_dir_st(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)', 'XoFinSt': 'Tar.x_fin_st(Tar.is_ok(k) && Tar.mc_same(st, mc), mc, x)'}
BADA = 'Tar.FxQ{Tar.QSay{"tar: internal: an unexpected answer"}, Tar.XoSkip{}, mc, Tar.xs_bad(x)}'
AVAL = {'AKv': 'Tar.AKv{k, v}', 'ANum': 'Tar.ANum{e}', 'AStr': 'Tar.AStr{e, s}', 'AStat': 'Tar.AStat{k, v, ws}'}
CX = 'Tar.CxFin{rest, code, line, f, o}'
def leaf(fx, L, ind):
    return '%s(Tar.x_spend(%s, %s), ({==}, SPF(%s, rest, code, line, f, o, %s)))\n' % (ind, fx, CX, fx, L)
for c, fs in XO:
    fs = ['x' + f if f == 'line' else f for f in fs]
    w('    case Tar.%s{%s}:\n' % (c, ', '.join('+' + f for f in fs)))
    xov = 'Tar.%s{%s}' % (c, ', '.join(fs))
    if c in ANYB:
        w(leaf(ANYB[c][0], ANYB[c][1], '      ')); continue
    want, body = NEED[c]
    w('      match ans:\n')
    for a, afs in ANS:
        if a == want:
            w('        case %s:\n' % APAT[a])
            if a == 'AStat':
                w('          +st = Tar.stt_of(ws)\n')
                w(leaf(STF[c], body, '          '))
            else:
                w(leaf('Tar.x_ans(mc, %s, x, %s)' % (xov, AVAL[a]), body, '          '))
        else:
            w('        case %s:\n' % pat(a, afs, 'b'))
            w(leaf(BADA, '{==}', '          '))

IHT = '@g2: Tar.Go -> @n2: U32 -> @hg: {ginv(g2) == True{} : Bool} -> {Tar.mt_log(Tar.m_steps(p, Tar.m_turn(g2, Tar.Mw{Tar.OqY{n2}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}'
MW = '+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>'
w('''
# a move handed on as a package: the run's claim for its value is the claim for it
def SG(+p: Nat, -g0: Tar.Go, c: GP(g0), +n: U32, %s, ih: %s) -> {Tar.mt_log(Tar.m_steps(p, Tar.m_turn(g0, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}:
  match c:
    case (g, q):
      match q:
        case (e, hg):
          %%Equal.sym(Tar.Go, g0, g, e) : {Tar.mt_log(Tar.m_steps(p, Tar.m_turn(_, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}
          ih(g, n, hg)
''' % (MW, IHT))
w('''
# a step from the pass's state, given the run's claim for the next move
def S(+p: Nat, st: Tar.St, a: Tar.Ans, +n: U32, %s, +h: {sx_fin(st) == True{} : Bool}, ih: %s) -> {Tar.mt_log(Tar.m_steps(p, Tar.m_turn(Tar.step(st, a), Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}:
  match st:
''' % (MW, IHT))
SGOAL = '{Tar.mt_log(Tar.m_steps(p, Tar.m_turn(Tar.step(%s, a), Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}'
for c, fs in ST:
    w('    case %s:\n' % ('Tar.SX{+g0, g1, +g2, g3}' if c == 'SX' else pat(c, fs)))
    if c == 'SX':
        w('''      match g3:
        case Tar.CxFin{+rest, +code, +line, +f, +o}:
          SG(p, Tar.x_spend(Tar.x_ans(g0, g1, g2, a), Tar.CxFin{rest, code, line, f, o}), ANSX(g0, g1, g2, a, rest, code, line, f, o), n, ps, inp, out, th, tr, ms, log, ih)
        case Tar.CxWalk{c0, c1, c2, c3, c4, c5, c6, c7}:
          Arr.C1.Bool.clash.ft(%s, h)
''' % (SGOAL % 'Tar.SX{g0, g1, g2, Tar.CxWalk{c0, c1, c2, c3, c4, c5, c6, c7}}'))
    else:
        w('      Arr.C1.Bool.clash.ft(%s, h)\n' % (SGOAL % pat(c, fs)))

GG = '{Tar.mt_log(Tar.m_steps(%s, Tar.m_turn(Tar.Go{%s, st}, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}'
w('''
# the run at fuel 0 is the move's turn: the log stays
def G0(g: Tar.Go, +n: U32, %s, +h: {ginv(g) == True{} : Bool}) -> {Tar.mt_log(Tar.m_steps(0n, Tar.m_turn(g, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}:
  match g:
    case Tar.Go{q, st}:
      match q:
''' % MW)
for c, fs in REQ:
    P = pat(c, fs)
    w('        case %s:\n' % P)
    if c in ENDS or c in GOES: w('          {==}\n')
    else: w('          Arr.C1.Bool.clash.ft(%s, h)\n' % (GG % ('0n', P)))

w('''
# the run from a move with the invariant: the log stays, at any fuel
def G(fuel: Nat, g: Tar.Go, +n: U32, %s, +h: {ginv(g) == True{} : Bool}) -> {Tar.mt_log(Tar.m_steps(fuel, Tar.m_turn(g, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}))) == List.reverse(&2, Fs.Xe, log) : List<&2, Fs.Xe>}:
  match fuel:
    case 0n:
      G0(g, n, ps, inp, out, th, tr, ms, log, h)
    case 1n+(+p):
      match g:
        case Tar.Go{q, st}:
          match q:
''' % MW)
for c, fs in REQ:
    P = pat(c, fs)
    w('            case %s:\n' % (pat(c, fs, plus='+') if c in GOES else P))
    if c in ENDS:
        w('              {==}\n')
    elif c in GOES:
        if c in FS: a, nn = 'ra_f(Tar.fs_rq(%s), n)' % P, 'rn_f(Tar.fs_rq(%s), n)' % P
        elif c == 'QSay': a, nn = 'Tar.AGo{}', 'n'
        elif c == 'QStatAt': a, nn = 'Tar.st_ans(Tar.m_stat(String.is_empty(g1) && Bool.not(U32.is_eq(g0, 4294967295)), ps, g0, g1, Tar.u_nz(g2)))', 'n'
        else: a, nn = 'Tar.AStr{0, "error " ++ Ustar.dec(g0, "")}', 'n'
        w('              S(p, st, %s, %s, ps, inp, out, th, tr, ms, log, h, g2 => n2 => hg => G(p, g2, n2, ps, inp, out, th, tr, ms, log, hg))\n' % (a, nn))
    else:
        w('              Arr.C1.Bool.clash.ft(%s, h)\n' % (GG % ('1n+p', P)))

w('''
# Exported: LAWS' tar_bad_header
def BADH(fuel: Nat, +f: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, +extract: Tar.Xs, +verbose: Bool, +files: List<&2, Fs.Xe>) -> {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Fs.Xe, files) : List<&2, Fs.Xe>}:
  G(fuel, Tar.x_fin(extract, "tar: header checksum error", 0n, U64.zero()), 0, M.Ps{Tar.w_empty(), []}, [], [], 1, [], [], files, FN(Tar.xs_take_defer(extract), Tar.xs_no_defer(extract), "tar: header checksum error", 0n, U64.zero()))
''')
open(os.path.join(here, 'bh.bend'), 'w').write(''.join(o))
