#!/usr/bin/env python3
# Generates proof/tm3.bend (tar_total's step and run, route B) from
# tm3_head.bend.in, core.bend's St, Req and Ans, the per-state table
# below, tm_run.bend.in (via gen_tm.py's template) and tm3_tail.bend.in.
# Usage: python3 proof/gen_tm3.py > proof/tm3.bend
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
core = open(os.path.join(here, '..', 'core.bend')).read()

def ctors(ty):
    body = core[core.index('type %s is Type:' % ty):]
    body = body[:body.index('\n\n')]
    out = []
    for m in re.finditer(r'^  (\w+)\{([^}]*)\}', body, re.M):
        fs = []
        depth = 0; cur = ''
        for ch in m.group(2):
            if ch == '<': depth += 1
            if ch == '>': depth -= 1
            if ch == ',' and depth == 0:
                fs.append(cur); cur = ''
            else:
                cur += ch
        if cur.strip(): fs.append(cur)
        out.append((m.group(1), [(f.split(':', 1)[0].strip(), f.split(':', 1)[1].strip()) for f in fs]))
    return out

DATA = {'Bool', 'String', 'Nat', 'U32', 'U64.U64', 'Xs'}
ST, REQ, ANS = ctors('St'), ctors('Req'), ctors('Ans')

def pat(c, fs, pre='z_', plus=True, keep=()):
    return 'Tar.%s{%s}' % (c, ', '.join(('+' if plus and (t in DATA or n in keep) else '') + pre + n for n, t in fs))

def val(c, fs, pre='z_'):
    return 'Tar.%s{%s}' % (c, ', '.join(pre + n for n, t in fs))

DIE = 'Tar.die("tar: internal: an answer the machine did not ask for")'
RPT = 'T1.RP(W.Ii, W.Pp, 0n, B, %s)'

# the fine states: their potential (over z_ fields), for TURN's RUNR
POT = {
  'SXChk': '5n+W.qd(W.yq(z_gz))', 'SXChk2': '4n+W.qd(W.yq(z_gz))', 'SXWho': '3n+W.qd(W.yq(z_gz))', 'SXOpen': '2n+W.qd(W.yq(z_gz))',
  'SXSize': '1n+W.qd(W.yq(z_gz))', 'SXIn': 'W.qd(W.yq(z_gz))', 'SXFirst': 'W.qd(W.yq(z_gz))',
  'SOIn': 'W.qd(W.pot(z_f, z_o))', 'SOArr': '2n+W.qd(W.pot(z_f, z_o))',
  'SXMeta': '1n+W.qd(W.pot(z_f, z_o))', 'SXClose': 'W.qd(W.pot(z_f, z_o))', 'SXStop': '1n+W.qd(W.pot(z_f, z_o))',
  'SOIn2': 'W.qd(W.pot(z_f, z_o))', 'SOFeed': 'W.qd(W.pot(z_f, z_o))', 'SOFeedIn': 'W.qd(W.pot(z_f, z_o))',
  'SOYield': 'W.qd(W.pot(z_f, z_o))', 'SOWin': 'W.qd(W.pot(Tar.xinner(z_o), z_o))', 'SORd': 'W.qd(W.pot(Tar.xinner(z_o), z_o))',
}
CX = dict(ctors('Cx'))

o = []
w = o.append
w(open(os.path.join(here, 'tm3_head.bend.in')).read())

# MST
w('\n# a request that ends the run stops it, whoever answers')
w('def MST(q: Tar.Req, st: Tar.St, mw: Tar.Mw, +B: Nat, h: {W.stq(q) == True{} : Bool}) -> %s:' % (RPT % 'Tar.Mt{st, Tar.m_answer(q, mw)}'))
w('  match q:')
mwf = 'os, ps, inp, out, th, tr, ms, log'
for c, fs in REQ:
    w('    case %s:' % pat(c, fs, 'r_', plus=False))
    if c in ('QDie', 'QDone', 'QExit'):
        w('      match mw:')
        w('        case Tar.Mw{%s}:' % mwf)
        w('          match os:')
        for oc, ofs in ctors('Oq'):
            oq = val(oc, ofs, 'o_')
            w('            case %s:' % val(oc, ofs, 'o_'))
            w('              (Tar.Mt{st, Tar.m_answer(%s, Tar.Mw{%s, ps, inp, out, th, tr, ms, log})}, ({==}, Unit{}))' % (val(c, fs, 'r_'), oq))
    else:
        w('      Arr.C1.Bool.clash.ft(%s, h)' % (RPT % ('Tar.Mt{st, Tar.m_answer(%s, mw)}' % val(c, fs, 'r_'))))

# TURN
w('\n# a Go with gok, turned')
w('def TURN(g: Tar.Go, mw: Tar.Mw, +B: Nat, h: {W.gok(g, B) == True{} : Bool}) -> %s:' % (RPT % 'Tar.m_turn(g, mw)'))
w('  match g:')
w('    case Tar.Go{q, st}:')
w('      match st:')
def runr(stv, n):
    return 'RUNR(%s, Tar.m_answer(q, mw), B, %s, {==}, {==}, h)' % (stv, n)
def clashT(stv):
    return 'Arr.C1.Bool.clash.ft(%s, h)' % (RPT % ('Tar.Mt{%s, Tar.m_answer(q, mw)}' % stv))
for c, fs in ST:
    w('        case %s:' % pat(c, fs))
    v = val(c, fs)
    if c in ('SDie', 'SEnd'):
        w('          MST(q, %s, mw, B, h)' % v)
    elif c in POT:
        w('          ' + runr(v, POT[c]))
    elif c == 'SLv':
        w('          match z_k:')
        for c2, fs2 in ST:
            w('            case %s:' % pat(c2, fs2, 'y_'))
            v2 = 'Tar.SLv{z_pre, z_t, z_post, %s}' % val(c2, fs2, 'y_')
            if c2 == 'SOIn':
                w('              ' + runr(v2, '1n+W.qd(W.pot(y_f, y_o))'))
            else:
                w('              ' + clashT(v2))
    elif c in ('SX', 'SXEntW'):
        w('          match z_k:')
        for c2, fs2 in CX.items():
            w('            case %s:' % pat(c2, fs2, 'y_'))
            v2 = v.replace('z_k}', val(c2, fs2, 'y_') + '}')
            w('              ' + runr(v2, ('1n+' if c == 'SXEntW' else '') + 'W.qd(W.pot(y_f, y_o))'))
    else:
        w('          ' + clashT(v))

# TURNG
w('''
# a Go handed on with its fact
def TURNG(-e: Tar.Go, +B: Nat, r: W.GR(e, B), mw: Tar.Mw) -> %s:
  match r:
    case (y, p):
      match p:
        case (eq, h):
          %%Equal.sym(Tar.Go, e, y, eq) : %s
          TURN(y, mw, B, h)''' % (RPT % 'Tar.m_turn(e, mw)', RPT % 'Tar.m_turn(_, mw)'))

# SZT: the fstat's answer turned (its Stt is Data: used by the Go and the fact)
w('''
# the archive's fstat answered (x_sized)
def SZT(+ok: Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +st: Tar.Stt, mw: Tar.Mw, +B: Nat, +h: {Nat.is_lt(W.qd(W.yq(gz)), B) == True{} : Bool}) -> %s:
  TURN(Tar.x_sized(ok, gz, x, v, fd, st), mw, B, W.XSZD(ok, gz, x, v, fd, st, B, h))''' % (RPT % 'Tar.m_turn(Tar.x_sized(ok, gz, x, v, fd, st), mw)'))

# SOI
w('\n# a member\'s print or message answered (so_in)')
w('def SOI(inner: Tar.St, src: Tar.Src, +f: Nat, +o: U64.U64, +B: Nat, +hf: {Nat.is_lt(W.qd(W.pot(f, o)), 1n+B) == True{} : Bool}) -> W.GR(Tar.so_in(inner, src, f, o), B):')
w('  match inner:')
for c, fs in ST:
    w('    case %s:' % pat(c, fs))
    if c == 'SWalk':
        w('      W.PLT(f, o, Tar.WSkip{z_size, (z_off + 512 : U32), Ustar.padding(z_size)}, z_a, src, z_extract, z_verbose, B, hf)')
    else:
        w('      (Tar.so_in(%s, src, f, o), ({==}, {==}))' % val(c, fs))

# STEP: per fine state, (answer ctor, proof) with fields z_ (state) and a_ (answer)
def LEB(x): return 'W.LEB(%s, B, hB)' % x
PFO = 'W.qd(W.pot(z_f, z_o))'
def turn(g, fact): return 'TURN(%s, mw, B, %s)' % (g, fact)
def turng(g, gr): return 'TURNG(%s, B, %s, mw)' % (g, gr)
STEPS = {
  'SXChk': {'AKv': turn('Tar.x_chk(U32.is_eq(a_k, 0), a_v, z_gz, z_v, z_file)', 'W.XCHK(U32.is_eq(a_k, 0), a_v, z_gz, z_v, z_file, B, %s)' % LEB('5n+W.qd(W.yq(z_gz))'))},
  'SXChk2': {'ANum': turn('Tar.Go{Tar.QWho{}, Tar.SXWho{z_gz, z_v, z_file}}', LEB('4n+W.qd(W.yq(z_gz))'))},
  'SXWho': {'AWho': turn('Tar.x_in(z_gz, Tar.xs_new(U32.is_eq(a_euid, 0)), z_v, z_file)', 'W.XDSH(String.eq(z_file, "-"), z_gz, Tar.xs_new(U32.is_eq(a_euid, 0)), z_v, z_file, B, %s)' % LEB('3n+W.qd(W.yq(z_gz))'))},
  'SXOpen': {'AKv': turn('Tar.x_opened(U32.is_eq(a_k, 0), z_gz, z_extract, z_verbose, a_v)', 'W.XOPD(U32.is_eq(a_k, 0), z_gz, z_extract, z_verbose, a_v, B, %s)' % LEB('2n+W.qd(W.yq(z_gz))'))},
  'SXSize': {'AStat': 'SZT(U32.is_eq(a_k, 0), z_gz, z_extract, z_verbose, z_fd, Tar.stt_of(a_ws), mw, B, %s)' % LEB('1n+W.qd(W.yq(z_gz))')},
  'SXIn': {'AData': turng('Tar.in_first(a_r, z_gz, z_extract, z_verbose)', 'W.INF(a_r, z_gz, z_extract, z_verbose, B, %s)' % LEB('W.qd(W.yq(z_gz))'))},
  'SXFirst': {'ARead': turng('Tar.rd_full(Tar.rd_ok(a_err, a_got, z_k), Tar.x_first(Gzip.is_gzip(a_a), z_gz, z_extract, z_verbose, z_fd, z_size, z_k))', 'W.RDF(Tar.rd_ok(a_err, a_got, z_k), Tar.x_first(Gzip.is_gzip(a_a), z_gz, z_extract, z_verbose, z_fd, z_size, z_k), B, W.XFR(Gzip.is_gzip(a_a), z_gz, z_extract, z_verbose, z_fd, z_size, z_k, B, %s))' % LEB('W.qd(W.yq(z_gz))'))},
  'SOIn': {'AGo': turng('Tar.so_in(z_st, z_src, z_f, z_o)', 'SOI(z_st, z_src, z_f, z_o, B, %s)' % LEB(PFO))},
  'SOArr': {
    'ARead': turng('Tar.so_read(Tar.src_wn(z_src), a_err, a_got, z_w, a_a, z_f, z_o, z_extract, z_verbose)', 'SOR(Tar.src_wn(z_src), a_err, a_got, z_w, a_a, z_f, z_o, z_extract, z_verbose, B, WK2(%s, B, %s))' % (PFO, LEB('2n+' + PFO))),
    'AWr': turng('Tar.x_wrote(U32.is_eq(a_err, 0), a_err, z_w, a_a, z_src, z_f, z_o, z_extract, z_verbose)', 'W.XW(U32.is_eq(a_err, 0), a_err, z_w, a_a, z_src, z_f, z_o, z_extract, z_verbose, B, %s)' % LEB('2n+' + PFO))},
  'SXMeta': {'ANum': turn('Tar.Go{Tar.QClose{z_fd}, Tar.SXClose{z_w, z_a, z_src, z_f, z_o, z_x, z_v}}', LEB('1n+' + PFO))},
  'SXClose': {'ANum': turng('Tar.pl_go(z_f, z_o, Tar.AcWin{z_w, z_a, z_src}, z_x, z_v)', 'W.PLT(z_f, z_o, z_w, z_a, z_src, z_x, z_v, B, %s)' % LEB(PFO))},
  'SXStop': {'ANum': turn('Tar.x_fin(z_x, z_line, z_f, z_o)', 'W.XF(z_x, z_line, z_f, z_o, B, %s)' % LEB('1n+' + PFO))},
  'SOIn2': {'AData': turng('Tar.in_more(a_r, z_w, z_base, z_keep, z_want, z_path, z_f, z_o, z_extract, z_verbose)', 'W.INM(a_r, z_w, z_base, z_keep, z_want, z_path, z_f, z_o, z_extract, z_verbose, B, %s)' % LEB(PFO))},
  'SOFeed': {'ARead': turng('Tar.rd_full(Tar.rd_ok(a_err, a_got, z_k), Tar.pl_go(z_f, z_o, Tar.AcRd{z_w, Tar.gz_fed(a_a, z_start, z_k, z_s), z_fd}, z_extract, z_verbose))', 'W.RDF(Tar.rd_ok(a_err, a_got, z_k), Tar.pl_go(z_f, z_o, Tar.AcRd{z_w, Tar.gz_fed(a_a, z_start, z_k, z_s), z_fd}, z_extract, z_verbose), B, W.PLTR(z_f, z_o, z_w, Tar.gz_fed(a_a, z_start, z_k, z_s), z_fd, z_extract, z_verbose, B, %s))' % LEB(PFO))},
  'SOFeedIn': {'AData': turng('Tar.fed_in(a_r, z_w, z_s, z_off, z_start, z_k, z_path, z_f, z_o, z_extract, z_verbose)', 'W.FDI(a_r, z_w, z_s, z_off, z_start, z_k, z_path, z_f, z_o, z_extract, z_verbose, B, %s)' % LEB(PFO))},
  'SOYield': {'ANum': turng('Tar.pl_go(z_f, z_o, Tar.AcRd{z_w, Tar.gz_go(z_s), z_fd}, z_extract, z_verbose)', 'W.PLTR(z_f, z_o, z_w, Tar.gz_go(z_s), z_fd, z_extract, z_verbose, B, %s)' % LEB(PFO))},
  'SOWin': {'ANum': turng('Tar.pl_go(Tar.xinner(z_o), z_o, Tar.AcWin{z_w, z_a, z_src}, z_extract, z_verbose)', 'W.PLT(Tar.xinner(z_o), z_o, z_w, z_a, z_src, z_extract, z_verbose, B, %s)' % LEB('W.qd(W.pot(Tar.xinner(z_o), z_o))'))},
  'SORd': {'ANum': turng('Tar.pl_go(Tar.xinner(z_o), z_o, Tar.AcRd{z_w, z_q, z_fd}, z_extract, z_verbose)', 'W.PLTR(Tar.xinner(z_o), z_o, z_w, z_q, z_fd, z_extract, z_verbose, B, %s)' % LEB('W.qd(W.pot(Tar.xinner(z_o), z_o))'))},
}

w('\n# a fine state of potential B, answered: its turn')
w('def STEP(st: Tar.St, ans: Tar.Ans, mw: Tar.Mw, +B: Nat, hB: {W.Pp(Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == B : Nat}, h: {W.Ii(Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == True{} : Bool}) -> %s:' % (RPT % 'Tar.m_turn(Tar.step(st, ans), mw)'))
w('  match st:')
def anspats(ind, table, other):
    w(ind + 'match ans:')
    ind += '  '
    for c, fs in ANS:
        w(ind + 'case %s:' % pat(c, fs, 'a_'))
        w(ind + '  ' + (table[c] if c in table else other))
DIET = turn(DIE, '{==}')
for c, fs in ST:
    w('    case %s:' % pat(c, fs))
    v = val(c, fs)
    if c in STEPS:
        anspats('      ', STEPS[c], DIET)
    elif c == 'SLv':
        w('      match z_k:')
        for c2, fs2 in ST:
            w('        case %s:' % pat(c2, fs2, 'y_'))
            v2 = 'Tar.SLv{z_pre, z_t, z_post, %s}' % val(c2, fs2, 'y_')
            if c2 != 'SOIn':
                w('          Arr.C1.Bool.clash.ft(%s, h)' % (RPT % ('Tar.m_turn(Tar.step(%s, ans), mw)' % v2)))
                continue
            anspats('          ', {'AWords': turn('Tar.Go{Tar.QPrint{z_pre ++ Tar.lv_date(Tar.lv_list(a_ws), z_t) ++ z_post}, %s}' % val(c2, fs2, 'y_'), LEB('1n+W.qd(W.pot(y_f, y_o))'))}, DIET)
    elif c == 'SX':
        w('      match z_k:')
        for c2, fs2 in CX.items():
            w('        case %s:' % pat(c2, fs2, 'y_'))
            k2 = val(c2, fs2, 'y_')
            w('          ' + turng('Tar.x_spend(Tar.x_ans(z_mc, z_xo, z_x, ans), %s)' % k2, 'W.XSP(Tar.x_ans(z_mc, z_xo, z_x, ans), %s, B, %s)' % (k2, LEB('W.qd(W.pot(y_f, y_o))'))))
    elif c == 'SXEntW':
        w('      match z_k:')
        for c2, fs2 in CX.items():
            w('        case %s:' % pat(c2, fs2, 'y_'))
            k2 = val(c2, fs2, 'y_')
            anspats('          ', {'AGo': turng('Tar.x_q(z_r, %s)' % k2, 'W.XQ(z_r, %s, B, %s)' % (k2, LEB('1n+W.qd(W.pot(y_f, y_o))')))}, DIET)
    else:
        w('      Arr.C1.Bool.clash.ft(%s, h)' % (RPT % ('Tar.m_turn(Tar.step(%s, ans), mw)' % v)))

w('\n# The run\n# -------\n')
run = open(os.path.join(here, 'tm_run.bend.in')).read()
w(run.replace('{I}', 'W.Ii').replace('{P}', 'W.Pp'))
w(open(os.path.join(here, 'tm3_tail.bend.in')).read())
sys.stdout.write('\n'.join(o))
