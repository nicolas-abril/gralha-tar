#!/usr/bin/env python3
# Generates proof/gzr7.bend (tar_gz_bad, layer 7: the model's answer, TURN).
# Usage: python3 proof/gen_gzr7.py > proof/gzr7.bend
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
core = open(os.path.join(here, '..', 'core.bend')).read()

def ctors(ty):
    body = core[core.index('type %s is Type:' % ty):]
    body = body[:body.index('\n\n')]
    out = []
    for m in re.finditer(r'^  (\w+)\{([^}]*)\}', body, re.M):
        fs = []; depth = 0; cur = ''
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

DATA = {'Bool', 'String', 'Nat', 'U32', 'U64.U64', 'Xs', 'Mc', 'Hd.Mh', 'Mx', 'List<&2, Dm>', 'List<&2, String>', 'List<&2, U32>', 'Stt'}
ST, REQ = ctors('St'), ctors('Req')
def pat(c, fs, pre='z_', plus=True):
    return 'Tar.%s{%s}' % (c, ', '.join(('+' if plus and t in DATA else '') + pre + n for n, t in fs))
def val(c, fs, pre='z_'):
    return 'Tar.%s{%s}' % (c, ', '.join(pre + n for n, t in fs))

SD = '"/dev/stdin"'
# python3 gen_gzr7.py f: the archive FILE's twin (gzr7f.bend): the source's
# descriptor is 1 (the archive's, opened after the probe's 0), the model's
# invariant gzr9's NX on it in place of the input, the states before the
# open as gzr10 says (QS)
FM = len(sys.argv) > 1 and sys.argv[1] == 'f'
FD = 'Tar.afd()' if FM else 'Tar.in_fd()'
MS = 'f' if FM else ''
NSQ = ['QThreads', 'QFillIn', 'QSay', 'QPrint', 'QEntry', 'QStatAt', 'QErrText', 'QLTime', 'QWrite', 'QClose', 'QOpenAt', 'QMkdirAt',
       'QUnlinkAt', 'QSymlinkAt', 'QLinkAt', 'QMknodAt', 'QFMeta', 'QLMetaAt', 'QWho', 'QUserId', 'QGroupId']
FSQ = ['QOpenAt', 'QMkdirAt', 'QUnlinkAt', 'QSymlinkAt', 'QLinkAt', 'QMknodAt', 'QClose', 'QFMeta', 'QLMetaAt', 'QWho', 'QUserId', 'QGroupId']
SJX_STD = '    case Tar.SORd{w, b, fd, o, x, v}:\n      Pair(R2.GB<z, b>, {fd == Tar.in_fd() : U32})\n    case Tar.SOYield{w, s, fd, f, o, x, v}:\n      Pair(R1.RQ<z, Rr.GYield{s}>, {fd == Tar.in_fd() : U32})\n    case Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}:\n      Sigma<&1, &1, Arr.D.BT, t => Pair({ans == Tar.AData{(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), Tar.llen(Sc.fill(z, off, k), 0))} : Tar.Ans}, Pair(R1.RQ<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {path == "/dev/stdin" : String}))>\n    case Tar.SXChk{gz, v, file}:\n      Pair({String.eq(file, "-") == True{} : Bool}, R6.gin(z, gz))\n    case Tar.SXChk2{gz, v, file}:\n      Pair({String.eq(file, "-") == True{} : Bool}, R6.gin(z, gz))\n    case Tar.SXWho{gz, v, file}:\n      Pair({String.eq(file, "-") == True{} : Bool}, R6.gin(z, gz))\n    case Tar.SXIn{gz, x, v}:\n      Sigma<&1, &1, U32, k0 => Pair({k0 == Tar.wcap() : U32}, Pair({ans == Tar.AData{(Tar.wb_go(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0), Tar.llen(Sc.fill(z, U64.zero(), k0), 0))} : Tar.Ans}, R6.gin(z, gz)))>\n'
OMB_STD = 'def OMZ(+z: List<&2, U32>, mn: Ft.Man, +r: Ft.Rq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ei: {inp == z : List<&2, U32>}) -> MR(z, Tar.m_om(mn, r, ps, inp, out, th, tr, ms, log)):\n  match mn:\n    case Ft.Man{+ps2, +fa}:\n      (Tar.m_om(Ft.Man{ps2, fa}, r, ps, inp, out, th, tr, ms, log), ({==}, ({==}, ei)))\n\ndef isrq(f: Tar.Fq) -> Bool:\n  match f:\n    case Tar.FqRq{r}:\n      True{}\n    case _:\n      False{}\n\ndef FQZ(+z: List<&2, U32>, f: Tar.Fq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ei: {inp == z : List<&2, U32>}, +hf: {isrq(f) == True{} : Bool}) -> MR(z, Tar.m_q(f, Tar.OqM{}, ps, inp, out, th, tr, ms, log)):\n  match f:\n    case Tar.FqRq{+r}:\n      OMZ(z, Ft.mans(ps, r), r, ps, inp, out, th, tr, ms, log, ei)\n    case Tar.FqWrite{+r, a}:\n      Arr.C1.Bool.clash.ft(MR(z, Tar.m_q(Tar.FqWrite{r, a}, Tar.OqM{}, ps, inp, out, th, tr, ms, log)), hf)\n    case Tar.FqNo{q}:\n      Arr.C1.Bool.clash.ft(MR(z, Tar.m_q(Tar.FqNo{q}, Tar.OqM{}, ps, inp, out, th, tr, ms, log)), hf)\n\n# rb_go hands back an Rb\ndef RBQ(-e: Tar.Rb) -> Type:\n  Sigma<&1, &1, Array<U32>, a2 => Sigma<&1, &1, List<&2, U32>, o2 => {e == Tar.Rb{a2, o2} : Tar.Rb}>>\n\ndef RBG(k: Nat, st: Tar.Rb, +j: U32) -> RBQ(Tar.rb_go(k, st, j)):\n  match k:\n    case 0n:\n      match st:\n        case Tar.Rb{a, +out}:\n          (a, (out, {==}))\n    case 1n+(+p):\n      match st:\n        case Tar.Rb{a, +out}:\n          RBG(p, Tar.rb_cons(Words.byte_at(a, j), out), (j + 1 : U32))\n\ndef OMW(+z: List<&2, U32>, mn: Ft.Man, a: Array<U32>, +r: Ft.Rq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ei: {inp == z : List<&2, U32>}) -> MR(z, Tar.m_omw(mn, a, r, inp, out, th, tr, ms, log)):\n  match mn:\n    case Ft.Man{+ps2, +fa}:\n      (Tar.m_omw(Ft.Man{ps2, fa}, a, r, inp, out, th, tr, ms, log), ({==}, ({==}, ei)))\n\ndef QWZ(+z: List<&2, U32>, +fd: U32, -R: Tar.Rb, c: RBQ(R), +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ei: {inp == z : List<&2, U32>}) -> MR(z, Tar.m_q(Tar.fq_write(fd, R), Tar.OqM{}, ps, inp, out, th, tr, ms, log)):\n  match c:\n    case (a2, p):\n      match p:\n        case (+o2, e):\n          %Equal.sym(Tar.Rb, R, Tar.Rb{a2, o2}, e) : MR(z, Tar.m_q(Tar.fq_write(fd, _), Tar.OqM{}, ps, inp, out, th, tr, ms, log))\n          OMW(z, Ft.mans(ps, Ft.QWrite{U32.to_nat(fd), List.reverse(&2, U32, o2)}), a2, Ft.QWrite{U32.to_nat(fd), List.reverse(&2, U32, o2)}, inp, out, th, tr, ms, log, ei)\n\n'
MWF = 'os, ps, inp, out, th, tr, ms, log'
MWO = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'

MWT = '+inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>'
if FM:
    FIMP = """import ./gzr10.bend as G10
import ./gzr1f.bend as F1
import ../../bend2-libs/proof-kit/packed.bend as Pk
"""
    SJX = """    case Tar.SORd{w, b, fd, o, x, v}:
      Pair(F1.FKO<z, b>, {fd == Tar.afd() : U32})
    case Tar.SOYield{w, s, fd, f, o, x, v}:
      Pair(F1.FK<z, Rr.GYield{s}>, {fd == Tar.afd() : U32})
    case Tar.SOFeed{w, s, start, k, fd, f, o, x, v}:
      Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, U64.U64, off => Pair(F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, Pair({fd == Tar.afd() : U32}, G10.RDA(z, ans, off, k, Arr.AR.toArr(t), start)))>>
"""
    QRF = 'QS(z, st, ans, mw)'
    QSD = """# the states before the archive's open (gzr10's PC0, PC1), its open, its
# fstat and its first read; then the run's (mz and SJ)
def QS(+z: List<&2, U32>, st: Tar.St, ans: Tar.Ans, mw: Tar.Mw) -> Type:
  match st:
    case Tar.SXChk{gz, v, file}:
      G10.PC0(z, gz, file, ans, mw)
    case Tar.SXChk2{gz, v, file}:
      G10.PC1(z, gz, file, mw)
    case Tar.SXWho{gz, v, file}:
      G10.PC1(z, gz, file, mw)
    case Tar.SXOpen{gz, x, v}:
      Pair(mz(z, mw), Pair({ans == Tar.AKv{0, Tar.afd()} : Tar.Ans}, R6.gin(z, gz)))
    case Tar.SXSize{gz, x, v, fd}:
      Pair(mz(z, mw), Pair({fd == Tar.afd() : U32}, Pair(G10.SZA(z, ans), R6.gin(z, gz))))
    case Tar.SXFirst{gz, x, v, fd, size, k}:
      Pair(mz(z, mw), Pair({fd == Tar.afd() : U32}, Pair({U64.to_nat(size) == Pk.lenn(z) : Nat}, Pair({k == U64.clamp(size, Tar.wcap()) : U32}, Pair(G10.RDA(z, ans, U64.zero(), k, Array.new(U32, 18n, 0), 0), R6.gin(z, gz))))))
    case _:
      Pair(mz(z, mw), SJ(z, st, ans))
"""
else:
    FIMP = ''
    SJX = SJX_STD
    QRF = 'Pair(mz(z, mw), SJ(z, st, ans))'
    QSD = ''
MZI = '{inp == z : List<&2, U32>}'
OMB = OMB_STD

o = []
w = o.append
w('''# tar_gz_bad, layer 7: the run's invariant and the model's answer. Q(z, t):
# a stopped run is dead (SDie); a running one has the model answering
# (OqM) with the input z, and its state with its answer as SJ says (the
# walk's facts of gzr6's GI, the answer's array for a write, the bytes of
# a fill from the standard input). TURN: a request with GI, answered by
# the model: Q (NSD: a request ns admits never stops the model; the
# answers that matter are computed: TWR (a write of the window: AWr of
# the same array, gzr's ap.bend RBP), TFD/TXI (a fill: m_other's bytes)).
# A death's request stops the run (TDIE). Run states are handed on with
# their value (MQ).
# Generated by proof/gen_gzr7.py.
import Base
import ../core.bend as Tar
import ../fst.bend as Ft
import ../fsm.bend as M
import ../fs.bend as Fs
import ../../bend2-libs/byte-words/words.bend as Words
import ./gzr1.bend as R1
import ./gzr2.bend as R2
import ./gzr4%(MS)s.bend as R4
import ./gzr5.bend as R5
import ./gzr6%(MS)s.bend as R6
%(FIMP)simport ./ap.bend as Ap
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# The invariant
# -------------

def mz(+z: List<&2, U32>, mw: Tar.Mw) -> Type:
  match mw:
    case Tar.Mw{%(MWF)s}:
      Pair({os == Tar.OqM{} : Tar.Oq}, %(MZI)s)

def dead(st: Tar.St) -> Bool:
  match st:
    case Tar.SDie{}:
      True{}
    case _:
      False{}

def SJ(+z: List<&2, U32>, st: Tar.St, ans: Tar.Ans) -> Type:
  match st:
    case Tar.SX{mc, xo, x, k}:
      R6.cz(z, k)
    case Tar.SXEntW{r, k}:
      Pair({R5.fnk(r) == True{} : Bool}, R6.cz(z, k))
    case Tar.SOIn{s, src, f, o}:
      R6.iz(z, s, src)
    case Tar.SLv{pre, t, post, k}:
      match k:
        case Tar.SOIn{s, src, f, o}:
          R6.iz(z, s, src)
        case _:
          Empty
    case Tar.SOArr{w, src, f, o, x, v}:
      match ans:
        case Tar.AWr{a, err}:
          R6.WS<z, a, src>
        case _:
          Empty
    case Tar.SXMeta{fd, w, a, src, f, o, x, v}:
      R6.WS<z, a, src>
    case Tar.SXClose{w, a, src, f, o, x, v}:
      R6.WS<z, a, src>
    case Tar.SOWin{w, a, src, o, x, v}:
      R6.WS<z, a, src>
    case Tar.SXStop{x, line, f, o}:
      {String.eq(line, "") == False{} : Bool}
%(SJX)s    case _:
      Empty

%(QSD)sdef QR(+z: List<&2, U32>, st: Tar.St, r: Tar.Mr) -> Type:
  match r:
    case Tar.Mr{ans, mw, s}:
      match s:
        case True{}:
          {dead(st) == True{} : Bool}
        case False{}:
          %(QRF)s

def Q(+z: List<&2, U32>, t: Tar.Mt) -> Type:
  match t:
    case Tar.Mt{st, r}:
      QR(z, st, r)

def MQ(+z: List<&2, U32>, t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.Mt, y => Pair({t == y : Tar.Mt}, Q(z, y))>

# The model's answer
# ------------------

# an answer that goes on, with the model at z
def NRT(+z: List<&2, U32>, r: Tar.Mr) -> Type:
  match r:
    case Tar.Mr{ans, mw, s}:
      match s:
        case True{}:
          Empty
        case False{}:
          mz(z, mw)

def MR(+z: List<&2, U32>, e: Tar.Mr) -> Type:
  Sigma<&1, &1, Tar.Mr, r => Pair({e == r : Tar.Mr}, NRT(z, r))>

%(OMB)s# a request ns admits, answered by the model: it goes on
def NSD(+z: List<&2, U32>, q: Tar.Req, mw: Tar.Mw, +hn: {R5.ns(q) == True{} : Bool}, hm: mz(z, mw)) -> MR(z, Tar.m_answer(q, mw)):
  match q:''' % dict(MWF=MWF, SD=SD, MS=MS, FIMP=FIMP, MZI=MZI, SJX=SJX, QRF=QRF, QSD=QSD, OMB=OMB))
for c, fs in REQ:
    w('    case %s:' % pat(c, fs, 'r_'))
    v = val(c, fs, 'r_')
    if c not in NSQ:
        w('      Arr.C1.Bool.clash.ft(MR(z, Tar.m_answer(%s, mw)), hn)' % v)
        continue
    w('      match mw:')
    w('        case Tar.Mw{%s}:' % MWF)
    w('          match hm:')
    w('            case (eo, ei):')
    I = '              '
    w(I + '%%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : MR(z, Tar.m_answer(%s, Tar.Mw{_, ps, inp, out, th, tr, ms, log}))' % v)
    EI = 'ei'
    if c in FSQ:
        w(I + 'FQZ(z, Tar.fs_rq(%s), ps, inp, out, th, tr, ms, log, %s, {==}%s)' % (v, EI, ''))
    elif c == 'QWrite':
        w(I + 'QWZ(z, r_fd, Tar.rb_go(U32.to_nat(r_n), Tar.Rb{r_a, []}, r_start), RBG(U32.to_nat(r_n), Tar.Rb{r_a, []}, r_start), ps, inp, out, th, tr, ms, log, %s)' % EI)
    else:
        w(I + '(Tar.m_answer(%s, %s), ({==}, ({==}, %s)))' % (v, MWO, 'ei'))

# TDIE
w('''
# a death's request stops the run
def TDIE(+z: List<&2, U32>, q: Tar.Req, mw: Tar.Mw, hm: mz(z, mw), +h: {R4.dz(q) == True{} : Bool}) -> MQ(z, Tar.Mt{Tar.SDie{}, Tar.m_answer(q, mw)}):
  match q:''')
for c, fs in REQ:
    w('    case %s:' % pat(c, fs, 'r_'))
    v = val(c, fs, 'r_')
    if c in ('QDie', 'QExit'):
        w('      match mw:\n        case Tar.Mw{%s}:\n          match hm:\n            case (eo, ei):\n              %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : MQ(z, Tar.Mt{Tar.SDie{}, Tar.m_answer(%s, Tar.Mw{_, ps, inp, out, th, tr, ms, log})})\n              (Tar.Mt{Tar.SDie{}, Tar.m_answer(%s, %s)}, ({==}, {==}))' % (MWF, v, v, MWO))
    else:
        w('      Arr.C1.Bool.clash.ft(MQ(z, Tar.Mt{Tar.SDie{}, Tar.m_answer(%s, mw)}), h)' % v)

# per-state TK: a state whose SJ does not look at the answer
NSST = {  # state -> (GI's rest as SJ's value type expr builder)
  'SX': 'R6.cz(z, z_k)', 'SXEntW': 'Pair({R5.fnk(z_r) == True{} : Bool}, R6.cz(z, z_k))', 'SOIn': 'R6.iz(z, z_st, z_src)',
  'SXMeta': 'R6.WS<z, z_a, z_src>', 'SXClose': 'R6.WS<z, z_a, z_src>', 'SOWin': 'R6.WS<z, z_a, z_src>',
  'SXStop': '{String.eq(z_line, "") == False{} : Bool}', 'SORd': 'Pair(%s<z, z_q>, {z_fd == %s : U32})' % ('F1.FKO' if FM else 'R2.GB', FD),
  'SOYield': 'Pair(%s<z, Rr.GYield{z_s}>, {z_fd == %s : U32})' % ('F1.FK' if FM else 'R1.RQ', FD),
  'SXChk': 'Pair({String.eq(z_file, "-") == True{} : Bool}, R6.gin(z, z_gz))', 'SXChk2': 'Pair({String.eq(z_file, "-") == True{} : Bool}, R6.gin(z, z_gz))',
  'SXWho': 'Pair({String.eq(z_file, "-") == True{} : Bool}, R6.gin(z, z_gz))',
}
if FM:
    for c in ('SXChk', 'SXChk2', 'SXWho'):
        del NSST[c]
STD = dict(ST)
def params(fs):
    return ', '.join(('+' if t in DATA else '') + 'z_' + n + ': ' + ('Tar.' + t if t in ('Want', 'Src', 'Cx', 'Xo', 'Fx', 'St', 'Xs', 'Mc') else t.replace('Rr.', 'Rr.')) for n, t in fs)
def tyfix(t):
    if t in ('Want', 'Src', 'Cx', 'Xo', 'Fx', 'St', 'Xs', 'Mc', 'Dm'):
        return 'Tar.' + t
    return t.replace('List<&2, Dm>', 'List<&2, Tar.Dm>')
def params(fs):
    return ', '.join(('+' if t in DATA else '') + 'z_' + n + ': ' + tyfix(t) for n, t in fs)

def tkpair(name, prm, J, v, args):
    w("""
def TKR_%s(+z: List<&2, U32>, %s, r: Tar.Mr, h: NRT(z, r), j: %s) -> MQ(z, Tar.Mt{%s, r}):
  match r:
    case Tar.Mr{ans, mw2, s}:
      match s:
        case True{}:
          Empty.absurd(MQ(z, Tar.Mt{%s, Tar.Mr{ans, mw2, True{}}}), h)
        case False{}:
          (Tar.Mt{%s, Tar.Mr{ans, mw2, False{}}}, ({==}, (h, j)))

def TK_%s(+z: List<&2, U32>, %s, -e: Tar.Mr, d: MR(z, e), j: %s) -> MQ(z, Tar.Mt{%s, e}):
  match d:
    case (r, p):
      match p:
        case (er, h):
          %%Equal.sym(Tar.Mr, e, r, er) : MQ(z, Tar.Mt{%s, _})
          TKR_%s(z, %s, r, h, j)""" % (name, prm, J, v, v, v, name, prm, J, v, v, name, args))

for c, J in NSST.items():
    fs = STD[c]
    tkpair(c, params(fs), J, val(c, fs), ', '.join('z_' + n for n, t in fs))
tkpair('SLv', '+pre: String, +t: U64.U64, +post: String, z_st: Tar.St, z_src: Tar.Src, +z_f: Nat, +z_o: U64.U64', 'R6.iz(z, z_st, z_src)', 'Tar.SLv{pre, t, post, Tar.SOIn{z_st, z_src, z_f, z_o}}', 'pre, t, post, z_st, z_src, z_f, z_o')

# TWR: a write of the window
_tw = ('''
def TWO(+z: List<&2, U32>, w: Tar.Want, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, mn: Ft.Man, +T: Arr.D.BT, gs: Rr.Gs, +n0: U32, +hb: Bool, es: {src == Tar.CGz{gs, n0, False{}, %(FD)s} : Tar.Src}, hh: {Tar.src_held(Tar.CGz{gs, n0, False{}, %(FD)s}) == (Tar.CGz{gs, n0, False{}, %(FD)s}, hb) : Tar.Src & Bool}, rq: %(RQT)s<z, Rr.GWin{Arr.AR.toArr(T), n0, False{}, gs}>, +r: Ft.Rq, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, %(EIT)s) -> MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_omw(mn, Arr.AR.toArr(T), r, inp, out, th, tr, ms, log)}):
  match mn:
    case Ft.Man{+ps2, +fa}:
      (Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_omw(Ft.Man{ps2, fa}, Arr.AR.toArr(T), r, inp, out, th, tr, ms, log)}, ({==}, (({==}, %(EIV)s), R6.WS{T, gs, n0, hb, {==}, es, hh, rq})))

def TWS(+z: List<&2, U32>, w: Tar.Want, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +fd: U32, -a: Array<U32>, +s: U32, +n: U32, mw: Tar.Mw, hm: mz(z, mw), ws: R6.WS<z, a, src>) -> MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_answer(Tar.QWrite{fd, a, s, n}, mw)}):
  match mw:
    case Tar.Mw{%(MWF)s}:
      match hm:
        case (eo, ei):
%(EIM)s          match ws:
            case R6.WS{+T, gs, +n0, +hb, ea, es, hh, rq}:
              %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_answer(Tar.QWrite{fd, a, s, n}, Tar.Mw{_, ps, inp, out, th, tr, ms, log})})
              %%Equal.sym(Array<U32>, a, Arr.AR.toArr(T), ea) : MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_answer(Tar.QWrite{fd, _, s, n}, %(MWO)s)})
              %%Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(n), Tar.Rb{Arr.AR.toArr(T), []}, s), Tar.Rb{Arr.AR.toArr(T), Ap.rbm(T, U32.to_nat(n), [], s)}, Ap.RBP(T, U32.to_nat(n), [], s)) : MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_q(Tar.fq_write(fd, _), Tar.OqM{}, ps, inp, out, th, tr, ms, log)})
              TWO(z, w, src, f, o, x, v, Ft.mans(ps, Ft.QWrite{U32.to_nat(fd), List.reverse(&2, U32, Ap.rbm(T, U32.to_nat(n), [], s))}), T, gs, n0, hb, es, hh, rq, Ft.QWrite{U32.to_nat(fd), List.reverse(&2, U32, Ap.rbm(T, U32.to_nat(n), [], s))}, inp, out, th, tr, ms, log, %(EIA)s)

def TWR(+z: List<&2, U32>, q: Tar.Req, w: Tar.Want, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, mw: Tar.Mw, hm: mz(z, mw), j: R6.wz(z, q, src)) -> MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_answer(q, mw)}):
  match q:''' % dict(SD=SD, FD=FD, MWF=MWF, MWO=MWO, RQT='F1.FK' if FM else 'R1.RQ',
    EIT='+ei: {inp == z : List<&2, U32>}',
    EIV='ei',
    EIM='',
    EIA='ei'))
def fix_tws(t):
    # FM: the lines after the NX's match nest under it
    out, deep = [], False
    for l in t.split('\n'):
        if l.startswith('def '):
            deep = False
        out.append(('    ' + l) if deep and l.strip() else l)
        if l.strip() == 'case (+iF, nx):' and l.startswith('            case'):
            deep = True
    return '\n'.join(out)
w(fix_tws(_tw))
for c, fs in REQ:
    w('    case %s:' % pat(c, fs, 'r_'))
    v = val(c, fs, 'r_')
    if c == 'QWrite':
        w('      TWS(z, w, src, f, o, x, v, r_fd, r_a, r_start, r_n, mw, hm, j)')
    else:
        w('      Empty.absurd(MQ(z, Tar.Mt{Tar.SOArr{w, src, f, o, x, v}, Tar.m_answer(%s, mw)}), j)' % v)

# TFD (SOFeedIn), TXI (SXIn)
FILLA = lambda l, off, k, a, start: 'Tar.AData{(Tar.wb_go(Sc.fill(%s, %s, %s), %s, %s), Tar.llen(Sc.fill(%s, %s, %s), 0))}' % (l, off, k, a, start, l, off, k)
TPR = '''
# the archive's pread (SOFeed): the model reads inp at afd() (gzr10 PRF)
def TPR(+z: List<&2, U32>, -q: Tar.Req, w: Tar.Want, s: Rr.Gs, +start: U32, +k: U32, +fd: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, mw: Tar.Mw, hm: mz(z, mw), j: Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, U64.U64, off => Pair({q == Tar.QPreadIn{fd, off, Arr.AR.toArr(t), start, k} : Tar.Req}, Pair(F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {fd == Tar.afd() : U32}))>>) -> MQ(z, Tar.Mt{Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, Tar.m_answer(q, mw)}):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
      match hm:
        case (eo, ei0):
          match j:
            case (+t, p):
              match p:
                case (+off, p2):
                  match p2:
                    case (eq, p3):
                      match p3:
                        case (fk, efd):
                          +ei = ei0
                          %%Equal.sym(Tar.Req, q, Tar.QPreadIn{fd, off, Arr.AR.toArr(t), start, k}, eq) : MQ(z, Tar.Mt{Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, Tar.m_answer(_, Tar.Mw{os, ps, inp, out, th, tr, ms, log})})
                          %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : MQ(z, Tar.Mt{Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, Tar.m_answer(Tar.QPreadIn{fd, off, Arr.AR.toArr(t), start, k}, Tar.Mw{_, ps, inp, out, th, tr, ms, log})})
                          (Tar.Mt{Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, Tar.m_answer(Tar.QPreadIn{fd, off, Arr.AR.toArr(t), start, k}, %(MWO)s)}, ({==}, (({==}, ei), (t, (off, (fk, (efd, (List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(off)), U32.to_nat(k)), ({==}, G10.PRF(inp, z, ei, off, k))))))))))
''' % dict(MWO=MWO)
if FM:
    w(TPR)
else:
    w('''
def TFD(+z: List<&2, U32>, -q: Tar.Req, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, mw: Tar.Mw, hm: mz(z, mw), j: Sigma<&1, &1, Arr.D.BT, t => Pair({q == Tar.QFillIn{path, off, Arr.AR.toArr(t), start, k} : Tar.Req}, Pair(R1.RQ<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {path == %(SD)s : String}))>) -> MQ(z, Tar.Mt{Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, Tar.m_answer(q, mw)}):
  match mw:
    case Tar.Mw{%(MWF)s}:
      match hm:
        case (eo, ei0):
          match j:
            case (+t, p):
              match p:
                case (eq, p2):
                  +ei = ei0
                  %%Equal.sym(Tar.Req, q, Tar.QFillIn{path, off, Arr.AR.toArr(t), start, k}, eq) : MQ(z, Tar.Mt{Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, Tar.m_answer(_, Tar.Mw{os, ps, inp, out, th, tr, ms, log})})
                  %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : MQ(z, Tar.Mt{Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, Tar.m_answer(Tar.QFillIn{path, off, Arr.AR.toArr(t), start, k}, Tar.Mw{_, ps, inp, out, th, tr, ms, log})})
                  (Tar.Mt{Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, Tar.m_answer(Tar.QFillIn{path, off, Arr.AR.toArr(t), start, k}, %(MWO)s)}, ({==}, (({==}, ei), (t, (Equal.cong(List<&2, U32>, Tar.Ans, l => %(FL)s, inp, z, ei), p2)))))

# the first fill (k0 a variable: wcap() is never expanded; the window A a
# variable: TXK only carries it, so no conversion walks a closed one)
def TXP(+z: List<&2, U32>, +k0: U32, mw: Tar.Mw, -A: Array<U32>) -> Type:
  Sigma<&1, &1, Tar.Ans, a => Sigma<&1, &1, Tar.Mw, m => Pair({Tar.m_answer(Tar.QFillIn{%(SD)s, U64.zero(), A, 0, k0}, mw) == Tar.Mr{a, m, False{}} : Tar.Mr}, Pair(mz(z, m), {a == %(FLK)s : Tar.Ans}))>>

def TXK(+z: List<&2, U32>, +k0: U32, A: Array<U32>, mw: Tar.Mw, hm: mz(z, mw)) -> TXP(z, k0, mw, A):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
      match hm:
        case (eo, ei0):
          +ei = ei0
          %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : TXP(z, k0, Tar.Mw{_, ps, inp, out, th, tr, ms, log}, A)
          (%(FLI)s, (%(MWO)s, ({==}, (({==}, ei), Equal.cong(List<&2, U32>, Tar.Ans, l => %(FLL)s, inp, z, ei)))))

def TXJ(+z: List<&2, U32>, +k0: U32, +gz: Bool, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw, c: TXP(z, k0, mw, Array.new(U32, 18n, 0)), ek: {k0 == Tar.wcap() : U32}, hg: R6.gin(z, gz)) -> MQ(z, Tar.Mt{Tar.SXIn{gz, x, v}, Tar.m_answer(Tar.QFillIn{%(SD)s, U64.zero(), Array.new(U32, 18n, 0), 0, k0}, mw)}):
  match c:
    case (a, p):
      match p:
        case (m, p2):
          match p2:
            case (er, p3):
              match p3:
                case (hm2, ea):
                  %%Equal.sym(Tar.Mr, Tar.m_answer(Tar.QFillIn{%(SD)s, U64.zero(), Array.new(U32, 18n, 0), 0, k0}, mw), Tar.Mr{a, m, False{}}, er) : MQ(z, Tar.Mt{Tar.SXIn{gz, x, v}, _})
                  (Tar.Mt{Tar.SXIn{gz, x, v}, Tar.Mr{a, m, False{}}}, ({==}, (hm2, (k0, (ek, (ea, hg))))))

def TXI(+z: List<&2, U32>, -q: Tar.Req, +gz: Bool, +x: Tar.Xs, +v: Bool, mw: Tar.Mw, hm: mz(z, mw), j: R6.GI(z, Tar.Go{q, Tar.SXIn{gz, x, v}})) -> MQ(z, Tar.Mt{Tar.SXIn{gz, x, v}, Tar.m_answer(q, mw)}):
  match j:
    case (eq, hg):
      %%Equal.sym(Tar.Req, q, Tar.QFillIn{%(SD)s, U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, eq) : MQ(z, Tar.Mt{Tar.SXIn{gz, x, v}, Tar.m_answer(_, mw)})
      TXJ(z, Tar.wcap(), gz, x, v, mw, TXK(z, Tar.wcap(), Array.new(U32, 18n, 0), mw, hm), {==}, hg)
''' % dict(SD=SD, MWF=MWF, MWO=MWO, FL=FILLA('l', 'off', 'k', 'Arr.AR.toArr(t)', 'start'), FL0=FILLA('z', 'U64.zero()', 'Tar.wcap()', 'Array.new(U32, 18n, 0)', '0'), FLK=FILLA('z', 'U64.zero()', 'k0', 'A', '0'), FLI=FILLA('inp', 'U64.zero()', 'k0', 'A', '0'), FLL=FILLA('l', 'U64.zero()', 'k0', 'A', '0')))

# TURN
w('''
# a request with GI, answered by the model
def TURN(+z: List<&2, U32>, g: Tar.Go, mw: Tar.Mw, hm: mz(z, mw), j: R6.GI(z, g)) -> MQ(z, Tar.m_turn(g, mw)):
  match g:
    case Tar.Go{q, st}:
      match st:''')
for c, fs in ST:
    w('        case %s:' % pat(c, fs))
    v = val(c, fs)
    if c == 'SDie':
        w('          TDIE(z, q, mw, hm, j)')
    elif c in NSST:
        args = ', '.join('z_' + n for n, t in fs)
        w('          match j:\n            case (+hn, jr):\n              TK_%s(z, %s, Tar.m_answer(q, mw), NSD(z, q, mw, hn, hm), jr)' % (c, args))
    elif c == 'SLv':
        w('          match z_k:')
        for c2, fs2 in ST:
            w('            case %s:' % pat(c2, fs2, 'y_'))
            if c2 == 'SOIn':
                w('              match j:\n                case (+hn, jr):\n                  TK_SLv(z, z_pre, z_t, z_post, y_st, y_src, y_f, y_o, Tar.m_answer(q, mw), NSD(z, q, mw, hn, hm), jr)')
            else:
                w('              Empty.absurd(MQ(z, Tar.m_turn(Tar.Go{q, Tar.SLv{z_pre, z_t, z_post, %s}}, mw)), j)' % val(c2, fs2, 'y_'))
    elif c == 'SOArr':
        w('          TWR(z, q, z_w, z_src, z_f, z_o, z_extract, z_verbose, mw, hm, j)')
    elif c == 'SOFeed' and FM:
        w('          TPR(z, q, z_w, z_s, z_start, z_k, z_fd, z_f, z_o, z_extract, z_verbose, mw, hm, j)')
    elif c == 'SOFeedIn' and not FM:
        w('          TFD(z, q, z_w, z_s, z_off, z_start, z_k, z_path, z_f, z_o, z_extract, z_verbose, mw, hm, j)')
    elif c == 'SXIn' and not FM:
        w('          TXI(z, q, z_gz, z_extract, z_verbose, mw, hm, j)')
    else:
        w('          Empty.absurd(MQ(z, Tar.m_turn(Tar.Go{q, %s}, mw)), j)' % v)

w('''
# a Go handed on with its fact
def TURNG(+z: List<&2, U32>, -e: Tar.Go, r: R6.GZ(z, e), mw: Tar.Mw, hm: mz(z, mw)) -> MQ(z, Tar.m_turn(e, mw)):
  match r:
    case (y, p):
      match p:
        case (eq, h):
          %Equal.sym(Tar.Go, e, y, eq) : MQ(z, Tar.m_turn(_, mw))
          TURN(z, y, mw, hm, h)
''')
sys.stdout.write('\n'.join(o) + '\n')
