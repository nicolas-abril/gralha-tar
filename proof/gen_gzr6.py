#!/usr/bin/env python3
# Generates proof/gzr6.bend (tar_gz_bad, layer 6: the walk at the run's
# level). Usage: python3 proof/gen_gzr6.py > proof/gzr6.bend
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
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

DATA = {'Bool', 'String', 'Nat', 'U32', 'U64.U64', 'Xs', 'Mc', 'Hd.Mh', 'Mx', 'List<&2, Dm>'}
ST = ctors('St')
def pat(c, fs, pre='z_'):
    return 'Tar.%s{%s}' % (c, ', '.join(('+' if t in DATA else '') + pre + n for n, t in fs))
def val(c, fs, pre='z_'):
    return 'Tar.%s{%s}' % (c, ', '.join(pre + n for n, t in fs))

# mode: the standard input (no argument) or the archive file ('f': gzr6f)
FM = len(sys.argv) > 1 and sys.argv[1] == 'f'
SD = '"/dev/stdin"'
FD = 'Tar.afd()' if FM else 'Tar.in_fd()'
FDE = '{fd == %s : U32}' % FD
def CGZ(gs, n): return 'Tar.CGz{%s, %s, False{}, %s}' % (gs, n, FD)
def RQ(q): return ('F1.FK<z, %s>' if FM else 'R1.RQ<z, %s>') % q
def GB(q): return ('F1.FKO<z, %s>' if FM else 'R2.GB<z, %s>') % q
BOK = 'F1.FKk' if FM else 'R2.BOk'
BBAD = 'F1.FKb' if FM else 'R2.BBad'
def modefix(t):
    t = t.replace('R1.RQ<z, ', 'F1.FK<z, ' if FM else 'R1.RQ<z, ').replace('R2.GB<z, ', 'F1.FKO<z, ' if FM else 'R2.GB<z, ')
    t = t.replace('R2.BOk{', BOK + '{').replace('R2.BBad{', BBAD + '{')
    return t
TA = 'Arr.AR.toArr(T)'
def GW(a, n, gs, eof='False{}'): return 'Rr.GWin{%s, %s, %s, %s}' % (a, n, eof, gs)
LN = lambda l: '{String.eq(%s, "") == False{} : Bool}' % l
NS = '{R5.ns(q) == True{} : Bool}'

F1IMP = '\nimport ./gzr1f.bend as F1' if FM else ''
if FM:
    RQTB = '''
  F1.FKT(z, q1, q2, e, r)'''
    GSCB = '''# a live copy of the source's state, from its request (gzr1f's FGS)
def GSC(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, r: F1.FK<z, Rr.GWin{a, n, eof, gs}>) -> GC(z, a, n, eof, gs):
  F1.FGS(z, a, n, eof, gs, r)'''
else:
    RQTB = '''
  match r:
    case R1.RQ{v, p, +e1}:
      R1.RQ{v, p, Equal.trans(Rr.Gq, q2, q1, R1.ga(v), Equal.sym(Rr.Gq, q1, q2, e), e1)}'''
    GSCB = '''def GS2(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, -v: Sc.Sv, +e: {Rr.GWin{a, n, eof, gs} == R1.ga(v) : Rr.Gq}, c: R1.C2<z, Rr.out_lim(), v>) -> GC(z, a, n, eof, gs):
  match c:
    case R1.C2{u, pu, u2, +eu, +eu2}:
      +e2 = Equal.trans(Rr.Gq, R1.ga(u2), R1.ga(v), Rr.GWin{a, n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => R1.ga(y), u2, v, eu2), Equal.sym(Rr.Gq, Rr.GWin{a, n, eof, gs}, R1.ga(v), e))
      +e3 = Equal.trans(Rr.Gq, Rr.GWin{a, n, eof, gs}, R1.ga(v), R1.ga(u), e, Equal.cong(Sc.Sv, Rr.Gq, y => R1.ga(y), v, u, Equal.sym(Sc.Sv, u, v, eu)))
      GS1(z, R1.ga(u2), a, n, eof, gs, e2, R1.RQ{u, pu, e3})

# a live copy of the source's state, from its reached request
def GSC(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, r: R1.RQ<z, Rr.GWin{a, n, eof, gs}>) -> GC(z, a, n, eof, gs):
  match r:
    case R1.RQ{v, p, +e}:
      GS2(z, a, n, eof, gs, v, e, R1.CP2(z, Rr.out_lim(), v, p))'''
# the states at the source's fill and at the start: the standard input's
# (QFillIn; the checks and SXIn), or the file's (QPreadIn on the archive's
# descriptor; the start is gzr8f's, outside the walk)
if FM:
    GIX = '''
        case Tar.SOFeed{w, s, start, k, fd, f, o, x, v}:
          Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, U64.U64, off => Pair({q == Tar.QPreadIn{fd, off, Arr.AR.toArr(t), start, k} : Tar.Req}, Pair(F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {fd == Tar.afd() : U32}))>>'''
else:
    GIX = '''
        case Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}:
          Sigma<&1, &1, Arr.D.BT, t => Pair({q == Tar.QFillIn{path, off, Arr.AR.toArr(t), start, k} : Tar.Req}, Pair(R1.RQ<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {path == %(SD)s : String}))>
        case Tar.SXChk{gz, v, file}:
          Pair(%(NS)s, Pair({String.eq(file, "-") == True{} : Bool}, gin(z, gz)))
        case Tar.SXChk2{gz, v, file}:
          Pair(%(NS)s, Pair({String.eq(file, "-") == True{} : Bool}, gin(z, gz)))
        case Tar.SXWho{gz, v, file}:
          Pair(%(NS)s, Pair({String.eq(file, "-") == True{} : Bool}, gin(z, gz)))
        case Tar.SXIn{gz, x, v}:
          Pair({q == Tar.QFillIn{%(SD)s, U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()} : Tar.Req}, gin(z, gz))'''

o = []
w = o.append
w('''# tar_gz_bad, layer 6: the walk at the run's level. A window tar holds
# (WS<z, a, src>: the array toArr(T), the source CGz{gs, n0, False,
# "/dev/stdin"}, src_held's fact, and the source's request reached, gzr1's
# RQ) and every request the walk makes (GI: one the model answers and goes
# on with, holding what its answer needs; a death's request ends the run)
# are kept by the walk until its next request (PL, over pl_go): a look at
# the window is gzr4's WIN, its outcome turned into this level (CONV); a
# look at the source (rd_step) is a window (EF: eof False), a fill, a
# yield, or damage (a stop with a line that is not empty). Lemmas hand
# their outcome on as a value with its fact (GZ, AZ: a state is linear);
# the values they rebuild need copies of a Want (CPW) and of the source's
# state (GSC: from the reached state's copies, gzr1's CP2). The fs layer's
# moves (XOUTZ, XSPZ, XQZ), the write's answer (XWZ), the print's (SOIZ),
# the fill's (FDZ) and the answer's fs move (XANSP, gzr5's XANS with its
# value) are here too, for gzr7's step.
# Generated by proof/gen_gzr6.py.
import Base
import ../core.bend as Tar
import ./gzr1.bend as R1
import ./gzr2.bend as R2%(F1IMP)s
import ./gzr4%(MS)s.bend as R4
import ./gzr5.bend as R5
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64

# The invariant
# -------------

# a window tar holds
type WS<-z: List<&2, U32>, -a: Array<U32>, -src: Tar.Src> is Type:
  WS{T: Arr.D.BT, gs: Rr.Gs, n0: U32, hb: Bool, ea: {a == %(TA)s : Array<U32>}, es: {src == %(CG)s : Tar.Src}, hh: {Tar.src_held(%(CG)s) == (%(CG)s, hb) : Tar.Src & Bool}, rq: R1.RQ<z, %(GWT)s>}

def cz(+z: List<&2, U32>, k: Tar.Cx) -> Type:
  match k:
    case Tar.CxWalk{a, src, f, o, v, off, size, n}:
      WS<z, a, src>
    case Tar.CxFin{rest, code, line, f, o}:
      %(LNl)s

def iz(+z: List<&2, U32>, s: Tar.St, src: Tar.Src) -> Type:
  match s:
    case Tar.SWalk{p, a, off, size, n, x, v}:
      WS<z, a, src>
    case _:
      Empty

def wz(+z: List<&2, U32>, q: Tar.Req, src: Tar.Src) -> Type:
  match q:
    case Tar.QWrite{fd, a, s, n}:
      WS<z, a, src>
    case _:
      Empty

def gin(+z: List<&2, U32>, gz: Bool) -> Type:
  {(gz || G.ids_ok(z)) == True{} : Bool}

# a request and the state waiting for its answer
def GI(+z: List<&2, U32>, g: Tar.Go) -> Type:
  match g:
    case Tar.Go{q, st}:
      match st:
        case Tar.SDie{}:
          {R4.dz(q) == True{} : Bool}
        case Tar.SX{mc, xo, x, k}:
          Pair(%(NS)s, cz(z, k))
        case Tar.SXEntW{r, k}:
          Pair(%(NS)s, Pair({R5.fnk(r) == True{} : Bool}, cz(z, k)))
        case Tar.SOIn{s, src, f, o}:
          Pair(%(NS)s, iz(z, s, src))
        case Tar.SLv{pre, t, post, k}:
          match k:
            case Tar.SOIn{s, src, f, o}:
              Pair(%(NS)s, iz(z, s, src))
            case _:
              Empty
        case Tar.SOArr{w, src, f, o, x, v}:
          wz(z, q, src)
        case Tar.SXMeta{fd, w, a, src, f, o, x, v}:
          Pair(%(NS)s, WS<z, a, src>)
        case Tar.SXClose{w, a, src, f, o, x, v}:
          Pair(%(NS)s, WS<z, a, src>)
        case Tar.SOWin{w, a, src, o, x, v}:
          Pair(%(NS)s, WS<z, a, src>)
        case Tar.SXStop{x, line, f, o}:
          Pair(%(NS)s, %(LNl)s)
        case Tar.SORd{w, b, fd, o, x, v}:
          Pair(%(NS)s, Pair(R2.GB<z, b>, %(FDE)s))
        case Tar.SOYield{w, s, fd, f, o, x, v}:
          Pair(%(NS)s, Pair(R1.RQ<z, Rr.GYield{s}>, %(FDE)s))%(GIX)s
        case _:
          Empty

# what the walk holds next: a request, a look at the window, or one at the
# source (its request reached, or damage)
def A(+z: List<&2, U32>, act: Tar.Act) -> Type:
  match act:
    case Tar.AcGo{g}:
      GI(z, g)
    case Tar.AcWin{w, a, src}:
      WS<z, a, src>
    case Tar.AcRd{w, q, fd}:
      Pair(R2.GB<z, q>, %(FDE)s)

def GZ(+z: List<&2, U32>, e: Tar.Go) -> Type:
  Sigma<&1, &1, Tar.Go, y => Pair({e == y : Tar.Go}, GI(z, y))>

def AZ(+z: List<&2, U32>, e: Tar.Act) -> Type:
  Sigma<&1, &1, Tar.Act, y => Pair({e == y : Tar.Act}, A(z, y))>

def GA(+z: List<&2, U32>, -g: Tar.Go, r: GZ(z, g)) -> AZ(z, Tar.AcGo{g}):
  match r:
    case (y, p):
      match p:
        case (+e, h):
          (Tar.AcGo{y}, (Equal.cong(Tar.Go, Tar.Act, u => Tar.AcGo{u}, g, y, e), h))

# Transports and copies
# ---------------------

def RQT(+z: List<&2, U32>, -q1: Rr.Gq, -q2: Rr.Gq, +e: {q1 == q2 : Rr.Gq}, r: R1.RQ<z, q1>) -> R1.RQ<z, q2>:%(RQTB)s

def GBT(+z: List<&2, U32>, -q1: Rr.Gq, -q2: Rr.Gq, +e: {q1 == q2 : Rr.Gq}, g: R2.GB<z, q1>) -> R2.GB<z, q2>:
  match g:
    case R2.BOk{r}:
      R2.BOk{RQT(z, q1, q2, e, r)}
    case R2.BBad{st, +hb, +e1}:
      R2.BBad{st, hb, Equal.trans(Rr.Gq, q2, q1, Rr.GBad{st}, Equal.sym(Rr.Gq, q1, q2, e), e1)}

def AJT(-a1: Tar.Act, -a2: Tar.Act, +e: {a1 == a2 : Tar.Act}, +T: Arr.D.BT, -gs: Rr.Gs, +n0: U32, j: R4.aj(a1, T, gs, n0)) -> R4.aj(a2, T, gs, n0):
  %%e : R4.aj(_, T, gs, n0)
  j

# two copies of a Want
def W2(-w: Tar.Want) -> Type:
  Sigma<&1, &1, Tar.Want, w2 => Sigma<&1, &1, Tar.Want, w3 => Pair({w2 == w : Tar.Want}, {w3 == w : Tar.Want})>>

def CPW(w: Tar.Want) -> W2(w):
  match w:
    case Tar.WHead{+t}:
      (Tar.WHead{t}, (Tar.WHead{t}, ({==}, {==})))
    case Tar.WData{+fd, +m, +left, +t, +pad}:
      (Tar.WData{fd, m, left, t, pad}, (Tar.WData{fd, m, left, t, pad}, ({==}, {==})))
    case Tar.WSkip{+left, +t, +pad}:
      (Tar.WSkip{left, t, pad}, (Tar.WSkip{left, t, pad}, ({==}, {==})))
    case Tar.WEnd{}:
      (Tar.WEnd{}, (Tar.WEnd{}, ({==}, {==})))
    case Tar.WMeta{+m, +t}:
      (Tar.WMeta{m, t}, (Tar.WMeta{m, t}, ({==}, {==})))

def gsof(q: Rr.Gq, d: Rr.Gs) -> Rr.Gs:
  match q:
    case Rr.GWin{a, n, eof, s}:
      s
    case _:
      d

def GC(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs) -> Type:
  Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, R1.RQ<z, Rr.GWin{a, n, eof, gs}>)>

def GS1(+z: List<&2, U32>, qq: Rr.Gq, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, +e: {qq == Rr.GWin{a, n, eof, gs} : Rr.Gq}, r: R1.RQ<z, Rr.GWin{a, n, eof, gs}>) -> GC(z, a, n, eof, gs):
  match qq:
    case Rr.GWin{a1, n1, e1, s1}:
      (s1, (Equal.cong(Rr.Gq, Rr.Gs, y => gsof(y, gs), Rr.GWin{a1, n1, e1, s1}, Rr.GWin{a, n, eof, gs}, e), r))
    case Rr.GFill{a1, +o1, +t1, +k1, s1}:
      Arr.C1.Bool.clash.ft(GC(z, a, n, eof, gs), Equal.cong(Rr.Gq, Bool, y => R1.isw(y), Rr.GFill{a1, o1, t1, k1, s1}, Rr.GWin{a, n, eof, gs}, e))
    case Rr.GYield{s1}:
      Arr.C1.Bool.clash.ft(GC(z, a, n, eof, gs), Equal.cong(Rr.Gq, Bool, y => R1.isw(y), Rr.GYield{s1}, Rr.GWin{a, n, eof, gs}, e))
    case Rr.GBad{st}:
      Arr.C1.Bool.clash.ft(GC(z, a, n, eof, gs), Equal.cong(Rr.Gq, Bool, y => R1.isw(y), Rr.GBad{st}, Rr.GWin{a, n, eof, gs}, e))

%(GSCB)s
''' % dict(TA=TA, CG=CGZ('gs', 'n0'), GWT=GW(TA, 'n0', 'gs'), LNl=LN('line'), NS=NS, SD=SD, FDE=FDE, F1IMP=F1IMP, MS=('f' if FM else ''), GIX=GIX % dict(NS=NS, SD=SD), RQTB=RQTB, GSCB=GSCB))

# WSG: a WS from the walk's facts (gs erased), its state copied from rq
CG = CGZ('gs', 'n0'); CGg = CGZ('g', 'n0')
w('''
# a WS from the window's facts, the source's state copied
def WSH(+z: List<&2, U32>, -a: Array<U32>, -src: Tar.Src, +T: Arr.D.BT, -gs: Rr.Gs, +n0: U32, +hb: Bool, +hh: {Tar.src_held(%(CG)s) == (%(CG)s, hb) : Tar.Src & Bool}, +ea: {a == %(TA)s : Array<U32>}, +es: {src == %(CG)s : Tar.Src}, c: GC(z, %(TA)s, n0, False{}, gs)) -> WS<z, a, src>:
  match c:
    case (g, p):
      match p:
        case (+eg, r):
          +es2 = Equal.trans(Tar.Src, src, %(CG)s, %(CGg)s, es, Equal.cong(Rr.Gs, Tar.Src, y => %(CGy)s, gs, g, Equal.sym(Rr.Gs, g, gs, eg)))
          +hh2 = Equal.trans(Tar.Src & Bool, Tar.src_held(%(CGg)s), Tar.src_held(%(CG)s), (%(CGg)s, hb), Equal.cong(Rr.Gs, Tar.Src & Bool, y => Tar.src_held(%(CGy)s), g, gs, eg), Equal.trans(Tar.Src & Bool, Tar.src_held(%(CG)s), (%(CG)s, hb), (%(CGg)s, hb), hh, Equal.cong(Rr.Gs, Tar.Src & Bool, y => (%(CGy)s, hb), gs, g, Equal.sym(Rr.Gs, g, gs, eg))))
          WS{T, g, n0, hb, ea, es2, hh2, RQT(z, %(GWs)s, %(GWg)s, Equal.cong(Rr.Gs, Rr.Gq, y => %(GWy)s, gs, g, Equal.sym(Rr.Gs, g, gs, eg)), r)}

def WSG(+z: List<&2, U32>, -a: Array<U32>, -src: Tar.Src, +T: Arr.D.BT, -gs: Rr.Gs, +n0: U32, +hb: Bool, +hh: {Tar.src_held(%(CG)s) == (%(CG)s, hb) : Tar.Src & Bool}, +ea: {a == %(TA)s : Array<U32>}, +es: {src == %(CG)s : Tar.Src}, r: R1.RQ<z, %(GWs)s>) -> WS<z, a, src>:
  WSH(z, a, src, T, gs, n0, hb, hh, ea, es, GSC(z, %(TA)s, n0, False{}, gs, r))
''' % dict(CG=CG, CGg=CGg, CGy=CGZ('y', 'n0'), TA=TA, GWs=GW(TA, 'n0', 'gs'), GWg=GW(TA, 'n0', 'g'), GWy=GW(TA, 'n0', 'y')))

# CONV / GCONV
WSARGS = 'T, gs, n0, hb, hh'
WSP = '+T: Arr.D.BT, -gs: Rr.Gs, +n0: U32, +hb: Bool, +hh: {Tar.src_held(%s) == (%s, hb) : Tar.Src & Bool}, rq: R1.RQ<z, %s>' % (CG, CG, GW(TA, 'n0', 'gs'))
def wsg(a, src): return 'WSG(z, %s, %s, T, gs, n0, hb, hh, ea, es, rq)' % (a, src)

w('''
# Turned to this level: what the walk did over the window (gzr4's aj)
# --------------------------------------------------------------------

def CJX(+z: List<&2, U32>, q: Tar.Req, +mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, k: Tar.Cx, +hn: %(NS)s, %(WSP)s, c: R4.cj(k, T, gs, n0)) -> GZ(z, Tar.Go{q, Tar.SX{mc, xo, x, k}}):
  match k:
    case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
      match c:
        case (ea, es):
          (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxWalk{a, src, f, o, v, off, size, n}}}, ({==}, (hn, %(WSG)s)))
    case Tar.CxFin{+rest, +code, +line, +f, +o}:
      (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}}, ({==}, (hn, c)))

def CJE(+z: List<&2, U32>, q: Tar.Req, r: Tar.Fx, k: Tar.Cx, +hn: %(NS)s, +hr: {R5.fnk(r) == True{} : Bool}, %(WSP)s, c: R4.cj(k, T, gs, n0)) -> GZ(z, Tar.Go{q, Tar.SXEntW{r, k}}):
  match k:
    case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
      match c:
        case (ea, es):
          (Tar.Go{q, Tar.SXEntW{r, Tar.CxWalk{a, src, f, o, v, off, size, n}}}, ({==}, (hn, (hr, %(WSG)s))))
    case Tar.CxFin{+rest, +code, +line, +f, +o}:
      (Tar.Go{q, Tar.SXEntW{r, Tar.CxFin{rest, code, line, f, o}}}, ({==}, (hn, (hr, c))))
''' % dict(NS=NS.replace('q)', 'q)'), WSP=WSP, WSG=wsg('a', 'src')))

# IJX: SOIn{s, src, f, o} (and under SLv)
def ijx(name, wrapv, wrapp):
    s = '\ndef %s(+z: List<&2, U32>, q: Tar.Req, %ss: Tar.St, src: Tar.Src, +f: Nat, +o: U64.U64, +hn: %s, %s, c: R4.ij(s, src, T, gs, n0)) -> GZ(z, Tar.Go{q, %s}):\n  match s:\n' % (name, wrapp, NS, WSP, wrapv('s'))
    for c, fs in ST:
        s += '    case %s:\n' % pat(c, fs)
        if c == 'SWalk':
            s += '      match c:\n        case (ea, es):\n          (Tar.Go{q, %s}, ({==}, (hn, %s)))\n' % (wrapv(val(c, fs)), wsg('z_a', 'src'))
        else:
            s += '      Empty.absurd(GZ(z, Tar.Go{q, %s}), c)\n' % wrapv(val(c, fs))
    return s
w(ijx('IJX', lambda s: 'Tar.SOIn{%s, src, f, o}' % s, ''))
w(ijx('IJL', lambda s: 'Tar.SLv{pre, t, post, Tar.SOIn{%s, src, f, o}}' % s, '+pre: String, +t: U64.U64, +post: String, '))

w('''
def WQX(+z: List<&2, U32>, q: Tar.Req, w: Tar.Want, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, %(WSP)s, j: Pair(%(NS)s, Pair(R4.wq(q, T), {src == %(CG)s : Tar.Src}))) -> GZ(z, Tar.Go{q, Tar.SOArr{w, src, f, o, x, v}}):
  match q:
''' % dict(WSP=WSP, NS=NS, CG=CG))
for c, fs in ctors('Req'):
    w('    case %s:' % pat(c, fs, 'r_'))
    if c == 'QWrite':
        w('      match j:\n        case (hn, p):\n          match p:\n            case (ea, es):\n              (Tar.Go{%s, Tar.SOArr{w, src, f, o, x, v}}, ({==}, %s))' % (val(c, fs, 'r_'), wsg('r_a', 'src')))
    else:
        w('      match j:\n        case (hn, p):\n          match p:\n            case (e, es):\n              Empty.absurd(GZ(z, Tar.Go{%s, Tar.SOArr{w, src, f, o, x, v}}), e)' % val(c, fs, 'r_'))

w('''
def GCONV(+z: List<&2, U32>, g: Tar.Go, %(WSP)s, j: R4.gj(g, T, gs, n0)) -> GZ(z, g):
  match g:
    case Tar.Go{q, st}:
      match st:''' % dict(WSP=WSP))
WA = WSARGS + ', rq'
for c, fs in ST:
    w('        case %s:' % pat(c, fs))
    v = val(c, fs)
    if c == 'SDie':
        w('          (Tar.Go{q, Tar.SDie{}}, ({==}, j))')
    elif c == 'SX':
        w('          match j:\n            case (+hn, cc):\n              CJX(z, q, z_mc, z_xo, z_x, z_k, hn, %s, cc)' % WA)
    elif c == 'SXEntW':
        w('          match j:\n            case (+hn, p):\n              match p:\n                case (+hr, cc):\n                  CJE(z, q, z_r, z_k, hn, hr, %s, cc)' % WA)
    elif c == 'SOIn':
        w('          match j:\n            case (+hn, cc):\n              IJX(z, q, z_st, z_src, z_f, z_o, hn, %s, cc)' % WA)
    elif c == 'SLv':
        w('          match z_k:')
        for c2, fs2 in ST:
            w('            case %s:' % pat(c2, fs2, 'y_'))
            if c2 == 'SOIn':
                w('              match j:\n                case (+hn, cc):\n                  IJL(z, q, z_pre, z_t, z_post, y_st, y_src, y_f, y_o, hn, %s, cc)' % WA)
            else:
                w('              Empty.absurd(GZ(z, Tar.Go{q, Tar.SLv{z_pre, z_t, z_post, %s}}), j)' % val(c2, fs2, 'y_'))
    elif c == 'SOArr':
        w('          WQX(z, q, z_w, z_src, z_f, z_o, z_extract, z_verbose, %s, j)' % WA)
    elif c == 'SXMeta':
        w('          match j:\n            case (+hn, p):\n              match p:\n                case (ea, es):\n                  (Tar.Go{q, %s}, ({==}, (hn, %s)))' % (v, wsg('z_a', 'z_src')))
    elif c == 'SXStop':
        w('          (Tar.Go{q, %s}, ({==}, j))' % v)
    else:
        w('          Empty.absurd(GZ(z, Tar.Go{q, %s}), j)' % v)

GNX = 'Tar.gz_next(%s, gs, Rr.drop_for(n0, s))' % TA
if FM:
    NGW = 'F1.FKW(z, %s, rq, T, n0, False{}, gs, {==}, s)' % GW(TA, 'n0', 'gs')
else:
    NGW = 'R2.NG(z, dm, %s, R1.WS1(z, %s, rq, T, n0, False{}, gs, {==}, s))' % (GNX, GW(TA, 'n0', 'gs'))
w('''
def CONV(+z: List<&2, U32>, +dm: R2.DM<z>, act: Tar.Act, %(WSP)s, j: R4.aj(act, T, gs, n0)) -> AZ(z, act):
  match act:
    case Tar.AcGo{g}:
      GA(z, g, GCONV(z, g, %(WA)s, j))
    case Tar.AcWin{w, a, src}:
      match j:
        case (ea, es):
          (Tar.AcWin{w, a, src}, ({==}, %(WSGa)s))
    case Tar.AcRd{w, q, path}:
      match j:
        case (sd, ep):
          match sd:
            case (+s, eq):
              (Tar.AcRd{w, q, path}, ({==}, (GBT(z, %(GN)s, q, Equal.sym(Rr.Gq, q, %(GN)s, eq), %(NGW)s), ep)))
''' % dict(WSP=WSP, WA=WA, WSGa=wsg('a', 'src'), GN='Tar.gz_next(%s, gs, Rr.drop_for(n0, s))' % TA, GWT=GW(TA, 'n0', 'gs'), NGW=NGW))


# Part 2: deaths, the source's look, the walk (PL), the fs layer
STOP_LINES = {'RBadCrc': 'tar: gzip CRC mismatch', 'RBadSize': 'tar: gzip length mismatch'}
w('''
# Deaths and stops with a line
# ----------------------------

def XQFZ(+z: List<&2, U32>, r: Tar.Fx, +t: List<&2, Tar.Dm>, +c: U32, +line: String, +f: Nat, +o: U64.U64, +hr: {R5.fnk(r) == True{} : Bool}, +hl: %(LNl)s) -> GZ(z, Tar.x_q(r, Tar.CxFin{t, c, line, f, o})):
  match r:
    case Tar.FxQ{q, xo, +mc, +x}:
      (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxFin{t, c, line, f, o}}}, ({==}, (hr, hl)))
    case Tar.FxSkip{+x}:
      (Tar.die("tar: internal: a request expected"), ({==}, {==}))
    case Tar.FxData{+x, +fd, +m}:
      (Tar.die("tar: internal: a request expected"), ({==}, {==}))

def XFNZ(+z: List<&2, U32>, rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +hl: %(LNl)s) -> GZ(z, Tar.x_fin_next(rest, x, line, f, o)):
  match rest:
    case Nil{}:
      %%Equal.sym(Bool, String.eq(line, ""), False{}, hl) : GZ(z, Tar.x_end(_, Tar.xs_is_bad(x), line))
      (Tar.die(line), ({==}, {==}))
    case Con{d, +t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          XQFZ(z, Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), t, 0, line, f, o, R5.XGO(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), hl)

def XFZ(+z: List<&2, U32>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +hl: %(LNl)s) -> GZ(z, Tar.x_fin(x, line, f, o)):
  XFNZ(z, Tar.xs_take_defer(x), Tar.xs_no_defer(x), line, f, o, hl)

def XSTZ(+z: List<&2, U32>, w: Tar.Want, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +hl: %(LNl)s) -> GZ(z, Tar.x_stop(w, x, line, f, o)):
  match w:
    case Tar.WData{+fd, +m, +left, +t, +pad}:
      (Tar.Go{Tar.QClose{fd}, Tar.SXStop{x, line, f, o}}, ({==}, ({==}, hl)))
    case Tar.WHead{+t}:
      XFZ(z, x, line, f, o, hl)
    case Tar.WSkip{+left, +t, +pad}:
      XFZ(z, x, line, f, o, hl)
    case Tar.WEnd{}:
      XFZ(z, x, line, f, o, hl)
    case Tar.WMeta{+m, +t}:
      XFZ(z, x, line, f, o, hl)

# The source's look
# -----------------

def GBE(+z: List<&2, U32>, +dm: R2.DM<z>, -a: Array<U32>, -n: U32, -s: Rr.Gs, gb: R2.GB<z, Rr.GWin{a, n, True{}, s}>) -> Empty:
  match gb:
    case R2.BOk{rq}:
      %(EFT)s
    case R2.BBad{st, +hb, +e}:
      Arr.C1.Bool.clash.ft(Empty, Equal.cong(Rr.Gq, Bool, y => R1.isw(y), Rr.GBad{st}, Rr.GWin{a, n, True{}, s}, Equal.sym(Rr.Gq, Rr.GWin{a, n, True{}, s}, Rr.GBad{st}, e)))

# src_held of the source, its state handed back
def shr(-s: Rr.Gs, +n: U32) -> Type:
  Sigma<&1, &1, Rr.Gs, s2 => Pair({s2 == s : Rr.Gs}, Sigma<&1, &1, Bool, hb => {Tar.src_held(%(CGs2)s) == (%(CGs2)s, hb) : Tar.Src & Bool}>)>

def SHE(s: Rr.Gs, +n: U32) -> shr(s, n):
  match s:
    case Rr.Gs{r, +g}:
      match r:
        case Rr.Rd{zw, +crc, +cnt, +total, +from, at, +eof, st}:
          match st:
''' % dict(LNl=LN('line'), CGs2=CGZ('s2', 'n'), EFT=('F1.FKE.t(z, Rr.GWin{a, n, True{}, s}, rq, a, n, s, {==})' if FM else 'R2.EF.t(z, dm, Rr.GWin{a, n, True{}, s}, rq, a, n, s, {==})')))
for st, hb in [('RBadCrc', 'True'), ('RBadSize', 'True'), ('RBadData', 'True'), ('RGo', 'False'), ('RFull', 'False'), ('RIn', 'False'), ('RDone', 'False')]:
    w('            case Rr.%s{}:' % st)
    w('              (Rr.Gs{Rr.Rd{zw, crc, cnt, total, from, at, eof, Rr.%s{}}, g}, ({==}, (%s{}, {==})))' % (st, hb))

GWa = GW('a', 'n', 's'); GWT_ = GW(TA, 'n', 's')
# the source's fill: the standard input's (QFillIn), or a pread of the file
def FILLGO(a):
    if FM:
        return 'Tar.AcGo{Tar.Go{Tar.QPreadIn{Tar.afd(), off, %s, start, k}, Tar.SOFeed{w, s, start, k, Tar.afd(), f, o, x, v}}}' % a
    return 'Tar.AcGo{Tar.Go{Tar.QFillIn{%s, off, %s, start, k}, Tar.SOFeedIn{w, s, off, start, k, %s, f, o, x, v}}}' % (SD, a, SD)
FGI = '(T, (off, ({==}, ' if FM else '(T, ({==}, '
FGC = ')' if FM else ''
w('''
def RWH(+z: List<&2, U32>, w: Tar.Want, -a: Array<U32>, +n: U32, +T: Arr.D.BT, +eT: {%(TA)s == a : Array<U32>}, -s: Rr.Gs, sh: shr(s, n), c: GC(z, %(TA)s, n, False{}, s)) -> AZ(z, Tar.AcWin{w, a, %(CGs)s}):
  match sh:
    case (s2, p1):
      match p1:
        case (+e2, p2):
          match p2:
            case (+hb, hh):
              match c:
                case (g, p3):
                  match p3:
                    case (+eg, r):
                      +ey = Equal.trans(Tar.Act, Tar.AcWin{w, a, %(CGs)s}, Tar.AcWin{w, %(TA)s, %(CGs)s}, Tar.AcWin{w, %(TA)s, %(CGg)s}, Equal.cong(Array<U32>, Tar.Act, b => Tar.AcWin{w, b, %(CGs)s}, a, %(TA)s, Equal.sym(Array<U32>, %(TA)s, a, eT)), Equal.cong(Rr.Gs, Tar.Act, h => Tar.AcWin{w, %(TA)s, %(CGh)s}, s, g, Equal.sym(Rr.Gs, g, s, eg)))
                      +es = Equal.cong(Rr.Gs, Tar.Src, h => %(CGh)s, g, s2, Equal.trans(Rr.Gs, g, s, s2, eg, Equal.sym(Rr.Gs, s2, s, e2)))
                      (Tar.AcWin{w, %(TA)s, %(CGg)s}, (ey, WS{T, s2, n, hb, {==}, es, hh, RQT(z, %(GWTs)s, %(GWTs2)s, Equal.cong(Rr.Gs, Rr.Gq, h => %(GWTh)s, s, s2, Equal.sym(Rr.Gs, s2, s, e2)), r)}))

def RWG(+z: List<&2, U32>, w: Tar.Want, -a: Array<U32>, +n: U32, s: Rr.Gs, rq: R1.RQ<z, %(GWa)s>, m: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> AZ(z, Tar.AcWin{w, a, %(CGs)s}):
  match m:
    case (+T, eT0):
      +eT = eT0
      RWH(z, w, a, n, T, eT, s, SHE(s, n), GSC(z, %(TA)s, n, False{}, s, RQT(z, %(GWa)s, %(GWTs)s, Equal.cong(Array<U32>, Rr.Gq, b => %(GWb)s, a, %(TA)s, Equal.sym(Array<U32>, %(TA)s, a, eT)), rq)))

def RWF(+z: List<&2, U32>, w: Tar.Want, a: Array<U32>, +n: U32, s: Rr.Gs, gb: R2.GB<z, %(GWa)s>) -> AZ(z, Tar.AcWin{w, a, %(CGs)s}):
  match gb:
    case R2.BOk{rq}:
      RWG(z, w, a, n, s, rq, WB.MIR(a))
    case R2.BBad{st, +hb, +e}:
      Arr.C1.Bool.clash.ft(AZ(z, Tar.AcWin{w, a, %(CGs)s}), Equal.cong(Rr.Gq, Bool, y => R1.isw(y), Rr.GBad{st}, %(GWa)s, Equal.sym(Rr.Gq, %(GWa)s, Rr.GBad{st}, e)))

def RFM(+z: List<&2, U32>, +f: Nat, +o: U64.U64, w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +x: Tar.Xs, +v: Bool, rq: R1.RQ<z, Rr.GFill{a, off, start, k, s}>, m: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> AZ(z, %(FGa)s):
  match m:
    case (+T, eT):
      +eb = Equal.sym(Array<U32>, %(TA)s, a, eT)
      (%(FGT)s, (Equal.cong(Array<U32>, Tar.Act, b => %(FGb)s, a, %(TA)s, eb), %(FGI)s(RQT(z, Rr.GFill{a, off, start, k, s}, Rr.GFill{%(TA)s, off, start, k, s}, Equal.cong(Array<U32>, Rr.Gq, b => Rr.GFill{b, off, start, k, s}, a, %(TA)s, eb), rq), {==}))%(FGC)s)))

def RFL(+z: List<&2, U32>, +f: Nat, +o: U64.U64, w: Tar.Want, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +x: Tar.Xs, +v: Bool, gb: R2.GB<z, Rr.GFill{a, off, start, k, s}>) -> AZ(z, %(FGa)s):
  match gb:
    case R2.BOk{rq}:
      RFM(z, f, o, w, a, off, start, k, s, x, v, rq, WB.MIR(a))
    case R2.BBad{st, +hb, +e}:
      Arr.C1.Bool.clash.ft(AZ(z, %(FGa)s), Equal.cong(Rr.Gq, Bool, y => R1.isf(y), Rr.GBad{st}, Rr.GFill{a, off, start, k, s}, Equal.sym(Rr.Gq, Rr.GFill{a, off, start, k, s}, Rr.GBad{st}, e)))

def RYL(+z: List<&2, U32>, +f: Nat, +o: U64.U64, w: Tar.Want, s: Rr.Gs, +x: Tar.Xs, +v: Bool, gb: R2.GB<z, Rr.GYield{s}>) -> AZ(z, Tar.AcGo{Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, %(FD)s, f, o, x, v}}}):
  match gb:
    case R2.BOk{rq}:
      (Tar.AcGo{Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, %(FD)s, f, o, x, v}}}, ({==}, ({==}, (rq, {==}))))
    case R2.BBad{st, +hb, +e}:
      Arr.C1.Bool.clash.ft(AZ(z, Tar.AcGo{Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, %(FD)s, f, o, x, v}}}), Equal.cong(Rr.Gq, Bool, y => R1.isy(y), Rr.GBad{st}, Rr.GYield{s}, Equal.sym(Rr.Gq, Rr.GYield{s}, Rr.GBad{st}, e)))

def RWE(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, a: Array<U32>, +n: U32, eof: Bool, s: Rr.Gs, gb: R2.GB<z, Rr.GWin{a, n, eof, s}>) -> AZ(z, Tar.AcWin{w, a, Tar.CGz{s, n, eof, %(FD)s}}):
  match eof:
    case True{}:
      Empty.absurd(AZ(z, Tar.AcWin{w, a, Tar.CGz{s, n, True{}, %(FD)s}}), GBE(z, dm, a, n, s, gb))
    case False{}:
      RWF(z, w, a, n, s, gb)

# a look at the source: a window (eof False), a fill, a yield, or damage
def RDJ(+z: List<&2, U32>, +dm: R2.DM<z>, +f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +fd: U32, +x: Tar.Xs, +v: Bool, j: Pair(R2.GB<z, q>, %(FDE)s)) -> AZ(z, Tar.rd_step(f, o, w, q, fd, x, v)):
  match q:
    case Rr.GWin{a, +n, eof, s}:
      match j:
        case (gb, hp):
          %%Equal.sym(U32, fd, %(FD)s, hp) : AZ(z, Tar.rd_step(f, o, w, Rr.GWin{a, n, eof, s}, _, x, v))
          RWE(z, dm, w, a, n, eof, s, gb)
    case Rr.GFill{a, +off, +start, +k, s}:
      match j:
        case (gb, hp):
          %%Equal.sym(U32, fd, %(FD)s, hp) : AZ(z, Tar.rd_step(f, o, w, Rr.GFill{a, off, start, k, s}, _, x, v))
          RFL(z, f, o, w, a, off, start, k, s, x, v, gb)
    case Rr.GYield{s}:
      match j:
        case (gb, hp):
          %%Equal.sym(U32, fd, %(FD)s, hp) : AZ(z, Tar.rd_step(f, o, w, Rr.GYield{s}, _, x, v))
          RYL(z, f, o, w, s, x, v, gb)
    case Rr.GBad{st}:
      match st:
''' % dict(TA=TA, CGs=CGZ('s', 'n'), CGg=CGZ('g', 'n'), CGh=CGZ('h', 'n'), CGt='Tar.CGz{s, n, True{}, %s}' % SD, GWTs=GW(TA, 'n', 's'), GWTs2=GW(TA, 'n', 's2'), GWTh=GW(TA, 'n', 'h'), GWa=GWa, GWb=GW('b', 'n', 's'), SD=SD, FD=FD, FDE=FDE, FGa=FILLGO('a'), FGT=FILLGO(TA), FGb=FILLGO('b'), FGI=FGI, FGC=FGC))
for st in ['RGo', 'RFull', 'RIn', 'RDone', 'RBadCrc', 'RBadSize', 'RBadData']:
    line = STOP_LINES.get(st, 'tar: bad gzip data (not gzip, damaged or truncated)')
    w('        case Rr.%s{}:' % st)
    w('          GA(z, Tar.x_stop(w, x, "%s", f, o), XSTZ(z, w, x, "%s", f, o, {==}))' % (line, line))

w('''
# The walk
# --------

def PKW(+z: List<&2, U32>, c: Bool, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, ws: WS<z, a, src>) -> GZ(z, Tar.park_win(c, o, w, a, src, x, v)):
  match c:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, {==}))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SOWin{w, a, src, U64.sub_u32(o, 1), x, v}}, ({==}, ({==}, ws)))

def PKR(+z: List<&2, U32>, c: Bool, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, j: Pair(R2.GB<z, q>, {path == %(FD)s : U32})) -> GZ(z, Tar.park_rd(c, o, w, q, path, x, v)):
  match c:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, {==}))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SORd{w, q, path, U64.sub_u32(o, 1), x, v}}, ({==}, ({==}, j)))

# a look at the window: gzr4's WIN, turned
def WINJ(+z: List<&2, U32>, +dm: R2.DM<z>, +f: Nat, +o: U64.U64, -w: Tar.Want, cw: W2(w), -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, ws: WS<z, a, src>) -> AZ(z, Tar.win_go(Tar.src_win(src), w, a, f, o, x, v)):
  match cw:
    case (w2, p):
      match p:
        case (w3, p2):
          match p2:
            case (+e2, e3):
              match ws:
                case WS{+T, gs, +n0, +hb, +ea, +es, +hh, rq}:
                  %%Equal.sym(Array<U32>, a, %(TA)s, ea) : AZ(z, Tar.win_go(Tar.src_win(src), w, _, f, o, x, v))
                  %%Equal.sym(Tar.Src, src, %(CG)s, es) : AZ(z, Tar.win_go(Tar.src_win(_), w, %(TA)s, f, o, x, v))
                  %%e2 : AZ(z, Tar.win_go(Tar.src_win(%(CG)s), _, %(TA)s, f, o, x, v))
                  CONV(z, dm, Tar.win_go(Tar.src_win(%(CG)s), w2, %(TA)s, f, o, x, v), T, gs, n0, hb, hh, rq, AJT(Tar.win_go(Tar.src_win(%(CG)s), w3, %(TA)s, f, o, x, v), Tar.win_go(Tar.src_win(%(CG)s), w2, %(TA)s, f, o, x, v), Equal.cong(Tar.Want, Tar.Act, u => Tar.win_go(Tar.src_win(%(CG)s), u, %(TA)s, f, o, x, v), w3, w2, Equal.trans(Tar.Want, w3, w, w2, e3, Equal.sym(Tar.Want, w2, w, e2))), T, gs, n0, R4.WIN(w3, f, o, x, v, T, gs, n0, hb, hh)))

# the walk until its next request
def PL(+z: List<&2, U32>, +dm: R2.DM<z>, +F: Nat, +o: U64.U64, -act0: Tar.Act, r: AZ(z, act0), +x: Tar.Xs, +v: Bool) -> GZ(z, Tar.pl_go(F, o, act0, x, v)):
  match F:
    case 0n:
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GZ(z, Tar.pl_go(0n, o, _, x, v))
                  (g, ({==}, j))
            case Tar.AcWin{w, a, src}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GZ(z, Tar.pl_go(0n, o, _, x, v))
                  PKW(z, U64.is_zero(o), o, w, a, src, x, v, j)
            case Tar.AcRd{w, b, path}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GZ(z, Tar.pl_go(0n, o, _, x, v))
                  PKR(z, U64.is_zero(o), o, w, b, path, x, v, j)
    case 1n+(+p):
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GZ(z, Tar.pl_go(1n+p, o, _, x, v))
                  (g, ({==}, j))
            case Tar.AcWin{w, a, src}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GZ(z, Tar.pl_go(1n+p, o, _, x, v))
                  PL(z, dm, p, o, Tar.win_go(Tar.src_win(src), w, a, p, o, x, v), WINJ(z, dm, p, o, w, CPW(w), a, src, x, v, j), x, v)
            case Tar.AcRd{w, b, path}:
              match q:
                case (+e, j):
                  %%Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GZ(z, Tar.pl_go(1n+p, o, _, x, v))
                  PL(z, dm, p, o, Tar.rd_step(p, o, w, b, path, x, v), RDJ(z, dm, p, o, w, b, path, x, v, j), x, v)

# a look at the window tar holds
def PLW(+z: List<&2, U32>, +dm: R2.DM<z>, +f: Nat, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, ws: WS<z, a, src>) -> GZ(z, Tar.pl_go(f, o, Tar.AcWin{w, a, src}, x, v)):
  PL(z, dm, f, o, Tar.AcWin{w, a, src}, (Tar.AcWin{w, a, src}, ({==}, ws)), x, v)

# a look at the source
def PLR(+z: List<&2, U32>, +dm: R2.DM<z>, +f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, j: Pair(R2.GB<z, q>, {path == %(FD)s : U32})) -> GZ(z, Tar.pl_go(f, o, Tar.AcRd{w, q, path}, x, v)):
  PL(z, dm, f, o, Tar.AcRd{w, q, path}, (Tar.AcRd{w, q, path}, ({==}, j)), x, v)
''' % dict(SD=SD, FD=FD, TA=TA, CG=CG))

# Part 3: the fs layer, the answers
if FM:
    FDZB = '''# the archive's pread answered in full: the source fed (gzr1f's FKF)
def FDZ(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +t: Arr.D.BT, rq: F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>) -> GZ(z, Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, s), Tar.afd()}, x, v)):
  PLR(z, dm, f, o, w, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, s), Tar.afd(), x, v, (F1.FKk{F1.FKF(z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, rq, t, off, start, k, s, {==})}, {==}))'''
else:
    FDZB = '''# the fill from the standard input answered
def FDZ(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +t: Arr.D.BT, rq: R1.RQ<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, +hp: {path == "/dev/stdin" : String}) -> GZ(z, Tar.pl_go(f, o, Tar.AcRd{w, R1.fq(Arr.AR.toArr(t), off, start, k, s, z), Tar.in_fd()}, x, v)):
  PLR(z, dm, f, o, w, R1.fq(Arr.AR.toArr(t), off, start, k, s, z), Tar.in_fd(), x, v, (R2.BOk{R1.FS1(z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}, rq, t, off, start, k, s, {==})}, {==}))'''
w("""
# The fs layer
# ------------

def XOUTZ(+z: List<&2, U32>, +dm: R2.DM<z>, r: Tar.Fx, k: Tar.Cx, +hr: {R5.fnk(r) == True{} : Bool}, j: cz(z, k)) -> GZ(z, Tar.x_out(r, k)):
  match r:
    case Tar.FxQ{q, xo, +mc, +x}:
      match k:
        case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
          (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxWalk{a, src, f, o, v, off, size, n}}}, ({==}, (hr, j)))
        case Tar.CxFin{+rest, +code, +line, +f, +o}:
          (Tar.Go{q, Tar.SX{mc, xo, x, Tar.CxFin{rest, code, line, f, o}}}, ({==}, (hr, j)))
    case Tar.FxSkip{+x}:
      match k:
        case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
          PLW(z, dm, f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src, x, v, j)
        case Tar.CxFin{rest, +code, +line, +f, +o}:
          XFNZ(z, rest, x, line, f, o, j)
    case Tar.FxData{+x, +fd, +m}:
      match k:
        case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
          (Tar.Go{Tar.QWrite{fd, a, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n))}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), n))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), n)) : U32), Ustar.padding(size)}, src, f, o, x, v}}, ({==}, j))
        case Tar.CxFin{+rest, +code, +line, +f, +o}:
          (Tar.die("tar: internal: data at the end"), ({==}, {==}))

def XPKZ(+z: List<&2, U32>, +dm: R2.DM<z>, c: Bool, r: Tar.Fx, k: Tar.Cx, +hr: {R5.fnk(r) == True{} : Bool}, j: cz(z, k)) -> GZ(z, Tar.x_park(c, r, k)):
  match c:
    case True{}:
      (Tar.die("tar: step limit"), ({==}, {==}))
    case False{}:
      XOUTZ(z, dm, r, k, hr, j)

def XSWZ(+z: List<&2, U32>, +dm: R2.DM<z>, f: Nat, +o: U64.U64, r: Tar.Fx, a: Array<U32>, src: Tar.Src, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +hr: {R5.fnk(r) == True{} : Bool}, j: WS<z, a, src>) -> GZ(z, Tar.x_spend_w(f, o, r, a, src, v, off, size, n)):
  match f:
    case 0n:
      XPKZ(z, dm, U64.is_zero(o), r, Tar.CxWalk{a, src, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), v, off, size, n}, hr, j)
    case 1n+(+p):
      XOUTZ(z, dm, r, Tar.CxWalk{a, src, p, o, v, off, size, n}, hr, j)

def XSFZ(+z: List<&2, U32>, +dm: R2.DM<z>, f: Nat, +o: U64.U64, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +hr: {R5.fnk(r) == True{} : Bool}, +j: %(LNl)s) -> GZ(z, Tar.x_spend_f(f, o, r, rest, code, line)):
  match f:
    case 0n:
      XPKZ(z, dm, U64.is_zero(o), r, Tar.CxFin{rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1)}, hr, j)
    case 1n+(+p):
      XOUTZ(z, dm, r, Tar.CxFin{rest, code, line, p, o}, hr, j)

def XSPZ(+z: List<&2, U32>, +dm: R2.DM<z>, r: Tar.Fx, k: Tar.Cx, +hr: {R5.fnk(r) == True{} : Bool}, j: cz(z, k)) -> GZ(z, Tar.x_spend(r, k)):
  match k:
    case Tar.CxWalk{a, src, f, +o, +v, +off, +size, +n}:
      XSWZ(z, dm, f, o, r, a, src, v, off, size, n, hr, j)
    case Tar.CxFin{+rest, +code, +line, f, +o}:
      XSFZ(z, dm, f, o, r, rest, code, line, hr, j)

def XQZ(+z: List<&2, U32>, r: Tar.Fx, k: Tar.Cx, +hr: {R5.fnk(r) == True{} : Bool}, j: cz(z, k)) -> GZ(z, Tar.x_q(r, k)):
  match r:
    case Tar.FxQ{q, xo, +mc, +x}:
      (Tar.Go{q, Tar.SX{mc, xo, x, k}}, ({==}, (hr, j)))
    case Tar.FxSkip{+x}:
      (Tar.die("tar: internal: a request expected"), ({==}, {==}))
    case Tar.FxData{+x, +fd, +m}:
      (Tar.die("tar: internal: a request expected"), ({==}, {==}))

# a write answered
def XWZ(+z: List<&2, U32>, +dm: R2.DM<z>, ok: Bool, +err: U32, w: Tar.Want, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, j: WS<z, a, src>) -> GZ(z, Tar.x_wrote(ok, err, w, a, src, f, o, x, v)):
  match ok:
    case True{}:
      PLW(z, dm, f, o, w, a, src, x, v, j)
    case False{}:
      XSTZ(z, w, x, "tar: write error (errno " ++ Ustar.dec(err, "") ++ ")", f, o, {==})

%(FDZB)s
# a print answered
def SOIZ(+z: List<&2, U32>, +dm: R2.DM<z>, st: Tar.St, src: Tar.Src, +f: Nat, +o: U64.U64, j: iz(z, st, src)) -> GZ(z, Tar.so_in(st, src, f, o)):
  match st:""" % dict(LNl=LN('line'), SD=SD, FDZB=FDZB))
for c, fs in ST:
    w('    case %s:' % pat(c, fs))
    if c == 'SWalk':
        w('      PLW(z, dm, f, o, Tar.WSkip{z_size, (z_off + 512 : U32), Ustar.padding(z_size)}, z_a, src, z_extract, z_verbose, j)')
    else:
        w('      Empty.absurd(GZ(z, Tar.so_in(%s, src, f, o)), j)' % val(c, fs))

# XANSP: gzr5's XANS with the move as a value
g5 = open(os.path.join(here, 'gzr5.bend')).read().split('\n')
i0 = next(i for i, l in enumerate(g5) if l.startswith('def XANS('))
body = []
for l in g5[i0 + 1:]:
    if l.startswith('def ') or l.startswith('#'):
        break
    body.append(l)
while body and not body[-1].strip():
    body.pop()
w("""
# the answer's fs move, as a value, one the model goes on with
def FXR(r0: Tar.Fx) -> Type:
  Sigma<&1, &1, Tar.Fx, r => Pair({r0 == r : Tar.Fx}, {R5.fnk(r) == True{} : Bool})>

# a list of words, copied
def LC(-xs: List<U32>) -> Type:
  Sigma<&1, &1, List<U32>, a => Sigma<&1, &1, List<U32>, b => Pair({xs == a : List<U32>}, {a == b : List<U32>})>>

def LCC(+h: U32, -t: List<U32>, c: LC(t)) -> LC(h <> t):
  match c:
    case (a, p):
      match p:
        case (b, q):
          match q:
            case (ea, eb):
              (h <> a, (h <> b, (Equal.cong(List<U32>, List<U32>, l => h <> l, t, a, ea), Equal.cong(List<U32>, List<U32>, l => h <> l, a, b, eb))))

def LCP(xs: List<U32>) -> LC(xs):
  match xs:
    case Nil{}:
      ([], ([], ({==}, {==})))
    case Con{+h, t}:
      LCC(h, t, LCP(t))

def TRS(-a: List<U32>, -b: List<U32>, e: {b == a : List<U32>}, -P: List<U32> -> Type, p: P(b)) -> P(a):
  %e : P(_)
  p

def LBA(-ws: List<U32>, -a: List<U32>, -b: List<U32>, ea: {ws == a : List<U32>}, eb: {ws == b : List<U32>}) -> {b == a : List<U32>}:
  Equal.trans(List<U32>, b, ws, a, Equal.sym(List<U32>, ws, b, eb), ea)

# a stat answer: its words are read twice
def XDS(+mc: Tar.Mc, +made: Bool, +x: Tar.Xs, +k: U32, +v: U32, -ws: List<U32>, c: LC(ws)) -> FXR(Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AStat{k, v, ws})):
  match c:
    case (a, p):
      match p:
        case (b, q):
          match q:
            case (ea, eb):
              +st = Tar.stt_of(b)
              %Equal.sym(List<U32>, ws, a, ea) : FXR(Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AStat{k, v, _}))
              (Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AStat{k, v, a}), ({==}, TRS(a, b, Equal.sym(List<U32>, a, b, eb), l => {R5.fnk(Tar.x_ans(mc, Tar.XoDirSt{made}, x, Tar.AStat{k, v, l})) == True{} : Bool}, R5.XDIRST(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x))))

def XFS(+mc: Tar.Mc, +x: Tar.Xs, +k: U32, +v: U32, -ws: List<U32>, c: LC(ws)) -> FXR(Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AStat{k, v, ws})):
  match c:
    case (a, p):
      match p:
        case (b, q):
          match q:
            case (ea, eb):
              %Equal.sym(List<U32>, ws, a, ea) : FXR(Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AStat{k, v, _}))
              (Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AStat{k, v, a}), ({==}, TRS(a, b, Equal.sym(List<U32>, a, b, eb), l => {R5.fnk(Tar.x_ans(mc, Tar.XoFinSt{}, x, Tar.AStat{k, v, l})) == True{} : Bool}, R5.XFINST(Tar.is_ok(k) && Tar.mc_same(Tar.stt_of(b), mc), mc, x))))

def XANSP(+mc: Tar.Mc, xo: Tar.Xo, ans: Tar.Ans, +x: Tar.Xs) -> FXR(Tar.x_ans(mc, xo, x, ans)):""")
xov = None; ansv = None
def plusall(l):
    m = re.match(r'(\s*case )Tar\.(\w+)\{(.*)\}:', l)
    fs = [f.strip().lstrip('+') for f in m.group(3).split(',') if f.strip()]
    return m.group(1) + 'Tar.%s{%s}:' % (m.group(2), ', '.join('+' + f for f in fs)), 'Tar.%s{%s}' % (m.group(2), ', '.join(fs))
for l in body:
    st = l.strip()
    ind = l[:len(l) - len(l.lstrip())]
    if st.startswith('case Tar.Xo'):
        l2, xov = plusall(l); ansv = None; w(l2); continue
    if st.startswith('case Tar.A'):
        m = re.match(r'\s*case Tar\.(\w+)\{(.*)\}:', l)
        fs = [f.strip().lstrip('+') for f in m.group(2).split(',') if f.strip()]
        ansv = 'Tar.%s{%s}' % (m.group(1), ', '.join(fs))
        ATY = {'AGo': [], 'AArgs': ['T'], 'AEnv': ['T'], 'ANum': ['D'], 'ASize': ['D'], 'AData': ['T'], 'AArr': ['T'], 'AKv': ['D', 'D'], 'AStat': ['D', 'D', 'T'], 'ANames': ['D', 'T'], 'AStr': ['D', 'D'], 'ARead': ['T', 'D', 'D'], 'AWr': ['T', 'D'], 'AWho': ['D', 'D', 'D'], 'AWords': ['T']}[m.group(1)]
        w(l[:l.index('case ')] + 'case Tar.%s{%s}:' % (m.group(1), ', '.join(('+' if t == 'D' else '') + f for f, t in zip(fs, ATY)))); continue
    if st == '+st = Tar.stt_of(ws)':
        continue
    if 'stt_of(ws)' in st or 'XDIRST' in st:
        hk = 'XDS' if 'XDIRST' in st else 'XFS'
        w(ind + ('%s(mc, made, x, k, v, ws, LCP(ws))' if hk == 'XDS' else '%s(mc, x, k, v, ws, LCP(ws))') % hk); continue
    if st.startswith('match ') or st.startswith('case ') or not st or re.match(r'\+?\w+ = ', st):
        w(l); continue
    w(ind + '(Tar.x_ans(mc, %s, x, %s), ({==}, %s))' % (xov, ansv or 'ans', re.sub(r'(?<![.\w])(X[A-Z0-9]+)\(', r'R5.\1(', st)))

sys.stdout.write(modefix('\n'.join(o) + '\n'))
