#!/usr/bin/env python3
# Generates proof/gzr8.bend (tar_gz_bad, layer 8: the step, the run, the start, the law).
# Usage: python3 proof/gen_gzr8.py > proof/gzr8.bend
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import importlib.util
spec = importlib.util.spec_from_file_location('g7', os.path.join(here, 'gen_gzr7.py'))
src7 = open(os.path.join(here, 'gen_gzr7.py')).read()
pre = src7[:src7.index("SD = '\"/dev/stdin\"'")]
g = {'__file__': os.path.join(here, 'gen_gzr7.py')}
exec(compile(pre.replace("sys.stdout.write", "pass;#"), 'g7', 'exec'), g)
ctors, pat, val, DATA = g['ctors'], g['pat'], g['val'], g['DATA']
ST, ANS = ctors('St'), ctors('Ans')
STD = dict(ST)
SD = '"/dev/stdin"'
# python3 gen_gzr8.py f: the archive FILE's twin (gzr8f.bend), and the law
# for any file (the standard input's case is gzr8's)
FM = len(sys.argv) > 1 and sys.argv[1] == 'f'
MS = 'f' if FM else ''
DIE = '(Tar.die("tar: internal: an answer the machine did not ask for"), ({==}, {==}))'
FILLA = lambda l, off, k, a, start: 'Tar.AData{(Tar.wb_go(Sc.fill(%s, %s, %s), %s, %s), Tar.llen(Sc.fill(%s, %s, %s), 0))}' % (l, off, k, a, start, l, off, k)
A0 = 'Tar.wb_go(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0)'
G0 = 'Tar.llen(Sc.fill(z, U64.zero(), k0), 0)'
TK = 'List.take(&2, U32, z, K)'
PK = 'Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(k0)), []))'

STDIN_ONLY = 'def ING(+z: List<&2, U32>, +dm: R2.DM<z>, +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +hk: {U32.is_le(k0, (1048576 - 16 : U32)) == True{} : Bool}, +hb: {U32.is_lt(1056, k0) == True{} : Bool}, +t: Arr.D.BT, eT: {Arr.AR.toArr(t) == %(A0)s : Array<U32>}, c: Bool, hc: {c == True{} : Bool}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +x: Tar.Xs, +v: Bool) -> R6.GZ(z, Tar.in_go(c, U32.is_lt(%(G0)s, Tar.wcap()), Arr.AR.toArr(t), %(G0)s, o, x, v)):\n  %%Equal.sym(Bool, c, True{}, hc) : R6.GZ(z, Tar.in_go(_, U32.is_lt(%(G0)s, Tar.wcap()), Arr.AR.toArr(t), %(G0)s, o, x, v))\n  %%ek : R6.GZ(z, Tar.in_go(True{}, U32.is_lt(%(G0)s, _), Arr.AR.toArr(t), %(G0)s, o, x, v))\n  %%Equal.sym(Tar.Go, Tar.in_go(True{}, U32.is_lt(%(G0)s, k0), Arr.AR.toArr(t), %(G0)s, o, x, v), Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), o), 1048576), Tar.in_fd()}, x, v), AK.IGK(U32.is_lt(%(G0)s, k0), Arr.AR.toArr(t), %(G0)s, o, x, v)) : R6.GZ(z, _)\n  +ea = Equal.trans(Array<U32>, Arr.AR.toArr(t), %(A0)s, Dr.put_bytes(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0), eT, R1.WBP(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0))\n  +eo = Equal.trans(Rr.Gq, R1.sq(z, Arr.AR.toArr(t), k0), Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), Tar.u64_max()), 1048576), Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), o), 1048576), R1.SQD(z, Arr.AR.toArr(t), k0), Equal.cong(U64.U64, Rr.Gq, u => Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), u), 1048576), Tar.u64_max(), o, Equal.sym(U64.U64, o, Tar.u64_max(), ho)))\n  R6.PLR(z, dm, Tar.xinner(o), o, Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), o), 1048576), Tar.in_fd(), x, v, (R2.BOk{R6.RQT(z, R1.sq(z, Arr.AR.toArr(t), k0), Tar.gz_start(Arr.AR.toArr(t), %(G0)s, Bool.pick(U64.U64, U32.is_lt(%(G0)s, k0), U64.from_u32(%(G0)s), o), 1048576), eo, R1.ST1(z, Arr.AR.toArr(t), k0, ea, hk, hb))}, {==}))\n\ndef INF(+z: List<&2, U32>, +dm: R2.DM<z>, +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +hk: {U32.is_le(k0, (1048576 - 16 : U32)) == True{} : Bool}, +hb: {U32.is_lt(1056, k0) == True{} : Bool}, +gz: Bool, +x: Tar.Xs, +v: Bool, c: MG(z, k0, gz)) -> R6.GZ(z, Tar.in_peek(Gz.is_gzip(%(A0)s), %(G0)s, gz, x, v)):\n  match c:\n    case (+t, p):\n      match p:\n        case (+m, p2):\n          match p2:\n            case (eT, p3):\n              match p3:\n                case (em, hm):\n                  %%Equal.sym(Array<U32> & Bool, Gz.is_gzip(%(A0)s), (Arr.AR.toArr(t), m), em) : R6.GZ(z, Tar.in_peek(_, %(G0)s, gz, x, v))\n                  ING(z, dm, k0, ek, hk, hb, t, eT, gz || m, hm, Tar.u64_max(), {==}, x, v)\n\n# the first fill\'s answer, k0 = wcap()\ndef XIN(+z: List<&2, U32>, +dm: R2.DM<z>, +gz: Bool, +x: Tar.Xs, +v: Bool, -ans: Tar.Ans, j: R7.SJ(z, Tar.SXIn{gz, x, v}, ans)) -> R6.GZ(z, Tar.step(Tar.SXIn{gz, x, v}, ans)):\n  match j:\n    case (+k0, p):\n      match p:\n        case (ek0, p2):\n          match p2:\n            case (eaa, hg):\n              +ek = ek0\n              +hk = Equal.trans(Bool, U32.is_le(k0, (1048576 - 16 : U32)), U32.is_le(Tar.wcap(), (1048576 - 16 : U32)), True{}, Equal.cong(U32, Bool, u => U32.is_le(u, (1048576 - 16 : U32)), k0, Tar.wcap(), ek), R1.WK())\n              +hb = Equal.trans(Bool, U32.is_lt(1056, k0), U32.is_lt(1056, Tar.wcap()), True{}, Equal.cong(U32, Bool, u => U32.is_lt(1056, u), k0, Tar.wcap(), ek), R1.WB())\n              +hK = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k0), 1n+U32.to_nat(Tar.wcap())), Nat.is_lt(U32.to_nat(Tar.wcap()), 1n+U32.to_nat(Tar.wcap())), True{}, Equal.cong(U32, Bool, u => Nat.is_lt(U32.to_nat(u), 1n+U32.to_nat(Tar.wcap())), k0, Tar.wcap(), ek), Nt.lt.self(U32.to_nat(Tar.wcap())))\n              +h2 = Equal.trans(Bool, Nat.is_lt(1n, U32.to_nat(k0)), Nat.is_lt(1n, U32.to_nat(Tar.wcap())), True{}, Equal.cong(U32, Bool, u => Nat.is_lt(1n, U32.to_nat(u)), k0, Tar.wcap(), ek), Mg.UNTm(1, Tar.wcap(), {==}))\n              %%Equal.sym(Tar.Ans, ans, %(FA)s, eaa) : R6.GZ(z, Tar.step(Tar.SXIn{gz, x, v}, _))\n              %%Equal.sym(Tar.Go, Tar.step(Tar.SXIn{gz, x, v}, Tar.AData{(%(A0)s, %(G0)s)}), Tar.in_peek(Gz.is_gzip(%(A0)s), %(G0)s, gz, x, v), AK.SIK(gz, x, v, %(A0)s, %(G0)s)) : R6.GZ(z, _)\n              INF(z, dm, k0, ek, hk, hb, gz, x, v, GM(z, k0, hK, h2, gz, hg))\n\n# The start\'s other states\n# ------------------------\n\ndef XCK(+z: List<&2, U32>, ok: Bool, +fd: U32, +gz: Bool, +v: Bool, +file: String, j: Pair({String.eq(file, "-") == True{} : Bool}, R6.gin(z, gz))) -> R6.GZ(z, Tar.x_chk(ok, fd, gz, v, file)):\n  match ok:\n    case True{}:\n      (Tar.Go{Tar.QClose{fd}, Tar.SXChk2{gz, v, file}}, ({==}, ({==}, j)))\n    case False{}:\n      (Tar.die("tar: x needs a file system (this backend has none)"), ({==}, {==}))\n\ndef XWH(+z: List<&2, U32>, +gz: Bool, +x: Tar.Xs, +v: Bool, +file: String, j: Pair({String.eq(file, "-") == True{} : Bool}, R6.gin(z, gz))) -> R6.GZ(z, Tar.x_in(gz, x, v, file)):\n  match j:\n    case (ef, hg):\n      %%Equal.sym(Bool, String.eq(file, "-"), True{}, ef) : R6.GZ(z, Tar.x_dash(_, gz, x, v, file))\n      (Tar.Go{Tar.QFillIn{%(SD)s, U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{gz, x, v}}, (AK.XDK(gz, x, v, file), ({==}, hg)))\n\n# an fs answer: x_ans\'s move spent\ndef XSS(+z: List<&2, U32>, +dm: R2.DM<z>, -r0: Tar.Fx, c: R6.FXR(r0), k: Tar.Cx, j: R6.cz(z, k)) -> R6.GZ(z, Tar.x_spend(r0, k)):\n  match c:\n    case (r, p):\n      match p:\n        case (er, hr):\n          %%Equal.sym(Tar.Fx, r0, r, er) : R6.GZ(z, Tar.x_spend(_, k))\n          R6.XSPZ(z, dm, r, k, hr, j)\n\ndef SFI(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, -ans: Tar.Ans, j: Sigma<&1, &1, Arr.D.BT, t => Pair({ans == %(FF)s : Tar.Ans}, Pair(R1.RQ<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, {path == %(SD)s : String}))>) -> R6.GZ(z, Tar.step(Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, ans)):\n  match j:\n    case (+t, p):\n      match p:\n        case (eaa, p2):\n          match p2:\n            case (rq, hp):\n              %%Equal.sym(Tar.Ans, ans, %(FF)s, eaa) : R6.GZ(z, Tar.step(Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}, _))\n              R6.FDZ(z, dm, w, s, off, start, k, path, f, o, x, v, t, rq, hp)\n\n'

if FM:
    FIMP = """import ./gzr8.bend as R8S
import ./gzr10.bend as G10
import ./gzr1f.bend as F1
import ./xf20.bend as XF20
import ./xf21.bend as XF21
import ./xf2.bend as XF2
import ./xf5.bend as XF5
import ../world.bend as Wo
"""
    STDL = '# an fs answer: x_ans\'s move spent\n' + 'def XSS' + STDIN_ONLY.split('def XSS')[1].split('\ndef SFI')[0].replace('%%', '%') + '\n'
else:
    FIMP = ''
    STDL = STDIN_ONLY % dict(A0=A0, G0=G0, SD=SD, FA=FILLA('z', 'U64.zero()', 'k0', 'Array.new(U32, 18n, 0)', '0'), FF=FILLA('z', 'off', 'k', 'Arr.AR.toArr(t)', 'start'))
o = []
w = o.append
w('''# tar_gz_bad, layer 8: the step, the run, the start and the law. STEP: a
# running state with its answer (gzr7's SJ) steps to a request with GI
# (gzr6's lemmas per state; the start's: XCK, XWH, and XIN, the first
# fill, whose magic test gin passes: MTWk, mgw's MTW with the window's
# length a variable K). RUN: Q at any depth (gzr7's TURN after STEP).
# START: the first request. LAW: tm3's TOTAL stops the run; a stopped run
# with Q is dead (FIN).
# Generated by proof/gen_gzr8.py.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ./gzr1.bend as R1
import ./gzr2.bend as R2
import ./gzr6%(MS)s.bend as R6
import ./gzr7%(MS)s.bend as R7
%(FIMP)simport ./mgw.bend as Mg
import ./ak.bend as AK
import ./sk1.bend as S1
import ./aw.bend as Aw
import ./tm3.bend as Tm
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64

# The first window's magic, its length K a variable
# --------------------------------------------------

def HLk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(%(TK)s, [])), Lk.Bd(18n)) == True{} : Bool}:
  +L = Pk.lenn(%(TK)s)
  +h1 = Nt.le.trans(L, K, U32.to_nat(Tar.wcap()), Mg.TKL(z, K), hK)
  +h2 = Nt.lelt(L, U32.to_nat(Tar.wcap()), Lk.Bd(18n), h1, Mg.BD18())
  %%Equal.sym(Nat, Pk.lenn(Lk.rev_onto(%(TK)s, [])), L, Lk.ro.len0(%(TK)s)) : {Nat.is_lt(_, Lk.Bd(18n)) == True{} : Bool}
  h2
''' % dict(TK=TK, MS=MS, FIMP=FIMP))
for i in (0, 1):
    XY = 'Con{x, Con{y, s}}'
    T = 'List.take(&2, U32, %s, K)' % XY
    P = 'Pk.packr(18n, Lk.rev_onto(%s, []))' % T
    w('''def W%(i)dk(+x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}) -> {S1.BV(%(P)s, %(i)d) == U32.and(%(v)s, 255) : U32}:
  +b = Mg.BYT(18n, {==}, %(T)s, HLk(%(XY)s, K, hK), %(i)d, %(i)dn, {==}, Mg.bd%(i)d(Arr.AR.P2(18n), Arr.AR.p2.pos(18n)))
  Equal.trans(U32, S1.BV(%(P)s, %(i)d), Lk.at(%(T)s, %(i)dn), U32.and(%(v)s, 255), b, Mg.A%(i)d(x, y, s, K, h2))
''' % dict(i=i, P=P, T=T, XY=XY, v='xy'[i]))
def MTT(zz):
    P = 'Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, %s, K), []))' % zz
    return '{Gz.is_gzip(Arr.AR.toArr(%s)) == (Arr.AR.toArr(%s), True{}) : Array<U32> & Bool}' % (P, P)
w('''def MTk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}, +h: {G.ids_ok(z) == True{} : Bool}) -> %(Tz)s:
  match z:
    case Nil{}:
      Arr.C1.Bool.clash.ft(%(Tn)s, h)
    case Con{+x, +r}:
      match r:
        case Nil{}:
          Arr.C1.Bool.clash.ft(%(Tx)s, h)
        case Con{+y, +s}:
          +hx = Nt.ueq(x, 31, Arr.BP.and.l(U32.is_eq(x, 31), U32.is_eq(y, 139), h))
          +hy = Nt.ueq(y, 139, Arr.BP.and.r(U32.is_eq(x, 31), U32.is_eq(y, 139), h))
          +h0 = Equal.trans(U32, S1.BV(%(P)s, 0), U32.and(x, 255), 31, W0k(x, y, s, K, hK, h2), Equal.cong(U32, U32, u => U32.and(u, 255), x, 31, hx))
          +h1 = Equal.trans(U32, S1.BV(%(P)s, 1), U32.and(y, 255), 139, W1k(x, y, s, K, hK, h2), Equal.cong(U32, U32, u => U32.and(u, 255), y, 139, hy))
          Mg.MAGW(%(P)s, 31, 139, h0, h1)

def WINk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, []))) : Array<U32>}:
  +e0 = Equal.cong(List<&2, U32>, Array<U32>, xs => Tar.wb_go(List.take(&2, U32, xs, K), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, z, U64.to_nat(U64.zero())), z, Mg.DZ0(z))
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Tar.wb_go(%(TK)s, Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, []))), e0, Aw.wb.new(18n, {==}, {==}, %(TK)s, HLk(z, K, hK)))

def MTWk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}, +h: {G.ids_ok(z) == True{} : Bool}) -> {Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0)) == (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, []))), True{}) : Array<U32> & Bool}:
  Equal.trans(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0)), Gz.is_gzip(Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, [])))), (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, []))), True{}), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gz.is_gzip(a), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(%(TK)s, []))), WINk(z, K, hK)), MTk(z, K, hK, h2, h))

# The first fill
# --------------

# the window's magic test: its array, and gz or the magic
def MG(+z: List<&2, U32>, +k0: U32, gz: Bool) -> Type:
  Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, Bool, m => Pair({Arr.AR.toArr(t) == %(A0)s : Array<U32>}, Pair({Gz.is_gzip(%(A0)s) == (Arr.AR.toArr(t), m) : Array<U32> & Bool}, {(gz || m) == True{} : Bool}))>>

def GMI(+z: List<&2, U32>, +k0: U32, c: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == %(A0)s : Array<U32>}>) -> MG(z, k0, True{}):
  match c:
    case (+t, eT0):
      +eT = eT0
      (t, (U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615), (eT, (Equal.trans(Array<U32> & Bool, Gz.is_gzip(%(A0)s), Gz.is_gzip(Arr.AR.toArr(t)), (Arr.AR.toArr(t), U32.is_eq(U32.and(U32.or(Arr.D.bt.get(t, 0), U32.shln(U32.shln(Arr.D.bt.get(t, 1), 24n), 8n)), 65535), 35615)), Equal.cong(Array<U32>, Array<U32> & Bool, a => Gz.is_gzip(a), %(A0)s, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), %(A0)s, eT)), R1.ISM(t)), {==}))))

def GM(+z: List<&2, U32>, +k0: U32, +hK: {Nat.is_lt(U32.to_nat(k0), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, U32.to_nat(k0)) == True{} : Bool}, gz: Bool, hg: R6.gin(z, gz)) -> MG(z, k0, gz):
  match gz:
    case True{}:
      GMI(z, k0, WB.MIR(%(A0)s))
    case False{}:
      (%(PK)s, (True{}, (Equal.sym(Array<U32>, %(A0)s, Arr.AR.toArr(%(PK)s), Equal.trans(Array<U32>, Tar.wb_go(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(k0)), []))), Equal.cong(List<&2, U32>, Array<U32>, l => Tar.wb_go(l, Array.new(U32, 18n, 0), 0), Sc.fill(z, U64.zero(), k0), List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), {==}), WINk(z, U32.to_nat(k0), hK))), (Equal.trans(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0)), Gz.is_gzip(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0)), (Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, U32.to_nat(k0)), []))), True{}), Equal.cong(List<&2, U32>, Array<U32> & Bool, l => Gz.is_gzip(Tar.wb_go(l, Array.new(U32, 18n, 0), 0)), Sc.fill(z, U64.zero(), k0), List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), {==}), MTWk(z, U32.to_nat(k0), hK, h2, hg)), {==}))))

%(STDL)s# The step
# --------

def STEP(+z: List<&2, U32>, +dm: R2.DM<z>, st: Tar.St, ans: Tar.Ans, j: R7.SJ(z, st, ans)) -> R6.GZ(z, Tar.step(st, ans)):
  match st:''' % dict(Tz=MTT('z'), Tn=MTT('Nil{}'), Tx=MTT('Con{x, Nil{}}'), P='Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, K), []))', TK=TK, A0=A0, G0=G0, PK=PK, SD=SD, MS=MS, FIMP=FIMP, STDL=STDL, FA=FILLA('z', 'U64.zero()', 'k0', 'Array.new(U32, 18n, 0)', '0'), FF=FILLA('z', 'off', 'k', 'Arr.AR.toArr(t)', 'start')))
w = o.append
def ansm(ind, cases, stv):
    # cases: ctor -> body
    w(ind + 'match ans:')
    for c, fs in ANS:
        w(ind + '  case %s:' % pat(c, fs, 'a_'))
        if c in cases:
            w(ind + '    ' + cases[c])
        else:
            w(ind + '    ' + DIE)
for c, fs in ST:
    w('    case %s:' % pat(c, fs))
    v = val(c, fs)
    I = '      '
    if c == 'SX':
        w(I + 'XSS(z, dm, Tar.x_ans(z_mc, z_xo, z_x, ans), R6.XANSP(z_mc, z_xo, ans, z_x), z_k, j)')
    elif c == 'SXEntW':
        ansm(I, {'AGo': 'match j:\n%s      case (+hr, jk):\n%s        R6.XQZ(z, z_r, z_k, hr, jk)' % (I, I)}, v)
    elif c == 'SOIn':
        ansm(I, {'AGo': 'R6.SOIZ(z, dm, z_st, z_src, z_f, z_o, j)'}, v)
    elif c == 'SLv':
        w(I + 'match z_k:')
        for c2, fs2 in ST:
            w(I + '  case %s:' % pat(c2, fs2, 'y_'))
            if c2 == 'SOIn':
                ansm(I + '    ', {'AWords': '(Tar.Go{Tar.QPrint{z_pre ++ Tar.lv_date(Tar.lv_list(a_ws), z_t) ++ z_post}, Tar.SOIn{y_st, y_src, y_f, y_o}}, ({==}, ({==}, j)))'}, None)
            else:
                w(I + '    Empty.absurd(R6.GZ(z, Tar.step(Tar.SLv{z_pre, z_t, z_post, %s}, ans)), j)' % val(c2, fs2, 'y_'))
    elif c == 'SOArr':
        w(I + 'match ans:')
        for c2, fs2 in ANS:
            w(I + '  case %s:' % pat(c2, fs2, 'a_'))
            if c2 == 'AWr':
                w(I + '    R6.XWZ(z, dm, U32.is_eq(a_err, 0), a_err, z_w, a_a, z_src, z_f, z_o, z_extract, z_verbose, j)')
            else:
                w(I + '    Empty.absurd(R6.GZ(z, Tar.step(%s, %s)), j)' % (v, val(c2, fs2, 'a_')))
    elif c == 'SXMeta':
        ansm(I, {'ANum': '(Tar.Go{Tar.QClose{z_fd}, Tar.SXClose{z_w, z_a, z_src, z_f, z_o, z_x, z_v}}, ({==}, ({==}, j)))'}, v)
    elif c == 'SXClose':
        ansm(I, {'ANum': 'R6.PLW(z, dm, z_f, z_o, z_w, z_a, z_src, z_x, z_v, j)'}, v)
    elif c == 'SXStop':
        ansm(I, {'ANum': 'R6.XFZ(z, z_x, z_line, z_f, z_o, j)'}, v)
    elif FM and c in ('SXChk', 'SXChk2', 'SXWho', 'SXIn', 'SOFeedIn'):
        w(I + 'Empty.absurd(R6.GZ(z, Tar.step(%s, ans)), j)' % v)
    elif FM and c == 'SOFeed':
        w(I + 'SFP(z, dm, z_w, z_s, z_start, z_k, z_fd, z_f, z_o, z_extract, z_verbose, ans, j)')
    elif FM and c == 'SOYield':
        ansm(I, {'ANum': 'match j:\n%s      case (rq, hp):\n%s        F1.FKY(R6.GZ(z, Tar.step(%s, Tar.ANum{a_n})), z, Rr.GYield{z_s}, rq, z_s, {==})' % (I, I, v)}, v)
    elif c == 'SXChk':
        ansm(I, {'AKv': 'XCK(z, U32.is_eq(a_k, 0), a_v, z_gz, z_v, z_file, j)'}, v)
    elif c == 'SXChk2':
        ansm(I, {'ANum': '(Tar.Go{Tar.QWho{}, Tar.SXWho{z_gz, z_v, z_file}}, ({==}, ({==}, j)))'}, v)
    elif c == 'SXWho':
        ansm(I, {'AWho': 'XWH(z, z_gz, Tar.xs_new(U32.is_eq(a_euid, 0)), z_v, z_file, j)'}, v)
    elif c == 'SXIn':
        w(I + 'XIN(z, dm, z_gz, z_extract, z_verbose, ans, j)')
    elif c == 'SOFeedIn':
        w(I + 'SFI(z, dm, z_w, z_s, z_off, z_start, z_k, z_path, z_f, z_o, z_extract, z_verbose, ans, j)')
    elif c == 'SOYield':
        ansm(I, {'ANum': 'match j:\n%s      case (rq, hp):\n%s        R6.PLR(z, dm, z_f, z_o, z_w, Tar.gz_go(z_s), z_fd, z_extract, z_verbose, (R2.BOk{R1.YS1(z, Rr.GYield{z_s}, rq, z_s, {==})}, hp))' % (I, I)}, v)
    elif c == 'SOWin':
        ansm(I, {'ANum': 'R6.PLW(z, dm, Tar.xinner(z_o), z_o, z_w, z_a, z_src, z_extract, z_verbose, j)'}, v)
    elif c == 'SORd':
        ansm(I, {'ANum': 'R6.PLR(z, dm, Tar.xinner(z_o), z_o, z_w, z_q, z_fd, z_extract, z_verbose, j)'}, v)
    else:
        w(I + 'Empty.absurd(R6.GZ(z, Tar.step(%s, ans)), j)' % v)

# the archive FILE: its reads, and the states before its first window
if FM:
    A0F = 'Array.new(U32, 18n, 0)'
    MWP = 'Tar.Mw{os, ps, inp, out, th, tr, ms, log}'
    MWM = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'
    INTERNAL = '"tar: internal: an answer the machine did not ask for"'
    def fmt(t, **kw):
        t = t.replace('%%', '%')
        for k, v in kw.items():
            t = t.replace('%(' + k + ')s', v)
        return t
    def ansd(ind, cases, die):
        r = [ind + 'match ans:']
        for c, fs in ANS:
            r.append(ind + '  case %s:' % pat(c, fs, 'a_'))
            r.append(ind + '    ' + (cases[c] if c in cases else die))
        return '\n'.join(r)
    def ansdh(last, cases, die):
        # ans first, then h (h comes after ans): h destructured per case
        H = ['      match h:', '        case (+W, p):', '          match p:', '            case (pw, p2):', '              match p2:', '                case %s:' % last]
        r = ['  match ans:']
        for c, fs in ANS:
            r.append('    case %s:' % pat(c, fs, 'a_'))
            b = cases[c] if c in cases else die
            MWL = 'match mw:\n                    case Tar.Mw{os, ps, +inp, +out, +th, +tr, +ms, +log}:\n'
            if b.startswith(MWL):
                # mw before h (h comes after mw)
                r.extend(['      match mw:', '        case Tar.Mw{os, ps, +inp, +out, +th, +tr, +ms, +log}:'])
                r.extend(['    ' + l for l in H])
                r.append(b[len(MWL):])
            else:
                r.extend(H)
                r.append('                  ' + b)
        return '\n'.join(r)
    def ansdw(H, cases, die):
        # ans first, then the given destructuring per case
        r = ['  match ans:']
        for c, fs in ANS:
            r.append('    case %s:' % pat(c, fs, 'a_'))
            r.extend(['      ' + l for l in H])
            r.append('      ' + ' ' * (len(H[-1]) - len(H[-1].lstrip()) + 2) + (cases[c] if c in cases else die))
        return '\n'.join(r)
    T = []
    T.append(fmt('''
# The archive FILE
# ----------------

# a pread of the archive answered: all k bytes (z's at off), or tar dies
def SFB(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, s: Rr.Gs, +start: U32, +k: U32, +fd: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +t: Arr.D.BT, +off: U64.U64, fk: F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, +efd: {fd == Tar.afd() : U32}, +bs: List<&2, U32>, b: Bool, +hb: {Tar.rd_ok(0, Tar.llen(bs, 0), k) == b : Bool}, full: G10.FULLB(z, off, k, bs, b))
    -> R6.GZ(z, Tar.step(Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, Tar.ARead{Tar.wb_go(bs, Arr.AR.toArr(t), start), 0, Tar.llen(bs, 0)})):
  match b:
    case True{}:
      %Equal.sym(Bool, Tar.rd_ok(0, Tar.llen(bs, 0), k), True{}, hb) : R6.GZ(z, Tar.rd_full(_, Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(bs, Arr.AR.toArr(t), start), start, k, s), fd}, x, v)))
      %Equal.sym(List<&2, U32>, bs, Sc.fill(z, off, k), full) : R6.GZ(z, Tar.rd_full(True{}, Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(_, Arr.AR.toArr(t), start), start, k, s), fd}, x, v)))
      %Equal.sym(U32, fd, Tar.afd(), efd) : R6.GZ(z, Tar.rd_full(True{}, Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, s), _}, x, v)))
      R6.FDZ(z, dm, w, s, off, start, k, f, o, x, v, t, fk)
    case False{}:
      %Equal.sym(Bool, Tar.rd_ok(0, Tar.llen(bs, 0), k), False{}, hb) : R6.GZ(z, Tar.rd_full(_, Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(bs, Arr.AR.toArr(t), start), start, k, s), fd}, x, v)))
      (Tar.die("tar: error reading the archive"), ({==}, {==}))

def SFP(+z: List<&2, U32>, +dm: R2.DM<z>, w: Tar.Want, s: Rr.Gs, +start: U32, +k: U32, +fd: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, -ans: Tar.Ans, j: Sigma<&1, &1, Arr.D.BT, t => Sigma<&1, &1, U64.U64, off => Pair(F1.FK<z, Rr.GFill{Arr.AR.toArr(t), off, start, k, s}>, Pair({fd == Tar.afd() : U32}, G10.RDA(z, ans, off, k, Arr.AR.toArr(t), start)))>>) -> R6.GZ(z, Tar.step(Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, ans)):
  match j:
    case (+t, p):
      match p:
        case (+off, p2):
          match p2:
            case (fk, p3):
              match p3:
                case (+efd, rda):
                  match rda:
                    case (+bs, p4):
                      match p4:
                        case (eaa, full):
                          %Equal.sym(Tar.Ans, ans, Tar.ARead{Tar.wb_go(bs, Arr.AR.toArr(t), start), 0, Tar.llen(bs, 0)}, eaa) : R6.GZ(z, Tar.step(Tar.SOFeed{w, s, start, k, fd, f, o, x, v}, _))
                          SFB(z, dm, w, s, start, k, fd, f, o, x, v, t, off, fk, efd, bs, U32.is_eq(Tar.llen(bs, 0), k), {==}, full)

# the model's invariant from its parts
def MZM(+z: List<&2, U32>, mw: Tar.Mw, +eo: {G10.mwos(mw) == Tar.OqM{} : Tar.Oq}, +ei: {G10.mwin(mw) == z : List<&2, U32>}) -> R7.mz(z, mw):
  match mw:
    case %(MWP)s:
      (eo, ei)

# a death: the run stops
def DIE0(+z: List<&2, U32>, +line: String, mw: Tar.Mw, +eo: {G10.mwos(mw) == Tar.OqM{} : Tar.Oq}) -> R7.MQ(z, Tar.m_turn(Tar.die(line), mw)):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
      %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : R7.MQ(z, Tar.m_turn(Tar.die(line), Tar.Mw{_, ps, inp, out, th, tr, ms, log}))
      (Tar.m_turn(Tar.die(line), %(MWM)s), ({==}, {==}))

def DIEM(+z: List<&2, U32>, +line: String, mw: Tar.Mw, hm: R7.mz(z, mw)) -> R7.MQ(z, Tar.m_turn(Tar.die(line), mw)):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
      match hm:
        case (+eo, hx):
          DIE0(z, line, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, eo)

# the probe answered (x_chk): closed, or tar dies
def CKT(+z: List<&2, U32>, +gz: Bool, +v: Bool, +file: String, +W: Fs.World, pw: G10.PW(z, gz, file, W), ok: Bool, +fd: U32, mw: Tar.Mw, +eo: {G10.mwos(mw) == Tar.OqM{} : Tar.Oq}, c: G10.CKB(W, ok, fd, mw)) -> R7.MQ(z, Tar.m_turn(Tar.x_chk(ok, fd, gz, v, file), mw)):
  match ok:
    case True{}:
      match mw:
        case Tar.Mw{os, ps, +inp, +out, +th, +tr, +ms, +log}:
          match c:
            case (+efd, +eps):
              %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : R7.MQ(z, Tar.m_turn(Tar.x_chk(True{}, fd, gz, v, file), Tar.Mw{_, ps, inp, out, th, tr, ms, log}))
              %%Equal.sym(M.Ps, ps, M.Ps{W, [M.FdOpen{Fs.cwd(W), False{}, 0n}]}, eps) : R7.MQ(z, Tar.m_turn(Tar.x_chk(True{}, fd, gz, v, file), Tar.Mw{Tar.OqM{}, _, inp, out, th, tr, ms, log}))
              %%Equal.sym(U32, fd, 0, efd) : R7.MQ(z, Tar.m_turn(Tar.x_chk(True{}, _, gz, v, file), Tar.Mw{Tar.OqM{}, M.Ps{W, [M.FdOpen{Fs.cwd(W), False{}, 0n}]}, inp, out, th, tr, ms, log}))
              (Tar.m_turn(Tar.x_chk(True{}, 0, gz, v, file), Tar.Mw{Tar.OqM{}, M.Ps{W, [M.FdOpen{Fs.cwd(W), False{}, 0n}]}, inp, out, th, tr, ms, log}), ({==}, (W, (pw, ({==}, {==})))))
    case False{}:
      DIE0(z, "tar: x needs a file system (this backend has none)", mw, eo)
''', MWP=MWP, MWM=MWM))
    # CK0: ans first (h's type depends on it), h in the helpers
    T.append(fmt('''# the probe's other answers: tar dies
def CK0x(+z: List<&2, U32>, +gz: Bool, +file: String, -ans: Tar.Ans, mw: Tar.Mw, h: G10.PC0(z, gz, file, ans, mw)) -> R7.MQ(z, Tar.m_turn(Tar.die(%(I)s), mw)):
  match h:
    case (+W, p):
      match p:
        case (pw, p2):
          match p2:
            case (+eo, c):
              DIE0(z, %(I)s, mw, eo)

def CK0k(+z: List<&2, U32>, +gz: Bool, +v: Bool, +file: String, +a_k: U32, +a_v: U32, mw: Tar.Mw, h: G10.PC0(z, gz, file, Tar.AKv{a_k, a_v}, mw)) -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXChk{gz, v, file}, Tar.AKv{a_k, a_v}), mw)):
  match h:
    case (+W, p):
      match p:
        case (pw, p2):
          match p2:
            case (+eo, c):
              CKT(z, gz, v, file, W, pw, U32.is_eq(a_k, 0), a_v, mw, eo, c)

''', I=INTERNAL))
    r = ['def CK0(+z: List<&2, U32>, +gz: Bool, +v: Bool, +file: String, ans: Tar.Ans, mw: Tar.Mw, h: G10.PC0(z, gz, file, ans, mw)) -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXChk{gz, v, file}, ans), mw)):', '  match ans:']
    for c, fs in ANS:
        p = pat(c, fs, 'a_')
        r.append('    case %s:' % p)
        if c == 'AKv':
            r.append('      CK0k(z, gz, v, file, a_k, a_v, mw, h)')
        else:
            r.append('      CK0x(z, gz, file, %s, mw, h)' % p.replace('+', ''))
    T.append('\n'.join(r) + '\n')
    # CK2 / WHO
    ANSD = dict(ANS)
    for name, st, ac, body in [
        ('CK2', 'Tar.SXChk2{gz, v, file}', 'ANum', '(Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, v, file}}, Tar.Mw{Tar.OqM{}, M.Ps{W, [M.FdNone{}]}, inp, out, th, tr, ms, log}), ({==}, (W, (pw, ({==}, {==})))))'),
        ('WHO', 'Tar.SXWho{gz, v, file}', 'AWho', 'WHO.o(z, W, file, gz, Tar.xs_new(U32.is_eq(a_euid, 0)), v, inp, out, th, tr, ms, log, pw)')]:
        ansv = val(ac, ANSD[ac], 'a_')
        T.append(fmt('''
def %(N)s(+z: List<&2, U32>, +gz: Bool, +v: Bool, +file: String, ans: Tar.Ans, mw: Tar.Mw, h: G10.PC1(z, gz, file, mw)) -> R7.MQ(z, Tar.m_turn(Tar.step(%(ST)s, ans), mw)):
''', N=name, ST=st) + ansdh('(+eo, +eps)', {ac: fmt('''match mw:
                    case Tar.Mw{os, ps, +inp, +out, +th, +tr, +ms, +log}:
                      %%Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : R7.MQ(z, Tar.m_turn(Tar.step(%(ST)s, %(ANS)s), Tar.Mw{_, ps, inp, out, th, tr, ms, log}))
                      %%Equal.sym(M.Ps, ps, M.Ps{W, [M.FdNone{}]}, eps) : R7.MQ(z, Tar.m_turn(Tar.step(%(ST)s, %(ANS)s), Tar.Mw{Tar.OqM{}, _, inp, out, th, tr, ms, log}))
                      %(B)s''', ST=st, B=body, ANS=ansv)}, 'DIE0(z, %s, mw, eo)' % INTERNAL))
    # fix ANS placeholders (the answer value per ctor)
    T.append(fmt('''
# the open of the file (x_in, x_dash, x_start): gzr10's OPN
def OPQ(+z: List<&2, U32>, -W: Fs.World, -F: String, +gz: Bool, +x: Tar.Xs, +v: Bool, -inp: List<&2, U32>, -out: List<&2, U32>, -th: U32, -tr: List<&2, Ft.Ev>, -ms: List<&2, Fs.Mut>, -log: List<&2, Fs.Xe>, mr: Tar.Mr, oa: G10.OPA(z, W, Tar.OqM{}, mr), hg: R6.gin(z, gz)) -> R7.MQ(z, Tar.Mt{Tar.SXOpen{gz, x, v}, mr}):
  match mr:
    case Tar.Mr{ans, mw, s}:
      match mw:
        case Tar.Mw{m_os, m_ps, m_inp, m_out, m_th, m_tr, m_ms, m_log}:
          match oa:
            case (+es, p):
              match p:
                case (+ea, p2):
                  match p2:
                    case (+eo, p3):
                      match p3:
                        case (+eps, +ein):
                          %Equal.sym(Bool, s, False{}, es) : R7.MQ(z, Tar.Mt{Tar.SXOpen{gz, x, v}, Tar.Mr{ans, Tar.Mw{m_os, m_ps, m_inp, m_out, m_th, m_tr, m_ms, m_log}, _}})
                          (Tar.Mt{Tar.SXOpen{gz, x, v}, Tar.Mr{ans, Tar.Mw{m_os, m_ps, m_inp, m_out, m_th, m_tr, m_ms, m_log}, False{}}}, ({==}, ((eo, ein), (ea, hg))))

def WHO.o(+z: List<&2, U32>, +W: Fs.World, +file: String, +gz: Bool, +x: Tar.Xs, +v: Bool, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, pw: G10.PW(z, gz, file, W)) -> R7.MQ(z, Tar.m_turn(Tar.x_in(gz, x, v, file), Tar.Mw{Tar.OqM{}, M.Ps{W, [M.FdNone{}]}, inp, out, th, tr, ms, log})):
  match pw:
    case (+hf, p):
      match p:
        case (+hd, hg):
          %Equal.sym(Bool, String.eq(file, "-"), False{}, hd) : R7.MQ(z, Tar.m_turn(Tar.x_dash(_, gz, x, v, file), Tar.Mw{Tar.OqM{}, M.Ps{W, [M.FdNone{}]}, inp, out, th, tr, ms, log}))
          OPQ(z, W, Hs.utf8(file), gz, x, v, inp, out, th, tr, ms, log, Tar.m_other(Tar.QOpenIn{Hs.utf8(file)}, Tar.OqM{}, M.Ps{W, [M.FdNone{}]}, inp, out, th, tr, ms, log), G10.OPN(z, W, Hs.utf8(file), hf, Tar.OqM{}, inp, out, th, tr, ms, log), hg)

# opened (afd()): its fstat, answered by in_stat
def OPS2(+z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +gz: Bool, +x: Tar.Xs, +v: Bool, mw: Tar.Mw, hm: R7.mz(z, mw), hg: R6.gin(z, gz)) -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXOpen{gz, x, v}, Tar.AKv{0, Tar.afd()}), mw)):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
      match hm:
        case (+eo, +ei):
          %Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXOpen{gz, x, v}, Tar.AKv{0, Tar.afd()}), Tar.Mw{_, ps, inp, out, th, tr, ms, log}))
          (Tar.m_turn(Tar.Go{Tar.QStatIn{Tar.afd()}, Tar.SXSize{gz, x, v, Tar.afd()}}, %(MWM)s), ({==}, (({==}, ei), ({==}, (G10.STI(inp, z, ei, hz), hg)))))

def OPS(+z: List<&2, U32>, +dm: R2.DM<z>, +gz: Bool, +x: Tar.Xs, +v: Bool, -ans: Tar.Ans, mw: Tar.Mw, h: Pair(R7.mz(z, mw), Pair({ans == Tar.AKv{0, Tar.afd()} : Tar.Ans}, R6.gin(z, gz)))) -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXOpen{gz, x, v}, ans), mw)):
  match dm:
    case R2.DM{+out0, +v0, +isb, +hz, +ho}:
      match h:
        case (hm, p):
          match p:
            case (ea, hg):
              %Equal.sym(Tar.Ans, ans, Tar.AKv{0, Tar.afd()}, ea) : R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXOpen{gz, x, v}, _), mw))
              OPS2(z, hz, gz, x, v, mw, hm, hg)

# its size: the first window's pread
def SZU(+z: List<&2, U32>, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, st: Tar.Stt, mw: Tar.Mw, hm: R7.mz(z, mw), +efd: {fd == Tar.afd() : U32}, +sk: {U64.to_nat(G10.ssize(st)) == Pk.lenn(z) : Nat}, hg: R6.gin(z, gz)) -> R7.MQ(z, Tar.m_turn(Tar.x_sized(True{}, gz, x, v, fd, st), mw)):
  match st:
    case Tar.Stt{+t, +mode, +uid, +gid, +size, +mtime, +ns, +dev, +ino, +nlink, +maj, +min}:
      match mw:
        case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
          match hm:
            case (+eo, +ei):
              %Equal.sym(Tar.Go, Tar.x_sized(True{}, gz, x, v, fd, Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}), Tar.x_size(gz, x, v, fd, size), AK.XZK(gz, x, v, fd, t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min)) : R7.MQ(z, Tar.m_turn(_, Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
              %Equal.sym(Tar.Oq, os, Tar.OqM{}, eo) : R7.MQ(z, Tar.m_turn(Tar.x_size(gz, x, v, fd, size), Tar.Mw{_, ps, inp, out, th, tr, ms, log}))
              %Equal.sym(Tar.Go, Tar.x_size(gz, x, v, fd, size), Tar.Go{Tar.QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, U64.clamp(size, Tar.wcap())}, Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}}, AK.XSK(gz, x, v, fd, size)) : R7.MQ(z, Tar.m_turn(_, %(MWM)s))
              %Equal.sym(Tar.Mt, Tar.m_turn(Tar.Go{Tar.QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, U64.clamp(size, Tar.wcap())}, Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}}, %(MWM)s), Tar.Mt{Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}, Tar.m_answer(Tar.QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, U64.clamp(size, Tar.wcap())}, %(MWM)s)}, AK.TPK(Tar.QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, U64.clamp(size, Tar.wcap())}, Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}, %(MWM)s)) : R7.MQ(z, _)
              %Equal.sym(U32, fd, Tar.afd(), efd) : R7.MQ(z, Tar.Mt{Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}, Tar.m_answer(Tar.QPreadIn{_, U64.zero(), %(A0F)s, 0, U64.clamp(size, Tar.wcap())}, %(MWM)s)})
              (Tar.Mt{Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}, Tar.m_answer(Tar.QPreadIn{Tar.afd(), U64.zero(), %(A0F)s, 0, U64.clamp(size, Tar.wcap())}, %(MWM)s)}, ({==}, (({==}, ei), (efd, (sk, ({==}, ((List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(size, Tar.wcap()))), ({==}, G10.PRF(inp, z, ei, U64.zero(), U64.clamp(size, Tar.wcap())))), hg)))))))

def SZT(+z: List<&2, U32>, ok: Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, ws: List<U32>, mw: Tar.Mw, hm: R7.mz(z, mw), +efd: {fd == Tar.afd() : U32}, sk: G10.SZK(z, ok, ws), hg: R6.gin(z, gz)) -> R7.MQ(z, Tar.m_turn(Tar.x_sized(ok, gz, x, v, fd, Tar.stt_of(ws)), mw)):
  match ok:
    case True{}:
      SZU(z, gz, x, v, fd, Tar.stt_of(ws), mw, hm, efd, sk, hg)
    case False{}:
      DIEM(z, "tar: cannot read the archive's size", mw, hm)
''', MWM=MWM, A0F=A0F))
    T.append('''def SZS(+z: List<&2, U32>, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, ans: Tar.Ans, mw: Tar.Mw, h: Pair(R7.mz(z, mw), Pair({fd == Tar.afd() : U32}, Pair(G10.SZA(z, ans), R6.gin(z, gz))))) -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXSize{gz, x, v, fd}, ans), mw)):
''' + ansdw(['match h:', '  case (hm, p):', '    match p:', '      case (+efd, p2):', '        match p2:', '          case (sza, hg):'], {'AStat': 'SZT(z, U32.is_eq(a_k, 0), gz, x, v, fd, a_ws, mw, hm, efd, sza, hg)'}, 'DIEM(z, %s, mw, hm)' % INTERNAL))
    T.append('''
# the first window read: gzip's magic or gz, then the reader's start (FK0)
def MIN2(S: Nat, C: Nat, +hS: {Nat.is_lt(1n, S) == True{} : Bool}, +hC: {Nat.is_lt(1n, C) == True{} : Bool}) -> {Nat.is_lt(1n, Nat.min(S, C)) == True{} : Bool}:
  match S, C:
    case 0n, C:
      hS
    case 1n+0n, 0n:
      hS
    case 1n+0n, 1n+c:
      hS
    case 1n+1n+s, 0n:
      hC
    case 1n+1n+s, 1n+0n:
      hC
    case 1n+1n+s, 1n+1n+c:
      {==}

def IDL(z: List<&2, U32>, +h: {G.ids_ok(z) == True{} : Bool}) -> {Nat.is_lt(1n, Pk.lenn(z)) == True{} : Bool}:
  match z:
    case Nil{}:
      h
    case Con{x, r}:
      match r:
        case Nil{}:
          h
        case Con{y, s}:
          {==}

def KH2(+z: List<&2, U32>, +size: U64.U64, +esz: {U64.to_nat(size) == Pk.lenn(z) : Nat}, +h: {G.ids_ok(z) == True{} : Bool}) -> {Nat.is_lt(1n, U32.to_nat(U64.clamp(size, Tar.wcap()))) == True{} : Bool}:
  +hS = Equal.trans(Bool, Nat.is_lt(1n, U64.to_nat(size)), Nat.is_lt(1n, Pk.lenn(z)), True{}, Equal.cong(Nat, Bool, n => Nat.is_lt(1n, n), U64.to_nat(size), Pk.lenn(z), esz), IDL(z, h))
  +hm = MIN2(U64.to_nat(size), U32.to_nat(Tar.wcap()), hS, Mg.UNTm(1, Tar.wcap(), {==}))
  Equal.trans(Bool, Nat.is_lt(1n, U32.to_nat(U64.clamp(size, Tar.wcap()))), Nat.is_lt(1n, Nat.min(U64.to_nat(size), U32.to_nat(Tar.wcap()))), True{}, Equal.cong(Nat, Bool, n => Nat.is_lt(1n, n), U32.to_nat(U64.clamp(size, Tar.wcap())), Nat.min(U64.to_nat(size), U32.to_nat(Tar.wcap())), XF2.CLAMP(size, Tar.wcap())), hm)

def GMF(+z: List<&2, U32>, +size: U64.U64, +esz: {U64.to_nat(size) == Pk.lenn(z) : Nat}, gz: Bool, +hg: {(gz || G.ids_ok(z)) == True{} : Bool}) -> MG(z, U64.clamp(size, Tar.wcap()), gz):
  match gz:
    case True{}:
      GMI(z, U64.clamp(size, Tar.wcap()), WB.MIR(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)))
    case False{}:
      GM(z, U64.clamp(size, Tar.wcap()), XF5.CLE(size, Tar.wcap()), KH2(z, size, esz, hg), False{}, hg)

# the reader's start over the window's array t
def XFK(+z: List<&2, U32>, +dm: R2.DM<z>, +size: U64.U64, +esz: {U64.to_nat(size) == Pk.lenn(z) : Nat}, +t: Arr.D.BT, +eT: {Arr.AR.toArr(t) == Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0) : Array<U32>})
    -> F1.FK<z, Tar.gz_start(Arr.AR.toArr(t), U64.clamp(size, Tar.wcap()), size, 1048576)>:
  +K = U64.clamp(size, Tar.wcap())
  +e1 = Equal.trans(Array<U32>, Arr.AR.toArr(t), Tar.wb_go(Sc.fill(z, U64.zero(), K), Array.new(U32, 18n, 0), 0), Dr.put_bytes(Sc.fill(z, U64.zero(), K), Array.new(U32, 18n, 0), 0), eT, R1.WBP(Sc.fill(z, U64.zero(), K), Array.new(U32, 18n, 0), 0))
  +e2 = Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(List.take(&2, U32, l, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, z, U64.to_nat(U64.zero())), z, Mg.DZ0(z))
  +e3 = Equal.trans(Array<U32>, Dr.put_bytes(Sc.fill(z, U64.zero(), K), Array.new(U32, 18n, 0), 0), Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Equal.cong(List<&2, U32>, Array<U32>, l => Dr.put_bytes(l, Array.new(U32, 18n, 0), 0), Sc.fill(z, U64.zero(), K), List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(K)), {==}), e2)
  +ea = Equal.trans(Array<U32>, Arr.AR.toArr(t), Dr.put_bytes(Sc.fill(z, U64.zero(), K), Array.new(U32, 18n, 0), 0), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), e1, e3)
  +eq = Equal.cong(Array<U32>, Rr.Gq, a => Tar.gz_start(a, K, size, 1048576), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), ea))
  F1.FKT(z, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(K)), Array.new(U32, 18n, 0), 0), K, size, 1048576), Tar.gz_start(Arr.AR.toArr(t), K, size, 1048576), eq,
    F1.FK0(z, dm, K, size, esz, XF20.KZI(z, size, esz, Tar.wcap()), XF20.KK(size, Tar.wcap(), {==}), XF20.KB(size, Tar.wcap(), XF21.HC(Tar.wcap(), {==}))))

def XFG.m(+z: List<&2, U32>, +dm: R2.DM<z>, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +efd: {fd == Tar.afd() : U32}, +size: U64.U64, +esz: {U64.to_nat(size) == Pk.lenn(z) : Nat}, c: MG(z, U64.clamp(size, Tar.wcap()), gz))
    -> R6.GZ(z, Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, U64.clamp(size, Tar.wcap()))):
  match c:
    case (+t, p):
      match p:
        case (+m, p2):
          match p2:
            case (+eT, p3):
              match p3:
                case (+em, +hm):
                  %Equal.sym(Array<U32> & Bool, Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), (Arr.AR.toArr(t), m), em) : R6.GZ(z, Tar.x_first(_, gz, x, v, fd, size, U64.clamp(size, Tar.wcap())))
                  %Equal.sym(Bool, gz || m, True{}, hm) : R6.GZ(z, Tar.x_gz(_, Arr.AR.toArr(t), x, v, fd, size, U64.clamp(size, Tar.wcap())))
                  %Equal.sym(Tar.Go, Tar.x_gz(True{}, Arr.AR.toArr(t), x, v, fd, size, U64.clamp(size, Tar.wcap())), Tar.pl_go(Tar.xinner(size), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), U64.clamp(size, Tar.wcap()), size, 1048576), fd}, x, v), AK.XGK(Arr.AR.toArr(t), x, v, fd, size, U64.clamp(size, Tar.wcap()))) : R6.GZ(z, _)
                  R6.PLR(z, dm, Tar.xinner(size), Tar.u64_max(), Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), U64.clamp(size, Tar.wcap()), size, 1048576), fd, x, v, (F1.FKk{XFK(z, dm, size, esz, t, eT)}, efd))

def FSB(+z: List<&2, U32>, +dm: R2.DM<z>, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32, mw: Tar.Mw, hm: R7.mz(z, mw), +efd: {fd == Tar.afd() : U32}, +esz: {U64.to_nat(size) == Pk.lenn(z) : Nat}, +ek: {k == U64.clamp(size, Tar.wcap()) : U32}, hg: R6.gin(z, gz), +bs: List<&2, U32>, b: Bool, +hb: {Tar.rd_ok(0, Tar.llen(bs, 0), k) == b : Bool}, full: G10.FULLB(z, U64.zero(), k, bs, b))
    -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, Tar.ARead{Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0)}), mw)):
  match b:
    case True{}:
      %Equal.sym(Tar.Go, Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, Tar.ARead{Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0)}), Tar.rd_full(Tar.rd_ok(0, Tar.llen(bs, 0), k), Tar.x_first(Gz.is_gzip(Tar.wb_go(bs, Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, k)), AK.FRK(gz, x, v, fd, size, k, Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0))) : R7.MQ(z, Tar.m_turn(_, mw))
      %Equal.sym(Bool, Tar.rd_ok(0, Tar.llen(bs, 0), k), True{}, hb) : R7.MQ(z, Tar.m_turn(Tar.rd_full(_, Tar.x_first(Gz.is_gzip(Tar.wb_go(bs, Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, k)), mw))
      %Equal.sym(List<&2, U32>, bs, Sc.fill(z, U64.zero(), k), full) : R7.MQ(z, Tar.m_turn(Tar.rd_full(True{}, Tar.x_first(Gz.is_gzip(Tar.wb_go(_, Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, k)), mw))
      %Equal.sym(U32, k, U64.clamp(size, Tar.wcap()), ek) : R7.MQ(z, Tar.m_turn(Tar.rd_full(True{}, Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), _), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, _)), mw))
      %Equal.sym(Tar.Go, Tar.rd_full(True{}, Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, U64.clamp(size, Tar.wcap()))), Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, U64.clamp(size, Tar.wcap())), AK.RFK(Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, U64.clamp(size, Tar.wcap())))) : R7.MQ(z, Tar.m_turn(_, mw))
      R7.TURNG(z, Tar.x_first(Gz.is_gzip(Tar.wb_go(Sc.fill(z, U64.zero(), U64.clamp(size, Tar.wcap())), Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, U64.clamp(size, Tar.wcap())), XFG.m(z, dm, gz, x, v, fd, efd, size, esz, GMF(z, size, esz, gz, hg)), mw, hm)
    case False{}:
      %Equal.sym(Tar.Go, Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, Tar.ARead{Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0)}), Tar.rd_full(Tar.rd_ok(0, Tar.llen(bs, 0), k), Tar.x_first(Gz.is_gzip(Tar.wb_go(bs, Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, k)), AK.FRK(gz, x, v, fd, size, k, Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0))) : R7.MQ(z, Tar.m_turn(_, mw))
      %Equal.sym(Bool, Tar.rd_ok(0, Tar.llen(bs, 0), k), False{}, hb) : R7.MQ(z, Tar.m_turn(Tar.rd_full(_, Tar.x_first(Gz.is_gzip(Tar.wb_go(bs, Array.new(U32, 18n, 0), 0)), gz, x, v, fd, size, k)), mw))
      DIEM(z, "tar: error reading the archive", mw, hm)

def FSS(+z: List<&2, U32>, +dm: R2.DM<z>, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32, -ans: Tar.Ans, mw: Tar.Mw, h: R7.QS(z, Tar.SXFirst{gz, x, v, fd, size, k}, ans, mw))
    -> R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, ans), mw)):
  match h:
    case (hm, p):
      match p:
        case (+efd, p2):
          match p2:
            case (+esz, p3):
              match p3:
                case (+ek, p4):
                  match p4:
                    case (rda, hg):
                      match rda:
                        case (+bs, p5):
                          match p5:
                            case (eaa, full):
                              %Equal.sym(Tar.Ans, ans, Tar.ARead{Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), 0, Tar.llen(bs, 0)}, eaa) : R7.MQ(z, Tar.m_turn(Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, _), mw))
                              FSB(z, dm, gz, x, v, fd, size, k, mw, hm, efd, esz, ek, hg, bs, U32.is_eq(Tar.llen(bs, 0), k), {==}, full)
''')
    # STEPQ
    S = ['''
# a step with Q: the states before the first window here, the run's by STEP and gzr7f's TURN
def STEPQ(+z: List<&2, U32>, +dm: R2.DM<z>, st: Tar.St, ans: Tar.Ans, mw: Tar.Mw, h: R7.QS(z, st, ans, mw)) -> R7.MQ(z, Tar.m_turn(Tar.step(st, ans), mw)):
  match st:''']
    SPEC = {'SXChk': 'CK0(z, z_gz, z_v, z_file, ans, mw, h)', 'SXChk2': 'CK2(z, z_gz, z_v, z_file, ans, mw, h)', 'SXWho': 'WHO(z, z_gz, z_v, z_file, ans, mw, h)',
            'SXOpen': 'OPS(z, dm, z_gz, z_extract, z_verbose, ans, mw, h)', 'SXSize': 'SZS(z, z_gz, z_extract, z_verbose, z_fd, ans, mw, h)',
            'SXFirst': 'FSS(z, dm, z_gz, z_extract, z_verbose, z_fd, z_size, z_k, ans, mw, h)'}
    for c, fs in ST:
        S.append('    case %s:' % pat(c, fs))
        if c in SPEC:
            S.append('      ' + SPEC[c])
        else:
            S.append('      match h:\n        case (hm, sj):\n          R7.TURNG(z, Tar.step(%s, ans), STEP(z, dm, %s, ans, sj), mw, hm)' % (val(c, fs), val(c, fs)))
    T.append('\n'.join(S))
    txt = '\n'.join(T)
    w(txt)

# appended to gen_gzr8.py: the run/start/law bodies, and the FILE's start lemmas
MWV = 'Tar.Mw{os, ps, inp, out, th, tr, ms, log}'
QO = 'Tar.QOpenAt{4294967295, ".", 33, 0}'
if not FM:
    RUN0 = """      match h:
        case (hm, sj):
          R7.TURNG(z, Tar.step(st, ans), STEP(z, dm, st, ans, sj), mw, hm)"""
    STARTB = """def START(+z: List<&2, U32>, +gz: Bool, +file: String, +th: U32, +w: Fs.World, +hd: {String.eq(file, "-") == True{} : Bool}, hg: R6.gin(z, gz)) -> R7.MQ(z, Tar.m_turn(Tar.Go{%(QO)s, Tar.SXChk{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, w, z, th))):
  R7.TURN(z, Tar.Go{%(QO)s, Tar.SXChk{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, w, z, th), ({==}, {==}), ({==}, (hd, hg)))
""" % dict(QO=QO)
    LAWB = """# Exported: the standard input's case (file "-"), any thread count
def LAW(+bytes: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, +v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hg: R6.gin(bytes, gz), +file: String, +th: U32, +w: Fs.World, +hd: {String.eq(file, "-") == True{} : Bool}) -> {Tar.extract_died(bytes, gz, file, th, w) == True{} : Bool}:
  FIN(bytes, Tar.extract_run(bytes, gz, file, th, w), RUNM(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{%(QO)s, Tar.SXChk{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, w, bytes, th)), bytes, R2.DM{out, v, isb, hz, ho}, START(bytes, gz, file, th, w, hd, hg)), Tm.TOTAL(bytes, gz, file, th, w))
""" % dict(QO=QO)
else:
    RUN0 = """      STEPQ(z, dm, st, ans, mw, h)"""
    PR = 'Tar.m_om(Ft.ma_pr(M.op_hit(M.Ps{W, []}, Tar.m_fl(33), %s, Fs.cwd(W))), Ft.QOpen{Tar.m_dir(4294967295), ".", Tar.m_fl(33), 0}, M.Ps{W, []}, z, [], th, [], [], [])'
    NODES = [('NDir', 'm, ks'), ('NReg', 'm, d'), ('NSym', 'm, t'), ('NFifo', 'm'), ('NDev', 'm, b, x, y'), ('NFree', '')]
    L = ["""# the probe of ".": answered as the cwd node says (gzr10's PC0)
def STN(+z: List<&2, U32>, +gz: Bool, +file: String, +th: U32, +W: Fs.World, pw: G10.PW(z, gz, file, W), n: Fs.Node) -> R7.MQ(z, Tar.Mt{Tar.SXChk{gz, False{}, file}, %s}):
  match n:""" % (PR % 'n')]
    for c, f in NODES:
        nv = 'Fs.%s{%s}' % (c, f)
        L.append('    case %s:' % nv)
        L.append('      (Tar.Mt{Tar.SXChk{gz, False{}, file}, %s}, ({==}, (W, (pw, ({==}, %s)))))' % (PR % nv, '({==}, {==})' if c == 'NDir' else 'Unit{}'))
    L.append("""
def START(+z: List<&2, U32>, +gz: Bool, +file: String, +th: U32, +W: Fs.World, pw: G10.PW(z, gz, file, W)) -> R7.MQ(z, Tar.m_turn(Tar.Go{%(QO)s, Tar.SXChk{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, W, z, th))):
  STN(z, gz, file, th, W, pw, M.nget(Fs.nodes(W), Fs.cwd(W)))
""" % dict(QO=QO))
    STARTB = '\n'.join(L)
    LAWB = """# the archive FILE's case
def LAWF(+bytes: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, +v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hg: R6.gin(bytes, gz), +file: String, +th: U32, +w: Fs.World, +hf: {Tar.file_is(Tar.wfile(w, Hs.utf8(file)), bytes) == True{} : Bool}, +hd: {String.eq(file, "-") == False{} : Bool}) -> {Tar.extract_died(bytes, gz, file, th, w) == True{} : Bool}:
  FIN(bytes, Tar.extract_run(bytes, gz, file, th, w), RUNM(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{%(QO)s, Tar.SXChk{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, w, bytes, th)), bytes, R2.DM{out, v, isb, hz, ho}, START(bytes, gz, file, th, w, (hf, (hd, hg)))), Tm.TOTAL(bytes, gz, file, th, w))

def LAWD(d: Bool, +bytes: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, +v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, hg: R6.gin(bytes, gz), +file: String, +th: U32, +w: Fs.World, +hd: {String.eq(file, "-") == d : Bool}, +has: {Tar.arch_has_if(d, bytes, file, w) == True{} : Bool}) -> {Tar.extract_died(bytes, gz, file, th, w) == True{} : Bool}:
  match d:
    case True{}:
      R8S.LAW(bytes, gz, out, v, isb, hz, ho, hg, file, th, w, hd)
    case False{}:
      LAWF(bytes, gz, out, v, isb, hz, ho, hg, file, th, w, has, hd)

# Exported: tar_gz_bad: tar x of damaged gzip input dies, from the standard
# input ("-") or an archive file holding bytes when tar x starts, at any
# thread count
def LAW(+bytes: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, +v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +hg: {Wo.gz_in(bytes, gz) == True{} : Bool}, +file: String, +threads: U32, +w: Fs.World, +has: {Tar.arch_has(bytes, file, w) == True{} : Bool}) -> {Tar.extract_died(bytes, gz, file, threads, w) == True{} : Bool}:
  LAWD(String.eq(file, "-"), bytes, gz, out, v, isb, hz, ho, hg, file, threads, w, {==}, has)
""" % dict(QO=QO)

w('''
# The run
# -------

def RUN.b(+z: List<&2, U32>, +dm: R2.DM<z>, +p: Nat, -T: Tar.Mt, c: R7.MQ(z, Tar.m_run(p, T)), k: @y: Tar.Mt -> R7.Q(z, y) -> R7.MQ(z, Tar.m_run(p, y))) -> R7.MQ(z, Tar.m_run(p, Tar.m_run(p, T))):
  match c:
    case (y, q):
      match q:
        case (e, hy):
          %%Equal.sym(Tar.Mt, Tar.m_run(p, T), y, e) : R7.MQ(z, Tar.m_run(p, _))
          k(y, hy)

def RUN(+d: Nat, t: Tar.Mt, +z: List<&2, U32>, +dm: R2.DM<z>, h: R7.Q(z, t)) -> R7.MQ(z, Tar.m_run(d, t)):
  match d, t:
    case 0n, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, h))
    case 0n, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}:
%(RUN0)s
    case 1n+p, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, h))
    case 1n+(+p), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}:
      RUN.b(z, dm, p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, RUN(p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, z, dm, h), y => hy => RUN(p, y, z, dm, hy))

def RUNM(+d: Nat, -t: Tar.Mt, +z: List<&2, U32>, +dm: R2.DM<z>, c: R7.MQ(z, t)) -> R7.MQ(z, Tar.m_run(d, t)):
  match c:
    case (y, q):
      match q:
        case (e, hy):
          %%Equal.sym(Tar.Mt, t, y, e) : R7.MQ(z, Tar.m_run(d, _))
          RUN(d, y, z, dm, hy)

# The start and the law
# ---------------------

%(STARTB)s
''' % dict(RUN0=RUN0, STARTB=STARTB))
DD = ['''# a stopped run with Q is dead
def DD(st: Tar.St, -r: Tar.Mr, h: {R7.dead(st) == True{} : Bool}) -> {Tar.mt_dead(Tar.Mt{st, r}) == True{} : Bool}:
  match st:''']
for c, fs in ST:
    DD.append('    case %s:' % pat(c, fs))
    if c == 'SDie':
        DD.append('      {==}')
    else:
        DD.append('      Arr.C1.Bool.clash.ft({Tar.mt_dead(Tar.Mt{%s, r}) == True{} : Bool}, h)' % val(c, fs))
w('\n'.join(DD))
w('''
def FINY(+z: List<&2, U32>, y: Tar.Mt, hs: {Tar.mt_stop(y) == True{} : Bool}, hy: R7.Q(z, y)) -> {Tar.mt_dead(y) == True{} : Bool}:
  match y:
    case Tar.Mt{st, r}:
      match r:
        case Tar.Mr{ans, mw, s}:
          match s:
            case True{}:
              DD(st, Tar.Mr{ans, mw, True{}}, hy)
            case False{}:
              Arr.C1.Bool.clash.ft({Tar.mt_dead(Tar.Mt{st, Tar.Mr{ans, mw, False{}}}) == True{} : Bool}, hs)

def FIN(+z: List<&2, U32>, -t: Tar.Mt, c: R7.MQ(z, t)) -> {Tar.mt_stop(t) == True{} : Bool} -> {Tar.mt_dead(t) == True{} : Bool}:
  match c:
    case (y, q):
      match q:
        case (e, hy):
          %%Equal.sym(Tar.Mt, t, y, e) : {Tar.mt_stop(_) == True{} : Bool} -> {Tar.mt_dead(_) == True{} : Bool}
          hs => FINY(z, y, hs, hy)

%(LAWB)s
''' % dict(LAWB=LAWB))
out_s = '\n'.join(o) + '\n'
if FM:
    # the archive's pread defs (SFB, SFP) go before STEP, which uses them
    a = out_s.index('# a pread of the archive answered')
    b = out_s.index('# the model\'s invariant from its parts')
    blk = out_s[a:b]
    out_s = out_s[:a] + out_s[b:]
    s = out_s.index('# The step')
    out_s = out_s[:s] + blk + out_s[s:]
    # OPQ and WHO.o before WHO
    a = out_s.index('# the open of the file (x_in')
    b = out_s.index('# opened (afd())')
    blk = out_s[a:b]
    out_s = out_s[:a] + out_s[b:]
    s = out_s.index('def CK2(')
    out_s = out_s[:s] + blk + out_s[s:]
if FM:
    # a pair's second component bound with + makes the checker infer the
    # pair's lambda: bind it linearly (each is used once)
    import re as _re
    # a pair's components bound with + make the checker infer Pair's
    # lambda: bind them linearly; one used more than once is copied after
    # the branch's matches
    L = out_s.split('\n')
    i = 0
    while i < len(L):
        m = _re.search(r'case \((\+?\w+), (\+?\w+)\):$', L[i])
        if m and ('+' in m.group(1) or '+' in m.group(2)):
            ind = len(L[i]) - len(L[i].lstrip())
            rest = []
            for l in L[i+1:]:
                if l.strip() and len(l) - len(l.lstrip()) <= ind: break
                rest.append(l)
            rest = '\n'.join(rest)
            names = []; copies = []
            for p in (m.group(1), m.group(2)):
                if p.startswith('+'):
                    v = p[1:]
                    if len(_re.findall(r'(?<![\w.])%s(?!\w)' % v, rest)) <= 1:
                        names.append(v)
                    else:
                        names.append(v + '0'); copies.append(v)
                else:
                    names.append(p)
            L[i] = L[i][:m.start()] + 'case (%s, %s):' % tuple(names)
            if copies:
                j = i + 1
                while j < len(L) and (L[j].strip().startswith('match ') or L[j].strip().startswith('case ')):
                    j += 1
                ci = ' ' * (len(L[j]) - len(L[j].lstrip()))
                for v in reversed(copies):
                    L.insert(j, ci + '+%s = %s0' % (v, v))
        i += 1
    out_s = '\n'.join(L)
sys.stdout.write(out_s)
