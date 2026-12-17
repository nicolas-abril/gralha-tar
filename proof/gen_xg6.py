#!/usr/bin/env python3
# Generates proof/xg6.bend: GREF generic in the source (kb True: a gzip'd
# FILE, kb False: gzip'd standard input).   python3 proof/gen_xg6.py > proof/xg6.bend
IP = "ip"
MW = "Tar.Mw{os, ps, inp, mo, th, tr, ms, log}"
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
LW = "RL29.lw"

def L(f, o, q):
    return "Tar.m_turn(Tar.pl_go(%s, %s, Tar.AcRd{w, %s, %s}, x, v), %s)" % (f, o, q, IP, MW)

def LWN(f, o, a, b):
    return "Tar.m_turn(Tar.pl_go(%s, %s, Tar.AcWin{w, %s, Tar.CGz{%s, %s}}, x, v), %s)" % (f, o, a, b, IP, MW)

CTX = "+kb: Bool, +ip: U32, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +mo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
CTA = "kb, ip, x, v, os, ps, inp, z, D, mo, th, tr, ms, log"
PRE = "+gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hn: {U32.is_eq(ip, Tar.in_fd()) == Bool.not(kb) : Bool}, +hF: {fsrc(kb, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>}"
PRA = "gzv, hz, hn, hF"

def GQ(q, b, c):
    return "XG3.GQ<kb, z, D, %s, %s, %s>" % (q, b, c)

HDR = "+Kf: Nat, +f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %s, %s" % (CTX, PRE)
HD0 = "+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %s, %s" % (CTX, PRE)
HA0 = "f, o, w, q, b, c, %s, %s" % (CTA, PRA)
GRF = "GRF(f, o, w, q, b, c, %s)" % CTA
SRT = "SRT(f, o, w, q, b, c, %s)" % CTA
HM = "+hm: {Nat.is_lt(c, %s) == True{} : Bool}" % BM
RD = ("+c1: Nat, +f2: Nat, +o2: U64.U64, eq1: XG4.SE(c1, %s, %s), +bd1: {Nat.is_lt(%s(f, o), 1n+%s(1n+f2, o2)) == True{} : Bool}"
      % (L("f", "o", "q"), L("1n+f2", "o2", "q"), LW, LW))
RDA = "c1, f2, o2, eq1, bd1"
GWT = "Rr.GWin{Arr.AR.toArr(T2), n, eof, gs}"
GFT = "Rr.GFill{Arr.AR.toArr(T), off, st, k, gs}"
FQT = "fqk(kb, Arr.AR.toArr(T), off, st, k, gs, z)"
MIRT = "Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>"

d = dict(CTX=CTX, CTA=CTA, PRE=PRE, PRA=PRA, BM=BM, LW=LW, HDR=HDR, HD0=HD0, HA0=HA0, GRF=GRF, SRT=SRT, HM=HM, RD=RD, RDA=RDA,
         GWT=GWT, GFT=GFT, FQT=FQT, MIRT=MIRT, MW=MW, IP=IP, GQ0=GQ("q", "b", "c"),
         L0=L("f", "o", "q"), L1=L("1n+f2", "o2", "q"), L1Y=L("1n+f2", "o2", "y"), L1W=L("1n+f2", "o2", GWT), LF=L("1n+f2", "o2", GFT),
         L2=L("f2", "o2", FQT), LWF=LWN("f2", "o2", "Arr.AR.toArr(T2)", "gs, n, eof"))


FA = "+o: U64.U64, -w: Tar.Want, -a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, -gs: Rr.Gs, +ip: U32, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
FAA = "o, w, a, off, st, k, gs, ip, x, v, os, ps, inp, out, th, tr, ms, log"
MWF = "Tar.Mw{os, ps, inp, out, th, tr, ms, log}"
def LF_(P, q):
    return "Tar.m_turn(Tar.pl_go(%s, o, Tar.AcRd{w, %s, ip}, x, v), %s)" % (P, q, MWF)
GFQ = "Rr.GFill{a, off, st, k, gs}"
def GZF(bs):
    return "Tar.gz_fed(Tar.wb_go(%s, a, st), st, k, gs)" % bs
TDZ = "List.take(&2, U32, List.drop(&2, U32, Tar.mbytes(m), U64.to_nat(off)), U32.to_nat(k))"
def MID(P, bb):
    return "Tar.m_turn(Tar.pl_go(%s, o, Tar.gz_fill(%s, w, a, off, st, k, gs, ip, %s, o, x, v), x, v), %s)" % (P, bb, P, MWF)
def FCASE(P, PP, file):
    # P: the post fuel, PP: 1n+P
    X = "Tar.m_steps(Nat.add(1n, K), %s)" % LF_(PP, GFQ)
    M1 = "Tar.m_steps(Nat.add(1n, K), %s)" % MID(P, 'U32.is_eq(ip, Tar.in_fd())')
    if file:
        b1 = "False{}"
        M2 = "Tar.m_steps(Nat.add(1n, K), %s)" % MID(P, b1)
        def RF(ok, bs):
            return "Tar.m_steps(K, Tar.m_turn(Tar.rd_full(%s, Tar.pl_go(%s, o, Tar.AcRd{w, %s, ip}, x, v)), %s))" % (ok, P, GZF(bs), MWF)
        OK = lambda bs: "Tar.rd_ok(0, Tar.llen(%s, 0), k)" % bs
        TDM = "List.take(&2, U32, List.drop(&2, U32, Tar.mbytes(m), U64.to_nat(off)), U32.to_nat(k))"
        FZ = "Sc.fill(z, off, k)"
        M3 = RF(OK(FZ), FZ)
        Y = "Tar.m_steps(K, %s)" % LF_(P, GZF(FZ))
        e1 = "Equal.cong(Bool, Tar.Mt, bb => Tar.m_steps(Nat.add(1n, K), %s), U32.is_eq(ip, Tar.in_fd()), %s, hn)" % (MID(P, "bb"), b1)
        e2 = "Equal.cong(Maybe<&2, List<&2, U32>>, Tar.Mt, m => %s, Some{inp}, Some{z}, hF)" % RF(OK(TDM), TDM)
        e3 = "Equal.cong(Bool, Tar.Mt, bb => %s, %s, True{}, hR)" % (RF("bb", FZ), OK(FZ))
        return "+K => Equal.trans(Tar.Mt, %s, %s, %s, %s, Equal.trans(Tar.Mt, %s, %s, %s, %s, %s))" % (M1, M2, Y, e1, M2, M3, Y, e2, e3)
    b1 = "True{}"
    M2 = "Tar.m_steps(Nat.add(1n, K), %s)" % MID(P, b1)
    def LI(q, ip):
        return "Tar.m_steps(K, Tar.m_turn(Tar.pl_go(%s, o, Tar.AcRd{w, %s, %s}, x, v), %s))" % (P, q, ip, MWF)
    Ym = "GZR1.fq(a, off, st, k, gs, Tar.mbytes(m))"
    Yz = "GZR1.fq(a, off, st, k, gs, z)"
    M3 = LI(Yz, "Tar.in_fd()")
    Y = LI(Yz, "ip")
    e1 = "Equal.cong(Bool, Tar.Mt, bb => Tar.m_steps(Nat.add(1n, K), %s), U32.is_eq(ip, Tar.in_fd()), %s, hn)" % (MID(P, "bb"), b1)
    e2 = "Equal.cong(Maybe<&2, List<&2, U32>>, Tar.Mt, m => %s, Some{inp}, Some{z}, hF)" % LI(Ym, "Tar.in_fd()")
    e3 = "Equal.cong(U32, Tar.Mt, y => %s, Tar.in_fd(), ip, Equal.sym(U32, ip, Tar.in_fd(), Nt.ueq(ip, Tar.in_fd(), hn)))" % LI(Yz, "y")
    return "+K => Equal.trans(Tar.Mt, %s, %s, %s, %s, Equal.trans(Tar.Mt, %s, %s, %s, %s, %s))" % (M1, M2, Y, e1, M2, M3, Y, e2, e3)
def FDEF(name, file):
    hn = "False{}" if file else "True{}"
    hf = "{Some{inp} == Some{z} : Maybe<&2, List<&2, U32>>}"
    hr = ", +hR: {Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}" if file else ""
    Yq = GZF("Sc.fill(z, off, k)") if file else "GZR1.fq(a, off, st, k, gs, z)"
    t = "def %s(p: Nat, %s,\n    +z: List<&2, U32>, +hn: {U32.is_eq(ip, Tar.in_fd()) == %s : Bool}, +hF: %s%s)\n" % (name, FA, hn, hf, hr)
    t += "    -> XG4.SE(1n, %s, %s):\n" % (LF_("1n+p", GFQ), LF_("p", Yq))
    t += "  match p:\n    case 0n:\n      %s\n    case 1n+q:\n      %s\n" % (FCASE("0n", "1n+0n", file), FCASE("1n+q", "1n+(1n+q)", file))
    return t
FILLS = "# the file's fill (xf19 FILLZ) as SE\n" + FDEF("FILLZS", True) + "\n# the standard input's fill (xg4 FILLK, any name) as SE\n" + FDEF("FILLIS", False)
d.update(FA=FA, FAA=FAA, FILLS=FILLS, XF=LF_("1n+p", GFQ), YK=LF_("p", "fqk(kb, a, off, st, k, gs, z)"))

s = """# bridge-xgz 3, layer 6: GREF generic in the source. xg5's loop for
# both of tar x's gzip'd sources: kb True, a gzip'd archive FILE ip (its
# bytes z = wfile(ip), filled by QFill: xf19 FILLZ, xf21 FQFB), kb False,
# gzip'd standard input (z = the model's input inp, filled by QFillIn: the
# model ignores the name, core's gz_fill dispatches on ip == Tar.in_fd()).
# Premises: hn: (ip == Tar.in_fd()) == not kb, hF: fsrc(kb, ps, ip, inp)
# == Some z. From a look AcRd{w, q, ip} with GQ<kb, z, D, q, b, c>, C model
# steps reach a look AcWin{w, toArr T2, CGz{gs2, n2, eof2, ip}} with GQ at
# the same base and moves c2, and lw(f, o) + c < 2 + lw(f2, o2) + c2.
#   fqk / FILLG / GQFG: the fill per source (FILLG as xg4 SE).
#   STEP / COMP / GREF.s / GREF: as xg5, kb generic (szk carried by SKT).
# Generated by proof/gen_xg6.py (from gen_xg5.py).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./gzr1.bend as GZR1
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./xf18.bend as XF18
import ./xf17.bend as XF17
import ./xf19.bend as XF19
import ./xf21.bend as XF21
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the source's bytes: the file's (kb True), the input's (kb False)
def fsrc(kb: Bool, +ps: M.Ps, +ip: U32, +inp: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match kb:
    case True{}:
      Some{inp}
    case False{}:
      Some{inp}

# Exported: the request after a fill
def fqk(kb: Bool, a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, gs: Rr.Gs, +z: List<&2, U32>) -> Rr.Gq:
  match kb:
    case True{}:
      Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), a, st), st, k, gs)
    case False{}:
      GZR1.fq(a, off, st, k, gs, z)

%(FILLS)s
# a file's fill is read whole (the standard input's may come back short)
def rdk(kb: Bool, +z: List<&2, U32>, +off: U64.U64, +k: U32) -> Data:
  match kb:
    case True{}:
      {Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}
    case False{}:
      Unit

# Exported: a fill the source asks is read whole from the file (GQ's szk:
# the size is |z|; xf19 GKV, RDZ)
def GQR.c(+kb: Bool, +z: List<&2, U32>, +out: List<&2, U32>, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: XG3.szk(kb, v, z),
    -a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{a, off, st, k, gs} : Rr.Gq})
    -> Sigma<&1, &1, XG3.GQ<kb, z, out, q, b, c>, _ => rdk(kb, z, off, k)>:
  match kb:
    case True{}:
      match cp:
        case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
          +hh = Equal.trans(Rr.Gq, GZR1.ga(w1), q, Rr.GFill{a, off, st, k, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(w1), XF18.QT(q, v, w1, e, Equal.sym(Sc.Sv, w1, v, e1))), h)
          +hs1 = Equal.trans(Nat, U64.to_nat(XF17.gsz(w1)), U64.to_nat(XF17.gsz(v)), Pk.lenn(z), Equal.cong(Sc.Sv, Nat, y => U64.to_nat(XF17.gsz(y)), w1, v, e1), hs)
          +hR = XF19.GKV(w1, z, a, off, st, k, gs, hh, hs1)
          (XG3.GQ{w2, XF18.JT(v, w2, Equal.sym(Sc.Sv, w2, v, e2), z, out, b, c, j), XF18.QT(q, v, w2, e, Equal.sym(Sc.Sv, w2, v, e2)), XG3.SKT(True{}, z, v, w2, Equal.sym(Sc.Sv, w2, v, e2), hs)}, hR)
    case False{}:
      match cp:
        case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
          (XG3.GQ{w2, XF18.JT(v, w2, Equal.sym(Sc.Sv, w2, v, e2), z, out, b, c, j), XF18.QT(q, v, w2, e, Equal.sym(Sc.Sv, w2, v, e2)), XG3.SKT(False{}, z, v, w2, Equal.sym(Sc.Sv, w2, v, e2), hs)}, Unit{})

# Exported: a fill the source asks is read whole from the file (GQ's szk:
# the size is |z|; xf19 GKV, RDZ), GQ handed back
def GQR(+kb: Bool, +z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, +b: U64.U64, +c: Nat, g: XG3.GQ<kb, z, out, q, b, c>,
    -a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{a, off, st, k, gs} : Rr.Gq})
    -> Sigma<&1, &1, XG3.GQ<kb, z, out, q, b, c>, _ => rdk(kb, z, off, k)>:
  match g:
    case XG3.GQ{v, +j, +e, +hs}:
      GQR.c(kb, z, out, v, XF18.CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, a, off, st, k, gs, h)

# Exported: a fill, one model step, either source
def FILLG(kb: Bool, p: Nat, %(FA)s,
    +z: List<&2, U32>, +hn: {U32.is_eq(ip, Tar.in_fd()) == Bool.not(kb) : Bool}, +hF: {fsrc(kb, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>}, +hR: rdk(kb, z, off, k))
    -> XG4.SE(1n, %(XF)s, %(YK)s):
  match kb:
    case True{}:
      FILLZS(p, %(FAA)s, z, hn, hF, hR)
    case False{}:
      FILLIS(p, %(FAA)s, z, hn, hF)

# xf21's FQB is GQ<True, ..> (as xf22 BQ)
def FBQ(+z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, +b: U64.U64, +c: Nat, fb: XF21.FQB<z, out, q, b, c>) -> XG3.GQ<True{}, z, out, q, b, c>:
  match fb:
    case XF21.FQB{v, +j, +e, +hs}:
      XG3.GQ{v, j, e, hs}

# Exported: GQ after a fill, either source
def GQFG(kb: Bool, +z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, +b: U64.U64, +c: Nat, g: XG3.GQ<kb, z, out, q, b, c>,
    +T: Arr.D.BT, +off: U64.U64, +st: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(T), off, st, k, gs} : Rr.Gq})
    -> XG3.GQ<kb, z, out, fqk(kb, Arr.AR.toArr(T), off, st, k, gs, z), b, 1n+c>:
  match kb:
    case True{}:
      match g:
        case XG3.GQ{v, +j, +e, hs}:
          FBQ(z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(T), st), st, k, gs), b, 1n+c, XF21.FQFB(z, out, hz, q, b, c, XF21.FQB{v, j, e, hs}, T, off, st, k, gs, h))
    case False{}:
      XG3.GQFI(z, out, hz, q, b, c, g, T, off, st, k, gs, h)

# Exported: the loop's outcome
def GRF(+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %(CTX)s) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, Bool, e2 => Sigma<&1, &1, Rr.Gs, gs2 => Sigma<&1, &1, Nat, c2 =>
  Sigma<&1, &1, XG4.SE(C, %(L0)s, %(LW2)s), _ =>
  Sigma<&1, &1, %(GQ2)s, _ =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(%(LW)s(f, o), c), 2n+Nat.add(%(LW)s(f2, o2), c2)) == True{} : Bool}, _ =>
  {Nat.is_lt(c, 1n+c2) == True{} : Bool}>>>>>>>>>>>

# one fill done: C1 steps to a look at the source's next request q3
def MORE(+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %(CTX)s) -> Type:
  Sigma<&1, &1, Nat, C1 => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 => Sigma<&1, &1, Rr.Gq, q3 =>
  Sigma<&1, &1, XG4.SE(C1, %(L0)s, %(L3)s), _ =>
  Sigma<&1, &1, %(GQ3)s, _ =>
  Sigma<&1, &1, {Nat.is_lt(%(LW)s(f, o), 2n+%(LW)s(f3, o3)) == True{} : Bool}, _ =>
  {Nat.is_lt(c, %(BM)s) == True{} : Bool}>>>>>>>

# a round's outcome
def SRT(+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %(CTX)s) -> Type:
  Either<&1, &1, %(GRF)s, MORE(f, o, w, q, b, c, %(CTA)s)>

""" % dict(d, LW2=LWN("f2", "o2", "Arr.AR.toArr(T2)", "gs2, n2, e2"), GQ2=GQ("Rr.GWin{Arr.AR.toArr(T2), n2, e2, gs2}", "b", "c2"),
           L3=L("f3", "o3", "q3"), GQ3=GQ("q3", "b", "1n+c"))

s += """def STEP.w(%(HD0)s, g: %(GQ0)s, %(HM)s, %(RD)s,
    -a: Array<U32>, +n: U32, +eof: Bool, gs: Rr.Gs, +e0: {Rr.GWin{a, n, eof, gs} == q : Rr.Gq}, m: %(MIRT)s) -> %(SRT)s:
  match m:
    case (+T2, +eT):
      +hq = Equal.trans(Rr.Gq, q, Rr.GWin{a, n, eof, gs}, %(GWT)s, Equal.sym(Rr.Gq, Rr.GWin{a, n, eof, gs}, q, e0), Equal.cong(Array<U32>, Rr.Gq, y => Rr.GWin{y, n, eof, gs}, a, Arr.AR.toArr(T2), Equal.sym(Array<U32>, Arr.AR.toArr(T2), a, eT)))
      +eL = Equal.trans(Tar.Mt, %(L1)s, %(L1W)s, %(LWF)s, Equal.cong(Rr.Gq, Tar.Mt, y => %(L1Y)s, q, %(GWT)s, hq),
          Equal.cong(Tar.Go, Tar.Mt, y => Tar.m_turn(y, %(MW)s), Tar.pl_go(1n+f2, o2, Tar.AcRd{w, %(GWT)s, %(IP)s}, x, v), Tar.pl_go(f2, o2, Tar.AcWin{w, Arr.AR.toArr(T2), Tar.CGz{gs, n, eof, %(IP)s}}, x, v), XF19.RDW(f2, o2, w, Arr.AR.toArr(T2), n, eof, gs, %(IP)s, x, v)))
      +hb = Nt.add.le.l(%(LW)s(f, o), %(LW)s(1n+f2, o2), c, bd1)
      Inl{(c1, (f2, (o2, (T2, (n, (eof, (gs, (c, (XG4.SEY(c1, %(L0)s, %(L1)s, %(LWF)s, eL, eq1), (XG3.GQT(kb, z, D, q, %(GWT)s, hq, b, c, g), (hb, Nt.le.refl(c))))))))))))}

""" % d

s += """def STEP.g2(%(HD0)s, %(HM)s, %(RD)s,
    -a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, gs: Rr.Gs, +e0: {Rr.GFill{a, off, st, k, gs} == q : Rr.Gq}, m: %(MIRT)s,
    gr: Sigma<&1, &1, %(GQ0)s, _ => rdk(kb, z, off, k)>) -> %(SRT)s:
  match m:
    case (+T, +eT):
      match gr:
        case (g, +hR):
          +hq = Equal.trans(Rr.Gq, q, Rr.GFill{a, off, st, k, gs}, %(GFT)s, Equal.sym(Rr.Gq, Rr.GFill{a, off, st, k, gs}, q, e0), Equal.cong(Array<U32>, Rr.Gq, y => Rr.GFill{y, off, st, k, gs}, a, Arr.AR.toArr(T), Equal.sym(Array<U32>, Arr.AR.toArr(T), a, eT)))
          Inr{(Nat.add(c1, 1n), (f2, (o2, (%(FQT)s, (XG4.SEC(c1, 1n, %(L0)s, %(LF)s, %(L2)s, XG4.SEY(c1, %(L0)s, %(L1)s, %(LF)s, Equal.cong(Rr.Gq, Tar.Mt, y => %(L1Y)s, q, %(GFT)s, hq), eq1), FILLG(kb, f2, o2, w, Arr.AR.toArr(T), off, st, k, gs, ip, x, v, os, ps, inp, mo, th, tr, ms, log, z, hn, hF, hR)), (GQFG(kb, z, D, hz, q, b, c, g, T, off, st, k, gs, hq), (bd1, hm)))))))}


def STEP.g(%(HD0)s, g: %(GQ0)s, %(HM)s, %(RD)s,
    -a: Array<U32>, +off: U64.U64, +st: U32, +k: U32, gs: Rr.Gs, +e0: {Rr.GFill{a, off, st, k, gs} == q : Rr.Gq}, m: %(MIRT)s) -> %(SRT)s:
  STEP.g2(%(HA0)s, hm, %(RDA)s, a, off, st, k, gs, e0, m, GQR(kb, z, D, q, b, c, g, a, off, st, k, gs, Equal.sym(Rr.Gq, Rr.GFill{a, off, st, k, gs}, q, e0)))
""" % d

s += """def STEP.q(%(HD0)s, g: %(GQ0)s, %(HM)s, %(RD)s, q0: Rr.Gq, +e0: {q0 == q : Rr.Gq}) -> %(SRT)s:
  match q0:
    case Rr.GWin{a, +n, +eof, gs}:
      STEP.w(%(HA0)s, g, hm, %(RDA)s, a, n, eof, gs, e0, WB.MIR(a))
    case Rr.GFill{a, +off, +st, +k, gs}:
      STEP.g(%(HA0)s, g, hm, %(RDA)s, a, off, st, k, gs, e0, WB.MIR(a))
    case Rr.GYield{gs}:
      XG3.GQY(%(SRT)s, kb, z, D, q, b, c, g, gs, Equal.sym(Rr.Gq, Rr.GYield{gs}, q, e0))
    case Rr.GBad{sb}:
      XG3.GQN(%(SRT)s, kb, z, D, q, b, c, g, sb, Equal.sym(Rr.Gq, Rr.GBad{sb}, q, e0))

def STEP.c(%(HD0)s, %(HM)s, %(RD)s, -v0: Sc.Sv, +j: Gq2.J(R4.KOk{}, z, D, Rr.out_lim(), v0, b, c), +e: {q == GZR1.ga(v0) : Rr.Gq}, hs: XG3.szk(kb, v0, z), cp: XF18.C6<v0>) -> %(SRT)s:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +e2s = Equal.sym(Sc.Sv, w2, v0, e2)
      +e0 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v0), q, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v0, e1), Equal.sym(Rr.Gq, q, GZR1.ga(v0), e))
      STEP.q(%(HA0)s, XG3.GQ{w2, XF18.JT(v0, w2, e2s, z, D, b, c, j), XF18.QT(q, v0, w2, e, e2s), XG3.SKT(kb, z, v0, w2, e2s, hs)}, hm, %(RDA)s, GZR1.ga(w1), e0)

def STEP.r(%(HD0)s, g: %(GQ0)s, %(HM)s, rd: XG4.RDYK.t(f, o, w, q, %(IP)s, x, v, os, ps, inp, mo, th, tr, ms, log)) -> %(SRT)s:
  match g:
    case XG3.GQ{v0, +j, +e, hs}:
      match rd:
        case (+c1, r1):
          match r1:
            case (+f2, r2):
              match r2:
                case (+o2, r3):
                  match r3:
                    case (eq1, +bd1):
                      STEP.c(%(HA0)s, hm, %(RDA)s, v0, j, e, hs, XF18.CPJ(R4.KOk{}, z, D, Rr.out_lim(), v0, b, c, j))

def STEP.m(%(HD0)s, pm: Pair({Nat.is_lt(c, %(BM)s) == True{} : Bool}, %(GQ0)s), rd: XG4.RDYK.t(f, o, w, q, %(IP)s, x, v, os, ps, inp, mo, th, tr, ms, log)) -> %(SRT)s:
  match pm:
    case (+hm, g1):
      STEP.r(%(HA0)s, g1, hm, rd)

# Exported: one round of the loop
def STEP(%(HD0)s, g: %(GQ0)s, +hk: {RL28.kz(f, o) == False{} : Bool}) -> %(SRT)s:
  STEP.m(%(HA0)s, XG3.GQM(kb, z, D, gzv, q, b, c, g), XG4.RDYK(f, o, w, q, %(IP)s, x, v, os, ps, inp, mo, th, tr, ms, log, hk))

""" % d

GR3 = "GRF(f3, o3, w, q3, b, 1n+c, %s)" % CTA
s += """def COMP(+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +b: U64.U64, +c: Nat, %(CTX)s,
    +C1: Nat, +f3: Nat, +o3: U64.U64, -q3: Rr.Gq, eq: XG4.SE(C1, %(L0)s, %(L3)s), +bd: {Nat.is_lt(%(LW)s(f, o), 2n+%(LW)s(f3, o3)) == True{} : Bool},
    r: %(GR3)s) -> %(GRF)s:
  match r:
    case (+C2, r1):
      match r1:
        case (+f4, r2):
          match r2:
            case (+o4, r3):
              match r3:
                case (+T4, r4):
                  match r4:
                    case (+n4, r5):
                      match r5:
                        case (+e4, r6):
                          match r6:
                            case (gs4, r7):
                              match r7:
                                case (+c4, r8):
                                  match r8:
                                    case (eqR, r9):
                                      match r9:
                                        case (g4, r10):
                                          match r10:
                                            case (+mR, +mC):
                                              eqT = XG4.SEC(C1, C2, %(L0)s, %(L3)s, %(LW4)s, eq, eqR)
                                              +hA = Nt.le.rwb(Nat.add(%(LW)s(f, o), c), 1n+Nat.add(%(LW)s(f3, o3), c), Nat.add(%(LW)s(f3, o3), 1n+c), Equal.sym(Nat, Nat.add(%(LW)s(f3, o3), 1n+c), 1n+Nat.add(%(LW)s(f3, o3), c), Arr.C4.Nat.add_succ(%(LW)s(f3, o3), c)), Nt.add.le.l(%(LW)s(f, o), 1n+%(LW)s(f3, o3), c, bd))
                                              (Nat.add(C1, C2), (f4, (o4, (T4, (n4, (e4, (gs4, (c4, (eqT, (g4, (Nt.lelt(Nat.add(%(LW)s(f, o), c), Nat.add(%(LW)s(f3, o3), 1n+c), 2n+Nat.add(%(LW)s(f4, o4), c4), hA, mR), Nt.lt.succ(c, c4, mC))))))))))))

""" % dict(d, L3=L("f3", "o3", "q3"), LW4=LWN("f4", "o4", "Arr.AR.toArr(T4)", "gs4, n4, e4"), GR3=GR3)

MDS = """          match m:
            case (+C1, m1):
              match m1:
                case (+f3, m2):
                  match m2:
                    case (+o3, m3):
                      match m3:
                        case (q3, m4):
                          match m4:
                            case (eq, m5):
                              match m5:
                                case (g3, m6):
                                  match m6:
                                    case (+bd, +hm):
"""
s += """# the loop over a round's outcome
def GREF.s(%(HDR)s, +hK: {Nat.is_lt(%(BM)s, 1n+Nat.add(Kf, c)) == True{} : Bool}, +hL: {Nat.is_lt(Kf, %(LW)s(f, o)) == True{} : Bool}, sr: %(SRT)s) -> %(GRF)s:
  match Kf:
    case 0n:
      match sr:
        case Inl{r}:
          r
        case Inr{m}:
%(MDS)s                                      Arr.C1.Bool.clash.ft(%(GRF)s, Equal.trans(Bool, False{}, Nat.is_lt(c, %(BM)s), True{}, Equal.sym(Bool, Nat.is_lt(c, %(BM)s), False{}, Nt.le.flip(%(BM)s, c, hK)), hm))
    case 1n+(+K2):
      match sr:
        case Inl{r}:
          r
        case Inr{m}:
%(MDS)s                                      +hK2 = Equal.trans(Bool, Nat.is_lt(%(BM)s, 1n+Nat.add(K2, 1n+c)), Nat.is_lt(%(BM)s, 2n+Nat.add(K2, c)), True{}, Equal.cong(Nat, Bool, y => Nat.is_lt(%(BM)s, 1n+y), Nat.add(K2, 1n+c), 1n+Nat.add(K2, c), Arr.C4.Nat.add_succ(K2, c)), hK)
                                      +hL2 = Nt.LTLE(1n+K2, %(LW)s(f, o), 1n+%(LW)s(f3, o3), hL, bd)
                                      +hk3 = RL29.KZF(f3, o3, 0n, Nt.lelt(0n, K2, %(LW)s(f3, o3), {==}, hL2))
                                      COMP(f, o, w, q, b, c, %(CTA)s, C1, f3, o3, q3, eq, bd,
                                        GREF.s(K2, f3, o3, w, q3, b, 1n+c, %(CTA)s, %(PRA)s, hK2, hL2, STEP(f3, o3, w, q3, b, 1n+c, %(CTA)s, %(PRA)s, g3, hk3)))

# Exported: the refill loop
def GREF(%(HDR)s, g: %(GQ0)s, +hK: {Nat.is_lt(%(BM)s, 1n+Nat.add(Kf, c)) == True{} : Bool}, +hL: {Nat.is_lt(Kf, %(LW)s(f, o)) == True{} : Bool}) -> %(GRF)s:
  GREF.s(Kf, %(HA0)s, hK, hL, STEP(%(HA0)s, g, RL29.KZF(f, o, 0n, Nt.lelt(0n, Kf, %(LW)s(f, o), {==}, hL))))
""" % dict(d, MDS=MDS)

SS = "Rr.drop_for(n, s)"
GN = "Tar.gz_next(Arr.AR.toArr(T), gs, %s)" % SS
C2 = "Nat.add(c, Sc.moved(U32.is_eq(%s, 0)))" % SS
B2 = "U64.add_u32(b, %s)" % SS
W2 = "Tar.w_shift(w, %s)" % SS
s += """
# Exported: core's refill on the gzip source is a look at its next request
def REFG(+f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, -a: Array<U32>, -gs: Rr.Gs, +n: U32, +eof: Bool, %(CTX)s)
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, a, Tar.CGz{gs, n, eof, ip}, x, v), x, v), %(MW)s)
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcRd{Tar.w_shift(w, Rr.drop_for(n, s)), Tar.gz_next(a, gs, Rr.drop_for(n, s)), ip}, x, v), %(MW)s) : Tar.Mt}:
  {==}

# Exported: a window handed back (eof False) and the source refilled until
# its next window: xg3 GQW (base + drop_for, moves + moved), then GREF
def REF(+Kf: Nat, +f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +n: U32, -gs: Rr.Gs, +b: U64.U64, +c: Nat, %(CTX)s, %(PRE)s,
    g: XG3.GQ<kb, z, D, Rr.GWin{Arr.AR.toArr(T), n, False{}, gs}, b, c>,
    +hK: {Nat.is_lt(%(BM)s, 1n+Nat.add(Kf, c)) == True{} : Bool}, +hL: {Nat.is_lt(Kf, %(LW)s(f, o)) == True{} : Bool})
    -> GRF(f, o, %(W2)s, %(GN)s, %(B2)s, %(C2)s, %(CTA)s):
  +hK2 = Nt.le.trans(%(BM)s, Nat.add(Kf, c), Nat.add(Kf, %(C2)s), hK, Nt.add.le.r(Kf, c, %(C2)s, Nt.le.addr(c, Sc.moved(U32.is_eq(%(SS)s, 0)))))
  GREF(Kf, f, o, %(W2)s, %(GN)s, %(B2)s, %(C2)s, %(CTA)s, %(PRA)s,
    XG3.GQW(kb, z, D, gzv, hz, Rr.GWin{Arr.AR.toArr(T), n, False{}, gs}, b, c, g, T, n, gs, {==}, s), hK2, hL)
""" % dict(d, SS=SS, GN=GN, C2=C2, B2=B2, W2=W2)

print(s, end="")
