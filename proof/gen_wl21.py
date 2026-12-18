#!/usr/bin/env python3
# python3 proof/gen_wl21.py > proof/wl21.bend   (run from bend2-tar-demo)
# The walk, part wl21: wr MS for the size-0 kinds 54 50 51 52 49 53, over wr.Rs.
import sys

KS = sys.argv[1:] or ["54", "50", "51", "52", "49", "53"]

A13 = "rs, path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min"
P13 = ("+rs: WR.Rs, +path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, "
       "+uname: String, +gname: String, +link: String, +maj: U32, +min: U32")
def F(K): return "path, %s, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min" % K
def H(K): return "Hd.Mh{%s}" % F(K)
def MM(K): return "CE1.Mm{%s, []}" % H(K)
PAD = "Ustar.padding(U64.zero())"
PADN = "U32.to_nat(%s)" % PAD
REST = "BL.app(BL.zeros(%s), CE2.plain(t, z))" % PADN
Q = REST
ENVP = ("+t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "t, z, B, inp, out, th, tr, mss"
def PREP(K):
    hil = "+hiL: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(link))), 1n+B) == True{} : Bool}, " if K == "49" else ""
    return ("+hmk: {CE21.mokm(%s) == True{} : Bool}, "
            "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, " + hil +
            "+I: List<&2, U32>, +hI: {Nat.is_lt(List.length(&2, U32, I), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(I) == I : List<&2, U32>}, "
            "+eR: {WKR.rab(rs, inp) == I : List<&2, U32>}, +eS: {WKR.rsl(rs, I) == List.length(&2, U32, I) : Nat}") % MM(K)
def PREA(K): return ("hmk, hiB, hiL, " if K == "49" else "hmk, hiB, ") + "I, hI, h8, eR, eS"
def HL(K): return "RP7.pc(%s)" % H(K)
def CH(K): return "Nat.add(4n, 3n+%s)" % HL(K)
CS = "Tar.comps(path)"
PAR = "Tar.ini(%s)" % CS
CMX = "L17.cm(x, %s)" % PAR
TODO = "Tar.ldrop(%s, %s)" % (CMX, PAR)
PP = "Tar.lnat(Tar.ldrop(%s, L17.nms(x)))" % CMX
XK = "RL51.xk(x, g, kv)"
X3 = "L17.x3(x, g, kv, %s, %s, k)" % (TODO, PP)
X1 = "L3.pusha(%s, L3.popn(%s, %s), k)" % (TODO, PP, XK)
def GW(c): return "Nat.add(Nat.double(%s), Nat.add(Nat.double(List.length(&2, String, %s)), Nat.add(%s, 0n)))" % (PP, TODO, c)
LKC = "Tar.comps(link)"
LB = "M.seq(%s, %s)" % (LKC, "Tar.comps(path)")
LB2 = "Tar.has_dd(%s) || Tar.lnil(%s)" % (LKC, LKC)
LFDT = "L4.lfd(Tar.ini(%s), L3.oyn(%s, k), [])" % (LKC, TODO)
G49 = ("Nat.add(Nat.double(%s), Nat.add(Nat.double(List.length(&2, String, %s)), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(%s))), "
       "Nat.add(Nat.double(List.length(&2, U32, %s)), Nat.add(1n, 0n))))))") % (PP, TODO, LKC, LFDT)
INFO = {
    # x after, counter after, G (walk units), gb name
    "54": (X1, "L3.oyn(%s, k)" % TODO, GW("7n"), "L21.gb7"),
    "50": ("L4.bx(Tar.has_nul(link), %s)" % X1, "L3.oyn(%s, k)" % TODO, GW("7n"), "L21.gb7"),
    "51": ("Tar.xs_bad(%s)" % XK, "k", "Nat.add(3n, 0n)", "L21.gb3"),
    "52": ("Tar.xs_bad(%s)" % XK, "k", "Nat.add(3n, 0n)", "L21.gb3"),
    "49": ("L4.lkx(%s, %s, %s)" % (LB, LB2, X1), "L4.lkn2(%s, %s, %s, L3.oyn(%s, k))" % (LB, LB2, LKC, TODO), G49, "L21.gb49"),
    "53": (X1, "L3.oyn(%s, k)" % TODO, GW("5n"), "L21.gb5"),
}
def AK(K):
    return ("path, (mode .&. 4095 : U32), uid, gid, U64.zero(), mtime, Hd.pick(M.needm(%s), ns, 0), uname, gname, link, "
            "Hd.pick(Hd.is_dev(%s), maj, 0), Hd.pick(Hd.is_dev(%s), min, 0)") % (H(K), K, K)
SRC2 = "WKR.src(rs, base2, eof2)"
def margs(K):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, f2, o2, T2, n2, %s, k, WR.ps(rs), "
            "inp, out, th, tr, mss, log") % (AK(K), TODO, CS, CS, PP, XK, SRC2)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
LOOK0 = "WR.look(rs, %s, inp, out, th, tr, mss, log)" % Q0
TT = "((off + 512 : U32) + %s : U32)" % PAD
EOF3 = "WKS.seof(%s, n2)" % SRC2
def Q2(K):
    XS, NC, G, gbn = INFO[K]
    return "L13.Lq{f3, o3, T2, %s, n2, base2, %s, %s, %s}" % (TT, EOF3, XS, NC)
LOG2 = lambda K: "Con{CE1.rd(%s), log}" % MM(K)
def LOOK2(K): return "WR.look(rs, %s, inp, out, th, tr, mss, %s)" % (Q2(K), LOG2(K))
def NXT(K, xs=None):
    XS, NC, G, gbn = INFO[K]
    return ("Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{Tar.WHead{%s}, Arr.AR.toArr(T2), WKS.ssrc(%s, n2)}, %s, False{}), "
            "CE3.mwy(%s, WR.ps(rs), inp, out, th, tr, mss, %s))") % (TT, SRC2, xs or XS, NC, LOG2(K))
def C(K): return "L21.c%s(%s, B)" % (K, HL(K))
def MST(K): return "WR.MST(rs, %s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM(K), C(K), Q0)
def XQT(K):
    return ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), WKS.ssrc(%s, n2), f2, o2, x, False{}, off, n2, g, kv), "
            "CE3.mwy(k, WR.ps(rs), inp, out, th, tr, mss, log))") % (H(K), SRC2)
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
def XP(K):
    return ("+eI: {inp == I : List<&2, U32>}, +hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
            "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C(K), LW)
XA = "eI, hx, hon, hg, hs, hf"
def P2(K):
    return ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
            "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
            "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +na2: {Bool.or(%s, U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
            "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT(K), EOF3, LW, CH(K), LW2)
A2 = "C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1"
# the window, opened (M2W -> M3)
PW = ("+hpf: {Arr.AR.perf(18n, T2) == True{} : Bool}, +hJ: {List.append(&2, U32, RL37.rw(T2, (off + 512 : U32), n2), RL43.bin(inp, WKS.sbase(%s), n2)) == %s : List<&2, U32>}, "
      "+htn: {Nat.is_lt(U32.to_nat(n2), U32.to_nat((off + 512 : U32))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n2), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, "
      "tl: WKS.STL(%s, T2, n2, inp)") % (SRC2, Q, SRC2)
AW = "hpf, hJ, htn, hN, tl"
O5N = "U32.to_nat((off + 512 : U32))"
DQ = "RL41.dd(Nat.add(qo, 128n))"

def unpack(var, names, body, ind):
    pad = " " * ind
    lines = []
    cur = var
    k = 0
    for i, nm in enumerate(names):
        last2 = i == len(names) - 2
        a = nm[0] if isinstance(nm, tuple) else nm
        if last2:
            lines.append(pad + "match %s:" % cur)
            lines.append(pad + "  case (%s, %s):" % (a, names[i + 1]))
            pad += "    "
            if isinstance(nm, tuple):
                lines.append(pad + "match %s:" % a.lstrip("+"))
                lines.append(pad + "  case (%s, %s):" % nm[1])
                pad += "    "
            break
        k += 1
        nxt = "%s_%d" % (var, k)
        lines.append(pad + "match %s:" % cur)
        lines.append(pad + "  case (%s, %s):" % (a, nxt))
        pad += "    "
        if isinstance(nm, tuple):
            lines.append(pad + "match %s:" % a.lstrip("+"))
            lines.append(pad + "  case (%s, %s):" % nm[1])
            pad += "    "
        cur = nxt
    for l in body.split("\n"):
        lines.append(pad + l)
    return "\n".join(lines)

out = []
w = out.append
w("""# GENERATED by proof/gen_wl21.py (python3 proof/gen_wl21.py > proof/wl21.bend)
# tar t / the file walk, part wl21: wr MS for the size-0 kinds 54 50 51 52 49
# 53, one proof for both sources (wr.Rs).
#   MS<K>(rs, path.., t, z, B, inp.., hmk: mokm(Mm{H, []}), hiB: |ini(comps path)| <= B,
#     (49: hiL), I, hI, h8, eR, eS (the source's bytes, wkr), px: wkr PXR(rs, H, 3 + RP7.pc(H)))
#     : WR.MS(rs, Mm{H, []}, t, z, L21.c<K>(RP7.pc(H), B), B, ..),
#     H = Mh{path, K, mode, uid, gid, U64.zero(), mtime, ..} (size 0, no data).
#   Route: ls16 SP -> wkr HDK (hok := cgh HOKM, hp := ls20 HPM) -> wk8 MT<K>
#   at src(rs, base2, eof2) (same window) -> the look at WHead{(off + 512) +
#   padding(0)}: wkr LKE (53: wkr DFR first), INV by wkr INVP (pad 0), ls19
#   HT, 4 | t from the head's end; xq/xv through the kind's x (ls21's lemmas).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./cgh.bend as CGH
import ./ls3.bend as L3
import ./ls4.bend as L4
import ./ls13.bend as L13
import ./ls14.bend as L14
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls19.bend as L19
import ./ls20.bend as L20
import ./ls21.bend as L21
import ./ls23.bend as L23
import ./wks.bend as WKS
import ./wk8.bend as WK8
import ./wr.bend as WR
import ./wkr.bend as WKR
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/u64/u64.bend as U64
""")

def xfacts(K):
    """(hx2, v2, gbh) expressions"""
    hs3 = "Nt.lt.rw(L17.lstk(%s), Tar.lnat(%s), 1n+B, L17.STKW(x, g, kv, %s, k), hiB)" % (X3, PAR, PAR)
    xv3 = "L17.XV3(x, g, kv, %s, %s, k, B, (hon, (hg, hs)), %s)" % (TODO, PP, hs3)
    hx3 = "Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %s, %s, k), hx)" % (X3, TODO, PP)
    gb7 = "L21.GBC(x, %s, B, 7n, hs, hiB)" % PAR
    if K == "54":
        return hx3, xv3, gb7
    if K == "53":
        return hx3, xv3, "L21.GBC(x, %s, B, 5n, hs, hiB)" % PAR
    if K == "49":
        hx = "Equal.trans(Bool, L13.xq(L4.lkx(%s, %s, %s)), L13.xq(%s), True{}, L21.XQLKX(%s, %s, %s), %s)" % (LB, LB2, X3, X3, LB, LB2, X3, hx3)
        return hx, "L21.XVLKX(%s, %s, %s, B, %s)" % (LB, LB2, X3, xv3), "L21.GB49(x, %s, %s, L3.oyn(%s, k), B, hs, hiB, hiL)" % (PAR, LKC, TODO)
    if K == "50":
        hx = "Equal.trans(Bool, L13.xq(L4.bx(Tar.has_nul(link), %s)), L13.xq(%s), True{}, L21.XQB(Tar.has_nul(link), %s), %s)" % (X3, X3, X3, hx3)
        return hx, "L21.XVB(Tar.has_nul(link), %s, B, %s)" % (X3, xv3), gb7
    hx = ("Equal.trans(Bool, L13.xq(Tar.xs_bad(%s)), L13.xq(%s), True{}, L21.XQBAD(%s), Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L21.XQK(x, g, kv), hx))"
          % (XK, XK, XK, XK))
    v = "L21.XVBAD(%s, B, L21.XVK(x, g, kv, B, (hon, (hg, hs))))" % XK
    return hx, v, "Nt.le.refl(Nat.add(3n, 0n))"

# e2 (MT<K>'s turn, at the window as wk8 leaves it) up to the look
def E2(K):
    XS, NC, G, gbn = INFO[K]
    lke = "WKR.LKE(rs, f3, o3, T2, %s, n2, base2, eof2, %s, %s, inp, out, th, tr, mss, %s)" % (TT, XS, NC, LOG2(K))
    if K != "53":
        return "Equal.trans(Tar.Mt, Tar.m_steps(C2, %s), %s, %s, e2, %s)" % (XQT(K), NXT(K), LOOK2(K), lke)
    AKH = AK(K).replace("path, ", "path, 53, ", 1)
    MC = "Tar.Mc{Hd.Mh{%s}, [], Tar.lst(%s), %s, 0n, off, False{}, path, U64.zero(), U64.zero()}" % (AKH, CS, CS)
    DXS = "L4.dxs(L4.sdir(WR.ps(rs), %s, Tar.lst(%s)), %s, %s)" % (X1, CS, MC, X1)
    lam = ("y => Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{Tar.WHead{%s}, Arr.AR.toArr(T2), WKS.ssrc(%s, n2)}, y, False{}), "
           "CE3.mwy(%s, WR.ps(rs), inp, out, th, tr, mss, %s))") % (TT, SRC2, NC, LOG2(K))
    he = "L23.LHE(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
    ha = "L23.LHA(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
    return ("Equal.trans(Tar.Mt, Tar.m_steps(C2, %s), %s, %s, e2,\n"
            "                    Equal.trans(Tar.Mt, %s, %s, %s, Equal.cong(Tar.Xs, Tar.Mt, %s, %s, %s, WKR.DFR(rs, %s, Tar.lst(%s), %s, %s, %s)), %s))"
            % (XQT(K), NXT(K, DXS), LOOK2(K), NXT(K, DXS), NXT(K), LOOK2(K), lam, DXS, X1, X1, CS, MC, he, ha, lke))

for K in KS:
    XS, NC, G, gbn = INFO[K]
    GB = "%s(B)" % gbn
    R = "Nat.add(%s, 2n+3n)" % GB
    MTTK = "WK8.MTT%s(%s)" % (K, margs(K))
    hx2, v2, gbh = xfacts(K)
    pre = (P13, ENVP, PREP(K), LQP, XP(K), P2(K))
    # M3: after MT<K>
    body3 = """+e = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), %(LOOK0)s), Tar.m_steps(C2, %(XQT)s), %(LOOK2)s, L14.CH(C1, C2, %(LOOK0)s, %(XQT)s, e1),
  %(E2)s)
+fu = L19.FUEL(%(LW)s, %(LW2)s, %(LW3)s, %(CH)s, %(G)s, %(GB)s, 3n, fu1, fu2, %(gbh)s)
(Nat.add(C1, C2), (%(Q2)s, (e,
  (WKR.INVP(rs, f3, o3, T2, (off + 512 : U32), n2, base2, eof2, %(XS)s, %(NC)s, inp, U64.zero(), t, z, B, I, q2, eq2, hpf, hJ, htn, hN, tl,
     na2, ht2, Nat.add(qo, 128n), eqt, %(hx2)s, %(v2)s, eI, eR, eS),
   fu))))""" % dict(E2=E2(K), LOOK0=LOOK0, XQT=XQT(K), LOOK2=LOOK2(K), LW=LW, LW2=LW2, LW3=LW3, CH=CH(K), G=G, GB=GB, gbh=gbh, Q2=Q2(K),
                     XS=XS, NC=NC, hx2=hx2, v2=v2)
    w("""
# Kind %(K)s
# -------

def M3_%(K)s(%(pre)s, %(PW)s,
    +ht2: {Nat.is_lt(U32.to_nat(%(TT)s), 512n+U32.to_nat(n2)) == True{} : Bool}, +eqt: {U32.to_nat(%(TT)s) == %(DQ)s : Nat},
    r: %(MTTK)s)
    -> %(MST)s:
%(body)s
""" % dict(K=K, pre=", ".join(pre), PW=PW, TT=TT, DQ=DQ, MTTK=MTTK, MST=MST(K),
           body=unpack("r", ["+C2", "+f3", "+o3", "+e2", "+fu2"], body3, 2)))
    # M2W: open w
    body2 = """+eO = Equal.trans(Nat, %(O5N)s, Nat.add(U32.to_nat(off), 512n), %(DQ)s, RL52.OFFA(off, n2, 512, ho, hN),
  Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), %(DQ)s,
    Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
    Equal.sym(Nat, %(DQ)s, Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
+ea = RL43.EA((off + 512 : U32), n2, %(PAD)s, htn, hN, HDP.PADL(U64.zero()))
+eqt = Equal.trans(Nat, U32.to_nat(%(TT)s), Nat.add(%(O5N)s, %(PADN)s), %(DQ)s, ea,
  Equal.trans(Nat, Nat.add(%(O5N)s, %(PADN)s), Nat.add(%(DQ)s, %(PADN)s), %(DQ)s,
    Equal.cong(Nat, Nat, y => Nat.add(y, %(PADN)s), %(O5N)s, %(DQ)s, eO), Arr.C4.Nat.add_zero(%(DQ)s)))
+ht2 = L19.HT((off + 512 : U32), n2, %(PAD)s, ea, htn, HDP.PADL(U64.zero()))
+hR = L13.SND(%(CH)s, %(R)s, %(LW)s, %(LW2)s, hf, fu1)
+hL5 = L19.HLF(%(G)s, %(GB)s, 3n, %(LW2)s, %(gbh)s, hR)
+hL = Nt.le.lt(Nat.add(%(G)s, 2n), Nat.add(%(G)s, 2n+3n), %(LW2)s, Nt.add.le.r(%(G)s, 2n, 2n+3n, {==}), hL5)
+hr = Equal.trans(Bool, Tar.xs_root(%(XK)s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), L19.ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
M3_%(K)s(%(args)s, %(AW)s, ht2, eqt,
  WK8.MT%(K)s(%(margs)s, hr, L18.MLN(%(F)s, [], hmk), L18.MHD(%(F)s, [], hmk), {==}, hL))""" % dict(
        K=K, O5N=O5N, DQ=DQ, PAD=PAD, PADN=PADN, TT=TT, CH=CH(K), R=R, LW=LW, LW2=LW2, G=G, GB=GB, gbh=gbh, XK=XK,
        args=", ".join([A13, ENVA, PREA(K), LQA, XA, A2]), AW=AW, margs=margs(K), F=F(K))
    w("""
def M2W_%(K)s(%(pre)s,
    w: WKS.SWJ(%(SRC2)s, T2, (off + 512 : U32), n2, inp, %(Q)s))
    -> %(MST)s:
%(body)s
""" % dict(K=K, pre=", ".join(pre), SRC2=SRC2, Q=Q, MST=MST(K), body=unpack("w", ["+hpf", "+hJ", "+htn", "+hN", "tl"], body2, 2)))
    # M2: unpack MHTR
    MHTR = "WKR.MHTR(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, %s)" % (H(K), Q, CH(K))
    w("""
def M2_%(K)s(%(p13)s, %(env)s, %(prep)s, %(lqp)s, %(xp)s,
    r: %(MHTR)s)
    -> %(MST)s:
%(body)s
""" % dict(K=K, p13=P13, env=ENVP, prep=PREP(K), lqp=LQP, xp=XP(K), MHTR=MHTR, MST=MST(K),
           body=unpack("r", ["+C1", "+f2", "+o2", "+T2", "+n2", "+base2", "+eof2", "+off", "+g", "+kv", "+e1", "w", "+ho", "+na2",
                             ("+hq2", ("+q2", "+eq2")), ("+hqo", ("+qo", "+eqo")), "+fu1"],
                       "M2W_%s(%s, C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1, w)" % (K, ", ".join([A13, ENVA, PREA(K), LQA, XA])), 2)))
    # M1H / M1 / MS<K>
    S = "CE2.plain(Con{%s, t}, z)" % MM(K)
    HF = "+hf: {Nat.is_lt(%s, %s) == True{} : Bool}" % (C(K), LW)
    hdb = unpack("hk", ["m", "+eI", "+hx", ("v", ("+hon", "v1")), ("+hg", "+hs")][:0] or ["m", "r1"], "", 0) if False else None
    w("""
def M1H_%(K)s(%(p13)s, %(env)s, %(prep)s, %(lqp)s, %(HF)s,
    hk: WKR.HDKT(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %(H)s, %(Q)s, I, B))
    -> %(MST)s:
  match hk:
    case (m, r1):
      match r1:
        case (+eI, r2):
          match r2:
            case (+hx, v):
              match v:
                case (+hon, v1):
                  match v1:
                    case (+hg, +hs):
                      M2_%(K)s(%(args)s, m)

def M1_%(K)s(%(p13)s, %(env)s, %(prep)s, px: WKR.PXR(rs, %(H)s, 3n+%(HL)s),
    +q: L13.Lq, +log: List<&2, Fs.Xe>, i: WR.INV(rs, q, inp, %(S)s, B), +hf: {Nat.is_lt(%(C)s, L13.qlw(q)) == True{} : Bool})
    -> WR.MST(rs, %(MM)s, t, z, %(C)s, B, q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t0, +n, +base, +eof, +x, +k}:
      M1H_%(K)s(%(a13)s, %(enva)s, %(prea)s, f, o, T, t0, n, base, eof, x, k, log, hf,
        WKR.HDK(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %(S)s, %(Q)s, %(H)s, B, I, hI, h8,
          L16.SP(%(F)s, [], t, z), 1n+Lk.Bd(14n), {==}, CGH.HOKM(1n+Lk.Bd(14n), {==}, %(H)s, [], hmk), L18.MMOK(%(F)s, [], hmk), {==},
          L20.HPM(%(F)s, [], hmk), {==}, Arr.C4.Nat.up(32n, 1n), {==}, L13.FST(%(CH)s, %(R)s, %(LW)s, hf), eR, eS, px, i))

# the member step for a member of kind %(K)s (size 0)
def MS%(K)s(%(p13)s, %(env)s, %(prep)s, px: WKR.PXR(rs, %(H)s, 3n+%(HL)s))
    -> WR.MS(rs, %(MM)s, t, z, %(C)s, B, inp, out, th, tr, mss):
  q => log => i => hf => M1_%(K)s(%(a13)s, %(enva)s, %(prea)s, px, q, log, i, hf)
""" % dict(K=K, p13=P13, env=ENVP, prep=PREP(K), lqp=LQP, HF=HF, H=H(K), HL=HL(K), S=S, C=C(K), MM=MM(K), Q=Q, F=F(K), CH=CH(K), R=R, LW=LW,
           MST=MST(K), args=", ".join([A13, ENVA, PREA(K), LQA, XA]), a13=A13, enva=ENVA, prea=PREA(K)))

sys.stdout.write("".join(out))
