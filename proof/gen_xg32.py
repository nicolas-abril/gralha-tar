#!/usr/bin/env python3
# python3 proof/gen_xg32.py [K..] > proof/xg32.bend   (run from bend2-tar-demo)
# bridge-xgz 11, layer 32: xg21 LGMS for the size-0 kinds over the gzip'd
# standard input (ls21 MS<K>'s twins, now wl21's).
import os, sys

KS = sys.argv[1:] or ["54", "50", "51", "52", "49", "53"]

# The size-0 kinds' data and x facts (once gen_ls21.py's; ls21 now keeps
# only the costs and x lemmas, wl21 the steps over wr.Rs)
A13 = "path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min"
P13 = ("+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, "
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
            "+hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}") % MM(K)
def PREA(K): return "hmk, hiB, hiL, hI, h8" if K == "49" else "hmk, hiB, hI, h8"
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
    "54": (X1, "L3.oyn(%s, k)" % TODO, GW("7n"), "gb7"),
    "50": ("L4.bx(Tar.has_nul(link), %s)" % X1, "L3.oyn(%s, k)" % TODO, GW("7n"), "gb7"),
    "51": ("Tar.xs_bad(%s)" % XK, "k", "Nat.add(3n, 0n)", "gb3"),
    "52": ("Tar.xs_bad(%s)" % XK, "k", "Nat.add(3n, 0n)", "gb3"),
    "49": ("L4.lkx(%s, %s, %s)" % (LB, LB2, X1), "L4.lkn2(%s, %s, %s, L3.oyn(%s, k))" % (LB, LB2, LKC, TODO), G49, "gb49"),
    "53": (X1, "L3.oyn(%s, k)" % TODO, GW("5n"), "gb5"),
}
def AK(K):
    return ("path, (mode .&. 4095 : U32), uid, gid, U64.zero(), mtime, Hd.pick(M.needm(%s), ns, 0), uname, gname, link, "
            "Hd.pick(Hd.is_dev(%s), maj, 0), Hd.pick(Hd.is_dev(%s), min, 0)") % (H(K), K, K)
def margs(K):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, f2, o2, T2, n2, base2, eof2, \"/dev/stdin\", k, L12.ps0(), "
            "inp, out, th, tr, mss, log") % (AK(K), TODO, CS, CS, PP, XK)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
LOOK0 = "L13.look(%s, inp, out, th, tr, mss, log)" % Q0
TT = "((off + 512 : U32) + %s : U32)" % PAD
def Q2(K):
    XS, NC, G, gbn = INFO[K]
    return "L13.Lq{f3, o3, T2, %s, n2, base2, eof2, %s, %s}" % (TT, XS, NC)
def LOOK2(K): return "L13.look(%s, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2(K), MM(K))
def C(K): return "c%s(%s, B)" % (K, HL(K))
def MST(K): return "L13.MST(%s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM(K), C(K), Q0)
def XQT(K):
    return ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, \"/dev/stdin\"}, f2, o2, x, False{}, off, n2, g, kv), "
            "CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log))") % H(K)
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
def XP(K):
    return ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
            "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C(K), LW)
XA = "hx, hon, hg, hs, hf"
def P2(K):
    return ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
            "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
            "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +na2: {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
            "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT(K), LW, CH(K), LW2)
A2 = "C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1"
O5N = "U32.to_nat((off + 512 : U32))"
DQ = "RL41.dd(Nat.add(qo, 128n))"

def xfacts(K):
    """(hx2, v2, gbh) expressions"""
    hs3 = "Nt.lt.rw(L17.lstk(%s), Tar.lnat(%s), 1n+B, L17.STKW(x, g, kv, %s, k), hiB)" % (X3, PAR, PAR)
    xv3 = "L17.XV3(x, g, kv, %s, %s, k, B, (hon, (hg, hs)), %s)" % (TODO, PP, hs3)
    hx3 = "Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %s, %s, k), hx)" % (X3, TODO, PP)
    gb7 = "GBC(x, %s, B, 7n, hs, hiB)" % PAR
    if K == "54":
        return hx3, xv3, gb7
    if K == "53":
        return hx3, xv3, "GBC(x, %s, B, 5n, hs, hiB)" % PAR
    if K == "49":
        hx = "Equal.trans(Bool, L13.xq(L4.lkx(%s, %s, %s)), L13.xq(%s), True{}, XQLKX(%s, %s, %s), %s)" % (LB, LB2, X3, X3, LB, LB2, X3, hx3)
        return hx, "XVLKX(%s, %s, %s, B, %s)" % (LB, LB2, X3, xv3), "GB49(x, %s, %s, L3.oyn(%s, k), B, hs, hiB, hiL)" % (PAR, LKC, TODO)
    if K == "50":
        hx = "Equal.trans(Bool, L13.xq(L4.bx(Tar.has_nul(link), %s)), L13.xq(%s), True{}, XQB(Tar.has_nul(link), %s), %s)" % (X3, X3, X3, hx3)
        return hx, "XVB(Tar.has_nul(link), %s, B, %s)" % (X3, xv3), gb7
    hx = ("Equal.trans(Bool, L13.xq(Tar.xs_bad(%s)), L13.xq(%s), True{}, XQBAD(%s), Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, XQK(x, g, kv), hx))"
          % (XK, XK, XK, XK))
    v = "XVBAD(%s, B, XVK(x, g, kv, B, (hon, (hg, hs))))" % XK
    return hx, v, "Nt.le.refl(Nat.add(3n, 0n))"


LU = "List<&2, U32>"
IP = "Tar.in_fd()"
REST = "BL.app(BL.zeros(%s), CE2.plain(t, zz))" % PADN
Q = REST
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
ENVP = ("+t: List<&2, CE1.Mm>, +zz: Nat, +B: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "t, zz, B, z, D, out, th, tr, mss"
def PREP(K):
    hil = "+hiL: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(link))), 1n+B) == True{} : Bool}, " if K == "49" else ""
    return ("+hmk: {CE21.mokm(%s) == True{} : Bool}, "
            "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, " + hil +
            "+hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}, +hzz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, "
            "+gzv: Gz.Gzip<z, D>, +A: Nat, +eA: {A == Nat.add(Nat.add(%s, %s), 1n+%s) : Nat}") % (MM(K), BM, BM, BM)
def PREA(K): return "hmk, hiB, hiL, hI, hzz, gzv, A, eA" if K == "49" else "hmk, hiB, hI, hzz, gzv, A, eA"
def CH(K): return "3n+%s" % HL(K)
def GBN(K): return "L21.%s(B)" % INFO[K][3]
def COST(K): return "cz%s(%s, B)" % (K, HL(K))
TT = "((off + 512 : U32) + %s : U32)" % PAD
S0P = "(off + 512 : U32)"
LOOK0 = ("Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t0}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, %s}}, x, False{}), "
         "CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log))") % IP
def XQT(K):
    return ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, eof2, %s}, f2, o2, x, False{}, off, n2, g, kv), "
            "Tar.Mw{RP6.oqc(RP6.OCY{k}), L12.ps0(), z, out, th, tr, mss, log})") % (H(K), IP)
def LOOKX(K, xs):
    NC = INFO[K][1]
    return ("Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{Tar.WHead{%s}, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, eof2, %s}}, %s, False{}), "
            "CE3.mwy(%s, L12.ps0(), z, out, th, tr, mss, Con{CE1.rd(%s), log}))") % (TT, IP, xs, NC, MM(K))
def LOOK2(K): return LOOKX(K, INFO[K][0])
def Q2(K):
    XS, NC = INFO[K][0], INFO[K][1]
    return "XG21.Lz{f3, o3, T2, %s, n2, b2, eof2, c2, %s, %s}" % (TT, XS, NC)
POT0 = "Nat.add(Nat.add(c, c), RL29.lw(f, o))"
POT2 = "Nat.add(Nat.add(c2, c2), RL29.lw(f2, o2))"
POT3 = "Nat.add(Nat.add(c2, c2), RL29.lw(f3, o3))"
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +b: U64.U64, +eof: Bool, -gs: Rr.Gs, +c: Nat, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, b, eof, gs, c, x, k, log"
QL = "XG21.Lz{f, o, T, t0, n, b, eof, c, x, k}"
def MST(K): return "XG21.LGMST(%s, t, zz, %s, B, %s, gs, log, z, D, out, th, tr, mss)" % (MM(K), COST(K), QL)
def XP(K):
    return ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
            "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(%s, A), %s) == True{} : Bool}") % (COST(K), POT0)
XA = "hx, hon, hg, hs, hf"
def margs(K):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, f2, o2, T2, n2, eof2, gs2, %s, k, L12.ps0(), "
            "z, out, th, tr, mss, log") % (AK(K), TODO, CS, CS, PP, XK, IP)
def P2(K):
    return ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
            "e1: XG4.SE(C1, %s, %s), +q2: Nat, +eq2: {U64.to_nat(b2) == RL41.dd(q2) : Nat}, +qo: Nat, "
            "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT(K), POT0, CH(K), POT2)
A2 = "C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, q2, eq2, qo, fu1"
GQ2 = "XG3.GQ<False{}, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, b2, c2>"

out = []
w = out.append
w("""# GENERATED by proof/gen_xg32.py (python3 proof/gen_xg32.py > proof/xg32.bend)
# bridge-xgz 11, layer 32: xg21 LGMS for the size-0 kinds 54 50 51 52 49 53
# over the gzip'd standard input, tar t (ls21 MS<K>'s twins).
#   LGMS<K>(path.., t, zz, B, z, D, out, th, tr, mss, hmk: mokm(Mm{H, []}),
#     hiB: |ini(comps path)| <= B, [49: hiL: |ini(comps link)| <= B], hI: |D| < 2^64,
#     hzz: |z| < 2^64, gzv: Gzip<z, D>, A, eA, px: XG26.PXZ(H, Q, 3 + RP7.pc(H),
#     False, Tar.in_fd(), z, z, D, out, th))
#     : XG21.LGMS(Mm{H, []}, t, zz, cz<K>(RP7.pc(H), B), A, B, z, D, out, th, tr, mss),
#     H = Mh{path, K, mode, uid, gid, U64.zero(), mtime, ..}, Q = zeros(padding(0)) ++ plain(t, zz),
#     cz<K>(P, B) = (3 + P) + (gb<K>(B) + (2 + 3)) (ls21's gb<K>).
#   Route: LGINV opened; ls16 SP; xg26 HXZF (N, ok := cgh HOKM, hl := ls20
#   HPM); xg8 GLK at off + 512 (rl52 OFFA; ls17 EA with padding(0)); XQE's
#   turn == xg31's S0 by computation; xg31 MTZ<K> (the same window and
#   reader state); the look at WHead{(off + 512) + padding(0)}: LGINV
#   (drop by rl43 DD + ls16 DPZ, 4 | t from the head's end, ls21's x
#   facts; 53: ls12 DEFER0 by DXZ); fuel by xg30 HLZ2 + xg27 LWB2 (MTZ's
#   hL) and FU0 + xg30 FUELZ2.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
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
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls20.bend as L20
import ./ls19.bend as L19
import ./ls21.bend as L21
import ./ls23.bend as L23
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg8.bend as XG8
import ./xg21.bend as XG21
import ./xg25.bend as XG25
import ./xg26.bend as XG26
import ./xg27.bend as XG27
import ./xg30.bend as XG30
import ./xg31.bend as XG31
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/u64/u64.bend as U64

# Fuel
# ----

# l2 < G + (3 + l3): cc + l2 <= G + (3 + (cc + l3))
def FU0(+cc: Nat, +l2: Nat, +l3: Nat, +G: Nat, +fu2: {Nat.is_lt(l2, Nat.add(G, 3n+l3)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(cc, l2), 1n+Nat.add(G, Nat.add(3n, Nat.add(cc, l3)))) == True{} : Bool}:
  +h1 = Nt.lt.addl(cc, l2, Nat.add(G, 3n+l3), fu2)
  +e1 = Equal.trans(Nat, Nat.add(cc, Nat.add(G, 3n+l3)), Nat.add(Nat.add(cc, G), 3n+l3), Nat.add(G, Nat.add(cc, 3n+l3)),
    Equal.sym(Nat, Nat.add(Nat.add(cc, G), 3n+l3), Nat.add(cc, Nat.add(G, 3n+l3)), Arr.C4.Nat.add_assoc(cc, G, 3n+l3)),
    Equal.trans(Nat, Nat.add(Nat.add(cc, G), 3n+l3), Nat.add(Nat.add(G, cc), 3n+l3), Nat.add(G, Nat.add(cc, 3n+l3)),
      Equal.cong(Nat, Nat, y => Nat.add(y, 3n+l3), Nat.add(cc, G), Nat.add(G, cc), Arr.C4.Nat.add_comm(cc, G)), Arr.C4.Nat.add_assoc(G, cc, 3n+l3)))
  +e2 = Equal.trans(Nat, Nat.add(cc, 3n+l3), Nat.add(3n+l3, cc), 3n+Nat.add(cc, l3), Arr.C4.Nat.add_comm(cc, 3n+l3),
    Equal.cong(Nat, Nat, y => 3n+y, Nat.add(l3, cc), Nat.add(cc, l3), Arr.C4.Nat.add_comm(l3, cc)))
  +e = Equal.trans(Nat, Nat.add(cc, Nat.add(G, 3n+l3)), Nat.add(G, Nat.add(cc, 3n+l3)), Nat.add(G, 3n+Nat.add(cc, l3)), e1,
    Equal.cong(Nat, Nat, y => Nat.add(G, y), Nat.add(cc, 3n+l3), 3n+Nat.add(cc, l3), e2))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(cc, l2), Nat.add(G, 3n+Nat.add(cc, l3))), Nat.is_lt(Nat.add(cc, l2), Nat.add(cc, Nat.add(G, 3n+l3))), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(Nat.add(cc, l2), y), Nat.add(G, 3n+Nat.add(cc, l3)), Nat.add(cc, Nat.add(G, 3n+l3)), Equal.sym(Nat, Nat.add(cc, Nat.add(G, 3n+l3)), Nat.add(G, 3n+Nat.add(cc, l3)), e)), h1)
  Nt.lt.le1(Nat.add(cc, l2), Nat.add(G, 3n+Nat.add(cc, l3)), h2)
""")
for K in KS:
    w("""
# Exported: kind %s's cost over the gzip source
def cz%s(+P: Nat, +B: Nat) -> Nat:
  Nat.add(3n+P, Nat.add(L21.%s(B), 2n+3n))
""" % (K, K, INFO[K][3]))

for K in KS:
    XS, NC, G, gbn = INFO[K]
    GB = GBN(K)
    hx2, v2, gbh = xfacts(K)
    hx2 = hx2.replace("XQBAD(", "L21.XQBAD(").replace("XQB(", "L21.XQB(").replace("XQK(", "L21.XQK(").replace("XQLKX(", "L21.XQLKX(").replace("L21.L21.", "L21.")
    v2 = v2.replace("XVBAD(", "L21.XVBAD(").replace("XVB(", "L21.XVB(").replace("XVK(", "L21.XVK(").replace("XVLKX(", "L21.XVLKX(").replace("L21.L21.", "L21.")
    gbh = gbh.replace("GBC(", "L21.GBC(").replace("GB49(", "L21.GB49(")
    pre = ", ".join((P13, ENVP, PREP(K), LQP, XP(K), P2(K)))
    args = ", ".join((A13, ENVA, PREA(K), LQA, XA, A2))
    MTT = "XG31.MTZT%s(%s)" % (K, margs(K))
    if K == "53":
        AKH = AK(K).replace("path, ", "path, 53, ", 1)
        MC = "Tar.Mc{Hd.Mh{%s}, [], Tar.lst(%s), %s, 0n, off, False{}, path, U64.zero(), U64.zero()}" % (AKH, CS, CS)
        DXS = "L4.dxs(L4.sdir(L12.ps0(), %s, Tar.lst(%s)), %s, %s)" % (X1, CS, MC, X1)
        he = "L23.LHE(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
        ha = "L23.LHA(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
        w("""
# kind 53: the directory's deferred record is dropped (ls12 DEFER0) at the next look
def DXZ(%s, +hmk: {CE21.mokm(%s) == True{} : Bool}, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, -gs2: Rr.Gs, +f2: Nat, +o2: U64.U64, +x: Tar.Xs, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, +k: U32, +log: List<&2, Fs.Xe>,
    +C2: Nat, +f3: Nat, +o3: U64.U64, s: XG4.SE(C2, %s, %s)) -> XG4.SE(C2, %s, %s):
  %%L12.DEFER0(%s, Tar.lst(%s), %s, %s, %s) : XG4.SE(C2, %s, %s)
  s
""" % (", ".join((P13, ENVP)), MM(K), XQT(K), LOOKX(K, DXS), XQT(K), LOOK2(K), X1, CS, MC, he, ha, XQT(K), LOOKX(K, "_")))
        se2 = "DXZ(%s, %s, hmk, T2, n2, eof2, gs2, f2, o2, x, off, g, kv, k, log, C2, f3, o3, se2)" % (A13, ENVA)
    else:
        se2 = "se2"
    w("""
# Kind %(K)s
# -------

def K4_%(K)s(%(pre)s,
    gq2: %(GQ2)s, +hSP: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), U32.to_nat(%(TT)s))) == CE2.plain(t, zz) : %(LU)s},
    +eqt: {U32.to_nat(%(TT)s) == %(DQ)s : Nat},
    r: %(MTT)s)
    -> %(MST)s:
  match r:
    case (+C2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (se2, +fu2):
                  +fu = XG30.FUELZ2(%(POT0)s, %(POT2)s, %(POT3)s, %(CH)s, %(G)s, %(GB)s, 3n, fu1,
                    FU0(Nat.add(c2, c2), RL29.lw(f2, o2), RL29.lw(f3, o3), %(G)s, fu2), %(gbh)s)
                  (Nat.add(C1, C2), (%(Q2)s, (gs2, (XG4.SEC(C1, C2, %(LOOK0)s, %(XQT)s, %(LOOK2)s, e1, %(se2)s),
                    ((gq2, (hSP, ((q2, eq2), ((Nat.add(qo, 128n), eqt), (%(hx2)s, %(v2)s))))), fu)))))
""" % dict(K=K, pre=pre, GQ2=GQ2, TT=TT, LU=LU, DQ=DQ, MTT=MTT, MST=MST(K), POT0=POT0, POT2=POT2, POT3=POT3, CH=CH(K), G=G, GB=GB,
           gbh=gbh, Q2=Q2(K), LOOK0=LOOK0, XQT=XQT(K), LOOK2=LOOK2(K), se2=se2, hx2=hx2, v2=v2))
    P3 = pre.replace(", +fu1:", ", +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, +hQ: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))) == %s : %s}, "
                     "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +fu1:" % (Q, LU))
    A3 = args.replace(", fu1", ", eqo, hQ, ho, fu1")
    DS0 = "List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), %s))" % O5N
    w("""
def K3_%(K)s(%(P3)s,
    p: XG8.GLT(False{}, z, D, T2, %(S0P)s, n2, eof2, gs2, b2, c2))
    -> %(MST)s:
  match p:
    case (sj, p1):
      match sj:
        case (+hp2, j1):
          match j1:
            case (+hJ2, j2):
              match j2:
                case (+hN2, j3):
                  match p1:
                    case (+hm2, gq2):
                      +e5 = RL52.OFFA(off, n2, 512, ho, hN2)
                      +eD = Equal.cong(Nat, %(LU)s, y => List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), y)), %(O5N)s, Nat.add(U32.to_nat(off), 512n), e5)
                      +hSQ = Equal.trans(%(LU)s, %(DS0)s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))), %(Q)s, eD, hQ)
                      +htnm = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n2), %(O5N)s), Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(n2), y), %(O5N)s, Nat.add(U32.to_nat(off), 512n), e5), ho)
                      +eO = Equal.trans(Nat, %(O5N)s, Nat.add(U32.to_nat(off), 512n), %(DQ)s, e5,
                        Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), %(DQ)s,
                          Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                          Equal.sym(Nat, %(DQ)s, Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                      +ea = RL43.EA(%(S0P)s, n2, %(PAD)s, htnm, hN2, HDP.PADL(U64.zero()))
                      +eqt = Equal.trans(Nat, U32.to_nat(%(TT)s), Nat.add(%(O5N)s, %(PADN)s), %(DQ)s, ea,
                        Equal.trans(Nat, Nat.add(%(O5N)s, %(PADN)s), Nat.add(%(DQ)s, %(PADN)s), %(DQ)s,
                          Equal.cong(Nat, Nat, y => Nat.add(y, %(PADN)s), %(O5N)s, %(DQ)s, eO), Arr.C4.Nat.add_zero(%(DQ)s)))
                      +eb = Equal.trans(Nat, Nat.add(U64.to_nat(b2), U32.to_nat(%(TT)s)), Nat.add(U64.to_nat(b2), Nat.add(%(O5N)s, %(PADN)s)), Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s),
                        Equal.cong(Nat, Nat, y => Nat.add(U64.to_nat(b2), y), U32.to_nat(%(TT)s), Nat.add(%(O5N)s, %(PADN)s), ea),
                        Equal.sym(Nat, Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s), Nat.add(U64.to_nat(b2), Nat.add(%(O5N)s, %(PADN)s)), Arr.C4.Nat.add_assoc(U64.to_nat(b2), %(O5N)s, %(PADN)s)))
                      +hSP = Equal.trans(%(LU)s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), U32.to_nat(%(TT)s))), List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s)), CE2.plain(t, zz),
                        Equal.cong(Nat, %(LU)s, y => List.drop(&2, U32, D, y), Nat.add(U64.to_nat(b2), U32.to_nat(%(TT)s)), Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s), eb),
                        Equal.trans(%(LU)s, List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s)), List.drop(&2, U32, %(DS0)s, %(PADN)s), CE2.plain(t, zz),
                          Equal.sym(%(LU)s, List.drop(&2, U32, %(DS0)s, %(PADN)s), List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s)), RL43.DD(D, Nat.add(U64.to_nat(b2), %(O5N)s), %(PADN)s)),
                          Equal.trans(%(LU)s, List.drop(&2, U32, %(DS0)s, %(PADN)s), List.drop(&2, U32, %(Q)s, %(PADN)s), CE2.plain(t, zz),
                            Equal.cong(%(LU)s, %(LU)s, y => List.drop(&2, U32, y, %(PADN)s), %(DS0)s, %(Q)s, hSQ), L16.DPZ(%(PADN)s, CE2.plain(t, zz)))))
                      +h5 = XG30.HLZ2(%(POT0)s, %(POT2)s, %(CH)s, %(G)s, %(GB)s, 2n+3n, A, hf, fu1, %(gbh)s)
                      +h6 = XG27.LWK(%(BM)s, Nat.add(%(G)s, 2n+3n), RL29.lw(f2, o2), XG27.LWB2(A, %(BM)s, c2, RL29.lw(f2, o2), Nat.add(%(G)s, 2n+3n), eA, h5, hm2))
                      +hL = Nt.le.lt(Nat.add(%(G)s, 2n), Nat.add(%(G)s, 2n+3n), RL29.lw(f2, o2), Nt.add.le.r(%(G)s, 2n, 2n+3n, {==}), h6)
                      +hr = Equal.trans(Bool, Tar.xs_root(%(XK)s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), L19.ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
                      K4_%(K)s(%(args)s, gq2, hSP, eqt,
                        XG31.MTZ%(K)s(%(margs)s, hr, L18.MLN(%(F)s, [], hmk), L18.MHD(%(F)s, [], hmk), {==}, hL))
""" % dict(K=K, P3=P3, S0P=S0P, MST=MST(K), LU=LU, O5N=O5N, DS0=DS0, Q=Q, DQ=DQ, PAD=PAD, PADN=PADN, TT=TT, POT0=POT0, POT2=POT2,
           CH=CH(K), G=G, GB=GB, gbh=gbh, BM=BM, XK=XK, args=args, margs=margs(K), F=F(K)))
    HXZ = ("XG25.HXZ(f, o, T, t0, n, eof, gs, b, c, False{}, %s, x, False{}, RP6.oqc(RP6.OCY{k}), L12.ps0(), z, z, D, out, th, tr, mss, log, %s, %s, %s)"
           % (IP, H(K), Q, CH(K)))
    pre1 = ", ".join((P13, ENVP, PREP(K), LQP, XP(K)))
    args1 = ", ".join((A13, ENVA, PREA(K), LQA, XA))
    w("""
def K2_%(K)s(%(pre1)s,
    r: %(HXZ)s)
    -> %(MST)s:
  match r:
    case (+C1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+T2, r4):
                  match r4:
                    case (+n2, r5):
                      match r5:
                        case (+eof2, r6):
                          match r6:
                            case (gs2, r7):
                              match r7:
                                case (+b2, r8):
                                  match r8:
                                    case (+c2, r9):
                                      match r9:
                                        case (+off, r10):
                                          match r10:
                                            case (+g, r11):
                                              match r11:
                                                case (+kv, r12):
                                                  match r12:
                                                    case (e1, r13):
                                                      match r13:
                                                        case (gq, r14):
                                                          match r14:
                                                            case (+hQ, r15):
                                                              match r15:
                                                                case (+ho, r16):
                                                                  match r16:
                                                                    case (hq, r17):
                                                                      match hq:
                                                                        case (+q2, +eq2):
                                                                          match r17:
                                                                            case (hqo, +fu1):
                                                                              match hqo:
                                                                                case (+qo, +eqo):
                                                                                  K3_%(K)s(%(args1)s, C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, q2, eq2, qo, eqo, hQ, ho, fu1,
                                                                                    XG8.GLK(False{}, z, D, gzv, T2, %(S0P)s, n2, eof2, gs2, b2, c2, gq, q2, eq2))
""" % dict(K=K, pre1=pre1, HXZ=HXZ, MST=MST(K), args1=args1, S0P=S0P))
    S = "CE2.plain(Con{%s, t}, zz)" % MM(K)
    PX = "px: XG26.PXZ(%s, %s, %s, False{}, %s, z, z, D, out, th)" % (H(K), Q, CH(K), IP)
    w("""
def K1_%(K)s(%(p13)s, %(env)s, %(prep)s, %(PX)s,
    +q: XG21.Lz, gs: Rr.Gs, +log: List<&2, Fs.Xe>, i: XG21.LGINV(q, gs, z, D, %(S)s, B), +hf: {Nat.is_lt(Nat.add(%(C)s, A), XG21.lpot(q)) == True{} : Bool})
    -> XG21.LGMST(%(MM)s, t, zz, %(C)s, B, q, gs, log, z, D, out, th, tr, mss):
  match q:
    case XG21.Lz{+f, +o, +T, +t0, +n, +b, +eof, +c, +x, +k}:
      match i:
        case (g, i1):
          match i1:
            case (+hS, i2):
              match i2:
                case (hqb, i3):
                  match hqb:
                    case (+qb, +eb):
                      match i3:
                        case (hqt, i4):
                          match hqt:
                            case (+qt, +et):
                              match i4:
                                case (+hx, v):
                                  match v:
                                    case (+hon, v1):
                                      match v1:
                                        case (+hg, +hs):
                                          K2_%(K)s(%(args1)s,
                                            XG26.HXZF(f, o, t0, T, n, eof, gs, b, c, False{}, %(IP)s, x, False{}, RP6.OCY{k}, L12.ps0(), z, z, D, out, th, tr, mss, log, %(H)s, %(Q)s,
                                              gzv, hzz, {==}, {==}, hI, g, qb, eb, qt, et,
                                              Equal.trans(%(LU)s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t0))), %(S)s, BL.app(BL.str_bytes(Hd.head(%(H)s)), %(Q)s), hS, L16.SP(%(F)s, [], t, zz)),
                                              1n+Lk.Bd(14n), {==}, CGH.HOKM(1n+Lk.Bd(14n), {==}, %(H)s, [], hmk), L18.MMOK(%(F)s, [], hmk), {==}, L20.HPM(%(F)s, [], hmk), {==}, hon, hg,
                                              Arr.C4.Nat.up(32n, 1n), {==}, A, eA, %(CH)s, {==}, px,
                                              XG30.HFH(%(CH)s, Nat.add(%(GB)s, 2n+3n), A, %(POT0)s, hf)))

# Exported: the member step for a member of kind %(K)s (size 0) over the gzip'd standard input
def LGMS%(K)s(%(p13)s, %(env)s, %(prep)s, %(PX)s)
    -> XG21.LGMS(%(MM)s, t, zz, %(C)s, A, B, z, D, out, th, tr, mss):
  +q => gs => +log => i => +hf => K1_%(K)s(%(a13)s, %(enva)s, %(prea)s, px, q, gs, log, i, hf)
""" % dict(K=K, p13=P13, env=ENVP, prep=PREP(K), PX=PX, S=S, C=COST(K), MM=MM(K), args1=args1, IP=IP, H=H(K), Q=Q, LU=LU, F=F(K),
           CH=CH(K), GB=GB, POT0=POT0, a13=A13, enva=ENVA, prea=PREA(K)))

sys.stdout.write("".join(out))
