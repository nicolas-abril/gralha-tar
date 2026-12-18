#!/usr/bin/env python3
# python3 proof/gen_wl19.py > proof/wl19.bend   (run from bend2-tar-demo)
# The walk, part wl19: wr MS for a regular member (kind 48), over wr.Rs.
import sys

F13 = "path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
A13 = "rs, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
P13 = ("+rs: WR.Rs, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, "
       "+uname: String, +gname: String, +link: String, +maj: U32, +min: U32")
H = "Hd.Mh{%s}" % F13
MM = "CE1.Mm{%s, d}" % H
PAD = "Ustar.padding(size)"
PADN = "U32.to_nat(%s)" % PAD
REST = "BL.app(BL.zeros(%s), CE2.plain(t, z))" % PADN
Q = "BL.app(d, %s)" % REST
S = "CE2.plain(Con{%s, t}, z)" % MM
ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "d, t, z, B, inp, out, th, tr, mss"
PREP = ("+hmk: {CE21.mokm(%s) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {UT.h_okn(N, %s) == True{} : Bool}, "
        "+hp: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, "
        "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, "
        "+I: List<&2, U32>, +hI: {Nat.is_lt(List.length(&2, U32, I), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(I) == I : List<&2, U32>}, "
        "+eR: {WKR.rab(rs, inp) == I : List<&2, U32>}, +eS: {WKR.rsl(rs, I) == List.length(&2, U32, I) : Nat}, "
        "+U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}") % (MM, H)
PREA = "hmk, N, eN, hok, hp, hiB, I, hI, h8, eR, eS, U, eU"
HL = "RP7.pc(%s)" % H
CH = "Nat.add(4n, 3n+%s)" % HL
K = "L8.k5(Nat.add(2n, Nat.double(U64.to_nat(size))))"
GBB = "L19.gb(B)"
R = "Nat.add(%s, 2n+%s)" % (GBB, K)
C48 = "L19.c48(%s, B, size)" % HL
CS = "Tar.comps(path)"
PAR = "Tar.ini(%s)" % CS
CMX = "L17.cm(x, %s)" % PAR
TODO = "Tar.ldrop(%s, %s)" % (CMX, PAR)
PP = "Tar.lnat(Tar.ldrop(%s, L17.nms(x)))" % CMX
G = "Nat.add(Nat.double(%s), Nat.add(Nat.double(List.length(&2, String, %s)), Nat.add(5n, 0n)))" % (PP, TODO)
XK = "RL51.xk(x, g, kv)"
A48 = ("path, (mode .&. 4095 : U32), uid, gid, size, mtime, Hd.pick(M.needm(%s), ns, 0), uname, gname, link, "
       "Hd.pick(Hd.is_dev(48), maj, 0), Hd.pick(Hd.is_dev(48), min, 0)") % H
def mtargs(T, n, base, qa, eof, f, o):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, %s, %s, %s, %s, WKR.src(rs, %s, %s), %s, k, WR.ps(rs), "
            "inp, out, th, tr, mss, log, d, %s") % (A48, TODO, CS, CS, PP, XK, f, o, T, n, base, eof, qa, REST)
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
X3 = "L17.x3(x, g, kv, %s, %s, k)" % (TODO, PP)
K3 = "(L3.oyn(%s, k) + 1 : U32)" % TODO
Q2 = "L13.Lq{f3, o3, T3, (t3 + %s : U32), n3, base3, WKS.seof(WKR.src(rs, base3, eof3), n3), %s, %s}" % (PAD, X3, K3)
XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), WKS.ssrc(WKR.src(rs, base2, eof2), n2), f2, o2, x, False{}, off, n2, g, kv), "
       "CE3.mwy(k, WR.ps(rs), inp, out, th, tr, mss, log))") % H
LOOK0 = "WR.look(rs, %s, inp, out, th, tr, mss, log)" % Q0
LOOK2 = "WR.look(rs, %s, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2, MM)
MST = "WR.MST(rs, %s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM, C48, Q0)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
XP = ("+eI: {inp == I : List<&2, U32>}, +hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
      "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C48, LW)
XA = "eI, hx, hon, hg, hs, hf"
P2 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
      "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
      "+w1: {Nat.add(Nat.add(U64.to_nat(base2), U32.to_nat((off + 512 : U32))), List.length(&2, U32, %s)) == List.length(&2, U32, inp) : Nat}, "
      "+eO: {U32.to_nat((off + 512 : U32)) == RL41.dd(Nat.add(qo, 128n)) : Nat}, "
      "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT, Q, LW, CH, LW2)
A2 = "C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1"
QP = "Pk.q4(Nat.add(U64.to_nat(size), %s))" % PADN
QT2 = "Nat.sub(Nat.add(Nat.add(q2, Nat.add(qo, 128n)), %s), qa3)" % QP

def dd(x): return "RL41.dd(%s)" % x
LQ = "List.length(&2, U32, %s)" % Q
LD = "List.length(&2, U32, d)"
LR = "List.length(&2, U32, %s)" % REST
LI = "List.length(&2, U32, inp)"
B2N = "U64.to_nat(base2)"
O5N = "U32.to_nat((off + 512 : U32))"


NXT = ("Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{Tar.WHead{(t3 + %s : U32)}, Arr.AR.toArr(T3), WKS.ssrc(WKS.snext(WKR.src(rs, base2, eof2), base3, eof3), n3)}, %s, False{}), "
       "CE3.mwy(%s, WR.ps(rs), inp, out, th, tr, mss, Con{CE1.rd(%s), log}))") % (PAD, X3, K3, MM)

out = []
w = out.append

def unpack(var, names, body, ind):
    pad = " " * ind
    lines = []
    cur = var
    k = 0
    i = 0
    while i < len(names):
        nm = names[i]
        if i == len(names) - 2:
            a, b = names[i], names[i + 1]
            lines.append(pad + "match %s:" % cur)
            lines.append(pad + "  case (%s, %s):" % (a if not isinstance(a, tuple) else a[0], b))
            pad += "    "
            if isinstance(a, tuple):
                lines.append(pad + "match %s:" % a[0].lstrip("+"))
                lines.append(pad + "  case (%s, %s):" % a[1])
                pad += "    "
            break
        k += 1
        nxt = "%s_%d" % (var, k)
        lines.append(pad + "match %s:" % cur)
        lines.append(pad + "  case (%s, %s):" % (nm if not isinstance(nm, tuple) else nm[0], nxt))
        pad += "    "
        if isinstance(nm, tuple):
            lines.append(pad + "match %s:" % nm[0].lstrip("+"))
            lines.append(pad + "  case (%s, %s):" % nm[1])
            pad += "    "
        cur = nxt
        i += 1
    for l in body.split("\n"):
        lines.append(pad + l)
    return "\n".join(lines)

HPX = "px: WKR.PXR(rs, %s, 3n+%s)" % (H, HL)

w("""# GENERATED by proof/gen_wl19.py (python3 proof/gen_wl19.py > proof/wl19.bend)
# tar t / the file walk, part wl19: wr's MS for a regular member (kind 48),
# one proof for both sources (stdin and a file: wr.Rs).
#   MS48(rs, path.., d, t, z, B, inp.., hmk: mokm(Mm{H, d}), N, eN, hok: h_okn(N, H)
#     (a named premise: bridge-gzo's lemma), hp: slen(path) <= 65536, hiB:
#     |ini(comps path)| <= B, I, hI, h8 (the source's bytes I: eR: rab(rs, inp)
#     == I, eS: rsl(rs, I) == |I|, wkr), U, eU, px: wkr PXR(rs, H, 3 + RP7.pc(H)))
#     : WR.MS(rs, Mm{H, d}, t, z, L19.c48(RP7.pc(H), B, size), B, ..),  H = Mh{path, 48, ..}.
#   Route: ls16 SP -> wkr HDK (the head: ls15 HDM / lf15 HDRF) -> wk9 MT48 at
#   src(rs, base2, eof2) (the data) -> the look at WHead{t3 + pad}: wkr NXJ /
#   NXN / LKN after the refill, INV by wkr INVP, t3 + pad < 512 + n3 (ls19 HT),
#   4 | t3 + pad (ls19 ALN over wkr OFFK at off + 512 and at t3), xq/xv by ls17
#   XQ3/XV3/STKW; fuel by ls19 FUEL.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./ls3.bend as L3
import ./ls8.bend as L8
import ./ls13.bend as L13
import ./ls14.bend as L14
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls19.bend as L19
import ./wks.bend as WKS
import ./wk9.bend as WK9
import ./wr.bend as WR
import ./wkr.bend as WKR
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/u64/u64.bend as U64
""")

# M3J: after the data (wk9 MTT unpacked), the look at the next head
P3 = ("+C2: Nat, +f3: Nat, +o3: U64.U64, +T3: Arr.D.BT, +t3: U32, +n3: U32, +base3: U64.U64, +eof3: Bool, "
      "+e2: {Tar.m_steps(C2, %s) == %s : Tar.Mt}, +qa3: Nat, +eq3: {U64.to_nat(base3) == RL41.dd(qa3) : Nat}, "
      "+na3: {Bool.or(WKS.seof(WKR.src(rs, base3, eof3), n3), U32.is_eq(n3, Tar.wcap())) == True{} : Bool}, "
      "+fu2: {Nat.is_lt(%s, Nat.add(%s, Nat.add(%s, %s))) == True{} : Bool}, "
      "j3: WKS.SWJ(WKR.src(rs, base3, eof3), T3, t3, n3, inp, %s)") % (XQT, NXT, LW2, G, K, LW3, REST)
A3 = "C2, f3, o3, T3, t3, n3, base3, eof3, e2, qa3, eq3, WKR.NXN(rs, base2, eof2, base3, eof3, n3, na3), fu2, WKR.NXJ(rs, base2, eof2, base3, eof3, T3, t3, n3, inp, %s, j3)" % REST
P3K = P3.split(", j3:")[0] + (", +hp3: {Arr.AR.perf(18n, T3) == True{} : Bool}, +hJ3: {List.append(&2, U32, RL37.rw(T3, t3, n3), RL43.bin(inp, WKS.sbase(WKR.src(rs, base3, eof3)), n3)) == %s : List<&2, U32>}, "
       "+htn3: {Nat.is_lt(U32.to_nat(n3), U32.to_nat(t3)) == False{} : Bool}, +hN3: {Nat.is_lt(U32.to_nat(n3), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, "
       "ow: WKR.OFFT(rs, base3, eof3, T3, t3, n3, inp, %s)") % (REST, REST)
A3K = "C2, f3, o3, T3, t3, n3, base3, eof3, e2, qa3, eq3, na3, fu2, hp3, hJ3, htn3, hN3"
SRC3 = "WKR.src(rs, base3, eof3)"
BODY3 = """match ow:
  case (+wl3, tl4):
    +ea = RL43.EA(t3, n3, %(pad)s, htn3, hN3, HDP.PADL(size))
    +eQL = Equal.trans(Nat, %(lq)s, List.length(&2, U32, List.append(&2, U32, d, %(rest)s)), Nat.add(%(ld)s, %(lr)s),
      Equal.cong(List<&2, U32>, Nat, y => List.length(&2, U32, y), %(q)s, List.append(&2, U32, d, %(rest)s), L16.APL(d, %(rest)s)), RL38.LEN_APP(d, %(rest)s))
    +ep = Equal.trans(Nat, Nat.add(%(ld)s, %(padn)s), Nat.add(U64.to_nat(size), %(padn)s), RL41.dd(%(qp)s),
      Equal.cong(Nat, Nat, y => Nat.add(y, %(padn)s), %(ld)s, U64.to_nat(size), L18.MLEN(%(f13)s, d, hmk)), Equal.sym(Nat, RL41.dd(%(qp)s), Nat.add(U64.to_nat(size), %(padn)s), HDP.PADW(size)))
    +al = L19.ALN(q2, Nat.add(qo, 128n), qa3, %(qp)s, %(b2n)s, %(o5n)s, %(lq)s, U64.to_nat(base3), U32.to_nat(t3), %(ld)s, %(lr)s, %(padn)s, %(li)s, w1, eq2, eO, eQL, wl3, eq3, ep)
    +eqt = Equal.trans(Nat, U32.to_nat((t3 + %(pad)s : U32)), Nat.add(U32.to_nat(t3), %(padn)s), RL41.dd(%(qt2)s), ea, al)
    +hs3 = Nt.lt.rw(L17.lstk(%(x3)s), Tar.lnat(%(par)s), 1n+B, L17.STKW(x, g, kv, %(par)s, k), hiB)
    +hx3 = Equal.trans(Bool, L13.xq(%(x3)s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %(todo)s, %(pp)s, k), hx)
    +e = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), %(look0)s), Tar.m_steps(C2, %(xqt)s), %(look2)s, L14.CH(C1, C2, %(look0)s, %(xqt)s, e1),
      Equal.trans(Tar.Mt, Tar.m_steps(C2, %(xqt)s), %(nxt)s, %(look2)s, e2,
        WKR.LKN(rs, f3, o3, T3, (t3 + %(pad)s : U32), n3, base2, eof2, base3, eof3, %(x3)s, %(k3)s, inp, out, th, tr, mss, Con{CE1.rd(%(mm)s), log})))
    +gbh = L17.GB(x, %(par)s, B, hs, hiB)
    +fu = L19.FUEL(%(lw)s, %(lw2)s, %(lw3)s, %(ch)s, %(g)s, %(gbb)s, %(k)s, fu1, fu2, gbh)
    (Nat.add(C1, C2), (%(q2l)s, (e,
      (WKR.INVP(rs, f3, o3, T3, t3, n3, base3, eof3, %(x3)s, %(k3)s, inp, size, t, z, B, I, qa3, eq3, hp3, hJ3, htn3, hN3, tl4,
         na3, L19.HT(t3, n3, %(pad)s, ea, htn3, HDP.PADL(size)), %(qt2)s, eqt, hx3,
         L17.XV3(x, g, kv, %(todo)s, %(pp)s, k, B, (hon, (hg, hs)), hs3), eI, eR, eS),
      fu))))""" % dict(pad=PAD, padn=PADN, rest=REST, lq=LQ, ld=LD, lr=LR, q=Q, qp=QP, f13=F13, b2n=B2N, o5n=O5N, li=LI,
       qt2=QT2, x3=X3, par=PAR, todo=TODO, pp=PP, look0=LOOK0, xqt=XQT, look2=LOOK2, nxt=NXT, k3=K3, mm=MM, lw=LW, lw2=LW2,
       lw3=LW3, ch=CH, g=G, gbb=GBB, k=K, q2l=Q2)
w("""
# after the data: the look at the next head
def M3K(%s, %s, %s, %s, %s, %s,
    %s)
    -> %s:
%s

def M3J(%s, %s, %s, %s, %s, %s,
    %s)
    -> %s:
%s
""" % (P13, ENVP, PREP, LQP, XP, P2, P3K, MST, "\n".join("  " + l for l in BODY3.split("\n")),
       P13, ENVP, PREP, LQP, XP, P2, P3, MST,
       unpack("j3", ["+hp3", "+hJ3", "+htn3", "+hN3", "tl3"],
              "M3K(%s, %s, %s, %s, %s, %s, %s,\n  WKR.OFFK(rs, base3, eof3, T3, t3, n3, inp, %s, I, hJ3, htn3, tl3, eI, eR, eS))" % (A13, ENVA, PREA, LQA, XA, A2, A3K, REST), 2)))

w("""
def M3(%s, %s, %s, %s, %s, %s,
    r: WK9.MTT(%s))
    -> %s:
%s
""" % (P13, ENVP, PREP, LQP, XP, P2, mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2"), MST,
       unpack("r", ["+C2", "+f3", "+o3", "+T3", "+t3", "+n3", "+base3", "+eof3", "+e2", "j3", "+qa3", "+eq3", "+na3", "+fu2"],
              "M3J(%s, %s, %s, %s, %s, %s, %s)" % (A13, ENVA, PREA, LQA, XA, A2, A3), 2)))

# M2W: open the window at off + 512, run wk9 MT48 -> M3
P2W = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
       "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
       "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, "
       "+na2: {Bool.or(WKS.seof(WKR.src(rs, base2, eof2), n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
       "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}, w: WKS.SWJ(WKR.src(rs, base2, eof2), T2, (off + 512 : U32), n2, inp, %s)") % (LOOK0, XQT, LW, CH, LW2, Q)
A2W = "C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1, w"
SB2 = "WKS.sbase(WKR.src(rs, base2, eof2))"
BODY2W = """match ow:
  case (+w1, tl2):
    +eO = Equal.trans(Nat, %(o5n)s, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), RL52.OFFA(off, n2, 512, ho, hN),
      Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
        Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
        Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
    +hJW = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T2, (off + 512 : U32), n2), RL43.bin(inp, %(sb2)s, n2)), %(q)s, List.append(&2, U32, d, %(rest)s), hJ, L16.APL(d, %(rest)s))
    +hR = L13.SND(%(ch)s, %(r)s, %(lw)s, %(lw2)s, hf, fu1)
    +hL = L19.HLF(%(g)s, %(gbb)s, %(k)s, %(lw2)s, L17.GB(x, %(par)s, B, hs, hiB), hR)
    +hr = Equal.trans(Bool, Tar.xs_root(%(xk)s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), L19.ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
    M3(%(a13)s, %(enva)s, %(prea)s, %(lqa)s, %(xa)s, C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1,
      WK9.MT48(%(mt)s, hr, L18.MLN(%(f13)s, d, hmk), L18.MHD(%(f13)s, d, hmk),
        WKR.RI(inp, I, eI, hI), WKR.SFK(rs, base2, eof2, inp, I, eI, eR, eS), WKR.R8(inp, I, eI, h8),
        (hpf, (hJW, (htn, (hN, tl2)))), WKR.SBQ(rs, base2, eof2, q2, eq2), na2, L18.MLEN(%(f13)s, d, hmk), hL))""" % dict(
    q=Q, o5n=O5N, sb2=SB2, rest=REST, ch=CH, r=R, lw=LW, lw2=LW2, g=G, gbb=GBB, k=K, par=PAR, xk=XK,
    a13=A13, enva=ENVA, prea=PREA, lqa=LQA, xa=XA, mt=mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2"), f13=F13)
P2O = P2W.split(", w:")[0] + (", +hpf: {Arr.AR.perf(18n, T2) == True{} : Bool}, +hJ: {List.append(&2, U32, RL37.rw(T2, (off + 512 : U32), n2), RL43.bin(inp, %s, n2)) == %s : List<&2, U32>}, "
       "+htn: {Nat.is_lt(U32.to_nat(n2), U32.to_nat((off + 512 : U32))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n2), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, "
       "ow: WKR.OFFT(rs, base2, eof2, T2, (off + 512 : U32), n2, inp, %s)") % (SB2, Q, Q)
A2O = A2W.rsplit(", w", 1)[0] + ", hpf, hJ, htn, hN"
w("""
def M2O(%s, %s, %s, %s, %s,
    %s)
    -> %s:
%s

def M2W(%s, %s, %s, %s, %s,
    %s)
    -> %s:
%s
""" % (P13, ENVP, PREP, LQP, XP, P2O, MST, "\n".join("  " + l for l in BODY2W.split("\n")),
       P13, ENVP, PREP, LQP, XP, P2W, MST,
       unpack("w", ["+hpf", "+hJ", "+htn", "+hN", "tl"],
              "M2O(%s, %s, %s, %s, %s, %s,\n  WKR.OFFK(rs, base2, eof2, T2, (off + 512 : U32), n2, inp, %s, I, hJ, htn, tl, eI, eR, eS))" % (A13, ENVA, PREA, LQA, XA, A2O, Q), 2)))

MHTR = "WKR.MHTR(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, %s)" % (H, Q, CH)
w("""
# after the head: unpack MHTR
def M2(%s, %s, %s, %s, %s,
    r: %s)
    -> %s:
%s
""" % (P13, ENVP, PREP, LQP, XP, MHTR, MST,
       unpack("r", ["+C1", "+f2", "+o2", "+T2", "+n2", "+base2", "+eof2", "+off", "+g", "+kv", "+e1", "w", "+ho", "+na2",
                    ("+hq2", ("+q2", "+eq2")), ("+hqo", ("+qo", "+eqo")), "+fu1"],
              "M2W(%s, %s, %s, %s, %s, %s)" % (A13, ENVA, PREA, LQA, XA, A2W), 2)))

# M1: open the look, the head (wkr HDK)
HDB = """match hk:
  case (m, r1):
    match r1:
      case (+eI, r2):
        match r2:
          case (+hx, v):
            match v:
              case (+hon, v1):
                match v1:
                  case (+hg, +hs):
                    M2(%s, %s, %s, %s, %s, m)""" % (A13, ENVA, PREA, LQA, XA)
HDB = "\n".join("  " + l for l in HDB.split("\n"))
XP1 = XP.replace("+eI: {inp == I : List<&2, U32>}, ", "")
HF = "+hf: {Nat.is_lt(%s, %s) == True{} : Bool}" % (C48, LW)
w("""
def M1H(%s, %s, %s, %s, %s,
    hk: WKR.HDKT(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, I, B))
    -> %s:
%s
""" % (P13, ENVP, PREP, LQP, HF, H, Q, MST, HDB))
w("""
def M1(%s, %s, %s, %s,
    +q: L13.Lq, +log: List<&2, Fs.Xe>, i: WR.INV(rs, q, inp, %s, B), +hf: {Nat.is_lt(%s, L13.qlw(q)) == True{} : Bool})
    -> WR.MST(rs, %s, t, z, %s, B, q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t0, +n, +base, +eof, +x, +k}:
      M1H(%s, %s, %s, f, o, T, t0, n, base, eof, x, k, log, hf,
        WKR.HDK(rs, f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, %s, B, I, hI, h8,
          L16.SP(%s, d, t, z), N, eN, hok, L18.MMOK(%s, d, hmk), {==}, hp, {==}, U, eU, L13.FST(%s, %s, %s, hf), eR, eS, px, i))

# the member step for a regular member
def MS48(%s, %s, %s, %s)
    -> WR.MS(rs, %s, t, z, %s, B, inp, out, th, tr, mss):
  q => log => i => hf => M1(%s, %s, %s, px, q, log, i, hf)
""" % (P13, ENVP, PREP, HPX, S, C48, MM, C48, A13, ENVA, PREA, S, Q, H, F13, F13, CH, R, LW,
       P13, ENVP, PREP, HPX, MM, C48, A13, ENVA, PREA))

print("\n".join(out).rstrip("\n"))
