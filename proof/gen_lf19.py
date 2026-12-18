#!/usr/bin/env python3
# python3 proof/gen_lf19.py > proof/lf19.bend   (run from bend2-tar-demo)
# (made from gen_ls19.py by x6's mk_gen_lf19.py)
# tar t of an archive FILE, part 19: lf13 MS for a regular member (kind 48).
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))

# WJLP: ls17 WJL's body over the equality facts only (WJ's eofok part is
# linear on an erased eof, so a WJ cannot be both read and passed on)
def wjl_body_unused():
    src = open(os.path.join(HERE, "ls17.bend")).read().split("\n")
    i = next(k for k, l in enumerate(src) if l.startswith("def WJL("))
    j = next(k for k in range(i, len(src)) if src[k].strip() == "case (+hB, he):")
    out = []
    for l in src[j + 1:]:
        if not l.strip():
            break
        out.append("  " + l.lstrip())
    return "\n".join(out)

F13 = "path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
A13 = "path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
P13 = ("+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, "
       "+uname: String, +gname: String, +link: String, +maj: U32, +min: U32")
H = "Hd.Mh{%s}" % F13
MM = "CE1.Mm{%s, d}" % H
PAD = "Ustar.padding(size)"
PADN = "U32.to_nat(%s)" % PAD
REST = "BL.app(BL.zeros(%s), CE2.plain(t, z))" % PADN
Q = "BL.app(d, %s)" % REST
S = "CE2.plain(Con{%s, t}, z)" % MM
ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "d, t, z, B, F, AB, ip, inp, out, th, tr, mss"
SZ = "Tar.fsize(AB)"
PS = "LF12.ps0F(F, AB)"
PREP = ("+hmk: {CE21.mokm(%s) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {UT.h_okn(N, %s) == True{} : Bool}, "
        "+hp: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, "
        "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, "
        "+hS: {U64.to_nat(Tar.fsize(AB)) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, "
        "+U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}") % (MM, H)
PREA = "hmk, N, eN, hok, hp, hiB, hS, h8, U, eU"
HL = "RP7.pc(%s)" % H
CH = "Nat.add(4n, 3n+%s)" % HL
K = "L8.k5(Nat.add(2n, Nat.double(U64.to_nat(size))))"
GBB = "gb(B)"
R = "Nat.add(%s, 2n+%s)" % (GBB, K)
C48 = "c48(%s, B, size)" % HL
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
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, %s, %s, %s, %s, %s, %s, Tar.fsize(AB), ip, k, LF12.ps0F(F, AB), "
            "inp, AB, out, th, tr, mss, log, d, %s") % (A48, TODO, CS, CS, PP, XK, f, o, T, n, base, qa, REST)
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
X3 = "L17.x3(x, g, kv, %s, %s, k)" % (TODO, PP)
Q2 = "L13.Lq{f3, o3, T3, (t3 + %s : U32), n3, base3, XF4.eof(Tar.fsize(AB), base3, n3), %s, (L3.oyn(%s, k) + 1 : U32)}" % (PAD, X3, TODO)
XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.fsize(AB), ip}, f2, o2, x, False{}, off, n2, g, kv), "
       "Tar.Mw{RP6.oqc(RP6.OCY{k}), LF12.ps0F(F, AB), inp, out, th, tr, mss, log})") % H
LOOK0 = "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, log)" % Q0
LOOK2 = "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2, MM)
MST = "LF13.MST(%s, t, z, %s, B, %s, log, F, AB, ip, inp, out, th, tr, mss)" % (MM, C48, Q0)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
XP = ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
      "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C48, LW)
XA = "hx, hon, hg, hs, hf"
P2 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
      "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
      "+w1: {Nat.add(Nat.add(U64.to_nat(base2), U32.to_nat((off + 512 : U32))), List.length(&2, U32, %s)) == List.length(&2, U32, AB) : Nat}, "
      "+eO: {U32.to_nat((off + 512 : U32)) == RL41.dd(Nat.add(qo, 128n)) : Nat}, "
      "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT, Q, LW, CH, LW2)
A2 = "C1, f2, o2, T2, n2, base2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1"
QP = "Pk.q4(Nat.add(U64.to_nat(size), %s))" % PADN
QT2 = "Nat.sub(Nat.add(Nat.add(q2, Nat.add(qo, 128n)), %s), qa3)" % QP

def dd(x): return "RL41.dd(%s)" % x
LQ = "List.length(&2, U32, %s)" % Q
LD = "List.length(&2, U32, d)"
LR = "List.length(&2, U32, %s)" % REST
LI = "List.length(&2, U32, AB)"
B2N = "U64.to_nat(base2)"
O5N = "U32.to_nat((off + 512 : U32))"

# appended to the transformed top of gen_ls19.py (see mk_gen_lf19.py): the file version's body
XP = ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
      "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hI: {inp == AB : List<&2, U32>}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C48, LW)
XA = "hx, hon, hg, hs, hI, hf"
out = []
w = out.append
w("""# GENERATED by proof/gen_lf19.py (python3 proof/gen_lf19.py > proof/lf19.bend)
# tar t of an archive FILE, part 19: lf13 MS for a regular member (kind 48),
# ls19's twin over the file's windows CFile{n, base, fsize AB, ip}.
#   MS48F(path.., d, t, z, B, F, AB, ip, inp.., hmk, N, eN, hok, hp, hiB, hS, h8, U, eU)
#     : LF13.MS(Mm{H, d}, t, z, L19.c48(RP7.pc(H), B, size), B, F, AB, ip, ..).
#   Route: ls16 SP -> lf15 HDRF at OCY{k} (the head over the file, the
#   streamed case by rp15 SPCF: no px premise) -> XQE's turn == lf9's S0 by
#   computation -> lf9 MT48 (xf7 WJF rebuilt over d ++ rest by ls16 APL) ->
#   the look at WHead{t3 + pad}: INVF by xf12 MKSJF + SJF_PAD (SJNF), the
#   offsets by WJFLP (xf30 OFFE), t3 + pad < 512 + n3 (HT), 4 | t3 + pad
#   (ALN), xq/xv as ls19 (ls17 XQ3/XV3/STKW), fuel by FUEL.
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
import ./rl48.bend as RL48
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./sk1.bend as SK1
import ./ls3.bend as L3
import ./ls8.bend as L8
import ./ls13.bend as L13
import ./ls14.bend as L14
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls19.bend as L19
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./lf9.bend as LF9
import ./lf12.bend as LF12
import ./lf13.bend as LF13
import ./lf15.bend as LF15
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf12.bend as XF12
import ./xf29.bend as XF29
import ./xf30.bend as XF30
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

# a file window's stream offset: (base + t) + |S| == |B| (xf30 OFFE from xf7 WJF's parts)
def WJFLP(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool})
    -> {Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)) == List.length(&2, U32, B) : Nat}:
  +htz = Lk.ge.trans(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n), U32.to_nat(t), hl, htn)
  +hJ2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n)), U32.to_nat(t)), List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(B, base, n)), S,
    RL48.DSPLIT(T, U32.to_nat(t), U32.to_nat(n), RL43.bin(B, base, n), htn), hJ)
  XF30.OFFE(T, t, n, base, sz, B, S, hS, hJ2, hfw, hbs, htz)

# the SJF after the data and the pad, for plain(t, z)
def SJNF(+T: Arr.D.BT, +tt: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +size: U64.U64, +t: List<&2, CE1.Mm>, +z: Nat,
    +qa: Nat, +eqa: {U64.to_nat(base) == RL41.dd(qa) : Nat}, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, tt, n), RL43.bin(B, base, n)) == %s : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(tt)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hl: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool},
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +na: {Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, Tar.wcap())) == True{} : Bool})
    -> XF12.SJF(T, (tt + %s : U32), n, base, sz, B, CE2.plain(t, z)):
  +htz = Lk.ge.trans(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n), U32.to_nat(tt), hl, htn)
  +hJ2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n)), U32.to_nat(tt)), List.append(&2, U32, RL37.rw(T, tt, n), RL43.bin(B, base, n)), %s,
    RL48.DSPLIT(T, U32.to_nat(tt), U32.to_nat(n), RL43.bin(B, base, n), htn), hJ)
  %%L16.DPZ(%s, CE2.plain(t, z)) : XF12.SJF(T, (tt + %s : U32), n, base, sz, B, _)
  XF12.SJF_PAD(T, tt, n, base, sz, B, %s, %s, RL43.EA(tt, n, %s, htn, hN, HDP.PADL(size)), hS, XF29.LZL(%s, CE2.plain(t, z)),
    XF12.MKSJF(T, tt, n, base, sz, B, %s, hp, hJ2, hN, hfw, hl, hbs, htz, na, qa, eqa))
""" % (REST, PAD, REST, PADN, PAD, REST, PAD, PAD, PADN, REST))

MTTF = "LF9.MTT(%s)" % mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2")
M3P = ("%s, %s, %s, %s, %s, %s,\n    r: %s)") % (P13, ENVP, PREP, LQP, XP, P2, MTTF)
M3B = "%s, %s, %s, %s, %s, %s" % (P13, ENVP, PREP, LQP, XP, P2)
w("""
# after the data: the look at the next head
def M3(%s
    -> %s:
  match r:
    case (+C2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+T3, r4):
                  match r4:
                    case (+t3, r5):
                      match r5:
                        case (+n3, r6):
                          match r6:
                            case (+base3, r8):
                              match r8:
                                case (+e2, r9):
                                  match r9:
                                    case (j3, r10):
                                      match r10:
                                        case (+qa3, r11):
                                          match r11:
                                            case (+eq3, r12):
                                              match r12:
                                                case (+na3, +fu2):
                                                  M3J(%s, %s, %s, %s, %s, %s, C2, f3, o3, T3, t3, n3, base3, e2, qa3, eq3, na3, fu2, j3)

def M3J(%s,
    +C2: Nat, +f3: Nat, +o3: U64.U64, +T3: Arr.D.BT, +t3: U32, +n3: U32, +base3: U64.U64,
    +e2: {Tar.m_steps(C2, %s) == %s : Tar.Mt}, +qa3: Nat, +eq3: {U64.to_nat(base3) == RL41.dd(qa3) : Nat},
    +na3: {Bool.or(XF4.eof(Tar.fsize(AB), base3, n3), U32.is_eq(n3, Tar.wcap())) == True{} : Bool},
    +fu2: {Nat.is_lt(%s, Nat.add(%s, Nat.add(%s, %s))) == True{} : Bool},
    j3: XF7.WJF(T3, t3, n3, base3, Tar.fsize(AB), AB, %s))
    -> %s:
  match j3:
    case (+hp3, j4):
      match j4:
        case (+hJ3, j5):
          match j5:
            case (+htn3, j6):
              match j6:
                case (+hN3, j7):
                  match j7:
                    case (+hfw3, j8):
                      match j8:
                        case (+hl3, +hbs3):
                          +ea = RL43.EA(t3, n3, %s, htn3, hN3, HDP.PADL(size))
                          +w3 = WJFLP(T3, t3, n3, base3, Tar.fsize(AB), AB, %s, hS, hJ3, htn3, hfw3, hl3, hbs3)
                          +eQL = Equal.trans(Nat, %s, List.length(&2, U32, List.append(&2, U32, d, %s)), Nat.add(%s, %s),
                            Equal.cong(List<&2, U32>, Nat, y => List.length(&2, U32, y), %s, List.append(&2, U32, d, %s), L16.APL(d, %s)), RL38.LEN_APP(d, %s))
                          +ep = Equal.trans(Nat, Nat.add(%s, %s), Nat.add(U64.to_nat(size), %s), RL41.dd(%s),
                            Equal.cong(Nat, Nat, y => Nat.add(y, %s), %s, U64.to_nat(size), L18.MLEN(%s, d, hmk)), Equal.sym(Nat, RL41.dd(%s), Nat.add(U64.to_nat(size), %s), HDP.PADW(size)))
                          +al = L19.ALN(q2, Nat.add(qo, 128n), qa3, %s, %s, %s, %s, U64.to_nat(base3), U32.to_nat(t3), %s, %s, %s, %s, w1, eq2, eO, eQL, w3, eq3, ep)
                          +eqt = Equal.trans(Nat, U32.to_nat((t3 + %s : U32)), Nat.add(U32.to_nat(t3), %s), RL41.dd(%s), ea, al)
                          +hs3 = Nt.lt.rw(L17.lstk(%s), Tar.lnat(%s), 1n+B, L17.STKW(x, g, kv, %s, k), hiB)
                          +hx3 = Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %s, %s, k), hx)
                          +e = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), %s), Tar.m_steps(C2, %s), %s, L14.CH(C1, C2, %s, %s, e1), e2)
                          +gbh = L17.GB(x, %s, B, hs, hiB)
                          +fu = L19.FUEL(%s, %s, %s, %s, %s, %s, %s, fu1, fu2, gbh)
                          (Nat.add(C1, C2), (%s, (e,
                            ((SJNF(T3, t3, n3, base3, Tar.fsize(AB), AB, size, t, z, qa3, eq3, hS, hp3, hJ3, htn3, hN3, hfw3, hl3, hbs3, na3),
                             ({==}, (L19.HT(t3, n3, %s, ea, htn3, HDP.PADL(size)), ((%s, eqt), (hx3, (L17.XV3(x, g, kv, %s, %s, k, B, (hon, (hg, hs)), hs3), hI)))))),
                            fu))))
""" % (M3P, MST, A13, ENVA, PREA, LQA, XA, A2,
       M3B, XQT, LOOK2, LW2, G, K, LW3, REST, MST,
       PAD, REST,
       LQ, REST, LD, LR, Q, REST, REST, REST,
       LD, PADN, PADN, QP, PADN, LD, F13, QP, PADN,
       QP, B2N, O5N, LQ, LD, LR, PADN, LI,
       PAD, PADN, QT2,
       X3, PAR, PAR,
       X3, TODO, PP,
       LOOK0, XQT, LOOK2, LOOK0, XQT,
       PAR,
       LW, LW2, LW3, CH, G, GBB, K,
       Q2,
       PAD, QT2, TODO, PP))

HLFT = "LF15.HLF(f, o, T, t0, n, base, Tar.fsize(AB), ip, x, False{}, RP6.OCY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, %s, %s, %s)" % (H, Q, CH)
w("""
# after the head: unpack lf15 HLF, run MT48
def M2(%s, %s, %s, %s, %s,
    r: %s)
    -> %s:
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
                        case (+base2, r7):
                          match r7:
                            case (+off, r8):
                              match r8:
                                case (+g, r9):
                                  match r9:
                                    case (+kv, r10):
                                      match r10:
                                        case (+e1, r11):
                                          match r11:
                                            case (w, r12):
                                              match r12:
                                                case (+ho, r13):
                                                  match r13:
                                                    case (+na2, r14):
                                                      match r14:
                                                        case (+hq2, r15):
                                                          match hq2:
                                                            case (+q2, +eq2):
                                                              match r15:
                                                                case (+hqo, +fu1):
                                                                  match hqo:
                                                                    case (+qo, +eqo):
                                                                      M2W(%s, %s, %s, %s, %s, C1, f2, o2, T2, n2, base2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1, w)
""" % (P13, ENVP, PREP, LQP, XP, HLFT, MST, A13, ENVA, PREA, LQA, XA))

P2W = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
       "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
       "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +na2: {Bool.or(XF4.eof(Tar.fsize(AB), base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
       "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}, w: XF7.WJF(T2, (off + 512 : U32), n2, base2, Tar.fsize(AB), AB, %s)") % (LOOK0, XQT, LW, CH, LW2, Q)
w("""
def M2W(%s, %s, %s, %s, %s,
    %s)
    -> %s:
  match w:
    case (+hpf, w2):
      match w2:
        case (+hJ, w3):
          match w3:
            case (+htn, w4):
              match w4:
                case (+hN, w5):
                  match w5:
                    case (+hfw, w6):
                      match w6:
                        case (+hl, +hbs):
                          +w1 = WJFLP(T2, (off + 512 : U32), n2, base2, Tar.fsize(AB), AB, %s, hS, hJ, htn, hfw, hl, hbs)
                          +eO = Equal.trans(Nat, %s, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), RL52.OFFA(off, n2, 512, ho, hN),
                            Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                              Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                              Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                          +hJW = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T2, (off + 512 : U32), n2), RL43.bin(AB, base2, n2)), %s, List.append(&2, U32, d, %s), hJ, L16.APL(d, %s))
                          +hR = L13.SND(%s, %s, %s, %s, hf, fu1)
                          +hL = L19.HLF(%s, %s, %s, %s, L17.GB(x, %s, B, hs, hiB), hR)
                          +hr = Equal.trans(Bool, Tar.xs_root(%s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), L19.ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
                          M3(%s, %s, %s, %s, %s, %s,
                            LF9.MT48(%s, hr, L18.MLN(%s, d, hmk), L18.MHD(%s, d, hmk), hS, h8, hI,
                              XF7.MKWJF(T2, (off + 512 : U32), n2, base2, Tar.fsize(AB), AB, List.append(&2, U32, d, %s), hpf, hJW, htn, hN, hfw, hl, hbs), eq2, na2, L18.MLEN(%s, d, hmk), hL))
""" % (P13, ENVP, PREP, LQP, XP, P2W, MST,
       Q, O5N, Q, REST, REST,
       CH, R, LW, LW2,
       G, GBB, K, LW2, PAR,
       XK,
       A13, ENVA, PREA, LQA, XA, A2,
       mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2"), F13, F13, REST, F13))

SH = "BL.app(BL.str_bytes(Hd.head(%s)), %s)" % (H, Q)
w("""
def M1(%s, %s, %s,
    +q: L13.Lq, +log: List<&2, Fs.Xe>, i: LF13.INVF(q, F, AB, ip, inp, %s, B), +hf: {Nat.is_lt(%s, L13.qlw(q)) == True{} : Bool})
    -> LF13.MST(%s, t, z, %s, B, q, log, F, AB, ip, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t0, +n, +base, +eof, +x, +k}:
      match i:
        case (j, i1):
          match i1:
            case (+he, i2):
              match i2:
                case (+ht, i3):
                  match i3:
                    case (+hq, i4):
                      match hq:
                        case (+qt, +eqt):
                          match i4:
                            case (+hx, i5):
                              match i5:
                                case (v, +hI):
                                  match v:
                                    case (+hon, v1):
                                      match v1:
                                        case (+hg, +hs):
                                          M2(%s, %s, %s, %s, %s,
                                            LF15.HDRF(f, o, T, t0, n, base, Tar.fsize(AB), ip, x, False{}, RP6.OCY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, %s, %s,
                                              LF15.SJFR(T, t0, n, base, Tar.fsize(AB), AB, %s, %s, j, L16.SP(%s, d, t, z)), qt, eqt, hS, h8, hI, hon, hg,
                                              N, eN, hok, L18.MMOK(%s, d, hmk), {==}, hp, {==}, U, eU,
                                              Nt.lt.k(1n, 3n+(3n+%s), %s, L13.FST(%s, %s, %s, hf))))

# the member step for a regular member, over the file
def MS48F(%s, %s, %s)
    -> LF13.MS(%s, t, z, %s, B, F, AB, ip, inp, out, th, tr, mss):
  q => log => i => hf => M1(%s, %s, %s, q, log, i, hf)
""" % (P13, ENVP, PREP, S, C48, MM, C48,
       A13, ENVA, PREA, LQA, XA, H, Q, S, SH, F13, F13, HL, LW, CH, R, LW,
       P13, ENVP, PREP, MM, C48, A13, ENVA, PREA))

txt = "\n".join(out).replace("c48(", "L19.c48(").replace("gb(B)", "L19.gb(B)").replace("def L19.", "def ")
import re
k = txt.index("\n# after the data: the look at the next head")
head, tail = txt[:k], txt[k:]
parts = re.split(r"\n\n(?=#|def )", tail)
byname = {}
pre = []
for p_ in parts:
    m = re.search(r"^def ([A-Za-z0-9_.]+)\(", p_, re.M)
    if m: byname[m.group(1)] = p_
    elif p_.strip(): pre.append(p_)
order = ["M3J", "M3", "M2W", "M2", "M1", "MS48F"]
assert sorted(order) == sorted(byname), byname.keys()

# the stock checker's spelling (x6's szfix.sh / lf19fix.py, folded in): the
# size as len64(AB, 0), the form a Sigma match hands over (fsize(AB) there
# sends SJF/WJF to a full compare that overflows), and each "r: LF15.HLF(..)"
# cost as HDRF states it, 4n+(3n+pc), not Nat.add(4n, 3n+pc)
def _stock(t):
    import re as _re
    t = t.replace("Tar.fsize(AB)", "Tar.len64(AB, U64.U64{0, 0})")
    return _re.sub(r"r: LF15\.HLF\([^\n]*", lambda m: _re.sub(r"Nat\.add\(4n, 3n\+RP7\.pc\((Hd\.Mh\{[^}]*\})\)\)", r"4n+(3n+RP7.pc(\1))", m.group(0)), t)
sys.stdout.write(_stock(head + "\n\n" + "\n\n".join(pre + [byname[n] for n in order]) + "\n"))
