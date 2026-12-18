#!/usr/bin/env python3
# python3 proof/gen_ls19.py > proof/ls19.bend   (run from bend2-tar-demo)
# tar t (run_list), part 19: ls13 MS for a regular member (kind 48).
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))

# WJLP: ls17 WJL's body over the equality facts only (WJ's eofok part is
# linear on an erased eof, so a WJ cannot be both read and passed on)
def wjl_body():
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
ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "d, t, z, B, inp, out, th, tr, mss"
PREP = ("+hmk: {CE21.mokm(%s) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {UT.h_okn(N, %s) == True{} : Bool}, "
        "+hp: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, "
        "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, "
        "+hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, "
        "+U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}") % (MM, H)
PREA = "hmk, N, eN, hok, hp, hiB, hI, h8, U, eU"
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
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, %s, %s, %s, %s, %s, %s, %s, \"/dev/stdin\", k, L12.ps0(), "
            "inp, out, th, tr, mss, log, d, %s") % (A48, TODO, CS, CS, PP, XK, f, o, T, n, base, qa, eof, REST)
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
X3 = "L17.x3(x, g, kv, %s, %s, k)" % (TODO, PP)
Q2 = "L13.Lq{f3, o3, T3, (t3 + %s : U32), n3, base3, eof3, %s, (L3.oyn(%s, k) + 1 : U32)}" % (PAD, X3, TODO)
XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, \"/dev/stdin\"}, f2, o2, x, False{}, off, n2, g, kv), "
       "CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log))") % H
LOOK0 = "L13.look(%s, inp, out, th, tr, mss, log)" % Q0
LOOK2 = "L13.look(%s, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2, MM)
MST = "L13.MST(%s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM, C48, Q0)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
XP = ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
      "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C48, LW)
XA = "hx, hon, hg, hs, hf"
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

out = []
w = out.append
w("""# GENERATED by proof/gen_ls19.py (python3 proof/gen_ls19.py > proof/ls19.bend)
# tar t (run_list), part 19: ls13 MS for a regular member (kind 48).
#   MS48(path.., d, t, z, B, inp.., hmk: mokm(Mm{H, d}), N, eN, hok: h_okn(N, H)
#     (a named premise: bridge-gzo's lemma), hp: slen(path) <= 65536 (U32
#     form, as rl52 DIRECT / ls15 HDM take it), hiB: |ini(comps path)| <= B,
#     hI, h8, U, eU, px: ls15 PXH(H, 3 + RP7.pc(H)))
#     : L13.MS(Mm{H, d}, t, z, c48(RP7.pc(H), B, size), B, ..),  H = Mh{path, 48, ..},
#     c48(P, B, size) = (4 + (3 + P)) + (gb(B) + (2 + k5(2 + 2 size))), gb(B) = 2B + (2B + 5).
#   Route: ls16 SP (the stream at the head) -> ls15 HDM (the head, at cost
#   4 + (3 + RP7.pc(H))) -> XQE's turn == ls9's S0 by computation (rx0 rdm's
#   fields, mc_plan with todo = ldrop(cm, ini cs), p = lnat(ldrop(cm, nms x)),
#   x := rl51 xk(x, g, kv)) -> ls9 MT48 (the data; its WJ rebuilt over
#   d ++ rest by ls16 APL) -> the look at WHead{t3 + pad}: INV by rl48 SJ_WJ +
#   SJ_PAD (ls17 EA) + ls16 DPZ, t3 + pad < 512 + n3 (HT), 4 | t3 + pad (ALN:
#   WJLP at off + 512 and at t3, ls17 ALNN, ustar PADW), na from MTT, xq/xv by
#   ls17 XQ3/XV3/STKW; fuel by FUEL (ls17 GB bounds the walk units by gb(B)).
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
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./ls3.bend as L3
import ./ls8.bend as L8
import ./ls9.bend as L9
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./ls14.bend as L14
import ./ls15.bend as L15
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/u64/u64.bend as U64

# Costs
# -----

def gb(+B: Nat) -> Nat:
  Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(5n, 0n)))

def c48(+L: Nat, +B: Nat, +size: U64.U64) -> Nat:
  Nat.add(Nat.add(4n, 3n+L), Nat.add(gb(B), 2n+L8.k5(Nat.add(2n, Nat.double(U64.to_nat(size))))))

# a <= cH + a2, a2 < G + (K + a3), G <= GB give a <= (cH + (GB + (2 + K))) + a3
def FUEL(+a: Nat, +a2: Nat, +a3: Nat, +cH: Nat, +G: Nat, +GB: Nat, +K: Nat,
    +fu1: {Nat.is_lt(a, 1n+Nat.add(cH, a2)) == True{} : Bool}, +fu2: {Nat.is_lt(a2, Nat.add(G, Nat.add(K, a3))) == True{} : Bool},
    +gb: {Nat.is_lt(G, 1n+GB) == True{} : Bool}) -> {Nat.is_lt(a, 1n+Nat.add(Nat.add(cH, Nat.add(GB, 2n+K)), a3)) == True{} : Bool}:
  +R = Nat.add(GB, 2n+K)
  +s1 = Nt.lt.le1(a2, Nat.add(G, Nat.add(K, a3)), fu2)
  +s2 = Nt.add.le.l(G, GB, Nat.add(K, a3), gb)
  +s3 = Nt.add.le.r(GB, Nat.add(K, a3), Nat.add(2n+K, a3), Nt.le.addl(2n, Nat.add(K, a3)))
  +s4 = Equal.sym(Nat, Nat.add(R, a3), Nat.add(GB, Nat.add(2n+K, a3)), Arr.C4.Nat.add_assoc(GB, 2n+K, a3))
  +sA = Nt.le.trans(a2, Nat.add(G, Nat.add(K, a3)), Nat.add(R, a3), s1, Nt.le.trans(Nat.add(G, Nat.add(K, a3)), Nat.add(GB, Nat.add(K, a3)), Nat.add(R, a3), s2, Nt.le.rwb(Nat.add(GB, Nat.add(K, a3)), Nat.add(GB, Nat.add(2n+K, a3)), Nat.add(R, a3), s4, s3)))
  +s6 = Nt.add.le.r(cH, a2, Nat.add(R, a3), sA)
  +s7 = Equal.sym(Nat, Nat.add(Nat.add(cH, R), a3), Nat.add(cH, Nat.add(R, a3)), Arr.C4.Nat.add_assoc(cH, R, a3))
  Nt.le.trans(a, Nat.add(cH, a2), Nat.add(Nat.add(cH, R), a3), fu1, Nt.le.rwb(Nat.add(cH, a2), Nat.add(cH, Nat.add(R, a3)), Nat.add(Nat.add(cH, R), a3), s7, s6))

# MT48's fuel: G <= GB and GB + (2 + K) < a2 give G + (2 + K) < a2
def HLF(+G: Nat, +GB: Nat, +K: Nat, +a2: Nat, +gb: {Nat.is_lt(G, 1n+GB) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(GB, 2n+K), a2) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(G, 2n+K), a2) == True{} : Bool}:
  Nt.le.lt(Nat.add(G, 2n+K), Nat.add(GB, 2n+K), a2, Nt.add.le.l(G, GB, 2n+K, gb), h)

# Alignment
# ---------

# (B2 + O5) + QL == I with B2 == a, O5 == b, QL == c gives (a + b) + c == I
def E1(+B2: Nat, +O5: Nat, +QL: Nat, +I: Nat, +a: Nat, +b: Nat, +c: Nat,
    +w1: {Nat.add(Nat.add(B2, O5), QL) == I : Nat}, +ea: {B2 == a : Nat}, +eb: {O5 == b : Nat}, +ec: {QL == c : Nat})
    -> {Nat.add(Nat.add(a, b), c) == I : Nat}:
  %ea : {Nat.add(Nat.add(_, b), c) == I : Nat}
  %eb : {Nat.add(Nat.add(B2, _), c) == I : Nat}
  %ec : {Nat.add(Nat.add(B2, O5), _) == I : Nat}
  w1

# the next head t3 + pad: a multiple of 4
def ALN(+q2: Nat, +qs: Nat, +q3: Nat, +qp: Nat, +B2: Nat, +O5: Nat, +QL: Nat, +B3: Nat, +X: Nat, +Dn: Nat, +Rn: Nat, +Pn: Nat, +I: Nat,
    +w1: {Nat.add(Nat.add(B2, O5), QL) == I : Nat}, +eb2: {B2 == RL41.dd(q2) : Nat}, +eO: {O5 == RL41.dd(qs) : Nat}, +eQL: {QL == Nat.add(Dn, Rn) : Nat},
    +w3: {Nat.add(Nat.add(B3, X), Rn) == I : Nat}, +eb3: {B3 == RL41.dd(q3) : Nat}, +ep: {Nat.add(Dn, Pn) == RL41.dd(qp) : Nat})
    -> {Nat.add(X, Pn) == RL41.dd(Nat.sub(Nat.add(Nat.add(q2, qs), qp), q3)) : Nat}:
  L17.ALNN(q2, qs, q3, qp, X, Dn, Rn, Pn, I,
    E1(B2, O5, QL, I, RL41.dd(q2), RL41.dd(qs), Nat.add(Dn, Rn), w1, eb2, eO, eQL),
    E1(B3, X, Rn, I, RL41.dd(q3), X, Rn, w3, eb3, {==}, {==}), ep)

# ls17 WJL from WJ's equality facts
def WJLP(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool})
    -> {Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)) == List.length(&2, U32, inp) : Nat}:
""" + wjl_body() + """

# t + P < 512 + n (t <= n, P < 512, no wrap)
def HT(+t: U32, +n: U32, +P: U32, +ea: {U32.to_nat((t + P : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(P)) : Nat},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(P), 512n) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat((t + P : U32)), 512n+U32.to_nat(n)) == True{} : Bool}:
  Nt.lt.rw(U32.to_nat((t + P : U32)), Nat.add(U32.to_nat(P), U32.to_nat(t)), 512n+U32.to_nat(n),
    Equal.trans(Nat, U32.to_nat((t + P : U32)), Nat.add(U32.to_nat(t), U32.to_nat(P)), Nat.add(U32.to_nat(P), U32.to_nat(t)), ea, Nt.add.comm(U32.to_nat(t), U32.to_nat(P))),
    Nt.lt.add2(U32.to_nat(P), 512n, U32.to_nat(t), U32.to_nat(n), hp, Nt.nlt.le(U32.to_nat(t), U32.to_nat(n), htn)))

# x not root, from xq
def ANR(+r: Bool, +b: Bool, +h: {Bool.and(Bool.not(r), b) == True{} : Bool}) -> {r == False{} : Bool}:
  match r:
    case True{}:
      Nt.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the SJ after the data and the pad, for plain(t, z)
def SJN(+T: Arr.D.BT, +tt: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +size: U64.U64, +t: List<&2, CE1.Mm>, +z: Nat,
    +qa: Nat, +eqa: {U64.to_nat(base) == RL41.dd(qa) : Nat},
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.append(&2, U32, RL37.rw(T, tt, n), RL43.bin(inp, base, n)) == %s : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(tt)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    he: RL45.eofok(eof, RL43.bin(inp, base, n)))
    -> RL48.SJ(T, (tt + %s : U32), n, base, eof, inp, CE2.plain(t, z)):
  %%L16.DPZ(%s, CE2.plain(t, z)) : RL48.SJ(T, (tt + %s : U32), n, base, eof, inp, _)
  RL48.SJ_PAD(T, tt, n, base, eof, inp, %s, %s, RL43.EA(tt, n, %s, htn, hN, HDP.PADL(size)),
    RL48.SJ_WJ(T, tt, n, base, eof, inp, %s, qa, eqa, (hp, (hJ, (htn, (hN, (hB, he)))))))
""" % (REST, PAD, PADN, PAD, REST, PAD, PAD, REST))

# M3: after MT48
M3P = ("%s, %s, %s, %s, %s, %s,\n    r: L9.MTT(%s))") % (
    P13, ENVP, PREP, LQP, XP, P2, mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2"))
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
                            case (+base3, r7):
                              match r7:
                                case (+eof3, r8):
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
                                                      M3J(%s, %s, %s, %s, %s, %s, C2, f3, o3, T3, t3, n3, base3, eof3, e2, qa3, eq3, na3, fu2, j3)

def M3J(%s,
    +C2: Nat, +f3: Nat, +o3: U64.U64, +T3: Arr.D.BT, +t3: U32, +n3: U32, +base3: U64.U64, +eof3: Bool,
    +e2: {Tar.m_steps(C2, %s) == %s : Tar.Mt}, +qa3: Nat, +eq3: {U64.to_nat(base3) == RL41.dd(qa3) : Nat},
    +na3: {Bool.or(eof3, U32.is_eq(n3, Tar.wcap())) == True{} : Bool},
    +fu2: {Nat.is_lt(%s, Nat.add(%s, Nat.add(%s, %s))) == True{} : Bool},
    j3: RL45.WJ(T3, t3, n3, base3, eof3, inp, %s))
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
                    case (+hB3, he3):
                      +ea = RL43.EA(t3, n3, %s, htn3, hN3, HDP.PADL(size))
                      +w3 = WJLP(T3, t3, n3, base3, inp, %s, hJ3, htn3, hB3)
                      +eQL = Equal.trans(Nat, %s, List.length(&2, U32, List.append(&2, U32, d, %s)), Nat.add(%s, %s),
                        Equal.cong(List<&2, U32>, Nat, y => List.length(&2, U32, y), %s, List.append(&2, U32, d, %s), L16.APL(d, %s)), RL38.LEN_APP(d, %s))
                      +ep = Equal.trans(Nat, Nat.add(%s, %s), Nat.add(U64.to_nat(size), %s), RL41.dd(%s),
                        Equal.cong(Nat, Nat, y => Nat.add(y, %s), %s, U64.to_nat(size), L18.MLEN(%s, d, hmk)), Equal.sym(Nat, RL41.dd(%s), Nat.add(U64.to_nat(size), %s), HDP.PADW(size)))
                      +al = ALN(q2, Nat.add(qo, 128n), qa3, %s, %s, %s, %s, U64.to_nat(base3), U32.to_nat(t3), %s, %s, %s, %s, w1, eq2, eO, eQL, w3, eq3, ep)
                      +eqt = Equal.trans(Nat, U32.to_nat((t3 + %s : U32)), Nat.add(U32.to_nat(t3), %s), RL41.dd(%s), ea, al)
                      +hs3 = Nt.lt.rw(L17.lstk(%s), Tar.lnat(%s), 1n+B, L17.STKW(x, g, kv, %s, k), hiB)
                      +hx3 = Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %s, %s, k), hx)
                      +e = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), %s), Tar.m_steps(C2, %s), %s, L14.CH(C1, C2, %s, %s, e1), e2)
                      +gbh = L17.GB(x, %s, B, hs, hiB)
                      +fu = FUEL(%s, %s, %s, %s, %s, %s, %s, fu1, fu2, gbh)
                      (Nat.add(C1, C2), (%s, (e,
                        ((SJN(T3, t3, n3, base3, eof3, inp, size, t, z, qa3, eq3, hp3, hJ3, htn3, hN3, hB3, he3),
                         (HT(t3, n3, %s, ea, htn3, HDP.PADL(size)), ((%s, eqt), (na3, (hx3, L17.XV3(x, g, kv, %s, %s, k, B, (hon, (hg, hs)), hs3)))))),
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

# M2: after the head (MHT unpacked), MT48
MHT = "L15.MHT(f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, %s)" % (H, Q, CH)
w("""
# after the head: unpack MHT, run MT48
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
                        case (+base2, r6):
                          match r6:
                            case (+eof2, r7):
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
                                                                          M2W(%s, %s, %s, %s, %s, C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1, w)
""" % (P13, ENVP, PREP, LQP, XP, MHT, MST, A13, ENVA, PREA, LQA, XA))

# M2W: open the WJ at off + 512, run MT48 -> M3
P2W = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
       "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
       "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +na2: {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
       "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}, w: RL45.WJ(T2, (off + 512 : U32), n2, base2, eof2, inp, %s)") % (LOOK0, XQT, LW, CH, LW2, Q)
MTT = "L9.MTT(%s)" % mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2")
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
                    case (+hB, he):
                      +w1 = WJLP(T2, (off + 512 : U32), n2, base2, inp, %s, hJ, htn, hB)
                      +eO = Equal.trans(Nat, %s, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), RL52.OFFA(off, n2, 512, ho, hN),
                        Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                          Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                          Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                      +hJW = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T2, (off + 512 : U32), n2), RL43.bin(inp, base2, n2)), %s, List.append(&2, U32, d, %s), hJ, L16.APL(d, %s))
                      +hR = L13.SND(%s, %s, %s, %s, hf, fu1)
                      +hL = HLF(%s, %s, %s, %s, L17.GB(x, %s, B, hs, hiB), hR)
                      +hr = Equal.trans(Bool, Tar.xs_root(%s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
                      M3(%s, %s, %s, %s, %s, %s,
                        L9.MT48(%s, hr, L18.MLN(%s, d, hmk), L18.MHD(%s, d, hmk), hI, h8,
                          (hpf, (hJW, (htn, (hN, (hB, he))))), eq2, na2, L18.MLEN(%s, d, hmk), hL))
""" % (P13, ENVP, PREP, LQP, XP, P2W, MST,
       Q, O5N, Q, REST, REST,
       CH, R, LW, LW2,
       G, GBB, K, LW2, PAR,
       XK,
       A13, ENVA, PREA, LQA, XA, A2,
       mtargs("T2", "n2", "base2", "q2", "eof2", "f2", "o2"), F13, F13, F13))

# M1: open the look and INV, the head (ls15 HDM)
w("""
def M1(%s, %s, %s, px: L15.PXH(%s, 3n+%s),
    +q: L13.Lq, +log: List<&2, Fs.Xe>, i: L13.INV(q, inp, %s, B), +hf: {Nat.is_lt(%s, L13.qlw(q)) == True{} : Bool})
    -> L13.MST(%s, t, z, %s, B, q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t0, +n, +base, +eof, +x, +k}:
      match i:
        case (j, i1):
          match i1:
            case (+ht, i2):
              match i2:
                case (+hq, i3):
                  match hq:
                    case (+qt, +eqt):
                      match i3:
                        case (+na, i4):
                          match i4:
                            case (+hx, v):
                              match v:
                                case (+hon, v1):
                                  match v1:
                                    case (+hg, +hs):
                                      M2(%s, %s, %s, %s, %s,
                                        L15.HDM(f, o, T, t0, n, base, eof, x, k, inp, out, th, tr, mss, log, %s, %s, %s, hI, h8, j, ht, qt, eqt, na,
                                          L16.SP(%s, d, t, z), N, eN, hok, L18.MMOK(%s, d, hmk), {==}, hp, {==}, hon, hg, U, eU, px,
                                          L13.FST(%s, %s, %s, hf)))

# the member step for a regular member
def MS48(%s, %s, %s, px: L15.PXH(%s, 3n+%s))
    -> L13.MS(%s, t, z, %s, B, inp, out, th, tr, mss):
  q => log => i => hf => M1(%s, %s, %s, px, q, log, i, hf)
""" % (P13, ENVP, PREP, H, HL, S, C48, MM, C48,
       A13, ENVA, PREA, LQA, XA, S, Q, H, F13, F13, CH, R, LW,
       P13, ENVP, PREP, H, HL, MM, C48, A13, ENVA, PREA))

# defs are checked in file order: callees first
import re
txt = "\n".join(out)
k = txt.index("\n# after the data: the look at the next head")
head, tail = txt[:k], txt[k:]
parts = re.split(r"\n\n(?=#|def )", tail)
byname = {}
pre = []
for p_ in parts:
    m = re.search(r"^def ([A-Za-z0-9_.]+)\(", p_, re.M)
    if m: byname[m.group(1)] = p_
    elif p_.strip(): pre.append(p_)
order = ["M3J", "M3", "M2W", "M2", "M1", "MS48"]
assert sorted(order) == sorted(byname), byname.keys()
sys.stdout.write(head + "\n\n" + "\n\n".join(pre + [byname[n] for n in order]) + "\n")
