#!/usr/bin/env python3
# python3 proof/gen_xg30.py > proof/xg30.bend   (run from bend2-tar-demo)
# bridge-xgz 11, layer 30: xg21 LGMS for a regular member (kind 48) over the
# gzip'd standard input (ls19 MS48's twin).

F13 = "path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
A13 = "path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
P13 = ("+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, "
       "+uname: String, +gname: String, +link: String, +maj: U32, +min: U32")
H = "Hd.Mh{%s}" % F13
MM = "CE1.Mm{%s, d}" % H
PAD = "Ustar.padding(size)"
PADN = "U32.to_nat(%s)" % PAD
REST = "BL.app(BL.zeros(%s), CE2.plain(t, zz))" % PADN
Q = "BL.app(d, %s)" % REST
S = "CE2.plain(Con{%s, t}, zz)" % MM
LU = "List<&2, U32>"
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +zz: Nat, +B: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "d, t, zz, B, z, D, out, th, tr, mss"
PREP = ("+hmk: {CE21.mokm(%s) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {UT.h_okn(N, %s) == True{} : Bool}, "
        "+hp: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, "
        "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, "
        "+hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}, +hzz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, "
        "+gzv: Gz.Gzip<z, D>, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, "
        "+A: Nat, +eA: {A == Nat.add(Nat.add(%s, %s), 1n+%s) : Nat}") % (MM, H, BM, BM, BM)
PREA = "hmk, N, eN, hok, hp, hiB, hI, hzz, gzv, U, eU, A, eA"
HL = "RP7.pc(%s)" % H
CH = "3n+%s" % HL
KK = "Nat.add(2n, Nat.double(U64.to_nat(size)))"
K5 = "L8.k5(%s)" % KK
GBB = "L19.gb(B)"
COST = "cz48(%s, B, size)" % HL
CS = "Tar.comps(path)"
PAR = "Tar.ini(%s)" % CS
CMX = "L17.cm(x, %s)" % PAR
TODO = "Tar.ldrop(%s, %s)" % (CMX, PAR)
PP = "Tar.lnat(Tar.ldrop(%s, L17.nms(x)))" % CMX
G = "Nat.add(Nat.double(%s), Nat.add(Nat.double(List.length(&2, String, %s)), Nat.add(5n, 0n)))" % (PP, TODO)
XK = "RL51.xk(x, g, kv)"
A48 = ("path, (mode .&. 4095 : U32), uid, gid, size, mtime, Hd.pick(M.needm(%s), ns, 0), uname, gname, link, "
       "Hd.pick(Hd.is_dev(48), maj, 0), Hd.pick(Hd.is_dev(48), min, 0)") % H
X3 = "L17.x3(x, g, kv, %s, %s, k)" % (TODO, PP)
K3 = "(L3.oyn(%s, k) + 1 : U32)" % TODO
S0P = "(off + 512 : U32)"
IP = "Tar.in_fd()"
LOOK0 = ("Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t0}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, %s}}, x, False{}), "
         "CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log))") % IP
XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, eof2, %s}, f2, o2, x, False{}, off, n2, g, kv), "
       "Tar.Mw{RP6.oqc(RP6.OCY{k}), L12.ps0(), z, out, th, tr, mss, log})") % (H, IP)
LOOK2 = ("Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{Tar.WHead{(t3 + %s : U32)}, Arr.AR.toArr(T3), Tar.CGz{gs3, n3, eof3, %s}}, %s, False{}), "
         "CE3.mwy(%s, L12.ps0(), z, out, th, tr, mss, Con{CE1.rd(%s), log}))") % (PAD, IP, X3, K3, MM)
Q2 = "XG21.Lz{f3, o3, T3, (t3 + %s : U32), n3, b3, eof3, c3, %s, %s}" % (PAD, X3, K3)
POT0 = "Nat.add(Nat.add(c, c), RL29.lw(f, o))"
POT2 = "Nat.add(Nat.add(c2, c2), RL29.lw(f2, o2))"
POT3 = "Nat.add(Nat.add(c3, c3), RL29.lw(f3, o3))"
MTA = ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, f2, o2, T2, n2, eof2, gs2, b2, q2, c2, %s, False{}, k, L12.ps0(), "
       "z, z, D, out, th, tr, mss, log, d, %s, A") % (A48, TODO, CS, CS, PP, XK, IP, REST)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +b: U64.U64, +eof: Bool, -gs: Rr.Gs, +c: Nat, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, b, eof, gs, c, x, k, log"
QL = "XG21.Lz{f, o, T, t0, n, b, eof, c, x, k}"
MST = "XG21.LGMST(%s, t, zz, %s, B, %s, gs, log, z, D, out, th, tr, mss)" % (MM, COST, QL)
XP = ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
      "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(%s, A), %s) == True{} : Bool}") % (COST, POT0)
XA = "hx, hon, hg, hs, hf"
P2 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, -gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
      "e1: XG4.SE(C1, %s, %s), +q2: Nat, +eq2: {U64.to_nat(b2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
      "+w1: {Nat.add(Nat.add(U64.to_nat(b2), U32.to_nat(%s)), List.length(&2, U32, %s)) == List.length(&2, U32, D) : Nat}, "
      "+eO: {U32.to_nat(%s) == RL41.dd(Nat.add(qo, 128n)) : Nat}, "
      "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT, S0P, Q, S0P, POT0, CH, POT2)
A2 = "C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1"
QP = "Pk.q4(Nat.add(U64.to_nat(size), %s))" % PADN
QT2 = "Nat.sub(Nat.add(Nat.add(q2, Nat.add(qo, 128n)), %s), qa3)" % QP
LQ = "List.length(&2, U32, %s)" % Q
LD = "List.length(&2, U32, d)"
LR = "List.length(&2, U32, %s)" % REST
LI = "List.length(&2, U32, D)"
B2N = "U64.to_nat(b2)"
O5N = "U32.to_nat(%s)" % S0P
GQ = lambda T_, n_, e_, g_, b_, c_: "XG3.GQ<False{}, z, D, Rr.GWin{Arr.AR.toArr(%s), %s, %s, %s}, %s, %s>" % (T_, n_, e_, g_, b_, c_)

out = []
w = out.append
w("""# GENERATED by proof/gen_xg30.py (python3 proof/gen_xg30.py > proof/xg30.bend)
# bridge-xgz 11, layer 30: xg21 LGMS for a regular member (kind 48) over the
# gzip'd standard input, tar t (ls19 MS48's twin).
#   LGMS48(path.., d, t, zz, B, z, D, out, th, tr, mss, hmk: mokm(Mm{H, d}), N, eN,
#     hok: h_okn(N, H), hp: slen(path) <= 65536, hiB: |ini(comps path)| <= B,
#     hI: |D| < 2^64, hzz: |z| < 2^64, gzv: Gzip<z, D>, U, eU, A, eA (A = (Bm +
#     Bm) + (1 + Bm), Bm = |z| + |D| + 2), px: XG26.PXZ(H, Q, 3 + RP7.pc(H),
#     False, Tar.in_fd(), z, z, D, out, th))
#     : XG21.LGMS(Mm{H, d}, t, zz, cz48(RP7.pc(H), B, size), A, B, z, D, out, th, tr, mss),
#     H = Mh{path, 48, ..}, Q = d ++ zeros(padding(size)) ++ plain(t, zz),
#     cz48(P, B, size) = (3 + P) + (gb(B) + (2 + k5(2 + 2 size))) (ls19 gb).
#   Route: LGINV opened; ls16 SP (the stream at the head); xg26 HXZF (the
#   head at cost 3 + P; the streamed pax head is px); xg8 GLK at off + 512
#   (rl52 OFFA: no wrap; ls19 WJLP: the length fact); XQE's turn == xg29's
#   S0 by computation (ls19's arguments); xg29 MT48Z (the data, k5 at 2 +
#   2 size); xg8 GLK at t3; the look at WHead{t3 + pad}: LGINV by ls17 EA,
#   rl43 DD, ls16 DPZ (drop), ls19 ALN (4 | t3 + pad), ls17 XQ3/XV3/STKW;
#   fuel by HLZ2 (MT48Z's hL) and FUELZ2 (the total).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl29.bend as RL29
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl48.bend as RL48
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./ls3.bend as L3
import ./ls8.bend as L8
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls19.bend as L19
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg8.bend as XG8
import ./xg25.bend as XG25
import ./xg21.bend as XG21
import ./xg26.bend as XG26
import ./xg29.bend as XG29
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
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

# Costs
# -----

# Exported: a regular member's cost over the gzip source
def cz48(+P: Nat, +B: Nat, +size: U64.U64) -> Nat:
  Nat.add(3n+P, Nat.add(L19.gb(B), 2n+L8.k5(Nat.add(2n, Nat.double(U64.to_nat(size))))))

# (cH + (GB + X)) + A < a, a <= cH + a2, G <= GB: (G + X) + A < a2
def HLZ2(+a: Nat, +a2: Nat, +cH: Nat, +G: Nat, +GB: Nat, +X: Nat, +A: Nat,
    +hf: {Nat.is_lt(Nat.add(Nat.add(cH, Nat.add(GB, X)), A), a) == True{} : Bool}, +fu1: {Nat.is_lt(a, 1n+Nat.add(cH, a2)) == True{} : Bool},
    +gb: {Nat.is_lt(G, 1n+GB) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(G, X), A), a2) == True{} : Bool}:
  +h1 = Nt.lt.le(a, Nat.add(Nat.add(cH, Nat.add(GB, X)), A), Nat.add(cH, a2), hf, fu1)
  +h2 = Nt.lt.rw(Nat.add(cH, Nat.add(Nat.add(GB, X), A)), Nat.add(Nat.add(cH, Nat.add(GB, X)), A), Nat.add(cH, a2),
    Equal.sym(Nat, Nat.add(Nat.add(cH, Nat.add(GB, X)), A), Nat.add(cH, Nat.add(Nat.add(GB, X), A)), Arr.C4.Nat.add_assoc(cH, Nat.add(GB, X), A)), h1)
  +h3 = Nt.lt.addl.inv(cH, Nat.add(Nat.add(GB, X), A), a2, h2)
  Nt.le.lt(Nat.add(Nat.add(G, X), A), Nat.add(Nat.add(GB, X), A), a2, Nt.add.le.l(Nat.add(G, X), Nat.add(GB, X), A, Nt.add.le.l(G, GB, X, gb)), h3)

# (cH + R) + A < a: cH + A < a
def HFH(+cH: Nat, +R: Nat, +A: Nat, +a: Nat, +hf: {Nat.is_lt(Nat.add(Nat.add(cH, R), A), a) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(cH, A), a) == True{} : Bool}:
  Nt.le.lt(Nat.add(cH, A), Nat.add(Nat.add(cH, R), A), a, Nt.add.le.l(cH, Nat.add(cH, R), A, Nt.le.addr(cH, R)), hf)

# a <= cH + a2, a2 <= G + (K + a3), G <= GB: a <= (cH + (GB + (2 + K))) + a3
def FUELZ2(+a: Nat, +a2: Nat, +a3: Nat, +cH: Nat, +G: Nat, +GB: Nat, +K: Nat,
    +fu1: {Nat.is_lt(a, 1n+Nat.add(cH, a2)) == True{} : Bool}, +fu2: {Nat.is_lt(a2, 1n+Nat.add(G, Nat.add(K, a3))) == True{} : Bool},
    +gb: {Nat.is_lt(G, 1n+GB) == True{} : Bool}) -> {Nat.is_lt(a, 1n+Nat.add(Nat.add(cH, Nat.add(GB, 2n+K)), a3)) == True{} : Bool}:
  +R = Nat.add(GB, 2n+K)
  +s2 = Nt.add.le.l(G, GB, Nat.add(K, a3), gb)
  +s3 = Nt.add.le.r(GB, Nat.add(K, a3), Nat.add(2n+K, a3), Nt.le.addl(2n, Nat.add(K, a3)))
  +s4 = Equal.sym(Nat, Nat.add(R, a3), Nat.add(GB, Nat.add(2n+K, a3)), Arr.C4.Nat.add_assoc(GB, 2n+K, a3))
  +sA = Nt.le.trans(a2, Nat.add(G, Nat.add(K, a3)), Nat.add(R, a3), fu2, Nt.le.trans(Nat.add(G, Nat.add(K, a3)), Nat.add(GB, Nat.add(K, a3)), Nat.add(R, a3), s2, Nt.le.rwb(Nat.add(GB, Nat.add(K, a3)), Nat.add(GB, Nat.add(2n+K, a3)), Nat.add(R, a3), s4, s3)))
  +s6 = Nt.add.le.r(cH, a2, Nat.add(R, a3), sA)
  +s7 = Equal.sym(Nat, Nat.add(Nat.add(cH, R), a3), Nat.add(cH, Nat.add(R, a3)), Arr.C4.Nat.add_assoc(cH, R, a3))
  Nt.le.trans(a, Nat.add(cH, a2), Nat.add(Nat.add(cH, R), a3), fu1, Nt.le.rwb(Nat.add(cH, a2), Nat.add(cH, Nat.add(R, a3)), Nat.add(Nat.add(cH, R), a3), s7, s6))

# the window join from GLK's SJ: rw(T, t, n) ++ bin == S
def HJS(+D: List<&2, U32>, +T: Arr.D.BT, +t: U32, +n: U32, +b: U64.U64, +S: List<&2, U32>,
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), U32.to_nat(t)) == List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))) : List<&2, U32>},
    +hS: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))) == S : List<&2, U32>},
    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}) -> {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(D, b, n)) == S : List<&2, U32>}:
  Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(D, b, n)), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), U32.to_nat(t)), S,
    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), U32.to_nat(t)), List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(D, b, n)), RL48.DSPLIT(T, U32.to_nat(t), U32.to_nat(n), RL43.bin(D, b, n), htn)),
    Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), U32.to_nat(t)), List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))), S, hJ, hS))
""")

# G5: after MT48Z and GLK at t3
w("""
# the look at the next head: LGINV and the fuel
def G5(%s, %s, %s, %s, %s, %s,
    +C2: Nat, +f3: Nat, +o3: U64.U64, +T3: Arr.D.BT, +t3: U32, +n3: U32, +eof3: Bool, gs3: Rr.Gs, +b3: U64.U64, +c3: Nat,
    se2: XG4.SE(C2, %s, %s), +hS3: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))) == %s : %s},
    +htn3: {Nat.is_lt(U32.to_nat(n3), U32.to_nat(t3)) == False{} : Bool}, +qa3: Nat, +eq3: {U64.to_nat(b3) == RL41.dd(qa3) : Nat},
    +fu2: {Nat.is_lt(%s, 1n+Nat.add(%s, Nat.add(%s, %s))) == True{} : Bool},
    p: XG8.GLT(False{}, z, D, T3, t3, n3, eof3, gs3, b3, c3))
    -> %s:
  match p:
    case (sj, p1):
      match sj:
        case (+hp3, j1):
          match j1:
            case (+hJ3, j2):
              match j2:
                case (+hN3, j3):
                  match j3:
                    case (+hB3, j4):
                      match p1:
                        case (+hm3, gq4):
                          +ea = RL43.EA(t3, n3, %s, htn3, hN3, HDP.PADL(size))
                          +hJ3r = HJS(D, T3, t3, n3, b3, %s, hJ3, hS3, htn3)
                          +w3 = L19.WJLP(T3, t3, n3, b3, D, %s, hJ3r, htn3, hB3)
                          +eQL = Equal.trans(Nat, %s, List.length(&2, U32, List.append(&2, U32, d, %s)), Nat.add(%s, %s),
                            Equal.cong(List<&2, U32>, Nat, y => List.length(&2, U32, y), %s, List.append(&2, U32, d, %s), L16.APL(d, %s)), RL38.LEN_APP(d, %s))
                          +ep = Equal.trans(Nat, Nat.add(%s, %s), Nat.add(U64.to_nat(size), %s), RL41.dd(%s),
                            Equal.cong(Nat, Nat, y => Nat.add(y, %s), %s, U64.to_nat(size), L18.MLEN(%s, d, hmk)), Equal.sym(Nat, RL41.dd(%s), Nat.add(U64.to_nat(size), %s), HDP.PADW(size)))
                          +al = L19.ALN(q2, Nat.add(qo, 128n), qa3, %s, %s, %s, %s, U64.to_nat(b3), U32.to_nat(t3), %s, %s, %s, %s, w1, eq2, eO, eQL, w3, eq3, ep)
                          +eqt = Equal.trans(Nat, U32.to_nat((t3 + %s : U32)), Nat.add(U32.to_nat(t3), %s), RL41.dd(%s), ea, al)
                          +eb3 = Equal.trans(Nat, Nat.add(U64.to_nat(b3), U32.to_nat((t3 + %s : U32))), Nat.add(U64.to_nat(b3), Nat.add(U32.to_nat(t3), %s)), Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s),
                            Equal.cong(Nat, Nat, y => Nat.add(U64.to_nat(b3), y), U32.to_nat((t3 + %s : U32)), Nat.add(U32.to_nat(t3), %s), ea),
                            Equal.sym(Nat, Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s), Nat.add(U64.to_nat(b3), Nat.add(U32.to_nat(t3), %s)), Arr.C4.Nat.add_assoc(U64.to_nat(b3), U32.to_nat(t3), %s)))
                          +hSP = Equal.trans(%s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat((t3 + %s : U32)))), List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s)), CE2.plain(t, zz),
                            Equal.cong(Nat, %s, y => List.drop(&2, U32, D, y), Nat.add(U64.to_nat(b3), U32.to_nat((t3 + %s : U32))), Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s), eb3),
                            Equal.trans(%s, List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s)), List.drop(&2, U32, List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))), %s), CE2.plain(t, zz),
                              Equal.sym(%s, List.drop(&2, U32, List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))), %s), List.drop(&2, U32, D, Nat.add(Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s)), RL43.DD(D, Nat.add(U64.to_nat(b3), U32.to_nat(t3)), %s)),
                              Equal.trans(%s, List.drop(&2, U32, List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))), %s), List.drop(&2, U32, %s, %s), CE2.plain(t, zz),
                                Equal.cong(%s, %s, y => List.drop(&2, U32, y, %s), List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))), %s, hS3), L16.DPZ(%s, CE2.plain(t, zz)))))
                          +hs3 = Nt.lt.rw(L17.lstk(%s), Tar.lnat(%s), 1n+B, L17.STKW(x, g, kv, %s, k), hiB)
                          +hx3 = Equal.trans(Bool, L13.xq(%s), L13.xq(x), True{}, L17.XQ3(x, g, kv, %s, %s, k), hx)
                          +gbh = L17.GB(x, %s, B, hs, hiB)
                          +fu = FUELZ2(%s, %s, %s, %s, %s, %s, %s, fu1, fu2, gbh)
                          (Nat.add(C1, C2), (%s, (gs3, (XG4.SEC(C1, C2, %s, %s, %s, e1, se2),
                            ((gq4, (hSP, ((qa3, eq3), ((%s, eqt), (hx3, L17.XV3(x, g, kv, %s, %s, k, B, (hon, (hg, hs)), hs3)))))),
                             fu)))))
""" % (P13, ENVP, PREP, LQP, XP, P2,
       XQT, LOOK2, REST, LU,
       POT2, G, K5, POT3,
       MST,
       PAD, REST, REST,
       LQ, REST, LD, LR, Q, REST, REST, REST,
       LD, PADN, PADN, QP, PADN, LD, F13, QP, PADN,
       QP, B2N, O5N, LQ, LD, LR, PADN, LI,
       PAD, PADN, QT2,
       PAD, PADN, PADN, PAD, PADN, PADN, PADN, PADN,
       LU, PAD, PADN, LU, PAD, PADN,
       LU, PADN, PADN, LU, PADN, PADN, PADN,
       LU, PADN, REST, PADN, LU, LU, PADN, REST, PADN,
       X3, PAR, PAR,
       X3, TODO, PP,
       PAR,
       POT0, POT2, POT3, CH, G, GBB, K5,
       Q2, LOOK0, XQT, LOOK2,
       QT2, TODO, PP))

# G4: MT48Z's result unpacked, GLK at t3
MTZ = "XG29.MTZT(%s)" % MTA
w("""
def G4(%s, %s, %s, %s, %s, %s,
    r: %s)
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
                            case (+eof3, r7):
                              match r7:
                                case (gs3, r8):
                                  match r8:
                                    case (+b3, r9):
                                      match r9:
                                        case (+c3, r10):
                                          match r10:
                                            case (se2, r11):
                                              match r11:
                                                case (gq3, r12):
                                                  match r12:
                                                    case (+hS3, r13):
                                                      match r13:
                                                        case (+htn3, r14):
                                                          match r14:
                                                            case (hq3, +fu2):
                                                              match hq3:
                                                                case (+qa3, +eq3):
                                                                  G5(%s, %s, %s, %s, %s, %s, C2, f3, o3, T3, t3, n3, eof3, gs3, b3, c3, se2, hS3, htn3, qa3, eq3, fu2,
                                                                    XG8.GLK(False{}, z, D, gzv, T3, t3, n3, eof3, gs3, b3, c3, gq3, qa3, eq3))
""" % (P13, ENVP, PREP, LQP, XP, P2, MTZ, MST, A13, ENVA, PREA, LQA, XA, A2))

# G3: GLK at off + 512 unpacked; MT48Z
P3 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
      "e1: XG4.SE(C1, %s, %s), +hQ: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))) == %s : %s}, "
      "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +q2: Nat, +eq2: {U64.to_nat(b2) == RL41.dd(q2) : Nat}, "
      "+qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, +fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT, Q, LU, POT0, CH, POT2)
A3 = "C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, hQ, ho, q2, eq2, qo, eqo, fu1"
DS0 = "List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), %s))" % O5N
w("""
def G3(%s, %s, %s, %s, %s, %s,
    p: XG8.GLT(False{}, z, D, T2, %s, n2, eof2, gs2, b2, c2))
    -> %s:
  match p:
    case (sj, p1):
      match sj:
        case (+hp2, j1):
          match j1:
            case (+hJ2, j2):
              match j2:
                case (+hN2, j3):
                  match j3:
                    case (+hB2, j4):
                      match p1:
                        case (+hm2, gq2):
                          +e5 = RL52.OFFA(off, n2, 512, ho, hN2)
                          +eD = Equal.cong(Nat, %s, y => List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), y)), %s, Nat.add(U32.to_nat(off), 512n), e5)
                          +hSQ = Equal.trans(%s, %s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))), %s, eD, hQ)
                          +hSm = Equal.trans(%s, %s, %s, List.append(&2, U32, d, %s), hSQ, L16.APL(d, %s))
                          +htnm = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n2), %s), Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(n2), y), %s, Nat.add(U32.to_nat(off), 512n), e5), ho)
                          +hJQ = HJS(D, T2, %s, n2, b2, %s, hJ2, hSQ, htnm)
                          +w1 = L19.WJLP(T2, %s, n2, b2, D, %s, hJQ, htnm, hB2)
                          +eO = Equal.trans(Nat, %s, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), e5,
                            Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                              Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                              Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                          +gbh = L17.GB(x, %s, B, hs, hiB)
                          +hL = HLZ2(%s, %s, %s, %s, %s, 2n+%s, A, hf, fu1, gbh)
                          +hr = Equal.trans(Bool, Tar.xs_root(%s), Tar.xs_root(x), False{}, L17.XRK(x, g, kv), L19.ANR(Tar.xs_root(x), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), hx))
                          G4(%s, %s, %s, %s, %s, C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1,
                            XG29.MT48Z(%s, gzv, hzz, {==}, {==}, hI, eA, hr, L18.MLN(%s, d, hmk), L18.MHD(%s, d, hmk),
                              gq2, hSm, htnm, eq2, L18.MLEN(%s, d, hmk), hL))
""" % (P13, ENVP, PREP, LQP, XP, P3, S0P, MST,
       LU, O5N,
       LU, DS0, Q,
       LU, DS0, Q, REST, REST,
       O5N, O5N,
       S0P, Q,
       S0P, Q,
       O5N,
       PAR,
       POT0, POT2, CH, G, GBB, K5,
       XK,
       A13, ENVA, PREA, LQA, XA,
       MTA, F13, F13, F13))

# G2: HXZ unpacked, GLK at off + 512
HXZ = ("XG25.HXZ(f, o, T, t0, n, eof, gs, b, c, False{}, %s, x, False{}, RP6.oqc(RP6.OCY{k}), L12.ps0(), z, z, D, out, th, tr, mss, log, %s, %s, %s)"
       % (IP, H, Q, CH))
w("""
def G2(%s, %s, %s, %s, %s,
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
                                                                                  G3(%s, %s, %s, %s, %s, C1, f2, o2, T2, n2, eof2, gs2, b2, c2, off, g, kv, e1, hQ, ho, q2, eq2, qo, eqo, fu1,
                                                                                    XG8.GLK(False{}, z, D, gzv, T2, %s, n2, eof2, gs2, b2, c2, gq, q2, eq2))
""" % (P13, ENVP, PREP, LQP, XP, HXZ, MST,
       A13, ENVA, PREA, LQA, XA, S0P))

# G1: LGINV opened, the head
PX = "px: XG26.PXZ(%s, %s, %s, False{}, %s, z, z, D, out, th)" % (H, Q, CH, IP)
w("""
def G1(%s, %s, %s, %s,
    +q: XG21.Lz, gs: Rr.Gs, +log: List<&2, Fs.Xe>, i: XG21.LGINV(q, gs, z, D, %s, B), +hf: {Nat.is_lt(Nat.add(%s, A), XG21.lpot(q)) == True{} : Bool})
    -> XG21.LGMST(%s, t, zz, %s, B, q, gs, log, z, D, out, th, tr, mss):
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
                                          G2(%s, %s, %s, %s, %s,
                                            XG26.HXZF(f, o, t0, T, n, eof, gs, b, c, False{}, %s, x, False{}, RP6.OCY{k}, L12.ps0(), z, z, D, out, th, tr, mss, log, %s, %s,
                                              gzv, hzz, {==}, {==}, hI, g, qb, eb, qt, et,
                                              Equal.trans(%s, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t0))), %s, BL.app(BL.str_bytes(Hd.head(%s)), %s), hS, L16.SP(%s, d, t, zz)),
                                              N, eN, hok, L18.MMOK(%s, d, hmk), {==}, hp, {==}, hon, hg, U, eU, A, eA, %s, {==}, px,
                                              HFH(%s, Nat.add(%s, 2n+%s), A, %s, hf)))

# Exported: the member step for a regular member over the gzip'd standard input
def LGMS48(%s, %s, %s, %s)
    -> XG21.LGMS(%s, t, zz, %s, A, B, z, D, out, th, tr, mss):
  +q => gs => +log => i => +hf => G1(%s, %s, %s, px, q, gs, log, i, hf)
""" % (P13, ENVP, PREP, PX, S, COST, MM, COST,
       A13, ENVA, PREA, LQA, XA,
       IP, H, Q,
       LU, S, H, Q, F13,
       F13, CH,
       CH, GBB, K5, POT0,
       P13, ENVP, PREP, PX, MM, COST, A13, ENVA, PREA))

import re, sys
txt = "\n".join(out)
k = txt.index("\n# the look at the next head")
head, tail = txt[:k], txt[k:]
parts = re.split(r"\n\n(?=#|def )", tail)
byname = {}
pre = []
for p_ in parts:
    m = re.search(r"^def ([A-Za-z0-9_.]+)\(", p_, re.M)
    if m: byname[m.group(1)] = p_
    elif p_.strip(): pre.append(p_)
order = ["G5", "G4", "G3", "G2", "G1", "LGMS48"]
assert sorted(order) == sorted(byname), byname.keys()
sys.stdout.write(head + "\n\n" + "\n\n".join(pre + [byname[n] for n in order]) + "\n")
