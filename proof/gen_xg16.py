#!/usr/bin/env python3
# Generates proof/xg16.bend: GES_P, the end of tar x's gzip walk
# (bridge-xgz 6).   python3 proof/gen_xg16.py > proof/xg16.bend
IP = "ip"
MW = "Tar.Mw{os, ps, inp, mo, th, tr, ms, log}"
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
AB = "Nat.add(Nat.add(%s, %s), 1n+%s)" % (BM, BM, BM)
LW = "RL29.lw"
CTX = "+kb: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +mo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
CTA = "kb, ip, x, v, os, ps, inp, z, D, mo, th, tr, ms, log"
PRE = "+gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hn: {String.eq(ip, \"/dev/stdin\") == Bool.not(kb) : Bool}, +hF: {XG6.fsrc(kb, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}"
PRA = "gzv, hz, hn, hF, hI"
PR4 = "gzv, hz, hn, hF"

def LH(f, o, t, T, gs, n, e):
    return "Tar.m_turn(Tar.pl_go(%s, %s, Tar.AcWin{Tar.WHead{%s}, Arr.AR.toArr(%s), Tar.CGz{%s, %s, %s, %s}}, x, v), %s)" % (f, o, t, T, gs, n, e, IP, MW)

def GH(f, o, t, T, gs, n, e):
    return "Tar.pl_go(%s, %s, Tar.AcWin{Tar.WHead{%s}, Arr.AR.toArr(%s), Tar.CGz{%s, %s, %s, %s}}, x, v)" % (f, o, t, T, gs, n, e, IP)

def GE(f, o, T, gs, n, e):
    return "Tar.pl_go(%s, %s, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(%s), Tar.CGz{%s, %s, %s, %s}}, x, v)" % (f, o, T, gs, n, e, IP)

def LE(f, o, T, gs, n, e):
    return "Tar.m_turn(%s, %s)" % (GE(f, o, T, gs, n, e), MW)

def FIN(f, o):
    return "Tar.m_turn(Tar.x_fin(x, \"\", %s, %s), %s)" % (f, o, MW)

def POT(c, f, o):
    return "Nat.add(Nat.add(%s, %s), %s(%s, %s))" % (c, c, LW, f, o)

def GQ(T, n, e, gs, b, c):
    return "XG3.GQ<kb, z, D, Rr.GWin{Arr.AR.toArr(%s), %s, %s, %s}, %s, %s>" % (T, n, e, gs, b, c)

SBT = "Nat.add(U64.to_nat(b), U32.to_nat(t))"
SBT2 = "Nat.add(U64.to_nat(b2), U32.to_nat(t2))"
S2 = "List.drop(&2, U32, D, %s)" % SBT2
S0 = "List.drop(&2, U32, D, %s)" % SBT
Z = "BL.zeros(Nat.add(512n, e))"
ZQ = "BL.app(BL.zeros(512n), BL.zeros(e))"
HFT = "{Nat.is_lt(Nat.add(Nat.add(A, 8n), R), %s) == True{} : Bool}" % POT("c", "f", "o")
EAT = "{A == %s : Nat}" % AB

# the look in GESQ's form (x, ps matched; os := OqM; mo := out)
XS = "Tar.Xs{on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk}"
XO = "RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)"
MQ = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}"
LQ = "Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, ip}}, %s, v), %s)" % (XS, MQ)
LQO = "Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, ip}}, %s, v), %s)" % (XO, MQ)
FQ = "Tar.m_turn(Tar.x_fin(%s, \"\", f4, o4), %s)" % (XO, MQ)
FC = "RL31.fc(defer, RL13.slen(stk))"
XC = "+on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>"
XA = "on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk"
HRX = "{Bool.and(Bool.and(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))), Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w)))) == True{} : Bool}"
XW = "RL53.xw([], M.Xs{M.Ps{w, fdsX}, dfs})"
GX = "+kb: Bool, +ip: String, +v: Bool, +inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32"
GXA = "kb, ip, v, inp, z, D, out, th"
GPRE = "+gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hn: {String.eq(ip, \"/dev/stdin\") == Bool.not(kb) : Bool}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}"
GPRA = "gzv, hz, hn, hI"
EU = "+U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}"
GCTA = "kb, ip, %s, v, Tar.OqM{}, M.Ps{w, fds}, inp, z, D, out, th, tr, ms, log" % XO

d = dict(CTX=CTX, CTA=CTA, PRE=PRE, PRA=PRA, PR4=PR4, BM=BM, AB=AB, MW=MW, HFT=HFT, EAT=EAT, SBT=SBT, SBT2=SBT2, S2=S2, S0=S0, Z=Z, ZQ=ZQ,
         L0=LH("f", "o", "t", "T", "gs", "n", "eof"), L2=LH("f2", "o2", "t2", "T2", "gs2", "n2", "e2"),
         L3H=LH("1n+f3", "o3", "t2", "T2", "gs2", "n2", "e2"), L3E=LE("f3", "o3", "T2", "gs2", "n2", "e2"),
         G3H=GH("1n+f3", "o3", "t2", "T2", "gs2", "n2", "e2"), G3E=GE("f3", "o3", "T2", "gs2", "n2", "e2"),
         F4=FIN("f4", "o4"), GQ0=GQ("T", "n", "eof", "gs", "b", "c"), GQ2=GQ("T2", "n2", "e2", "gs2", "b2", "c2"),
         P0=POT("c", "f", "o"), P2=POT("c2", "f2", "o2"), CC2="Nat.add(c2, c2)",
         XS=XS, XO=XO, MQ=MQ, LQ=LQ, LQO=LQO, FQ=FQ, FC=FC, XC=XC, XA=XA, HRX=HRX, XW=XW, GX=GX, GXA=GXA, GPRE=GPRE, GPRA=GPRA, EU=EU, GCTA=GCTA)

out = '''# bridge-xgz 6, layer 16: GES_P, the end of tar x's gzip walk: XG15.GES
# proved (rl60 ESQ's twin on the gzip source, stdin and file alike).
# Generated by proof/gen_xg16.py.
#   FP1 / FP2 / FP3: the fuel arithmetic (A = 2Bm + (1 + Bm), Bm = |z| +
#     |D| + 2; the look's potential P = (c + c) + lw(f, o) above (A + 8) + R).
#   HEZ: C steps from a header look over CGz to x_fin's turn at (f4, o4)
#     with R < lw(f4, o4).
#   HE: from a header look whose stream from b + t is zeros(512 + e), with
#     GQ, 4 | b, 4 | t: xg11 HEADZ (to a ready look; b2 + t2 == b + t) ->
#     xg8 GLK (SJ over D at the ready look; c2 < Bm) -> xg10 RDYW (kz
#     from xg11 LWB) -> xg14 HENDZ (the zero block: the look at WEnd) ->
#     xg12 ENDG (R := the end pass's fuel) : HEZ.
#   GESQ: GINV taken apart (as rl60 ESQ), rl61 QB.x for the descriptor
#     bound, HE, then rl60 FINX from x_fin.
#   GES_P(e, U, eU, kb, ip, v, inp, z, D, out, th, A, eA, gzv, hz, hn, hI)
#     : XG15.GES(512 + e, U, A, kb, ip, v, inp, z, D, out, th).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl13.bend as RL13
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ./rl60.bend as RL60
import ./rl61.bend as RL61
import ./ce2.bend as CE2
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ./xg8.bend as XG8
import ./xg10.bend as XG10
import ./xg11.bend as XG11
import ./xg12.bend as XG12
import ./xg14.bend as XG14
import ./xg15.bend as XG15
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# A = 2B + (1 + B) and (A + 8) + R < P: 2B + (1 + B) < P
def FP1(+A: Nat, +R: Nat, +P: Nat, +B: Nat, +eA: {A == Nat.add(Nat.add(B, B), 1n+B) : Nat}, +hf: {Nat.is_lt(Nat.add(Nat.add(A, 8n), R), P) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(B, B), 1n+B), P) == True{} : Bool}:
  +hA = Nt.le.lt(A, Nat.add(Nat.add(A, 8n), R), P, Nt.le.trans(A, Nat.add(A, 8n), Nat.add(Nat.add(A, 8n), R), Nt.le.addr(A, 8n), Nt.le.addr(Nat.add(A, 8n), R)), hf)
  Nt.lt.rw(Nat.add(Nat.add(B, B), 1n+B), A, P, Equal.sym(Nat, A, Nat.add(Nat.add(B, B), 1n+B), eA), hA)

# 2B + (1 + B) < P <= P2: 2B + 1 < P2
def FP2(+B: Nat, +P: Nat, +P2: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(B, B), 1n+B), P) == True{} : Bool}, +hp: {Nat.is_lt(P, 1n+P2) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(B, B), 1n), P2) == True{} : Bool}:
  +x1 = Nt.add.le.r(Nat.add(B, B), 1n, 1n+B, Nt.le.addr(1n, B))
  Nt.LTLE(Nat.add(Nat.add(B, B), 1n), P, P2, Nt.le.lt(Nat.add(Nat.add(B, B), 1n), Nat.add(Nat.add(B, B), 1n+B), P, x1, h), hp)

# (A + 8) + R < P <= cc + L2 <= cc + (1 + L3): 2B + (1 + (B + R)) < cc + L3
def FP3(+A: Nat, +R: Nat, +B: Nat, +P: Nat, +cc: Nat, +L2: Nat, +L3: Nat, +eA: {A == Nat.add(Nat.add(B, B), 1n+B) : Nat},
    +hf: {Nat.is_lt(Nat.add(Nat.add(A, 8n), R), P) == True{} : Bool}, +hp: {Nat.is_lt(P, 1n+Nat.add(cc, L2)) == True{} : Bool}, +d: {Nat.is_lt(L2, 1n+1n+L3) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(B, B), 1n+Nat.add(B, R)), Nat.add(cc, L3)) == True{} : Bool}:
  +hL2 = Nt.le.rwb(Nat.add(cc, L2), Nat.add(cc, 1n+L3), 1n+Nat.add(cc, L3), Arr.C4.Nat.add_succ(cc, L3), Nt.add.le.r(cc, L2, 1n+L3, d))
  +hP = Nt.le.trans(P, Nat.add(cc, L2), 1n+Nat.add(cc, L3), hp, hL2)
  +hH = Nt.LTLE(Nat.add(Nat.add(A, 8n), R), P, 1n+Nat.add(cc, L3), hf, hP)
  +h8 = Nt.lt.sub2(A, Nat.add(A, 8n), 1n+Nat.add(A, 7n), Arr.C4.Nat.add_succ(A, 7n), Nt.le.addr(A, 7n))
  +hG = Nt.add.le.l(1n+A, Nat.add(A, 8n), R, h8)
  +eG = Equal.trans(Nat, Nat.add(Nat.add(B, B), 1n+Nat.add(B, R)), Nat.add(Nat.add(Nat.add(B, B), 1n+B), R), Nat.add(A, R),
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(B, B), 1n+B), R), Nat.add(Nat.add(B, B), 1n+Nat.add(B, R)), Arr.C4.Nat.add_assoc(Nat.add(B, B), 1n+B, R)),
    Equal.cong(Nat, Nat, a => Nat.add(a, R), Nat.add(Nat.add(B, B), 1n+B), A, Equal.sym(Nat, A, Nat.add(Nat.add(B, B), 1n+B), eA)))
  Nt.lt.le(Nat.add(Nat.add(A, 8n), R), Nat.add(Nat.add(B, B), 1n+Nat.add(B, R)), Nat.add(cc, L3), Nt.lt.rw(Nat.add(Nat.add(B, B), 1n+Nat.add(B, R)), Nat.add(A, R), Nat.add(Nat.add(A, 8n), R), eG, hG), hH)

# Exported: C steps from a header look to x_fin's turn, R < lw there
def HEZ(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +R: Nat, %(CTX)s) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f4 => Sigma<&1, &1, U64.U64, o4 =>
  Sigma<&1, &1, XG4.SE(C, %(L0)s, %(F4)s), _ =>
  {Nat.is_lt(R, RL29.lw(f4, o4)) == True{} : Bool}>>>>

# ENDG's result: the steps composed
def HE5(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +R: Nat, %(CTX)s,
    +C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +e2: Bool, -gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, +c3: Nat, +f3: Nat, +o3: U64.U64,
    se1: XG4.SE(C1, %(L0)s, %(L2)s), se3: XG4.SE(c3, %(L2)s, %(L3H)s), +eH: {%(L3H)s == %(L3E)s : Tar.Mt},
    r: XG12.EZT(f3, o3, T2, n2, e2, gs2, b2, c2, R, %(CTA)s))
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  match r:
    case (+C4, r1):
      match r1:
        case (+f4, r2):
          match r2:
            case (+o4, r3):
              match r3:
                case (se4, +hR):
                  (Nat.add(C1, Nat.add(c3, C4)), (f4, (o4, (XG4.SEC(C1, Nat.add(c3, C4), %(L0)s, %(L2)s, %(F4)s, se1,
                    XG4.SEC(c3, C4, %(L2)s, %(L3E)s, %(F4)s, XG4.SEY(c3, %(L2)s, %(L3H)s, %(L3E)s, eH, se3), se4)), hR))))

# after RDYW: HENDZ, ENDG
def HE4(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s,
    +C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +e2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, se1: XG4.SE(C1, %(L0)s, %(L2)s),
    rd2: RL48.RDYH(e2, t2, n2), +hbt: {%(SBT2)s == %(SBT)s : Nat}, +qt2: Nat, +et2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hp2: {Nat.is_lt(%(P0)s, 1n+%(P2)s) == True{} : Bool},
    j2: RL48.SJ(T2, t2, n2, b2, e2, D, %(S2)s), g3: %(GQ2)s,
    +c3: Nat, +f3: Nat, +o3: U64.U64, se3: XG4.SE(c3, %(L2)s, %(L3H)s), +d3: {Nat.is_lt(RL29.lw(f2, o2), 1n+RL29.lw(1n+f3, o3)) == True{} : Bool})
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  +hS2 = Equal.trans(List<&2, U32>, %(S2)s, %(S0)s, %(ZQ)s,
    Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, D, k), %(SBT2)s, %(SBT)s, hbt),
    Equal.trans(List<&2, U32>, %(S0)s, %(Z)s, %(ZQ)s, hS, RL60.ZA(512n, e)))
  +eH = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, %(MW)s), %(G3H)s, %(G3E)s,
    XG14.HENDZ(f3, o3, T2, t2, n2, b2, gs2, e2, ip, x, v, D, %(S2)s, BL.zeros(e), j2, rd2, hS2, qt2, et2))
  +d3b = Nt.le.rwb(RL29.lw(f2, o2), RL29.lw(1n+f3, o3), 1n+RL29.lw(f3, o3), RL29.LWS(f3, o3), d3)
  +hP2 = FP3(A, R, %(BM)s, %(P0)s, %(CC2)s, RL29.lw(f2, o2), RL29.lw(f3, o3), eA, hf, hp2, d3b)
  HE5(f, o, t, T, n, eof, gs, R, %(CTA)s, C1, f2, o2, T2, t2, n2, e2, gs2, b2, c2, c3, f3, o3, se1, se3, eH,
    XG12.ENDG(%(BM)s, f3, o3, T2, n2, e2, gs2, b2, c2, R, %(CTA)s, %(PR4)s, g3, Nt.le.addr(%(BM)s, c2), hP2))

# RDYW's result
def HE3c(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s,
    +C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +e2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, se1: XG4.SE(C1, %(L0)s, %(L2)s),
    rd2: RL48.RDYH(e2, t2, n2), +hbt: {%(SBT2)s == %(SBT)s : Nat}, +qt2: Nat, +et2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hp2: {Nat.is_lt(%(P0)s, 1n+%(P2)s) == True{} : Bool},
    j2: RL48.SJ(T2, t2, n2, b2, e2, D, %(S2)s), g3: %(GQ2)s,
    y: XG10.RDYW.t(f2, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, e2, ip}, x, v, os, ps, inp, mo, th, tr, ms, log))
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  match y:
    case (+c3, y1):
      match y1:
        case (+f3, y2):
          match y2:
            case (+o3, y3):
              match y3:
                case (se3, +d3):
                  HE4(f, o, t, T, n, eof, gs, b, c, R, A, %(CTA)s, %(PRA)s, eA, e, hS, hf, C1, f2, o2, T2, t2, n2, e2, gs2, b2, c2, se1,
                    rd2, hbt, qt2, et2, hp2, j2, g3, c3, f3, o3, se3, d3)

# GLK's result: kz from LWB, RDYW
def HE3b(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s,
    +C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +e2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, se1: XG4.SE(C1, %(L0)s, %(L2)s),
    rd2: RL48.RDYH(e2, t2, n2), +hbt: {%(SBT2)s == %(SBT)s : Nat}, +qt2: Nat, +et2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hp2: {Nat.is_lt(%(P0)s, 1n+%(P2)s) == True{} : Bool},
    l: XG8.GLT(kb, z, D, T2, t2, n2, e2, gs2, b2, c2))
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  match l:
    case (j2, l1):
      match l1:
        case (+hm2, g3):
          +hA = FP1(A, R, %(P0)s, %(BM)s, eA, hf)
          +kz = RL60.KZ(f2, o2, 0n, XG11.LWB(RL29.lw(f2, o2), c2, %(BM)s, 1n, FP2(%(BM)s, %(P0)s, %(P2)s, hA, hp2), hm2))
          HE3c(f, o, t, T, n, eof, gs, b, c, R, A, %(CTA)s, %(PRA)s, eA, e, hS, hf, C1, f2, o2, T2, t2, n2, e2, gs2, b2, c2, se1,
            rd2, hbt, qt2, et2, hp2, j2, g3,
            XG10.RDYW(f2, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, e2, ip}, x, v, os, ps, inp, mo, th, tr, ms, log, kz))

# at the ready look: GLK
def HE3(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s,
    +C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +e2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat, se1: XG4.SE(C1, %(L0)s, %(L2)s),
    g2: %(GQ2)s, rd2: RL48.RDYH(e2, t2, n2), +hbt: {%(SBT2)s == %(SBT)s : Nat},
    ab2: Sigma<&1, &1, Nat, q => {U64.to_nat(b2) == RL41.dd(q) : Nat}>, at2: Sigma<&1, &1, Nat, q => {U32.to_nat(t2) == RL41.dd(q) : Nat}>,
    +hp2: {Nat.is_lt(%(P0)s, 1n+%(P2)s) == True{} : Bool})
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  match ab2:
    case (+qb2, +eb2):
      match at2:
        case (+qt2, +et2):
          HE3b(f, o, t, T, n, eof, gs, b, c, R, A, %(CTA)s, %(PRA)s, eA, e, hS, hf, C1, f2, o2, T2, t2, n2, e2, gs2, b2, c2, se1,
            rd2, hbt, qt2, et2, hp2, XG8.GLK(kb, z, D, gzv, T2, t2, n2, e2, gs2, b2, c2, g2, qb2, eb2))

# HEADZ's result taken apart
def HE2(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s, r: XG11.HZT(f, o, t, T, n, eof, gs, b, c, %(CTA)s))
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  match r:
    case (+C1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+T2, r4):
                  match r4:
                    case (+t2, r5):
                      match r5:
                        case (+n2, r6):
                          match r6:
                            case (+e2, r7):
                              match r7:
                                case (gs2, r8):
                                  match r8:
                                    case (+b2, r9):
                                      match r9:
                                        case (+c2, r10):
                                          match r10:
                                            case (se1, r11):
                                              match r11:
                                                case (g2, r12):
                                                  match r12:
                                                    case (rd2, r13):
                                                      match r13:
                                                        case (+hbt, r14):
                                                          match r14:
                                                            case (ab2, r15):
                                                              match r15:
                                                                case (at2, +hp2):
                                                                  HE3(f, o, t, T, n, eof, gs, b, c, R, A, %(CTA)s, %(PRA)s, eA, e, hS, hf, C1, f2, o2, T2, t2, n2, e2, gs2, b2, c2, se1,
                                                                    g2, rd2, hbt, ab2, at2, hp2)

# Exported: from a header look over CGz whose stream is zeros(512 + e), to x_fin
def HE(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, gs: Rr.Gs, +b: U64.U64, +c: Nat, +R: Nat, +A: Nat, %(CTX)s, %(PRE)s, +eA: %(EAT)s, +e: Nat,
    g: %(GQ0)s, +qb: Nat, +eb: {U64.to_nat(b) == RL41.dd(qb) : Nat}, +qt: Nat, +et: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +hS: {%(S0)s == %(Z)s : List<&2, U32>}, +hf: %(HFT)s)
    -> HEZ(f, o, t, T, n, eof, gs, R, %(CTA)s):
  +hA = FP1(A, R, %(P0)s, %(BM)s, eA, hf)
  HE2(f, o, t, T, n, eof, gs, b, c, R, A, %(CTA)s, %(PRA)s, eA, e, hS, hf,
    XG11.HEADZ(%(BM)s, f, o, t, T, n, eof, gs, b, c, %(CTA)s, %(PRA)s, Nt.le.addr(%(BM)s, c), hA, XG11.STEP(f, o, t, T, n, eof, gs, b, c, %(CTA)s, %(PRA)s, g, qb, eb, qt, et, hA)))

# rl60 GL from xg4 SE steps (the first Mt erased; xg15 PW)
def GLS(+C: Nat, -Y0: Tar.Mt, -Y: Tar.Mt, +W: Fs.World, se: XG4.SE(C, Y0, Y), r: RL60.RTM(Y, W)) -> RL60.RTM(Y0, W):
  match r:
    case (+C2, r1):
      match r1:
        case (ew, es):
          eS = se(C2)
          (Nat.add(C, C2), XG15.PW(Tar.m_steps(Nat.add(C, C2), Y0), Tar.m_steps(C2, Y), W, eS, ew, es))

# HE's result and the end pass: rl60 FINX
def GESR2(+e: Nat, %(EU)s, %(GX)s, %(XC)s,
    +w: Fs.World, +fds: List<&2, M.Fd>, +fdsX: List<&2, M.Fd>, +dfs: List<&2, M.Df>,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -gs: Rr.Gs,
    +hd: {RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool},
    +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool}, +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hb: {Nat.is_lt(RL31.bnd(defer, M.flen(fds)), U) == True{} : Bool},
    s: Sigma<&1, &1, Nat, d => {RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)) == Some{d} : Maybe<&2, Nat>}>,
    r: HEZ(f, o, t, T, n, eof, gs, %(FC)s, %(GCTA)s))
    -> RL60.RTM(%(LQO)s, %(XW)s):
  match s:
    case (+d0, +hS0):
      match r:
        case (+C, r1):
          match r1:
            case (+f4, r2):
              match r2:
                case (+o4, r3):
                  match r3:
                    case (se, +hR):
                      GLS(C, %(LQO)s, %(FQ)s, %(XW)s, se,
                        RL60.FINX(%(XA)s, w, fds, fdsX, dfs, f4, o4, inp, out, th, tr, ms, log, U, eU, d0, hd, hS0, hQ, hr, hb, Nt.lt.le1(%(FC)s, RL29.lw(f4, o4), hR)))

# GINV's parts: the descriptor bound (rl61 QB.x), HE
def GESR(+e: Nat, %(EU)s, %(GX)s, +A: Nat, +eA: %(EAT)s, %(GPRE)s, %(XC)s,
    +w: Fs.World, +fds: List<&2, M.Fd>, +fdsX: List<&2, M.Fd>, +dfs: List<&2, M.Df>,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +b: U64.U64, +eof: Bool, +c: Nat, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    gs: Rr.Gs, g: %(GQ0)s, +qb: Nat, +eb: {U64.to_nat(b) == RL41.dd(qb) : Nat}, +qt: Nat, +et: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +hS: {%(S0)s == CE2.plain([], Nat.add(512n, e)) : List<&2, U32>}, +hF: {XG6.fsrc(kb, M.Ps{w, fds}, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>},
    +hrx: %(HRX)s,
    +fb: {Nat.is_lt(Nat.add(M.flen(fds), RL53.dresX(M.Xs{M.Ps{w, fdsX}, dfs})), U) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(Nat.add(A, 8n), %(FC)s), %(P0)s) == True{} : Bool})
    -> RL60.RTM(%(LQO)s, %(XW)s):
  +hab = Arr.BP.and.l(Bool.and(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))), Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w))), hrx)
  +ha = Arr.BP.and.l(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w))), hab)
  +hbb = Arr.BP.and.r(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w))), hab)
  +hr = Arr.BP.and.r(on, RL4.b_eq(R, M.is_root(w)), ha)
  +hb1 = Arr.BP.and.l(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)), hbb)
  +hd = Arr.BP.and.r(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)), hbb)
  +hs1 = Arr.BP.and.l(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds)), hb1)
  +hQ = Arr.BP.and.r(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds)), hb1)
  +hb = RL61.QB.x(%(XA)s, w, fds, M.Xs{M.Ps{w, fdsX}, dfs}, U, hrx, fb)
  GESR2(e, U, eU, %(GXA)s, %(XA)s, w, fds, fdsX, dfs, f, o, T, t, n, eof, tr, ms, log, gs, hd, hQ, hr, hb,
    RL60.SOME(RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)), hs1),
    HE(f, o, t, T, n, eof, gs, b, c, %(FC)s, A, %(GCTA)s, gzv, hz, hn, hF, hI, eA, e, g, qb, eb, qt, et, hS, hf))

# GINV taken apart (rl60 ESQ's twin)
def GESQ(+e: Nat, %(EU)s, %(GX)s, +A: Nat, +eA: %(EAT)s, %(GPRE)s,
    +q: XG15.Gx, gs: Rr.Gs, +X: M.Xs, i: XG15.GINV(q, gs, kb, ip, inp, z, D, CE2.plain([], Nat.add(512n, e)), X),
    +fb: {Nat.is_lt(Nat.add(XG15.gqfl(q), RL53.dresX(X)), U) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(Nat.add(A, 8n), XG15.gqfc(q)), XG15.gpot(q)) == True{} : Bool})
    -> XG15.GRT([], q, gs, X, %(GXA)s):
  match q:
    case XG15.Gx{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +ps, +tr, +ms, +log}:
      match x:
        case Tar.Xs{+on, +stk, +defer, +R, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
          match ps:
            case M.Ps{+w, +fds}:
              match X:
                case M.Xs{+pX, +dfs}:
                  match pX:
                    case M.Ps{+wX, +fdsX}:
                      match i:
                        case (g, i1):
                          match i1:
                            case (+hS, i2):
                              match i2:
                                case (ab0, i3):
                                  match ab0:
                                    case (+qb, +eb):
                                      match i3:
                                        case (at0, i4):
                                          match at0:
                                            case (+qt, +et):
                                              match i4:
                                                case (rx, i5):
                                                  match rx:
                                                    case (+ea, +hrx):
                                                      match i5:
                                                        case (+hx, i6):
                                                         match i6:
                                                          case (+hF, fxp):
                                                          %%ea : RL60.RTM(%(LQ)s, RL53.xw(CE2.rdall([]), M.Xs{M.Ps{_, fdsX}, dfs}))
                                                          GESR(e, U, eU, %(GXA)s, A, eA, %(GPRA)s, %(XA)s, w, fds, fdsX, dfs, f, o, T, t, n, b, eof, c, tr, ms, log,
                                                            gs, g, qb, eb, qt, et, hS, hF, hrx, fb, hf)

# Exported: the end of the gzip walk, proved
def GES_P(+e: Nat, %(EU)s, %(GX)s, +A: Nat, +eA: %(EAT)s, %(GPRE)s)
    -> XG15.GES(Nat.add(512n, e), U, A, %(GXA)s):
  q => gs => X => i => fb => hf => GESQ(e, U, eU, %(GXA)s, A, eA, %(GPRA)s, q, gs, X, i, fb, hf)
'''
print(out % d, end="")
