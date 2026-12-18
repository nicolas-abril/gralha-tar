#!/usr/bin/env python3
# python3 proof/gen_lf21.py > proof/lf21.bend   (run from bend2-tar-demo)
# (made from gen_ls21.py by x6's mk_gen_lf21.py)
# tar t of an archive FILE, part 21: lf13 MS for the size-0 kinds.
import sys

KS = sys.argv[1:] or ["54", "50", "51", "52", "49", "53"]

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
ENVP = ("+t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, "
        "+tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>")
ENVA = "t, z, B, F, AB, ip, inp, out, th, tr, mss"
SZ = "Tar.fsize(AB)"
PS = "LF12.ps0F(F, AB)"
def PREP(K):
    hil = "+hiL: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(link))), 1n+B) == True{} : Bool}, " if K == "49" else ""
    return ("+hmk: {CE21.mokm(%s) == True{} : Bool}, "
            "+hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool}, " + hil +
            "+hS: {U64.to_nat(Tar.fsize(AB)) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}") % MM(K)
def PREA(K): return "hmk, hiB, hiL, hS, h8" if K == "49" else "hmk, hiB, hS, h8"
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
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, f2, o2, T2, n2, base2, Tar.fsize(AB), ip, k, LF12.ps0F(F, AB), "
            "inp, out, th, tr, mss, log") % (AK(K), TODO, CS, CS, PP, XK)
LQP = "+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t0: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>"
LQA = "f, o, T, t0, n, base, eof, x, k, log"
Q0 = "L13.Lq{f, o, T, t0, n, base, eof, x, k}"
LOOK0 = "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, log)" % Q0
TT = "((off + 512 : U32) + %s : U32)" % PAD
def Q2(K):
    XS, NC, G, gbn = INFO[K]
    return "L13.Lq{f3, o3, T2, %s, n2, base2, XF4.eof(Tar.fsize(AB), base2, n2), %s, %s}" % (TT, XS, NC)
def LOOK2(K): return "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2(K), MM(K))
def C(K): return "c%s(%s, B)" % (K, HL(K))
def MST(K): return "WR.MST(WR.RsF{F, AB, ip}, %s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM(K), C(K), Q0)
def XQT(K):
    return ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.fsize(AB), ip}, f2, o2, x, False{}, off, n2, g, kv), "
            "Tar.Mw{RP6.oqc(RP6.OCY{k}), LF12.ps0F(F, AB), inp, out, th, tr, mss, log})") % H(K)
LW = "RL29.lw(f, o)"
LW2 = "RL29.lw(f2, o2)"
LW3 = "RL29.lw(f3, o3)"
def XP(K):
    return ("+hx: {L13.xq(x) == True{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, "
            "+hs: {Nat.is_lt(List.length(&2, Tar.Pd, Tar.xs_stk(x)), 1n+B) == True{} : Bool}, +hI: {inp == AB : List<&2, U32>}, +hf: {Nat.is_lt(%s, %s) == True{} : Bool}") % (C(K), LW)
XA = "hx, hon, hg, hs, hI, hf"
def P2(K):
    return ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>, "
            "+e1: {Tar.m_steps(C1, %s) == %s : Tar.Mt}, +q2: Nat, +eq2: {U64.to_nat(base2) == RL41.dd(q2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, "
            "+ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +na2: {Bool.or(XF4.eof(Tar.fsize(AB), base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, "
            "+fu1: {Nat.is_lt(%s, 1n+Nat.add(%s, %s)) == True{} : Bool}") % (LOOK0, XQT(K), LW, CH(K), LW2)
A2 = "C1, f2, o2, T2, n2, base2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1"
O5N = "U32.to_nat((off + 512 : U32))"
DQ = "RL41.dd(Nat.add(qo, 128n))"

out = []
w = out.append
w("""# GENERATED by proof/gen_lf21.py (python3 proof/gen_lf21.py > proof/lf21.bend)
# tar t of an archive FILE, part 21: lf13 MS for the size-0 kinds, ls21's
# twin over CFile (lf15 HDRF at OCY{k}, lf10 MT<K>, lf19 SJNF, lf12
# DEFER0F for kind 53; ls21's GBC/x facts reused). ls21:
#   MS<K>(path.., t, z, B, inp.., hmk: mokm(Mm{H, []}), hiB: |ini(comps path)| <= B,
#     hI, h8, px: ls15 PXH(H, 3 + RP7.pc(H)))
#     : WR.MS(WR.RsI{}, Mm{H, []}, t, z, c<K>(RP7.pc(H), B), B, ..),
#     H = Mh{path, K, mode, uid, gid, U64.zero(), mtime, ..} (size 0, no data:
#     ls22's dispatch transports a mokm member of kind K /= 48, 53 here),
#     c<K>(P, B) = (4 + (3 + P)) + (gb<K>(B) + (2 + 3)),
#     gb7(B) = 2B + (2B + 7) (54, 50: ls10's walk units), gb3 = 3 (51, 52).
#   Route: ls16 SP -> ls15 HDM (hok := cgh HOKM, hp := ls20 HPM) -> XQE's turn
#   == ls10's S0 by computation -> ls10 MT<K> (same window) -> the look at
#   WHead{(off + 512) + padding(0)}: SJ by ls19 SJN (pad 0), HT, 4 | t from
#   the head's end (off + 512 == dd(qo + 128), + 0), na from MHT, xq/xv
#   through the kind's x (pusha/popn, bx, xs_bad of rl51 xk).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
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
import ./cgh.bend as CGH
import ./ls3.bend as L3
import ./ls4.bend as L4
import ./ls10.bend as L10
import ./ls21.bend as L21
import ./rp6.bend as RP6
import ./lf10.bend as LF10
import ./lf12.bend as LF12
import ./lf13.bend as LF13
import ./lf15.bend as LF15
import ./lf19.bend as LF19
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf12.bend as XF12
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./wr.bend as WR
import ./ls14.bend as L14
import ./ls15.bend as L15
import ./rp7.bend as RP7
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls18.bend as L18
import ./ls19.bend as L19
import ./ls20.bend as L20
import ./ls23.bend as L23
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/u64/u64.bend as U64

# Costs
# -----

def gb7(+B: Nat) -> Nat:
  Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(7n, 0n)))

def gb3(+B: Nat) -> Nat:
  Nat.add(3n, 0n)

def gb5(+B: Nat) -> Nat:
  Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(5n, 0n)))

def gb49(+B: Nat) -> Nat:
  Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(4n, Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(1n, 0n))))))
""")
for K in KS:
    gbn = INFO[K][3]
    w("""
def c%s(+L: Nat, +B: Nat) -> Nat:
  Nat.add(Nat.add(4n, 3n+L), Nat.add(%s(B), 2n+3n))
""" % (K, gbn))

w("""
# ls17 GB with the walk's constant a parameter: G <= 2B + 2B + c
def GBC(+x: Tar.Xs, +par: List<&2, String>, +B: Nat, +c: Nat,
    +hs: {Nat.is_lt(L17.lstk(x), 1n+B) == True{} : Bool}, +hp: {Nat.is_lt(Tar.lnat(par), 1n+B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.double(Tar.lnat(Tar.ldrop(L17.cm(x, par), L17.nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(L17.cm(x, par), par))), Nat.add(c, 0n))),
          1n+Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(c, 0n)))) == True{} : Bool}:
  +cc = L17.cm(x, par)
  +hpB = Nt.le.rw(Tar.lnat(Tar.ldrop(cc, L17.nms(x))), Nat.sub(Tar.lnat(L17.nms(x)), cc), B, L17.LDL(cc, L17.nms(x)),
    Nt.le.trans(Nat.sub(Tar.lnat(L17.nms(x)), cc), Tar.lnat(L17.nms(x)), B, RL43.SUBLE(Tar.lnat(L17.nms(x)), cc), Nt.le.rw(Tar.lnat(L17.nms(x)), L17.lstk(x), B, L17.NML(x), hs)))
  +htB = Nt.le.rw(List.length(&2, String, Tar.ldrop(cc, par)), Tar.lnat(Tar.ldrop(cc, par)), B, Equal.sym(Nat, Tar.lnat(Tar.ldrop(cc, par)), List.length(&2, String, Tar.ldrop(cc, par)), L17.LNL(Tar.ldrop(cc, par))),
    Nt.le.rw(Tar.lnat(Tar.ldrop(cc, par)), Nat.sub(Tar.lnat(par), cc), B, L17.LDL(cc, par), Nt.le.trans(Nat.sub(Tar.lnat(par), cc), Tar.lnat(par), B, RL43.SUBLE(Tar.lnat(par), cc), hp)))
  Nt.add.le(Nat.double(Tar.lnat(Tar.ldrop(cc, L17.nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(cc, par))), Nat.add(c, 0n)), Nat.double(B), Nat.add(Nat.double(B), Nat.add(c, 0n)),
    Nt.DM(Tar.lnat(Tar.ldrop(cc, L17.nms(x))), B, hpB),
    Nt.add.le.l(Nat.double(List.length(&2, String, Tar.ldrop(cc, par))), Nat.double(B), Nat.add(c, 0n), Nt.DM(List.length(&2, String, Tar.ldrop(cc, par)), B, htB)))

# x's flags
# ---------

def XQBAD(+y: Tar.Xs) -> {L13.xq(Tar.xs_bad(y)) == L13.xq(y) : Bool}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def ONB(+y: Tar.Xs) -> {Tar.xs_on(Tar.xs_bad(y)) == Tar.xs_on(y) : Bool}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def GKB(+y: Tar.Xs) -> {Tar.xs_gk(Tar.xs_bad(y)) == Tar.xs_gk(y) : List<&2, Tar.Kv>}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def STB(+y: Tar.Xs) -> {L17.lstk(Tar.xs_bad(y)) == L17.lstk(y) : Nat}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XVBAD(+y: Tar.Xs, +B: Nat, v: L13.xv(y, B)) -> L13.xv(Tar.xs_bad(y), B):
  match v:
    case (+hon, v1):
      match v1:
        case (+hg, +hs):
          (Equal.trans(Bool, Tar.xs_on(Tar.xs_bad(y)), Tar.xs_on(y), True{}, ONB(y), hon),
           (Equal.trans(List<&2, Tar.Kv>, Tar.xs_gk(Tar.xs_bad(y)), Tar.xs_gk(y), [], GKB(y), hg),
            Nt.le.rw(L17.lstk(Tar.xs_bad(y)), L17.lstk(y), B, STB(y), hs)))

def XQB(b: Bool, +y: Tar.Xs) -> {L13.xq(L4.bx(b, y)) == L13.xq(y) : Bool}:
  match b:
    case True{}:
      XQBAD(y)
    case False{}:
      {==}

def XVB(b: Bool, +y: Tar.Xs, +B: Nat, v: L13.xv(y, B)) -> L13.xv(L4.bx(b, y), B):
  match b:
    case True{}:
      XVBAD(y, B, v)
    case False{}:
      v

# rl51 xk keeps xq and xv
def XQK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {L13.xq(RL51.xk(x, g, kv)) == L13.xq(x) : Bool}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XVK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +B: Nat, v: L13.xv(x, B)) -> L13.xv(RL51.xk(x, g, kv), B):
  match v:
    case (+hon, v1):
      match v1:
        case (+hg, +hs):
          (Equal.trans(Bool, Tar.xs_on(RL51.xk(x, g, kv)), Tar.xs_on(x), True{}, L17.XOK(x, g, kv), hon),
           (Equal.trans(List<&2, Tar.Kv>, Tar.xs_gk(RL51.xk(x, g, kv)), Tar.xs_gk(x), [], L17.XGK(x, g, kv), hg),
            Nt.le.rw(L17.lstk(RL51.xk(x, g, kv)), L17.lstk(x), B, L17.XKS(x, g, kv), hs)))

# a hard link's x: lkx keeps xq and xv
def XQLKX(b: Bool, b2: Bool, +y: Tar.Xs) -> {L13.xq(L4.lkx(b, b2, y)) == L13.xq(y) : Bool}:
  match b:
    case True{}:
      XQBAD(y)
    case False{}:
      XQB(b2, y)

def XVLKX(b: Bool, b2: Bool, +y: Tar.Xs, +B: Nat, v: L13.xv(y, B)) -> L13.xv(L4.lkx(b, b2, y), B):
  match b:
    case True{}:
      XVBAD(y, B, v)
    case False{}:
      XVB(b2, y, B, v)

# a hard link's walk units: G49 <= gb49(B) (link's parents at most B)
def GB49(+x: Tar.Xs, +par: List<&2, String>, +lk: List<&2, String>, +m: U32, +B: Nat,
    +hs: {Nat.is_lt(L17.lstk(x), 1n+B) == True{} : Bool}, +hp: {Nat.is_lt(Tar.lnat(par), 1n+B) == True{} : Bool},
    +hl: {Nat.is_lt(Tar.lnat(Tar.ini(lk)), 1n+B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.double(Tar.lnat(Tar.ldrop(L17.cm(x, par), L17.nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(L17.cm(x, par), par))),
          Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(lk))), Nat.add(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.add(1n, 0n)))))),
          1n+gb49(B)) == True{} : Bool}:
  +cc = L17.cm(x, par)
  +hpB = Nt.le.rw(Tar.lnat(Tar.ldrop(cc, L17.nms(x))), Nat.sub(Tar.lnat(L17.nms(x)), cc), B, L17.LDL(cc, L17.nms(x)),
    Nt.le.trans(Nat.sub(Tar.lnat(L17.nms(x)), cc), Tar.lnat(L17.nms(x)), B, RL43.SUBLE(Tar.lnat(L17.nms(x)), cc), Nt.le.rw(Tar.lnat(L17.nms(x)), L17.lstk(x), B, L17.NML(x), hs)))
  +htB = Nt.le.rw(List.length(&2, String, Tar.ldrop(cc, par)), Tar.lnat(Tar.ldrop(cc, par)), B, Equal.sym(Nat, Tar.lnat(Tar.ldrop(cc, par)), List.length(&2, String, Tar.ldrop(cc, par)), L17.LNL(Tar.ldrop(cc, par))),
    Nt.le.rw(Tar.lnat(Tar.ldrop(cc, par)), Nat.sub(Tar.lnat(par), cc), B, L17.LDL(cc, par), Nt.le.trans(Nat.sub(Tar.lnat(par), cc), Tar.lnat(par), B, RL43.SUBLE(Tar.lnat(par), cc), hp)))
  +hiL = Nt.le.rw(List.length(&2, String, Tar.ini(lk)), Tar.lnat(Tar.ini(lk)), B, Equal.sym(Nat, Tar.lnat(Tar.ini(lk)), List.length(&2, String, Tar.ini(lk)), L17.LNL(Tar.ini(lk))), hl)
  +hfd = Nt.le.rw(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, [])), List.length(&2, String, Tar.ini(lk)), B, L23.LFD0(Tar.ini(lk), m), hiL)
  Nt.add.le(Nat.double(Tar.lnat(Tar.ldrop(cc, L17.nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(cc, par))), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(lk))), Nat.add(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.add(1n, 0n))))),
    Nat.double(B), Nat.add(Nat.double(B), Nat.add(4n, Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(1n, 0n))))),
    Nt.DM(Tar.lnat(Tar.ldrop(cc, L17.nms(x))), B, hpB),
    Nt.add.le(Nat.double(List.length(&2, String, Tar.ldrop(cc, par))), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(lk))), Nat.add(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.add(1n, 0n)))),
      Nat.double(B), Nat.add(4n, Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(1n, 0n)))),
      Nt.DM(List.length(&2, String, Tar.ldrop(cc, par)), B, htB),
      Nt.add.le.r(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(lk))), Nat.add(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.add(1n, 0n))), Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(1n, 0n))),
        Nt.add.le(Nat.double(List.length(&2, String, Tar.ini(lk))), Nat.add(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.add(1n, 0n)), Nat.double(B), Nat.add(Nat.double(B), Nat.add(1n, 0n)),
          Nt.DM(List.length(&2, String, Tar.ini(lk)), B, hiL),
          Nt.add.le.l(Nat.double(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, []))), Nat.double(B), Nat.add(1n, 0n), Nt.DM(List.length(&2, U32, L4.lfd(Tar.ini(lk), m, [])), B, hfd))))))
""")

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

def E2(K):
    if K != "53":
        return "e2"
    XS, NC, G, gbn = INFO[K]
    AKH = AK(K).replace("path, ", "path, 53, ", 1)
    MC = "Tar.Mc{Hd.Mh{%s}, [], Tar.lst(%s), %s, 0n, off, False{}, path, U64.zero(), U64.zero()}" % (AKH, CS, CS)
    DXS = "L4.dxs(L4.sdir(LF12.ps0F(F, AB), %s, Tar.lst(%s)), %s, %s)" % (X1, CS, MC, X1)
    lam = "y => LF13.lookF(L13.Lq{f3, o3, T2, %s, n2, base2, XF4.eof(Tar.fsize(AB), base2, n2), y, %s}, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (TT, NC, MM(K))
    L2D = "LF13.lookF(L13.Lq{f3, o3, T2, %s, n2, base2, XF4.eof(Tar.fsize(AB), base2, n2), %s, %s}, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (TT, DXS, NC, MM(K))
    he = "L23.LHE(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
    ha = "L23.LHA(path, L18.MLN(%s, [], hmk), L18.MHD(%s, [], hmk))" % (F(K), F(K))
    return ("Equal.trans(Tar.Mt, Tar.m_steps(C2, %s), %s, %s, e2, Equal.cong(Tar.Xs, Tar.Mt, %s, %s, %s, LF12.DEFER0F(F, AB, %s, Tar.lst(%s), %s, %s, %s)))"
            % (XQT(K), L2D, LOOK2(K), lam, DXS, X1, X1, CS, MC, he, ha))

for K in KS:
    XS, NC, G, gbn = INFO[K]
    GB = "%s(B)" % gbn
    R = "Nat.add(%s, 2n+3n)" % GB
    MTTK = "LF10.MTT%s(%s)" % (K, margs(K))
    hx2, v2, gbh = xfacts(K)
    pre = (P13, ENVP, PREP(K), LQP, XP(K), P2(K))
    # M3: after MT<K>
    w("""
# Kind %(K)s
# -------

def M3_%(K)s(%(pre)s,
    j2: XF12.SJF(T2, %(TT)s, n2, base2, Tar.fsize(AB), AB, CE2.plain(t, z)), +ht2: {Nat.is_lt(U32.to_nat(%(TT)s), 512n+U32.to_nat(n2)) == True{} : Bool},
    +eqt: {U32.to_nat(%(TT)s) == %(DQ)s : Nat}, +hx2: {L13.xq(%(XS)s) == True{} : Bool}, v2: L13.xv(%(XS)s, B),
    r: %(MTTK)s)
    -> %(MST)s:
  match r:
    case (+C2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e2, +fu2):
                  +e = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), %(LOOK0)s), Tar.m_steps(C2, %(XQT)s), %(LOOK2)s, L14.CH(C1, C2, %(LOOK0)s, %(XQT)s, e1), %(E2)s)
                  +fu = L19.FUEL(%(LW)s, %(LW2)s, %(LW3)s, %(CH)s, %(G)s, %(GB)s, 3n, fu1, fu2, %(gbh)s)
                  (Nat.add(C1, C2), (%(Q2)s, (e, ((j2, ({==}, (ht2, ((Nat.add(qo, 128n), eqt), (hx2, (v2, hI)))))), fu))))
""" % dict(K=K, E2=E2(K), pre=", ".join(pre), TT=TT, DQ=DQ, XS=XS, MTTK=MTTK, MST=MST(K), LOOK0=LOOK0, XQT=XQT(K), LOOK2=LOOK2(K),
           LW=LW, LW2=LW2, LW3=LW3, CH=CH(K), G=G, GB=GB, gbh=gbh, Q2=Q2(K)))
    # M2W: open w
    w("""
def M2W_%(K)s(%(pre)s,
    w: XF7.WJF(T2, (off + 512 : U32), n2, base2, Tar.fsize(AB), AB, %(Q)s))
    -> %(MST)s:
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
                          +eO = Equal.trans(Nat, %(O5N)s, Nat.add(U32.to_nat(off), 512n), %(DQ)s, RL52.OFFA(off, n2, 512, ho, hN),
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
                          M3_%(K)s(%(args)s, LF19.SJNF(T2, (off + 512 : U32), n2, base2, Tar.fsize(AB), AB, U64.zero(), t, z, q2, eq2, hS, hpf, hJ, htn, hN, hfw, hl, hbs, na2), ht2, eqt, %(hx2)s, %(v2)s,
                            LF10.MT%(K)s(%(margs)s, hr, L18.MLN(%(F)s, [], hmk), L18.MHD(%(F)s, [], hmk), {==}, hL))
""" % dict(K=K, pre=", ".join(pre), Q=Q, MST=MST(K), O5N=O5N, DQ=DQ, PAD=PAD, PADN=PADN, TT=TT, CH=CH(K), R=R, LW=LW, LW2=LW2,
           G=G, GB=GB, gbh=gbh, XK=XK, args=", ".join([A13, ENVA, PREA(K), LQA, XA, A2]), hx2=hx2, v2=v2, margs=margs(K), F=F(K)))
    # M2: unpack MHT
    MHT = "LF15.HLF(f, o, T, t0, n, base, Tar.fsize(AB), ip, x, False{}, RP6.OCY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, %s, %s, %s)" % (H(K), Q, CH(K))
    w("""
def M2_%(K)s(%(p13)s, %(env)s, %(prep)s, %(lqp)s, %(xp)s,
    r: %(MHT)s)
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
                                                                          M2W_%(K)s(%(args)s, C1, f2, o2, T2, n2, base2, off, g, kv, e1, q2, eq2, qo, eqo, ho, na2, fu1, w)
""" % dict(K=K, p13=P13, env=ENVP, prep=PREP(K), lqp=LQP, xp=XP(K), MHT=MHT, MST=MST(K), args=", ".join([A13, ENVA, PREA(K), LQA, XA])))
    # M1 + MS<K>
    S = "CE2.plain(Con{%s, t}, z)" % MM(K)
    w("""
def M1_%(K)s(%(p13)s, %(env)s, %(prep)s,
    +q: L13.Lq, +log: List<&2, Fs.Xe>, i: LF13.INVF(q, F, AB, ip, inp, %(S)s, B), +hf: {Nat.is_lt(%(C)s, L13.qlw(q)) == True{} : Bool})
    -> WR.MST(WR.RsF{F, AB, ip}, %(MM)s, t, z, %(C)s, B, q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t0, +n, +base, +eof, +x, +k}:
      match i:
        case (j, i1):
          match i1:
            case (+he, i1b):
              match i1b:
                case (+ht, i2):
                  match i2:
                    case (+hq, i3):
                      match hq:
                        case (+qt, +eqt):
                          match i3:
                            case (+hx, i4):
                              match i4:
                                case (v, +hI):
                                  match v:
                                    case (+hon, v1):
                                      match v1:
                                        case (+hg, +hs):
                                          M2_%(K)s(%(args)s,
                                            LF15.HDRF(f, o, T, t0, n, base, Tar.fsize(AB), ip, x, False{}, RP6.OCY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, %(H)s, %(Q)s,
                                              LF15.SJFR(T, t0, n, base, Tar.fsize(AB), AB, %(S)s, BL.app(BL.str_bytes(Hd.head(%(H)s)), %(Q)s), j, L16.SP(%(F)s, [], t, z)), qt, eqt, hS, h8, hI, hon, hg,
                                              1n+Lk.Bd(14n), {==}, CGH.HOKM(1n+Lk.Bd(14n), {==}, %(H)s, [], hmk), L18.MMOK(%(F)s, [], hmk), {==},
                                              L20.HPM(%(F)s, [], hmk), {==}, Arr.C4.Nat.up(32n, 1n), {==},
                                              Nt.lt.k(1n, 3n+(3n+%(HL)s), %(LW)s, L13.FST(%(CH)s, %(R)s, %(LW)s, hf))))

# the member step for a member of kind %(K)s (size 0)
def MS%(K)sF(%(p13)s, %(env)s, %(prep)s)
    -> WR.MS(WR.RsF{F, AB, ip}, %(MM)s, t, z, %(C)s, B, inp, out, th, tr, mss):
  q => log => i => hf => M1_%(K)s(%(a13)s, %(enva)s, %(prea)s, q, log, i, hf)
""" % dict(K=K, p13=P13, env=ENVP, prep=PREP(K), H=H(K), HL=HL(K), S=S, C=C(K), MM=MM(K), Q=Q, F=F(K), CH=CH(K), R=R, LW=LW,
           args=", ".join([A13, ENVA, PREA(K), LQA, XA]), a13=A13, enva=ENVA, prea=PREA(K)))


# the stock checker's spelling (x6's szfix.sh / lf19fix.py, folded in): the
# size as len64(AB, 0), the form a Sigma match hands over (fsize(AB) there
# sends SJF/WJF to a full compare that overflows), and each "r: LF15.HLF(..)"
# cost as HDRF states it, 4n+(3n+pc), not Nat.add(4n, 3n+pc)
def _stock(t):
    import re as _re
    t = t.replace("Tar.fsize(AB)", "Tar.len64(AB, U64.U64{0, 0})")
    return _re.sub(r"r: LF15\.HLF\([^\n]*", lambda m: _re.sub(r"Nat\.add\(4n, 3n\+RP7\.pc\((Hd\.Mh\{[^}]*\})\)\)", r"4n+(3n+RP7.pc(\1))", m.group(0)), t)
sys.stdout.write(_stock("".join(out)))
