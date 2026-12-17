#!/usr/bin/env python3
# python3 proof/gen_xf35.py > proof/xf35.bend
# bridge-xfile, layer 35: the REGULAR member's step (kind 48, data d, any
# size) over the archive FILE at any v, in xf24's frame form -- xf34 MSZF's
# twin with the fs layer FKDW (xf39) and xf30 DATAF in place of xf29 SKIPF
# (rl109 MSD's file twin). The fs layer is the typed parameter fkm.
H = "Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}"
HF = ("+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, "
      "+link: String, +maj: U32, +min: U32")
HA = "path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
M = "CE1.Mm{" + H + ", d}"
E = "CE1.rd(" + M + ")"
PC = "RP7.pc(" + H + ")"
A = "4n+(3n+" + PC + ")"
FV = "RL75.vn(v, Fk)"
K5 = "RL46.k5(RL58.kd(size))"
KK = "(2n + " + K5 + " : Nat)"
CR = "RL100.cr(" + PC + ", " + FV + ", G, size)"
SZ = "Tar.fsize(B)"
CTX = "v, ip, B, iF, inp, out, th"

CP = (HF + ",\n    +d: List<&2, U32>, +hd: {List.length(&2, U32, d) == U64.to_nat(size) : Nat},\n"
      "    +tl: List<&2, CE1.Mm>, +z: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat,"
      " +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,\n"
      "    +N0: Nat, +eN: {1n+Lk.Bd(14n) == N0 : Nat}, +ok: {UT.h_okn(N0, " + H + ") == True{} : Bool}, +mok: {RX0.mok(" + H + ") == True{} : Bool},\n"
      "    +hm: {Tar.meta_kind(48) == False{} : Bool}, +hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(48, Ustar.bad_kind()) == False{} : Bool},\n"
      "    +hS: {U64.to_nat(" + SZ + ") == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},\n"
      "    +hxc: {XF32.xcn(" + E + ") == True{} : Bool}, +Fk: Nat, +G: Nat")
CA = HA + ", d, hd, tl, z, U, eU, v, ip, B, iF, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hS, h8, hxc, Fk, G"

LKF = ("+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +ps: M.Ps, +X: M.Xs, "
       "+tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>")
LKA = "f, o, T, t, n, base, eof, x, ps, X, tr, ms, log"
LKA0 = "f, o, T, t, n, base, eof, x, ps, tr, ms, log, v, ip, B, iF, inp, out, th"
Q = "RL53.Lx{f, o, T, t, n, base, eof, x, ps, tr, ms, log}"
HFp = "+hf: {Nat.is_lt(" + CR + ", RL29.lw(f, o)) == True{} : Bool}"
TM = "+tm: {F39.tame_e(" + E + ", F6.xw(X)) == True{} : Bool}"
EW = "+ew: {M.ps_w(ps) == F6.xw(X) : Fs.World}"
RES = "XF24.MSTF(" + M + ", tl, z, " + CR + ", " + Q + ", X, " + CTX + ")"
FKT = "XF39.FKDW(" + HA + ", d, X, U, v, Fk, G, iF)"

S0 = "(off + 512 : U32)"
SRC2 = "Tar.CFile{n2, base2, " + SZ + ", ip}"
XQE = "Tar.m_turn(RL51.XQE(" + H + ", Arr.AR.toArr(T2), " + SRC2 + ", f2, o2, x, v, off, n2, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})"
KS = "RL28.ksf(N, f2, o2)"
KO = "RL28.kso(N, f2, o2)"
NX = "Hd.pick(M.needm(" + H + "), ns, 0)"
MD = "(mode .&. 4095 : U32)"
PMJ = "Hd.pick(Hd.is_dev(48), maj, 0)"
PMN = "Hd.pick(Hd.is_dev(48), min, 0)"
PSF = "RL58.PSF(w2, fds2, fd, d, x2, U2, G2, " + MD + ", mtime, " + NX + ")"
S0F = ("XF30.S0F(path, 48, " + MD + ", U2, G2, size, mtime, " + NX + ", uname, gname, link, " + PMJ + ", " + PMN + ", fd, x2, w2, fds2, v, ip, B, inp, out, th, "
       + KS + ", " + KO + ", T2, off, n2, base2, tr2, ms2, log2)")
XOUT = ("Tar.m_turn(Tar.x_out(Tar.FxData{x2, fd, RL34.mh(path, 48, " + MD + ", U2, G2, size, mtime, " + NX + ", uname, gname, link, " + PMJ + ", " + PMN + ")}, "
        "Tar.CxWalk{Arr.AR.toArr(T2), " + SRC2 + ", " + KS + ", " + KO + ", v, off, size, n2}), Tar.Mw{Tar.OqM{}, M.Ps{w2, fds2}, inp, out, th, tr2, ms2, log2})")
S0EA = ("path, " + MD + ", U2, G2, size, mtime, " + NX + ", uname, gname, link, " + PMJ + ", " + PMN + ", fd, x2, w2, fds2, v, ip, B, inp, out, th, "
        + KS + ", " + KO + ", T2, off, n2, base2, tr2, ms2, log2")
Q2 = "XF29.nxf(f3, o3, T3, (t3 + Ustar.padding(size) : U32), n3, base3, B, x2, " + PSF + ", tr3, ms3, log3)"
LOOK = "XF24.lookF(" + Q + ", " + CTX + ")"
LOOK2 = "XF24.lookF(" + Q2 + ", " + CTX + ")"
PL0 = "Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, " + SZ + ", ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})"
PL = "CE2.plain(tl, z)"
RST = "XF31.rest(d, size, tl, z)"
XE = "M.x_ent(" + E + ", X)"
CT = "Nat.add(C1, Nat.add(Nat.add(1n, N), C))"

# HLF's parts
HLP0 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>,\n"
        "    +e1: {Tar.m_steps(C1, " + PL0 + ") == " + XQE + " : Tar.Mt},\n"
        "    +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},\n"
        "    +fu1: {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(" + A + ", RL29.lw(f2, o2))) == True{} : Bool}")
HLA0 = "C1, f2, o2, T2, n2, base2, off, g, kv, e1, ho, qo, eqo, fu1"

# FSRDW's parts (after the descriptor fact)
FSP = ("+N: Nat, +x2: Tar.Xs, +w2: Fs.World, +fds2: List<&2, M.Fd>, +fd: U32, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +U2: U32, +G2: U32,\n"
       "    +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>,\n"
       "    +e2: {Tar.m_steps(Nat.add(1n, N), " + XQE + ") == " + XOUT + " : Tar.Mt},\n"
       "    +hx2: {RL53.xq(x2) == True{} : Bool},\n"
       "    +fb2: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(" + PSF + ")), RL53.dresX(" + XE + ")), 1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(" + E + "), RL53.dresX(X)))) == True{} : Bool},\n"
       "    +hc2: {Nat.is_lt(RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2))), 1n+Nat.add(RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x))), G)) == True{} : Bool},\n"
       "    +hN: {Nat.is_lt(N, 1n+" + FV + ") == True{} : Bool}, +fu2: {Nat.is_lt(RL29.lw(f2, o2), 1n+Nat.add(N, RL29.lw(" + KS + ", " + KO + "))) == True{} : Bool}")
FSA = "N, x2, w2, fds2, fd, i, md, t0, x0, u0, g0, U2, G2, tr2, ms2, log2, e2, hx2, fb2, hc2, hN, fu2"

OUT = []
P = OUT.append
P("""# GENERATED by proof/gen_xf35.py (python3 proof/gen_xf35.py > proof/xf35.bend)
# bridge-xfile, layer 35: the REGULAR member's step (kind 48, data d with
# |d| == size, any size) over the archive FILE at ANY verbose flag v, in
# xf24's frame form -- rl109 MSD's twin over the file, xf34 MSZF's with the
# data: xf31 FRONTF (A = 4 + (3 + pc h)) -> the fs layer, the typed
# parameter (xf39 FKDW: FxData, fd open at 0 on an empty node, fdw_ok on the
# descriptors before the data) -> xf30 DATAF (the data, the padding, the
# look at the next head; 2 + k5(kd size)) with xf8's frame before the data
# by xf38 FXR (tame, xcn, the fs layer's world fact, fdw_ok).
#   MSZF48.k(h's fields, d, hd, .., the file facts hS/h8, hxc, Fk, G, q, X,
#     INVF, tm, fb, hf, fk: XF39.FKDW(.., d, X, U, v, Fk, G, iF))
#     : XF24.MSTF(Mm{h48, d}, tl, z, RL100.cr(pc h48, vn(v, Fk), G, size), q, X, ..).
#   MSZF48(.., F0, fkm: @X @tm @hw -> FKDW(..)) : XF24.MSF(Mm{h48, d}, tl, z,
#     RL100.cr(pc h48, vn(v, Fk), G, size), U, F0, v, ip, B, iF, inp, out, th).
#   FKD48F(): the provider type (bridge-real 28's RL110.FK48 parameters + v, iF,
#     returning XF39.FKDW at Fk48 / fcq).  K48F_MK(fkd: FKD48F()) : XF41.K48F()
#     (= XF36.K48F(); xf36 is not imported: ~240 s).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ./rx0.bend as RX0
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl34.bend as RL34
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl46.bend as RL46
import ./rl51.bend as RL51
import ./rl53.bend as RL53
import ./rl58.bend as RL58
import ./rl70.bend as RL70
import ./rl73.bend as RL73
import ./rl75.bend as RL75
import ./rl77.bend as RL77
import ./rl79.bend as RL79
import ./rl100.bend as RL100
import ./rp7.bend as RP7
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf8.bend as XF8
import ./xf10.bend as XF10
import ./xf12.bend as XF12
import ./xf24.bend as XF24
import ./xf29.bend as XF29
import ./xf30.bend as XF30
import ./xf31.bend as XF31
import ./xf32.bend as XF32
import ./xf33.bend as XF33
import ./xf38.bend as XF38
import ./xf39.bend as XF39
import ./xf41.bend as XF41
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# xf10's k5 is rl46's
def K5E(k: Nat) -> {XF10.k5(k) == RL46.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Nat, Nat, y => 5n+y, XF10.k5(q), RL46.k5(q), K5E(q))

# SJF from WJF (xf34 WJN without the window bound)
def WJS(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>, +q: Nat, +eq: {U64.to_nat(base) == RL41.dd(q) : Nat},
    +hna: {Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, Tar.wcap())) == True{} : Bool}, w: XF7.WJF(T, t, n, base, sz, B, S))
    -> XF12.SJF(T, t, n, base, sz, B, S):
  match w:
    case (+hp, w0):
      match w0:
        case (+hJ, w01):
          match w01:
            case (+htn, w012):
              match w012:
                case (+hN, w0123):
                  match w0123:
                    case (+hfw, w01234):
                      match w01234:
                        case (+hl, +hbs):
                          XF12.SJF_WJF(T, t, n, base, sz, B, S, q, eq, hna, (hp, (hJ, (htn, (hN, (hfw, (hl, hbs)))))))

# FX with its descriptor fact and iF < nlen out, and inp == B (xf34 FXD)
def FXD(+ps: M.Ps, +F: String, +iF: Nat, +B: List<&2, U32>, +inp: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, fx: XF8.FX(ps, F, iF, B))
    -> Sigma<&1, &1, XF8.FX(ps, F, iF, B), r => Sigma<&1, &1, {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool}, hw =>
       Sigma<&1, &1, {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool}, hu =>
       {inp == B : List<&2, U32>}>>>:
  match fx:
    case (+hk, r):
      match r:
        case (+hb, +hw):
          ((hk, (hb, hw)), (hw, (XF33.NBL(Fs.nodes(M.ps_w(ps)), iF, B, hb), hI)))

# lookF at a literal look, unfolded (xf34 LKE)
def LKE(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +ps: M.Ps, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32)
    -> {XF24.lookF(RL53.Lx{f, o, T, t, n, base, eof, x, ps, tr, ms, log}, v, ip, B, iF, inp, out, th) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  {==}

# Fuel (rl109 FUH / FUL / FUD, K generic)
def FUH(+A: Nat, +Fk: Nat, +G: Nat, +K: Nat, +L: Nat, +L2: Nat,
    +h: {Nat.is_lt(Nat.add(Nat.add(A, Nat.add(Fk, Nat.add(3n, G))), K), L) == True{} : Bool}, +d: {Nat.is_lt(L, 1n+Nat.add(A, L2)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Fk, Nat.add(Nat.add(3n, G), K)), L2) == True{} : Bool}:
  +T = Nat.add(3n, G)
  +e1 = Arr.C4.Nat.add_assoc(A, Nat.add(Fk, T), K)
  +e2 = Equal.cong(Nat, Nat, y => Nat.add(A, y), Nat.add(Nat.add(Fk, T), K), Nat.add(Fk, Nat.add(T, K)), Arr.C4.Nat.add_assoc(Fk, T, K))
  +h2 = RL53.RWLT(Nat.add(Nat.add(A, Nat.add(Fk, T)), K), Nat.add(A, Nat.add(Fk, Nat.add(T, K))), L, L,
    Equal.trans(Nat, Nat.add(Nat.add(A, Nat.add(Fk, T)), K), Nat.add(A, Nat.add(Nat.add(Fk, T), K)), Nat.add(A, Nat.add(Fk, Nat.add(T, K))), e1, e2), {==}, h)
  RL53.SND(A, Nat.add(Fk, Nat.add(T, K)), L, L2, h2, d)

def FUL(+Fk: Nat, +G: Nat, +K: Nat, +L2: Nat, +N: Nat, +L3: Nat, +hR: {Nat.is_lt(Nat.add(Fk, Nat.add(Nat.add(3n, G), K)), L2) == True{} : Bool},
    +h2: {Nat.is_lt(N, 1n+Fk) == True{} : Bool}, +h3: {Nat.is_lt(L2, 1n+Nat.add(N, L3)) == True{} : Bool}) -> {Nat.is_lt(K, L3) == True{} : Bool}:
  +R = Nat.add(Nat.add(3n, G), K)
  +hL2 = Nt.le.trans(L2, Nat.add(N, L3), Nat.add(Fk, L3), h3, Nt.add.le.l(N, Fk, L3, h2))
  +hRF = Nt.lt.le(L2, Nat.add(Fk, R), Nat.add(Fk, L3), hR, hL2)
  Nt.le.lt(K, R, L3, Nt.le.addl(Nat.add(3n, G), K), Nt.lt.addl.inv(Fk, R, L3, hRF))

def FUD(+A: Nat, +Fk: Nat, +G: Nat, +K5: Nat, +L0: Nat, +L2: Nat, +N: Nat, +L3: Nat, +L4: Nat, +Q1: Nat, +Q2: Nat,
    +h1: {Nat.is_lt(L0, 1n+Nat.add(A, L2)) == True{} : Bool}, +h2: {Nat.is_lt(N, 1n+Fk) == True{} : Bool},
    +h3: {Nat.is_lt(L2, 1n+Nat.add(N, L3)) == True{} : Bool}, +h4: {Nat.is_lt(L3, Nat.add(K5, L4)) == True{} : Bool},
    +h5: {Nat.is_lt(Q2, 1n+Nat.add(Q1, G)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L0, Q2), 1n+Nat.add(Nat.add(Nat.add(A, Nat.add(Fk, Nat.add(3n, G))), (2n + K5 : Nat)), Nat.add(L4, Q1))) == True{} : Bool}:
  +Z = Nat.add(A, Nat.add(Fk, Nat.add(3n, G)))
  +V = Nat.add(L4, Q1)
  +h4b = Nt.lt.le2(L3, Nat.add(K5, L4), 3n+Nat.add(K5, L4), h4, Nt.le.addl(3n, Nat.add(K5, L4)))
  +hC = RL73.FUC(A, Fk, G, L0, L2, N, L3, Nat.add(K5, L4), Q1, Q2, h1, h2, h3, h4b, h5)
  +e1 = Arr.C4.Nat.add_assoc(K5, L4, Q1)
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(Z, K5), V), Nat.add(Z, Nat.add(K5, V)), Arr.C4.Nat.add_assoc(Z, K5, V))
  +eZ = Equal.trans(Nat, Nat.add(Z, Nat.add(Nat.add(K5, L4), Q1)), Nat.add(Z, Nat.add(K5, V)), Nat.add(Nat.add(Z, K5), V),
    Equal.cong(Nat, Nat, y => Nat.add(Z, y), Nat.add(Nat.add(K5, L4), Q1), Nat.add(K5, V), e1), e2)
  +hK = Nt.add.le.l(Nat.add(Z, K5), Nat.add(Z, (2n + K5 : Nat)), V, Nt.add.le.r(Z, K5, (2n + K5 : Nat), Nt.le.addl(2n, K5)))
  +hW = Nt.le.rw(Nat.add(Z, Nat.add(Nat.add(K5, L4), Q1)), Nat.add(Nat.add(Z, K5), V), Nat.add(Nat.add(Z, (2n + K5 : Nat)), V), eZ, hK)
  Nt.le.trans(Nat.add(L0, Q2), Nat.add(Z, Nat.add(Nat.add(K5, L4), Q1)), Nat.add(Nat.add(Z, (2n + K5 : Nat)), V), hC, hW)

# DATAF's fuel premise from K < L (k5 renamed)
def HLX(+size: U64.U64, +L: Nat, +h: {Nat.is_lt((2n + RL46.k5(RL58.kd(size)) : Nat), L) == True{} : Bool}) -> {Nat.is_lt(2n+XF10.k5(RL58.kd(size)), L) == True{} : Bool}:
  %Equal.sym(Nat, XF10.k5(RL58.kd(size)), RL46.k5(RL58.kd(size)), K5E(RL58.kd(size))) : {Nat.is_lt(2n+_, L) == True{} : Bool}
  h

# DATAF's fuel conclusion, k5 renamed back
def HLY(+size: U64.U64, +L3: Nat, +L4: Nat, +h: {Nat.is_lt(L3, Nat.add(XF10.k5(RL58.kd(size)), L4)) == True{} : Bool}) -> {Nat.is_lt(L3, Nat.add(RL46.k5(RL58.kd(size)), L4)) == True{} : Bool}:
  %K5E(RL58.kd(size)) : {Nat.is_lt(L3, Nat.add(_, L4)) == True{} : Bool}
  h

# xf30 S0F at a regular member, unfolded (stated once)
def S0E(+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +x2: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +v: Bool, +ip: U32, +B: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +off: U32, +n: U32, +base: U64.U64, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {XF30.S0F(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, inp, out, th, f, o, T, off, n, base, tr, ms, log)
       == Tar.m_turn(Tar.x_out(Tar.FxData{x2, fd, RL34.mh(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)}, Tar.CxWalk{Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}, f, o, v, off, size, n}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}) : Tar.Mt}:
  {==}

# The member step, in stages
# --------------------------
""")

# k3: after DATAF
P("""
def MSZF48.k3(""" + CP + """,
    """ + LKF + """,
    """ + HLP0 + """,
    """ + FSP + """,
    dr: XF30.DRTF(path, 48, """ + MD + """, U2, G2, size, mtime, """ + NX + """, uname, gname, link, """ + PMJ + """, """ + PMN + """, fd, x2, w2, fds2, v, ip, B, iF, inp, out, th,
      """ + KS + """, """ + KO + """, T2, off, n2, base2, tr2, ms2, log2, d, """ + PL + """, """ + XE + """))
    -> """ + RES + """:
  match dr:
    case (+C, r0):
      match r0:
        case (+f3, r1):
          match r1:
            case (+o3, r2):
              match r2:
                case (+T3, r3):
                  match r3:
                    case (+t3, r4):
                      match r4:
                        case (+n3, r5):
                          match r5:
                            case (+base3, r6):
                              match r6:
                                case (+tr3, r7):
                                  match r7:
                                    case (+ms3, r8):
                                      match r8:
                                        case (+log3, r9):
                                          match r9:
                                            case (+e3, r10):
                                              match r10:
                                                case (i3, +hl3):
                                                  +e3b = Equal.trans(Tar.Mt, Tar.m_steps(C, """ + XOUT + """), Tar.m_steps(C, """ + S0F + """), """ + LOOK2 + """,
                                                    Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C, y), """ + XOUT + """, """ + S0F + """, Equal.sym(Tar.Mt, """ + S0F + """, """ + XOUT + """, S0E(""" + S0EA + """))), e3)
                                                  +e0 = RL73.CMP(C1, Nat.add(Nat.add(1n, N), C), """ + PL0 + """, """ + XQE + """, """ + LOOK2 + """, e1,
                                                    RL73.CMP(Nat.add(1n, N), C, """ + XQE + """, """ + XOUT + """, """ + LOOK2 + """, e2, e3b))
                                                  +e = Equal.trans(Tar.Mt, Tar.m_steps(""" + CT + """, """ + LOOK + """), Tar.m_steps(""" + CT + """, """ + PL0 + """), """ + LOOK2 + """,
                                                    Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(""" + CT + """, y), """ + LOOK + """, """ + PL0 + """, LKE(""" + LKA0 + """)), e0)
                                                  +fu = FUD(""" + A + """, """ + FV + """, G, """ + K5 + """, RL29.lw(f, o), RL29.lw(f2, o2), N, RL29.lw(""" + KS + """, """ + KO + """), RL29.lw(f3, o3), RL53.qfc(""" + Q + """), RL53.qfc(""" + Q2 + """),
                                                    fu1, hN, fu2, HLY(size, RL29.lw(""" + KS + """, """ + KO + """), RL29.lw(f3, o3), hl3), hc2)
                                                  (""" + CT + """, (""" + Q2 + """, (e, (i3, (fb2, fu)))))
""")

# k2: take FSRDW apart, DATAF
P("""
def MSZF48.k2(""" + CP + """,
    """ + LKF + """, """ + TM + """, """ + EW + """, +F: String, fx: XF8.FX(ps, F, iF, B), +hI: {inp == B : List<&2, U32>},
    """ + HLP0 + """,
    j2: XF12.SJF(T2, """ + S0 + """, n2, base2, """ + SZ + """, B, """ + RST + """),
    +hR: {Nat.is_lt(Nat.add(""" + FV + """, Nat.add(Nat.add(3n, G), """ + KK + """)), RL29.lw(f2, o2)) == True{} : Bool},
    fs: XF39.FSRDW(""" + HA + """, d, Arr.AR.toArr(T2), """ + SRC2 + """, f2, o2, x, off, n2, g, kv, ps, inp, out, th, tr, ms, log, X, v, Fk, G, iF))
    -> """ + RES + """:
  match fs:
    case (+N, s0):
      match s0:
        case (+x2, s1):
          match s1:
            case (+w2, s2):
              match s2:
                case (+fds2, s3):
                  match s3:
                    case (+fd, s4):
                      match s4:
                        case (+i, s5):
                          match s5:
                            case (+md, s6):
                              match s6:
                                case (+t0, s7):
                                  match s7:
                                    case (+x0, s8):
                                      match s8:
                                        case (+u0, s9):
                                          match s9:
                                            case (+g0, s10):
                                              match s10:
                                                case (+U2, s11):
                                                  match s11:
                                                    case (+G2, s12):
                                                      match s12:
                                                        case (+tr2, s13):
                                                          match s13:
                                                            case (+ms2, s14):
                                                              match s14:
                                                                case (+log2, s15):
                                                                  match s15:
                                                                    case (+e2, s16):
                                                                      match s16:
                                                                        case (+hfd, s17):
                                                                          match s17:
                                                                            case (+hn, s18):
                                                                              match s18:
                                                                                case (rx2, g0x):
                                                                                  match rx2:
                                                                                    case (+ew2, +rb2):
                                                                                      match g0x:
                                                                                        case (+hx2, g1):
                                                                                          match g1:
                                                                                            case (+fb2, g2):
                                                                                              match g2:
                                                                                                case (+hc2, g3):
                                                                                                  match g3:
                                                                                                    case (+hN, g4):
                                                                                                      match g4:
                                                                                                        case (+fu2, +fw):
                                                                                                          +hL = FUL(""" + FV + """, G, """ + KK + """, RL29.lw(f2, o2), N, RL29.lw(""" + KS + """, """ + KO + """), hR, hN, fu2)
                                                                                                          MSZF48.k3(""" + CA + """, """ + LKA + """, """ + HLA0 + """, """ + FSA + """,
                                                                                                            XF30.DATAF(path, 48, """ + MD + """, U2, G2, size, mtime, """ + NX + """, uname, gname, link, """ + PMJ + """, """ + PMN + """, fd, x2, w2, fds2, i, md, t0, x0, u0, g0, hfd, hn,
                                                                                                              v, ip, B, iF, inp, out, th, hS, h8, hI,
                                                                                                              (F, XF38.FXR(""" + E + """, X, ps, w2, fds2, fd, d, x2, U2, G2, """ + MD + """, mtime, """ + NX + """, F, iF, B, fx, ew, tm, hxc, ew2, fw)),
                                                                                                              """ + KS + """, """ + KO + """, T2, off, n2, base2, tr2, ms2, log2, d, """ + PL + """, """ + XE + """, hd,
                                                                                                              XF31.SJFR(T2, """ + S0 + """, n2, base2, """ + SZ + """, B, """ + RST + """, BL.app(d, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), """ + PL + """)), j2, {==}), qo, eqo, ho, (ew2, rb2), hx2,
                                                                                                              HLX(size, RL29.lw(""" + KS + """, """ + KO + """), hL)))
""")

# k1: take FRONTF's HLF apart, call the fs layer
P("""
def MSZF48.k1(""" + CP + """,
    """ + LKF + """, """ + TM + """, +a: {M.ps_w(ps) == F6.xw(X) : Fs.World}, +rb: {RL4.rx_b(x, ps, X) == True{} : Bool}, +F: String, fx: XF8.FX(ps, F, iF, B), +hI: {inp == B : List<&2, U32>},
    +hw: {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool}, +hu: {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool},
    +hx: {RL53.xq(x) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(""" + E + """), RL53.dresX(X))), U) == True{} : Bool},
    """ + HFp + """, fk: """ + FKT + """,
    hl: XF31.HLF(f, o, T, t, n, base, """ + SZ + """, ip, x, v, ps, inp, out, th, tr, ms, log, B, """ + H + """, """ + RST + """, """ + A + """))
    -> """ + RES + """:
  match hl:
    case (+C1, r0):
      match r0:
        case (+f2, r1):
          match r1:
            case (+o2, r2):
              match r2:
                case (+T2, r3):
                  match r3:
                    case (+n2, r4):
                      match r4:
                        case (+base2, r5):
                          match r5:
                            case (+off, r6):
                              match r6:
                                case (+g, r7):
                                  match r7:
                                    case (+kv, r8):
                                      match r8:
                                        case (+e1, r9):
                                          match r9:
                                            case (w1, r10):
                                              match r10:
                                                case (+ho, r11):
                                                  match r11:
                                                    case (+na2, r12):
                                                      match r12:
                                                        case (hq, r13):
                                                          match hq:
                                                            case (+qb, +eqb):
                                                              match r13:
                                                                case (hqo, +fu1):
                                                                  match hqo:
                                                                    case (+qo, +eqo):
                                                                      +hR = FUH(""" + A + """, """ + FV + """, G, """ + KK + """, RL29.lw(f, o), RL29.lw(f2, o2), hf, fu1)
                                                                      +hIf = Nt.lt.succ(""" + FV + """, RL29.lw(f2, o2), Nt.le.lt(""" + FV + """, Nat.add(""" + FV + """, Nat.add(Nat.add(3n, G), """ + KK + """)), RL29.lw(f2, o2), Nt.le.addr(""" + FV + """, Nat.add(Nat.add(3n, G), """ + KK + """)), hR))
                                                                      MSZF48.k2(""" + CA + """, """ + LKA + """, tm, a, F, fx, hI, """ + HLA0 + """,
                                                                        WJS(T2, """ + S0 + """, n2, base2, """ + SZ + """, B, """ + RST + """, qb, eqb, na2, w1), hR,
                                                                        fk(x, ps, (a, rb), hx, fb, hw, hu)(Arr.AR.toArr(T2), """ + SRC2 + """, f2, o2, off, n2, g, kv, inp, out, th, tr, ms, log, hIf))
""")

# kd: the frame's parts, then FRONTF
P("""
def MSZF48.kd(""" + CP + """,
    """ + LKF + """, """ + TM + """, +a: {M.ps_w(ps) == F6.xw(X) : Fs.World}, +rb: {RL4.rx_b(x, ps, X) == True{} : Bool},
    +hx: {RL53.xq(x) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(""" + E + """), RL53.dresX(X))), U) == True{} : Bool},
    """ + HFp + """, fk: """ + FKT + """,
    j: XF12.SJF(T, t, n, base, """ + SZ + """, B, CE2.plain(Con{""" + M + """, tl}, z)), +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +F: String, fd: Sigma<&1, &1, XF8.FX(ps, F, iF, B), r => Sigma<&1, &1, {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool}, hw =>
       Sigma<&1, &1, {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool}, hu =>
       {inp == B : List<&2, U32>}>>>)
    -> """ + RES + """:
  match fd:
    case (fx, d1):
      match d1:
        case (+hw, d2):
          match d2:
            case (+hu, +hI):
              +hA = RL53.FST3(""" + A + """, Nat.add(""" + FV + """, Nat.add(3n, G)), """ + KK + """, RL29.lw(f, o), hf)
              +hfr = Nt.le.lt(3n+(3n+""" + PC + """), """ + A + """, RL29.lw(f, o), Nt.le.addl(1n, 3n+(3n+""" + PC + """)), hA)
              MSZF48.k1(""" + CA + """, """ + LKA + """, tm, a, rb, F, fx, hI, hw, hu, hx, fb, hf, fk,
                XF31.FRONTF(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, tl, z, f, o, T, t, n, base, """ + SZ + """, ip, x, v, ps, inp, out, th, tr, ms, log, B,
                  j, qt, eqt, hS, h8, hI, hx, N0, eN, ok, mok, hm, hl0, kb, U, eU, hfr))
""")

# k: from INVF's parts
P("""
def MSZF48.k(""" + CP + """,
    +q: RL53.Lx, +X: M.Xs, i: XF24.INVF(q, v, ip, B, iF, inp, CE2.plain(Con{""" + M + """, tl}, z), X), """ + TM + """,
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.x_one(""" + E + """), RL53.dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(""" + CR + """, RL53.qlw(q)) == True{} : Bool}, fk: """ + FKT + """)
    -> XF24.MSTF(""" + M + """, tl, z, """ + CR + """, q, X, """ + CTX + """):
  match q:
    case RL53.Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      match i:
        case (j, i1):
          match i1:
            case (+he, i2):
              match i2:
                case (+ht, i3):
                  match i3:
                    case (hq, i4):
                      match hq:
                        case (+qt, +eqt):
                          match i4:
                            case (rx, i5):
                              match rx:
                                case (+a, +rb):
                                  match i5:
                                    case (+hx, i6):
                                      match i6:
                                        case (+hI, fa):
                                          match fa:
                                            case (+F, fx0):
                                              MSZF48.kd(""" + CA + """, """ + LKA + """, tm, a, rb, hx, fb, hf, fk, j, qt, eqt, F, FXD(ps, F, iF, B, inp, hI, fx0))
""")

P("""
# Exported: the regular member's file step in xf24's frame form
def MSZF48(""" + CP + """, +F0: RL79.Fr,
    fkm: @+X: M.Xs -> @+tm: {F39.tame_e(""" + E + """, F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} -> """ + FKT + """)
    -> XF24.MSF(""" + M + """, tl, z, """ + CR + """, U, F0, """ + CTX + """):
  q => X => i => tm => fb => hf => hw => MSZF48.k(""" + CA + """, q, X, i, tm, fb, hf, fkm(X, tm, hw))
""")

# the provider type, xcn, K48F, K48F_MK
HCC = "{Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, \"\")), \"\")) == Tar.comps(path) : List<&2, String>}"
HCN = "{M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}"
FK48 = "RL100.Fk48(U, path)"
FCQ = "RL70.fcq(U, Tar.ini(Tar.comps(path)))"
P("""
# The provider (bridge-real 28's RL110.FK48 parameters + v, iF) and K48F
# -----------------------------------------------------------------------

def FKD48F() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+size: U64.U64 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+d: List<&2, U32> ->
  @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+hcc: """ + HCC + """ -> @+hcn: """ + HCN + """ ->
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(""" + E + """, F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF39.FKDW(""" + HA + """, d, X, U, v, """ + FK48 + """, """ + FCQ + """, iF)

# xf32 xcn of a regular member (its entry is EReg: kcn True)
def XCN48(""" + HF + """, +d: List<&2, U32>, +hcc: """ + HCC + """, +hcn: """ + HCN + """)
    -> {XF32.xcn(""" + E + """) == True{} : Bool}:
  %Equal.sym(List<&2, String>, Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")), Tar.comps(path), hcc) : {Bool.and(M.cname_ok(M.slast(_)), True{}) == True{} : Bool}
  %Equal.sym(Bool, M.cname_ok(M.slast(Tar.comps(path))), True{}, hcn) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

# Exported: K48F from the provider
def K48F_MK(fkd: FKD48F()) -> XF41.K48F():
  path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hd => tl => z => U => eU => eU2 =>
  v => ip => B => iF => inp => out => th => N0 => eN => ok => mok => hm => hl0 => kb => hS => h8 => hcc => hcn => F0 => hu0 => hg0 =>
    MSZF48(""" + HA + """, d, hd, tl, z, U, eU, v, ip, B, iF, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hS, h8,
      XCN48(""" + HA + """, d, hcc, hcn), """ + FK48 + """, """ + FCQ + """, F0,
      X => tm => hw => fkd(""" + HA + """, d, U, eU2, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF))
""")
import sys
sys.stdout.write("".join(OUT))
