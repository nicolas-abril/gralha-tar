#!/usr/bin/env python3
# python3 proof/gen_xg49.py > proof/xg49.bend
# bridge-xgx 4, layer 49: XG49.GMS48Z, the tar x member step (xg15 GMS)
# for a REGULAR member (kind 48) over the gzip'd standard input at ANY v
# (bridge-xgx 2's posted statement; rl116 MSD's twin over CGz, xg41 GMSZ's
# stages with xg45 DATAZ between the fs layer and the next head).
import sys, re

M = {}
def d(k, v): M[k] = v
def sub(s):
    for _ in range(14):
        s2 = re.sub(r"\$([A-Z][A-Z0-9_]*)", lambda m: M[m.group(1)], s)
        if s2 == s: return s
        s = s2
    raise Exception("macro loop")

d('HP', '+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32')
d('HA', 'path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min')
d('H', 'Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}')
d('MM', 'CE1.Mm{$H, d}')
d('PC', 'RP7.pc($H)')
d('CH', '3n+$PC')
d('VK', 'RL75.vn(v, RL100.Fk48(U, path))')
d('GG', 'RL70.fcq(U, Tar.ini(Tar.comps(path)))')
d('COST', 'RL100.cr($PC, $VK, $GG, size)')
d('KC', '(2n + RL46.k5(RL58.kd(size)) : Nat)')
d('KK', 'Nat.add(2n, Nat.double(U64.to_nat(size)))')
d('IP', 'Tar.in_fd()')
d('PADS', 'Ustar.padding(size)')
d('PADN', 'U32.to_nat($PADS)')
d('REST', 'BL.app(BL.zeros($PADN), CE2.plain(tl, zz))')
d('Q', 'BL.app(d, $REST)')
d('BM', 'Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)')
d('LU', 'List<&2, U32>')
# the statement's parameters (bridge-xgx 2's posted text, xg51 K48Z's spelling)
d('CP', '+v: Bool, $HP, +d: List<&2, U32>, +hd: {List.length(&2, U32, d) == U64.to_nat(size) : Nat}, '
        '+tl: List<&2, CE1.Mm>, +zz: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +eU2: {U64.up(32n, 1n) == U : Nat}, +F0: RL79.Fr, '
        '+inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, '
        '+N0: Nat, +eN: {1n+Lk.Bd(14n) == N0 : Nat}, +ok: {UT.h_okn(N0, $H) == True{} : Bool}, +mok: {RX0.mok($H) == True{} : Bool}, '
        '+hm: {Tar.meta_kind(48) == False{} : Bool}, +hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(48, Ustar.bad_kind()) == False{} : Bool}, '
        '+gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}, '
        '+A: Nat, +eA: {A == Nat.add(Nat.add($BM, $BM), 1n+$BM) : Nat}, '
        '+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}, '
        '+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>}')
d('CA', 'v, $HA, d, hd, tl, zz, U, eU, eU2, F0, inp, z, D, out, th, N0, eN, ok, mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0')
d('PXT', 'XG26.PXZ($H, $Q, 3n+$PC, False{}, $IP, inp, z, D, out, th)')
d('FKT', 'RL116.FKDB($HA, d, X, U, v, $VK, $GG)')
d('RT', 'XG15.GMST($MM, tl, zz, $COST, $Q0, gs, X, False{}, $IP, v, inp, z, D, out, th)')
# the look's state
d('QP', '+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +b: U64.U64, +eof: Bool, +c: Nat, +x: Tar.Xs, +ps: M.Ps, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>')
d('QA', 'f, o, T, t, n, b, eof, c, x, ps, tr, ms, log')
d('Q0', 'XG15.Gx{$QA}')
d('MW0', 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}')
d('LOOK0', 'Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, $IP}}, x, v), $MW0)')
def LT(a, b): return f"{{Nat.is_lt({a}, {b}) == True{{}} : Bool}}"
d('W0', 'Nat.add(Nat.add(c, c), RL29.lw(f, o))')
d('W2', 'Nat.add(Nat.add(c2, c2), RL29.lw(f2, o2))')
d('CC', 'Nat.add(c2, c2)')
d('L2', 'RL29.lw(f2, o2)')
d('KSF', 'RL28.ksf(N, f2, o2)')
d('KSO', 'RL28.kso(N, f2, o2)')
d('L3', 'RL29.lw($KSF, $KSO)')
d('W3', 'Nat.add($CC, $L3)')
d('XP', '+X: M.Xs, +hx: {RL53.xq(x) == True{} : Bool}, +hF: {XG6.fsrc(False{}, ps, $IP, inp) == Some{z} : Maybe<&2, List<&2, U32>>}, '
        '+fb: ' + LT('Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))', 'U') + ', +hf: ' + LT('Nat.add($COST, A)', '$W0'))
d('XA', 'X, hx, hF, fb, hf')
# after the head
d('HP2', '+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, +b2: U64.U64, +c2: Nat, +off: U32, +gg: U32, +kv: List<&2, Tar.Kv>')
d('HA2', 'C1, f2, o2, T2, n2, eof2, b2, c2, off, gg, kv')
def SRC(g): return f"Tar.CGz{{{g}, n2, eof2, $IP}}"
def XQ(g): return f"Tar.m_turn(RL51.XQE($H, Arr.AR.toArr(T2), {SRC(g)}, f2, o2, x, v, off, n2, gg, kv), $MW0)"
d('S1', 'XG4.SE(C1, $LOOK0, ' + XQ('gs2') + ')')
d('GQ2', 'XG3.GQ<False{}, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, b2, c2>')
d('S0', '(off + 512 : U32)')
d('O5N', 'U32.to_nat($S0)')
d('B2N', 'U64.to_nat(b2)')
d('DS0', 'List.drop(&2, U32, D, Nat.add($B2N, $O5N))')
d('HQ', '+hQ: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))) == $Q : $LU}, +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, '
        '+qb2: Nat, +eqb2: {U64.to_nat(b2) == RL41.dd(qb2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, '
        '+hk: ' + LT('$W0', '1n+Nat.add($CH, $W2)'))
d('HQA', 'hQ, ho, qb2, eqb2, qo, eqo, hk')
# after GLK at off + 512
d('LQ', 'List.length(&2, U32, $Q)')
d('GP', '+hN2: ' + LT('U32.to_nat(n2)', '1n+U32.to_nat(Tar.wcap())') + ', +hm2: ' + LT('c2', '$BM') + ', '
        '+qb2: Nat, +eqb2: {U64.to_nat(b2) == RL41.dd(qb2) : Nat}, +qo: Nat, +hSm: {$DS0 == List.append(&2, U32, d, $REST) : $LU}, +htnm: {Nat.is_lt(U32.to_nat(n2), $O5N) == False{} : Bool}, '
        '+w1: {Nat.add(Nat.add($B2N, $O5N), $LQ) == List.length(&2, U32, D) : Nat}, +eO: {$O5N == RL41.dd(Nat.add(qo, 128n)) : Nat}, '
        '+hk: ' + LT('$W0', '1n+Nat.add($CH, $W2)'))
d('GA', 'hN2, hm2, qb2, eqb2, qo, hSm, htnm, w1, eO, hk')
# the fs layer's result (RL116.FSRDB)
d('PS3', 'RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm($H), ns, 0))')
d('XE', 'M.x_ent(CE1.rd($MM), X)')
d('MH2', 'path, 48, (mode .&. 4095 : U32), U2, G2, size, mtime, Hd.pick(M.needm($H), ns, 0), uname, gname, link, Hd.pick(Hd.is_dev(48), maj, 0), Hd.pick(Hd.is_dev(48), min, 0)')
d('FP', '+N: Nat, +x2: Tar.Xs, +w2: Fs.World, +fds2: List<&2, M.Fd>, +fd: U32, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +U2: U32, +G2: U32, '
        '+tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>')
d('FA', 'N, x2, w2, fds2, fd, i, md, t0, x0, u0, g0, U2, G2, tr2, ms2, log2')
d('FC0', 'RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x)))')
d('FC2', 'RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2)))')
d('FR', 'rx2: RL4.RX(x2, $PS3, $XE), +hx2: {RL53.xq(x2) == True{} : Bool}, '
        '+fb2: ' + LT('Nat.add(M.flen(M.ps_fds($PS3)), RL53.dresX($XE))', '1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))') + ', '
        '+hc2: ' + LT('$FC2', '1n+Nat.add($FC0, $GG)') + ', +hN: ' + LT('N', '1n+$VK') + ', +fu2: ' + LT('$L2', '1n+Nat.add(N, $L3)'))
d('FRA', 'rx2, hx2, fb2, hc2, hN, fu2')
def EX(g): return (f"Tar.m_turn(Tar.x_out(Tar.FxData{{x2, fd, RL34.mh($MH2)}}, Tar.CxWalk{{Arr.AR.toArr(T2), {SRC(g)}, $KSF, $KSO, v, off, size, n2}}), "
                   f"Tar.Mw{{Tar.OqM{{}}, M.Ps{{w2, fds2}}, inp, out, th, tr2, ms2, log2}})")
d('S2', 'XG4.SE(Nat.add(1n, N), ' + XQ('gs2') + ', ' + EX('g3') + ')')
# the data's result (XG45.DZT)
d('T3S', '(t3 + $PADS : U32)')
def LOOK3(g): return (f"Tar.m_turn(Tar.pl_go(f3, o3, Tar.AcWin{{Tar.WHead{{$T3S}}, Arr.AR.toArr(T3), Tar.CGz{{{g}, n3, eof3, $IP}}}}, x2, v), "
                      f"Tar.Mw{{Tar.OqM{{}}, $PS3, inp, out, th, tr3, ms3, log3}})")
d('POT3', 'Nat.add(Nat.add(c3, c3), RL29.lw(f3, o3))')
d('DP3', '+C: Nat, +f3: Nat, +o3: U64.U64, +T3: Arr.D.BT, +t3: U32, +n3: U32, +eof3: Bool, gs3: Rr.Gs, +b3: U64.U64, +c3: Nat, '
         '+tr3: List<&2, Ft.Ev>, +ms3: List<&2, Fs.Mut>, +log3: List<&2, Fs.Xe>, s3: XG4.SE(C, ' + EX('g3') + ', ' + LOOK3('gs3') + '), '
         '+hS3: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat(t3))) == $REST : $LU}, +htn3: {Nat.is_lt(U32.to_nat(n3), U32.to_nat(t3)) == False{} : Bool}, '
         '+qa3: Nat, +eq3: {U64.to_nat(b3) == RL41.dd(qa3) : Nat}, +pot3: ' + LT('$W3', '1n+Nat.add(L8.k5($KK), $POT3)'))
d('Q3', 'XG15.Gx{f3, o3, T3, $T3S, n3, b3, eof3, c3, x2, $PS3, tr3, ms3, log3}')
d('LD', 'List.length(&2, U32, d)')
d('LR', 'List.length(&2, U32, $REST)')
d('LI', 'List.length(&2, U32, D)')
d('QP4', 'Pk.q4(Nat.add(U64.to_nat(size), $PADN))')
d('QT2', 'Nat.sub(Nat.add(Nat.add(qb2, Nat.add(qo, 128n)), $QP4), qa3)')
d('B3T', 'Nat.add(U64.to_nat(b3), U32.to_nat(t3))')

out = []
def P(s): out.append(sub(s))

P('''# GENERATED by proof/gen_xg49.py (python3 proof/gen_xg49.py > proof/xg49.bend)
# bridge-xgx 4, layer 49: XG49.GMS48Z -- the tar x member step (xg15 GMS,
# ks False, ip Tar.in_fd()) for a REGULAR member (kind 48) over the gzip'd
# standard input at ANY verbose flag v (bridge-xgx 2's posted statement):
#   GMS48Z(v, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj,
#     min, d, hd: |d| == size, tl, zz, U, eU, eU2, F0, inp, z, D, out, th, N0,
#     eN, ok, mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0,
#     px: XG26.PXZ(H48, d ++ (zeros(padding size) ++ plain(tl, zz)), 3 + pc H48,
#       False, Tar.in_fd(), inp, z, D, out, th))
#     : XG15.GMS(Mm{H48, d}, tl, zz, RL100.cr(pc H48, vn(v, Fk48(U, path)),
#       fcq(U, ini(comps path)), size), U, A, F0, False, Tar.in_fd(), v, inp, z, D, out, th).
#   Route (rl116 MSD over CGz, xg41 GMSZ's stages): GINV's parts -> ls16 SP ->
#   xg26 HXZF (the head, px) -> xg8 GLK at off + 512 (rl56 OFFA, xg46 HJS,
#   ls19 WJLP: the length fact) -> two xg40 DGS copies of the reader state
#   (g1 the fs layer's source, g4 the SE's start, g3 the data's) -> the fs
#   layer RL119.FK48 (RL116.FSRDB, N <= vn(v, Fk48) steps to x_out(FxData)),
#   its equation moved to g4 and made SE (xg46 SEF / SEX, xg4 SEY to g3) ->
#   xg45 DATAZ on g3 (GQ moved by xg3 GQT) -> xg8 GLK at t3 -> GINV at
#   WHead{t3 + padding(size)} (xg30 G5: ls17 EA, rl43 DD, ls16 DPZ, ls19 ALN)
#   on RL58.PSF (= DATAZ's fmc). Fuel: xg46 FL1 / FKH / FDL / HFH48 / FUD2.
import Base
import ../core.bend as Tar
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
import ./rl38.bend as RL38
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl46.bend as RL46
import ./rl51.bend as RL51
import ./rl53.bend as RL53
import ./rl56.bend as RL56
import ./rl57.bend as RL57
import ./rl58.bend as RL58
import ./rl70.bend as RL70
import ./rl75.bend as RL75
import ./rl77.bend as RL77
import ./rl79.bend as RL79
import ./rl100.bend as RL100
import ./rl116.bend as RL116
import ./rl119.bend as RL119
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ls8.bend as L8
import ./ls16.bend as L16
import ./ls17.bend as L17
import ./ls19.bend as L19
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ./xg8.bend as XG8
import ./xg15.bend as XG15
import ./xg25.bend as XG25
import ./xg26.bend as XG26
import ./xg40.bend as XG40
import ./xg45.bend as XG45
import ./xg46.bend as XG46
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

# the fs layer's equation along an equation of reader states
def RWF($HP, +d: List<&2, U32>, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, +f2: Nat, +o2: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +gg: U32, +kv: List<&2, Tar.Kv>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, $FP, -g1: Rr.Gs, -g4: Rr.Gs, +eg: {g1 == g4 : Rr.Gs},
    +ef: {Tar.m_steps(Nat.add(1n, N), ''' + XQ('g1') + ') == ' + EX('g1') + ''' : Tar.Mt})
    -> {Tar.m_steps(Nat.add(1n, N), ''' + XQ('g4') + ') == ' + EX('g4') + ''' : Tar.Mt}:
  %eg : {Tar.m_steps(Nat.add(1n, N), ''' + XQ('_') + ') == ' + EX('_') + ''' : Tar.Mt}
  ef

# The member step, in stages
# --------------------------

# the end: GLK at t3 unpacked, GINV at the next head, the fuel
def GMS48Z.e($CP, $QP, -gs: Rr.Gs, $XP, $HP2, -gs2: Rr.Gs, -g3: Rr.Gs, $GP, $FP, $FR, s1: $S1, s2: $S2, $DP3,
    p: XG8.GLT(False{}, z, D, T3, t3, n3, eof3, gs3, b3, c3))
    -> $RT:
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
                          +ea = RL43.EA(t3, n3, $PADS, htn3, hN3, HDP.PADL(size))
                          +hJ3r = XG46.HJS(D, T3, t3, n3, b3, $REST, hJ3, hS3, htn3)
                          +w3 = L19.WJLP(T3, t3, n3, b3, D, $REST, hJ3r, htn3, hB3)
                          +eQL = Equal.trans(Nat, $LQ, List.length(&2, U32, List.append(&2, U32, d, $REST)), Nat.add($LD, $LR),
                            Equal.cong($LU, Nat, y => List.length(&2, U32, y), $Q, List.append(&2, U32, d, $REST), L16.APL(d, $REST)), RL38.LEN_APP(d, $REST))
                          +ep = Equal.trans(Nat, Nat.add($LD, $PADN), Nat.add(U64.to_nat(size), $PADN), RL41.dd($QP4),
                            Equal.cong(Nat, Nat, y => Nat.add(y, $PADN), $LD, U64.to_nat(size), hd), Equal.sym(Nat, RL41.dd($QP4), Nat.add(U64.to_nat(size), $PADN), HDP.PADW(size)))
                          +al = L19.ALN(qb2, Nat.add(qo, 128n), qa3, $QP4, $B2N, $O5N, $LQ, U64.to_nat(b3), U32.to_nat(t3), $LD, $LR, $PADN, $LI, w1, eqb2, eO, eQL, w3, eq3, ep)
                          +eqt = Equal.trans(Nat, U32.to_nat($T3S), Nat.add(U32.to_nat(t3), $PADN), RL41.dd($QT2), ea, al)
                          +eb3 = Equal.trans(Nat, Nat.add(U64.to_nat(b3), U32.to_nat($T3S)), Nat.add(U64.to_nat(b3), Nat.add(U32.to_nat(t3), $PADN)), Nat.add($B3T, $PADN),
                            Equal.cong(Nat, Nat, y => Nat.add(U64.to_nat(b3), y), U32.to_nat($T3S), Nat.add(U32.to_nat(t3), $PADN), ea),
                            Equal.sym(Nat, Nat.add($B3T, $PADN), Nat.add(U64.to_nat(b3), Nat.add(U32.to_nat(t3), $PADN)), Arr.C4.Nat.add_assoc(U64.to_nat(b3), U32.to_nat(t3), $PADN)))
                          +hSP = Equal.trans($LU, List.drop(&2, U32, D, Nat.add(U64.to_nat(b3), U32.to_nat($T3S))), List.drop(&2, U32, D, Nat.add($B3T, $PADN)), CE2.plain(tl, zz),
                            Equal.cong(Nat, $LU, y => List.drop(&2, U32, D, y), Nat.add(U64.to_nat(b3), U32.to_nat($T3S)), Nat.add($B3T, $PADN), eb3),
                            Equal.trans($LU, List.drop(&2, U32, D, Nat.add($B3T, $PADN)), List.drop(&2, U32, List.drop(&2, U32, D, $B3T), $PADN), CE2.plain(tl, zz),
                              Equal.sym($LU, List.drop(&2, U32, List.drop(&2, U32, D, $B3T), $PADN), List.drop(&2, U32, D, Nat.add($B3T, $PADN)), RL43.DD(D, $B3T, $PADN)),
                              Equal.trans($LU, List.drop(&2, U32, List.drop(&2, U32, D, $B3T), $PADN), List.drop(&2, U32, $REST, $PADN), CE2.plain(tl, zz),
                                Equal.cong($LU, $LU, y => List.drop(&2, U32, y, $PADN), List.drop(&2, U32, D, $B3T), $REST, hS3), L16.DPZ($PADN, CE2.plain(tl, zz)))))
                          +h1 = XG46.FH1($PC, $W0, $W2, hk)
                          +h3 = XG46.SHN($CC, $L2, N, $L3, fu2)
                          +h4 = XG46.K4L($KK, $W3, $POT3, pot3)
                          +pot = XG46.FUD2(4n+(3n+$PC), $VK, $GG, RL46.k5(RL58.kd(size)), $W0, $W2, N, $W3, $POT3, $FC0, $FC2, h1, hN, h3, h4, hc2)
                          (Nat.add(C1, Nat.add(Nat.add(1n, N), C)), ($Q3, (gs3,
                            (XG4.SEC(C1, Nat.add(Nat.add(1n, N), C), $LOOK0, ''' + XQ('gs2') + ', ' + LOOK3('gs3') + ''', s1,
                               XG4.SEC(Nat.add(1n, N), C, ''' + XQ('gs2') + ', ' + EX('g3') + ', ' + LOOK3('gs3') + ''', s2, s3)),
                             ((gq4, (hSP, ((qa3, eq3), (($QT2, eqt), (rx2, (hx2, (hF, Unit{}))))))), (fb2, pot))))))

# the data's result unpacked, GLK at t3
def GMS48Z.r($CP, $QP, -gs: Rr.Gs, $XP, $HP2, -gs2: Rr.Gs, -g3: Rr.Gs, $GP, $FP, $FR, s1: $S1, s2: $S2,
    dz: XG45.DZT(fd, $MH2, $IP, x2, v, False{}, w2, fds2, i, md, t0, x0, u0, g0, inp, z, D, out, th, $REST, d, A, off, $KSF, $KSO, T2, n2, eof2, g3, b2, c2, tr2, ms2, log2))
    -> $RT:
  match dz:
    case (+C, r1):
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
                                            case (+tr3, r11):
                                              match r11:
                                                case (+ms3, r12):
                                                  match r12:
                                                    case (+log3, r13):
                                                      match r13:
                                                        case (s3, r14):
                                                          match r14:
                                                            case (gq3, r15):
                                                              match r15:
                                                                case (+hS3, r16):
                                                                  match r16:
                                                                    case (+htn3, r17):
                                                                      match r17:
                                                                        case (hq3, +pot3):
                                                                          match hq3:
                                                                            case (+qa3, +eq3):
                                                                              GMS48Z.e($CA, $QA, gs, $XA, $HA2, gs2, g3, $GA, $FA, $FRA, s1, s2,
                                                                                C, f3, o3, T3, t3, n3, eof3, gs3, b3, c3, tr3, ms3, log3, s3, hS3, htn3, qa3, eq3, pot3,
                                                                                XG8.GLK(False{}, z, D, gzv, T3, t3, n3, eof3, gs3, b3, c3, gq3, qa3, eq3))

# the fs layer's run, its equation moved to the copies, then the data
def GMS48Z.f($CP, $QP, -gs: Rr.Gs, $XP, $HP2, -gs2: Rr.Gs, -g1: Rr.Gs, +ea1: {g1 == gs2 : Rr.Gs}, g4: Rr.Gs, +e4: {g4 == gs2 : Rr.Gs}, g3: Rr.Gs, +e3: {g3 == gs2 : Rr.Gs},
    gq: $GQ2, $GP, s1: $S1, +hFL: ''' + LT('Nat.add(Nat.add($VK, Nat.add(Nat.add(3n, $GG), $KC)), A)', 'Nat.add($CC, $L2)') + ''',
    fr: RL116.FSRDB($HA, d, Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, x, off, n2, gg, kv, ps, inp, out, th, tr, ms, log, X, v, $VK, $GG))
    -> $RT:
  match fr:
    case (+N, r1):
      match r1:
        case (+x2, r2):
          match r2:
            case (+w2, r3):
              match r3:
                case (+fds2, r4):
                  match r4:
                    case (+fd, r5):
                      match r5:
                        case (+i, r6):
                          match r6:
                            case (+md, r7):
                              match r7:
                                case (+t0, r8):
                                  match r8:
                                    case (+x0, r9):
                                      match r9:
                                        case (+u0, r10):
                                          match r10:
                                            case (+g0, r11):
                                              match r11:
                                                case (+U2, r12):
                                                  match r12:
                                                    case (+G2, r13):
                                                      match r13:
                                                        case (+tr2, r14):
                                                          match r14:
                                                            case (+ms2, r15):
                                                              match r15:
                                                                case (+log2, r16):
                                                                  match r16:
                                                                    case (+ef, r17):
                                                                      match r17:
                                                                        case (+hfd, r18):
                                                                          match r18:
                                                                            case (+hn, r19):
                                                                              match r19:
                                                                                case (rx2, r20):
                                                                                  match r20:
                                                                                    case (+hx2, r21):
                                                                                      match r21:
                                                                                        case (+fb2, r22):
                                                                                          match r22:
                                                                                            case (+hc2, r23):
                                                                                              match r23:
                                                                                                case (+hN, +fu2):
                                                                                                  +eg = Equal.trans(Rr.Gs, g1, gs2, g4, ea1, Equal.sym(Rr.Gs, g4, gs2, e4))
                                                                                                  +ef4 = RWF($HA, d, T2, n2, eof2, f2, o2, x, v, off, gg, kv, ps, inp, out, th, tr, ms, log, $FA, g1, g4, eg, ef)
                                                                                                  +eX = Equal.cong(Rr.Gs, Tar.Mt, y => ''' + XQ('y') + ''', g4, gs2, e4)
                                                                                                  +e43 = Equal.trans(Rr.Gs, g4, gs2, g3, e4, Equal.sym(Rr.Gs, g3, gs2, e3))
                                                                                                  +eE = Equal.cong(Rr.Gs, Tar.Mt, y => ''' + EX('y') + ''', g4, g3, e43)
                                                                                                  s2a = XG46.SEF(Nat.add(1n, N), ''' + XQ('g4') + ', ' + EX('g4') + ''', ef4)
                                                                                                  s2b = XG46.SEX(Nat.add(1n, N), ''' + XQ('g4') + ', ' + XQ('gs2') + ', ' + EX('g4') + ''', eX, s2a)
                                                                                                  s2 = XG4.SEY(Nat.add(1n, N), ''' + XQ('gs2') + ', ' + EX('g4') + ', ' + EX('g3') + ''', eE, s2b)
                                                                                                  +eW = Equal.cong(Rr.Gs, Rr.Gq, y => Rr.GWin{Arr.AR.toArr(T2), n2, eof2, y}, gs2, g3, Equal.sym(Rr.Gs, g3, gs2, e3))
                                                                                                  gq3 = XG3.GQT(False{}, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, g3}, eW, b2, c2, gq)
                                                                                                  +hL0 = XG46.FDL($VK, Nat.add(3n, $GG), $KC, A, $CC, $L2, N, $L3, hFL, hN, fu2)
                                                                                                  +hL = XG46.K5L($KK, A, $W3, hL0)
                                                                                                  GMS48Z.r($CA, $QA, gs, $XA, $HA2, gs2, g3, $GA, $FA, $FRA, s1, s2,
                                                                                                    XG45.DATAZ(fd, $MH2, $IP, x2, v, False{}, w2, fds2, i, md, t0, x0, u0, g0, inp, z, D, out, th, $REST, d, A, gzv, hz, {==}, hF, hI, eA, hfd, hn,
                                                                                                      off, $KSF, $KSO, T2, n2, eof2, g3, b2, c2, tr2, ms2, log2, gq3, hSm, htnm, qb2, eqb2, hd, hL))

# the second copy of the reader state, the fs layer's fuel, the provider
def GMS48Z.d2($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, -gs2: Rr.Gs, g1: Rr.Gs, +ea1: {g1 == gs2 : Rr.Gs}, -gr: Rr.Gs, +er: {gr == gs2 : Rr.Gs},
    gq: $GQ2, $GP, s1: $S1, dp: XG40.DP(Rr.Gs, gr))
    -> $RT:
  match dp:
    case (g4, q1):
      match q1:
        case (g3, q2):
          match q2:
            case (+e4, +e3):
              +hFL = XG46.FL1($PC, $VK, $GG, $KC, A, $W0, $CC, $L2, hf, hk)
              +hFk = XG46.FKH($VK, Nat.add(3n, $GG), $KC, A, $CC, $L2, hFL, XG46.C2A(z, D, A, eA, c2, hm2))
              fsp = fk(x, ps, rx, hx, fb)
              GMS48Z.f($CA, $QA, gs, $XA, $HA2, gs2, g1, ea1, g4, Equal.trans(Rr.Gs, g4, gr, gs2, e4, er), g3, Equal.trans(Rr.Gs, g3, gr, gs2, e3, er), gq, $GA, s1, hFL,
                fsp(Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, off, n2, gg, kv, inp, out, th, tr, ms, log, hFk))

# the first copy of the reader state
def GMS48Z.d($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, -gs2: Rr.Gs, gq: $GQ2, $GP, s1: $S1, dp: XG40.DP(Rr.Gs, gs2))
    -> $RT:
  match dp:
    case (g1, q1):
      match q1:
        case (gr, q2):
          match q2:
            case (+ea1, +er):
              GMS48Z.d2($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, g1, ea1, gr, er, gq, $GA, s1, XG40.DGS(gr))

# the new window's facts at off + 512 (xg8 GLK; xg30 G3's length fact)
def GMS48Z.g($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, gs2: Rr.Gs, s1: $S1, $HQ, gl: XG8.GLT(False{}, z, D, T2, $S0, n2, eof2, gs2, b2, c2))
    -> $RT:
  match gl:
    case (j, gl1):
      match j:
        case (+hp, j1):
          match j1:
            case (+hJ, j2):
              match j2:
                case (+hN2, j3):
                  match j3:
                    case (+hB2, j4):
                      match gl1:
                        case (+hm2, gq):
                          +e5 = RL56.OFFA(off, n2, 512, ho, hN2)
                          +hSQ = Equal.trans($LU, $DS0, List.drop(&2, U32, D, Nat.add($B2N, Nat.add(U32.to_nat(off), 512n))), $Q,
                            Equal.cong(Nat, $LU, y => List.drop(&2, U32, D, Nat.add($B2N, y)), $O5N, Nat.add(U32.to_nat(off), 512n), e5), hQ)
                          +hSm = Equal.trans($LU, $DS0, $Q, List.append(&2, U32, d, $REST), hSQ, L16.APL(d, $REST))
                          +htnm = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n2), $O5N), Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)), False{},
                            Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(n2), y), $O5N, Nat.add(U32.to_nat(off), 512n), e5), ho)
                          +hJQ = XG46.HJS(D, T2, $S0, n2, b2, $Q, hJ, hSQ, htnm)
                          +w1 = L19.WJLP(T2, $S0, n2, b2, D, $Q, hJQ, htnm, hB2)
                          +eO = Equal.trans(Nat, $O5N, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), e5,
                            Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                              Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                              Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                          GMS48Z.d($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, gq, $GA, s1, XG40.DGS(gs2))

# the head read (XG26.HXZF's result)
def GMS48Z.h($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT,
    hz0: XG25.HXZ(f, o, T, t, n, eof, gs, b, c, False{}, $IP, x, v, RP6.oqc(RP6.OCM{}), ps, inp, z, D, out, th, tr, ms, log, $H, $Q, $CH))
    -> $RT:
  match hz0:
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
                                            case (+gg, r11):
                                              match r11:
                                                case (+kv, r12):
                                                  match r12:
                                                    case (s1, r13):
                                                      match r13:
                                                        case (gq, r14):
                                                          match r14:
                                                            case (+hQ, r15):
                                                              match r15:
                                                                case (+ho, r16):
                                                                  match r16:
                                                                    case (hq, r17):
                                                                      match hq:
                                                                        case (+qb2, +eqb2):
                                                                          match r17:
                                                                            case (hqo, +hk):
                                                                              match hqo:
                                                                                case (+qo, +eqo):
                                                                                  GMS48Z.g($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, s1, $HQA,
                                                                                    XG8.GLK(False{}, z, D, gzv, T2, $S0, n2, eof2, gs2, b2, c2, gq, qb2, eqb2))

# GINV's parts at the look
def GMS48Z.k($CP, px: $PXT, +q: XG15.Gx, gs: Rr.Gs, +X: M.Xs, i: XG15.GINV(q, gs, False{}, $IP, inp, z, D, CE2.plain(Con{$MM, tl}, zz), X),
    +fb: ''' + LT('Nat.add(XG15.gqfl(q), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))', 'U') + ''', +hf: ''' + LT('Nat.add($COST, A)', 'XG15.gpot(q)') + ''', fk: $FKT)
    -> XG15.GMST($MM, tl, zz, $COST, q, gs, X, False{}, $IP, v, inp, z, D, out, th):
  match q:
    case XG15.Gx{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +ps, +tr, +ms, +log}:
      match i:
        case (g, i1):
          match i1:
            case (+hS, i2):
              match i2:
                case (ab, i3):
                  match ab:
                    case (+qb, +eb):
                      match i3:
                        case (at, i4):
                          match at:
                            case (+qt, +et):
                              match i4:
                                case (rx, i5):
                                  match i5:
                                    case (+hx, i6):
                                      match i6:
                                        case (+hF, fx):
                                          +hS2 = Equal.trans($LU, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))), CE2.plain(Con{$MM, tl}, zz), BL.app(BL.str_bytes(Hd.head($H)), $Q), hS,
                                            L16.SP(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, tl, zz))
                                          GMS48Z.h($CA, $QA, gs, $XA, rx, fk,
                                            XG26.HXZF(f, o, t, T, n, eof, gs, b, c, False{}, $IP, x, v, RP6.OCM{}, ps, inp, z, D, out, th, tr, ms, log, $H, $Q, gzv, hz, {==}, hF, hI, g, qb, eb, qt, et, hS2,
                                              N0, eN, ok, mok, hm, hl0, kb, RL57.XON(x, hx), RL57.XGK(x, hx), U, eU, A, eA, $CH, {==}, px, XG46.HFH48($PC, $VK, $GG, $KC, A, $W0, hf)))

# Exported: the member step (xg15 GMS) for a regular member over the gzip'd standard input, at v
def GMS48Z($CP,
    px: $PXT)
    -> XG15.GMS($MM, tl, zz, $COST, U, A, F0, False{}, $IP, v, inp, z, D, out, th):
  q => gs => X => i => tm => fb => hf => hw => GMS48Z.k($CA, px, q, gs, X, i, fb, hf, RL119.FK48(v, $HA, d, U, eU2, hcc, hcn, F0, hu0, hg0, X, tm, hw))
''')

sys.stdout.write("".join(out))
