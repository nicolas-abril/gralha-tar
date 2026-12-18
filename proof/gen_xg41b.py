# included by gen_xg41.py (the stages of GMSZ)
d('GQ2', 'XG3.GQ<False{}, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, b2, c2>')
d('S1', 'XG4.SE(C1, $LOOK0, ' + XQ('gs2') + ')')
d('HQ', '+hQ: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))) == $Q : List<&2, U32>}, +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, '
        '+qb2: Nat, +eqb2: {U64.to_nat(b2) == RL41.dd(qb2) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat}, '
        '+hk: ' + LT('$W0', '1n+Nat.add($CH, $W2)'))
d('HQA', 'hQ, ho, qb2, eqb2, qo, eqo, hk')
d('RT', 'XG15.GMST($MM, tl, zz, $COST, $Q0, gs, X, False{}, $IP, v, inp, z, D, out, th)')
d('XP', '+X: M.Xs, +hx: {RL53.xq(x) == True{} : Bool}, +hF: {XG6.fsrc(False{}, ps, $IP, inp) == Some{z} : Maybe<&2, List<&2, U32>>}, '
        '+fb: ' + LT('Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))', 'U') + ', +hf: ' + LT('Nat.add($COST, A)', '$W0'))
d('XA', 'X, hx, hF, fb, hf')
d('WN', '+hN2: {Nat.is_lt(U32.to_nat(n2), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +hm2: ' + LT('c2', '$BM'))
d('L2', 'RL29.lw(f2, o2)')
d('L3', 'RL29.lw(RL28.ksf(N, f2, o2), RL28.kso(N, f2, o2))')
d('HR', '+hR: ' + LT('Nat.add($VK, Nat.add(3n, G))', '$L2'))
d('MS', 'CE1.rd($MM)')
d('FR', 'rx2: RL4.RX(x2, ps2, $XE), +hx2: {RL53.xq(x2) == True{} : Bool}, '
        '+fb2: ' + LT('Nat.add(M.flen(M.ps_fds(ps2)), RL53.dresX($XE))', '1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one($MS), RL53.dresX(X)))') + ', '
        '+hc2: ' + LT('$FC2', '1n+Nat.add($FC0, G)') + ', +hN: ' + LT('N', '1n+$VK') + ', +fu2: ' + LT('$L2', '1n+Nat.add(N, $L3)'))
d('FRA', 'rx2, hx2, fb2, hc2, hN, fu2')
d('CC', 'Nat.add(c2, c2)')

P('''
# The member step, in stages
# --------------------------

# the end: the skip of nothing, GINV at the next head
def GMSZ.r($CP, $QP, -gs: Rr.Gs, $XP, $HP2, -gs2: Rr.Gs, g3: Rr.Gs, +e3: {g3 == gs2 : Rr.Gs}, gq: $GQ2, $HQ, $WN, $FP, $FR, $HR,
    s1: $S1, s2: XG4.SE(Nat.add(1n, N), ''' + XQ('gs2') + ', ' + SK('gs2', 'RL28.ksf(N, f2, o2)', 'RL28.kso(N, f2, o2)') + '''),
    rd: XG10.RDYW.t(RL28.ksf(N, f2, o2), RL28.kso(N, f2, o2), Tar.WSkip{U64.zero(), $S0, $PAD}, Arr.AR.toArr(T2), ''' + SRC('gs2') + ''', x2, v, Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2))
    -> $RT:
  match rd:
    case (+cr, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (s3, +b3w):
                  +eSK = WKS.SKW(v, f3, o3, U64.zero(), $S0, T2, Tar.CGz{gs2, n2, eof2, $IP}, n2, eof2, x2, $MW2, {==}, {==})
                  s3b = XG4.SEY(cr, ''' + SK('gs2', 'RL28.ksf(N, f2, o2)', 'RL28.kso(N, f2, o2)') + ', ' + SK('gs2', '1n+f3', 'o3') + ', ' + LK3('gs2') + ''', eSK, s3)
                  s23 = XG4.SEC(Nat.add(1n, N), cr, ''' + XQ('gs2') + ', ' + SK('gs2', 'RL28.ksf(N, f2, o2)', 'RL28.kso(N, f2, o2)') + ', ' + LK3('gs2') + ''', s2, s3b)
                  s13 = XG4.SEC(C1, Nat.add(Nat.add(1n, N), cr), $LOOK0, ''' + XQ('gs2') + ', ' + LK3('gs2') + ''', s1, s23)
                  +eL = Equal.cong(Rr.Gs, Tar.Mt, y => ''' + LK3('y') + ''', gs2, g3, Equal.sym(Rr.Gs, g3, gs2, e3))
                  sF = XG4.SEY(Nat.add(C1, Nat.add(Nat.add(1n, N), cr)), $LOOK0, ''' + LK3('gs2') + ', ' + LK3('g3') + ''', eL, s13)
                  +eW = Equal.cong(Rr.Gs, Rr.Gq, y => Rr.GWin{Arr.AR.toArr(T2), n2, eof2, y}, gs2, g3, Equal.sym(Rr.Gs, g3, gs2, e3))
                  gq3 = XG3.GQT(False{}, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, g3}, eW, b2, c2, gq)
                  +S0N = U32.to_nat($S0)
                  +PN = U32.to_nat($PAD)
                  +ON = U32.to_nat(off)
                  +eo = RL56.OFFA(off, n2, 512, ho, hN2)
                  +htn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n2), S0N), Nat.is_lt(U32.to_nat(n2), Nat.add(ON, 512n)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(U32.to_nat(n2), y), S0N, Nat.add(ON, 512n), eo), ho)
                  +ea = RL43.EA($S0, n2, $PAD, htn, hN2, HX.PDL(U64.low(U64.zero())))
                  +eT = Equal.trans(Nat, U32.to_nat($T3), Nat.add(S0N, PN), Nat.add(ON, 512n), ea,
                    Equal.trans(Nat, Nat.add(S0N, PN), Nat.add(S0N, 0n), Nat.add(ON, 512n), Equal.cong(Nat, Nat, y => Nat.add(S0N, y), PN, 0n, {==}),
                      Equal.trans(Nat, Nat.add(S0N, 0n), S0N, Nat.add(ON, 512n), Arr.C4.Nat.add_zero(S0N), eo)))
                  +hS3 = Equal.trans(List<&2, U32>, List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), U32.to_nat($T3))), List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), Nat.add(ON, 512n))), CE2.plain(tl, zz),
                    Equal.cong(Nat, List<&2, U32>, y => List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), y)), U32.to_nat($T3), Nat.add(ON, 512n), eT), hQ)
                  +eqt = Equal.trans(Nat, U32.to_nat($T3), Nat.add(ON, 512n), RL41.dd(Nat.add(qo, 128n)), eT,
                    Equal.trans(Nat, Nat.add(ON, 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)), Equal.cong(Nat, Nat, y => Nat.add(y, 512n), ON, RL41.dd(qo), eqo),
                      Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                  +L4 = RL29.lw(f3, o3)
                  +h1 = Nt.le.trans($W0, Nat.add($CH, $W2), Nat.add(4n+$CH, $W2), hk, Nt.add.le.l($CH, 4n+$CH, $W2, Nt.le.addl(4n, $CH)))
                  +h3 = SHN($CC, $L2, N, $L3, fu2)
                  +h4a = Nt.add.le.r($CC, $L3, 1n+L4, b3w)
                  +h4b = Nt.le.rwb(Nat.add($CC, $L3), Nat.add($CC, 1n+L4), 1n+Nat.add($CC, L4), Arr.C4.Nat.add_succ($CC, L4), h4a)
                  +h4 = Nt.lt.succ(Nat.add($CC, $L3), 2n+Nat.add($CC, L4), h4b)
                  +pot = RL73.FUC(4n+$CH, $VK, G, $W0, $W2, N, Nat.add($CC, $L3), Nat.add($CC, L4), $FC0, $FC2, h1, hN, h3, h4, hc2)
                  (Nat.add(C1, Nat.add(Nat.add(1n, N), cr)), ($Q3, (g3, (sF, ((gq3, (hS3, ((qb2, eqb2), ((Nat.add(qo, 128n), eqt), (rx2, (hx2, (hF, Unit{}))))))), (fb2, pot))))))

# the fs layer's run, its equation moved to the copies
def GMSZ.f($CP, $QP, -gs: Rr.Gs, $XP, $HP2, -gs2: Rr.Gs, -g1: Rr.Gs, +ea1: {g1 == gs2 : Rr.Gs}, g4: Rr.Gs, +e4: {g4 == gs2 : Rr.Gs}, g3: Rr.Gs, +e3: {g3 == gs2 : Rr.Gs},
    gq: $GQ2, $HQ, $WN, $HR, s1: $S1,
    fr: RL76.FSRV($H, Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, x, v, off, n2, gg, kv, ps, inp, out, th, tr, ms, log, X, $MS, Fk, G))
    -> $RT:
  match fr:
    case (+N, r1):
      match r1:
        case (+x2, r2):
          match r2:
            case (+ps2, r3):
              match r3:
                case (+tr2, r4):
                  match r4:
                    case (+ms2, r5):
                      match r5:
                        case (+log2, r6):
                          match r6:
                            case (+ef, r7):
                              match r7:
                                case (rx2, r8):
                                  match r8:
                                    case (+hx2, r9):
                                      match r9:
                                        case (+fb2, r10):
                                          match r10:
                                            case (+hc2, r11):
                                              match r11:
                                                case (+hN, +fu2):
                                                  +eg = Equal.trans(Rr.Gs, g1, gs2, g4, ea1, Equal.sym(Rr.Gs, g4, gs2, e4))
                                                  +ef4 = RWF($HA, T2, n2, eof2, f2, o2, x, v, off, gg, kv, ps, inp, out, th, tr, ms, log, $FA, g1, g4, eg, ef)
                                                  +eX = Equal.cong(Rr.Gs, Tar.Mt, y => ''' + XQ('y') + ''', g4, gs2, e4)
                                                  +eE = Equal.cong(Rr.Gs, Tar.Mt, y => ''' + EX('y') + ''', g4, gs2, e4)
                                                  s2a = SEF(Nat.add(1n, N), ''' + XQ('g4') + ', ' + EX('g4') + ''', ef4)
                                                  s2b = SEX(Nat.add(1n, N), ''' + XQ('g4') + ', ' + XQ('gs2') + ', ' + EX('g4') + ''', eX, s2a)
                                                  s2 = XG4.SEY(Nat.add(1n, N), ''' + XQ('gs2') + ', ' + EX('g4') + ', ' + SK('gs2', 'RL28.ksf(N, f2, o2)', 'RL28.kso(N, f2, o2)') + ''', eE, s2b)
                                                  +h1 = RL73.FUB($VK, G, $L2, N, $L3, hR, hN, fu2)
                                                  GMSZ.r($CA, $QA, gs, $XA, $HA2, gs2, g3, e3, gq, $HQA, hN2, hm2, $FA, $FRA, hR, s1, s2,
                                                    XG10.RDYW(RL28.ksf(N, f2, o2), RL28.kso(N, f2, o2), Tar.WSkip{U64.zero(), $S0, $PAD}, Arr.AR.toArr(T2), ''' + SRC('gs2') + ''', x2, v, Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2,
                                                      RL29.KZF(RL28.ksf(N, f2, o2), RL28.kso(N, f2, o2), 0n, h1)))

# the copies of the reader state, then the fs layer
def GMSZ.d2($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, -gs2: Rr.Gs, g1: Rr.Gs, +ea1: {g1 == gs2 : Rr.Gs}, -gr: Rr.Gs, +er: {gr == gs2 : Rr.Gs},
    gq: $GQ2, $HQ, $WN, s1: $S1, dp: XG40.DP(Rr.Gs, gr))
    -> $RT:
  match dp:
    case (g4, d1):
      match d1:
        case (g3, d2):
          match d2:
            case (+e4, +e3):
              +hR = FHR($PC, $VK, G, A, $W0, $CC, $L2, hf, hk, C2A(z, D, A, eA, c2, hm2))
              fsp = fk(x, ps, rx, hx, fb)
              GMSZ.f($CA, $QA, gs, $XA, $HA2, gs2, g1, ea1, g4, Equal.trans(Rr.Gs, g4, gr, gs2, e4, er), g3, Equal.trans(Rr.Gs, g3, gr, gs2, e3, er), gq, $HQA, hN2, hm2, hR, s1,
                fsp(Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, off, n2, gg, kv, inp, out, th, tr, ms, log, RL73.FUA($VK, G, $L2, hR)))

def GMSZ.d($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, -gs2: Rr.Gs, gq: $GQ2, $HQ, $WN, s1: $S1, dp: XG40.DP(Rr.Gs, gs2))
    -> $RT:
  match dp:
    case (g1, d1):
      match d1:
        case (gr, d2):
          match d2:
            case (+ea1, +er):
              GMSZ.d2($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, g1, ea1, gr, er, gq, $HQA, hN2, hm2, s1, XG40.DGS(gr))

# the new window's facts (xg8 GLK: n2 <= wcap, c2 < Bm)
def GMSZ.g($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT, $HP2, gs2: Rr.Gs, s1: $S1, $HQ, gl: XG8.GLT(False{}, z, D, T2, $S0, n2, eof2, gs2, b2, c2))
    -> $RT:
  match gl:
    case (j, g1):
      match j:
        case (+hp, j1):
          match j1:
            case (+hJ, j2):
              match j2:
                case (+hN2, j3):
                  match g1:
                    case (+hm2, gq):
                      GMSZ.d($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, gq, $HQA, hN2, hm2, s1, XG40.DGS(gs2))

# the head read (XG26.HXZF)
def GMSZ.h($CP, $QP, -gs: Rr.Gs, $XP, rx: RL4.RX(x, ps, X), fk: $FKT,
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
                                                                                  GMSZ.g($CA, $QA, gs, $XA, rx, fk, $HA2, gs2, s1, $HQA,
                                                                                    XG8.GLK(False{}, z, D, gzv, T2, $S0, n2, eof2, gs2, b2, c2, gq, qb2, eqb2))

# GINV's parts at the look
def GMSZ.k($CP, px: $PXT, +q: XG15.Gx, gs: Rr.Gs, +X: M.Xs, i: XG15.GINV(q, gs, False{}, $IP, inp, z, D, CE2.plain(Con{$MM, tl}, zz), X),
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
                                          +hS2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))), CE2.plain(Con{$MM, tl}, zz), BL.app(BL.str_bytes(Hd.head($H)), $Q), hS,
                                            LS16.SP(path, k, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min, [], tl, zz))
                                          GMSZ.h($CA, $QA, gs, $XA, rx, fk,
                                            XG26.HXZF(f, o, t, T, n, eof, gs, b, c, False{}, $IP, x, v, RP6.OCM{}, ps, inp, z, D, out, th, tr, ms, log, $H, $Q, gzv, hz, {==}, hF, hI, g, qb, eb, qt, et, hS2,
                                              N0, eN, ok, mok, hm, hl0, kb, RL57.XON(x, hx), RL57.XGK(x, hx), U, eU, A, eA, $CH, {==}, px, HFH($PC, $VK, G, A, $W0, hf)))

# Exported: the member step (xg15 GMS) for a size-0 member over the gzip'd standard input, at v
def GMSZ($CP, px: $PXT, fkm: @+X: M.Xs -> @+tm: {F39.tame_e(CE1.rd($MM), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} -> $FKT)
    -> XG15.GMS($MM, tl, zz, $COST, U, A, F0, False{}, $IP, v, inp, z, D, out, th):
  q => gs => X => i => tm => fb => hf => hw => GMSZ.k($CA, px, q, gs, X, i, fb, hf, fkm(X, tm, hw))
''')

# RWF: the fs layer's equation moved along g1 == g4 (placed first)
RWF = sub('''
# the fs layer's equation along an equation of reader states
def RWF($HP, +T2: Arr.D.BT, +n2: U32, +eof2: Bool, +f2: Nat, +o2: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +gg: U32, +kv: List<&2, Tar.Kv>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, $FP, -g1: Rr.Gs, -g4: Rr.Gs, +eg: {g1 == g4 : Rr.Gs},
    +ef: {Tar.m_steps(Nat.add(1n, N), ''' + XQ('g1') + ') == ' + EX('g1') + ''' : Tar.Mt})
    -> {Tar.m_steps(Nat.add(1n, N), ''' + XQ('g4') + ') == ' + EX('g4') + ''' : Tar.Mt}:
  %eg : {Tar.m_steps(Nat.add(1n, N), ''' + XQ('_') + ') == ' + EX('_') + ''' : Tar.Mt}
  ef
''')
i = next(k for k, s in enumerate(out) if '# The member step, in stages' in s)
out.insert(i, RWF)
