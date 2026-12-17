#!/usr/bin/env python3
# python3 proof/gen_rp6f.py > proof/rp6f.bend
# bridge-paxrs 3, layer 6f: rp6 RS's twin over the archive FILE (CFile):
# gen_rp6.py's walk with xf7 WJF, xf2 STEP18F, xf10 TLTF/FALT, xf12 NALK.
LU = "List<&2, U32>"
FIX = [("h", "Hd.Mh"), ("l", "U64.U64"), ("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"), ("v", "Bool"), ("oc", "RP6.OC"),
       ("ps", "M.Ps"), ("inp", LU), ("out", LU), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"),
       ("log", "List<&2, Fs.Xe>"), ("rest", LU), ("U", "Nat"), ("sz", "U64.U64"), ("B", LU)]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"), ("base", "U64.U64"),
       ("D1", "String"), ("D2", "String")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
FIXH = [("ok", "{RX0.mok(h) == True{} : Bool}"), ("hl", "{U64.to_nat(l) == String.length(Hd.recs(h)) : Nat}"),
        ("hS", "{U64.to_nat(sz) == List.length(&2, U32, B) : Nat}"), ("h8", "{RL40.m8(B) == B : List<&2, U32>}"),
        ("hI", "{inp == B : List<&2, U32>}"),
        ("eU", "{Arr.C4.Nat.up(32n, 1n) == U : Nat}")]
HNs = [a for a, _ in FIXH]


def V0(**k):
    d = {a: a for a in VN}
    d.update(k)
    return d


def sig(pairs, nonplus=()):
    return ", ".join(("" if a in nonplus else "+") + a + ": " + t for a, t in pairs)


def args(names, V=None):
    V = V or {}
    return ", ".join(V.get(a, a) for a in names)


FS = sig(FIX)
FA = args(FN)
HS = sig(FIXH)
HA = args(HNs)
MW = "Tar.Mw{RP6.oqc(oc), ps, inp, out, th, tr, ms, log}"
M0 = "RP5.M0(l, pad)"
UP32 = "Arr.C4.Nat.up(32n, 1n)"
WQ = "Pk.q4(U32.to_nat(Tar.wcap()))"


def MM(V): return f"R15.mf({M0}, {V['D1']})"


def LOOKG(V, m=None):
    m = m or MM(V)
    return f"Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WMeta{{{m}, {V['t']}}}, Arr.AR.toArr({V['T']}), Tar.CFile{{{V['n']}, {V['base']}, sz, ip}}}}, x, v)"


def START(V): return f"Tar.m_turn({LOOKG(V)}, {MW})"


def FINAL(f2, o2, t2, T2, n2, b2):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WMeta{{R23.xhead(h, pad), ({t2} + pad : U32)}}, Arr.AR.toArr({T2}), "
            f"Tar.CFile{{{n2}, {b2}, sz, ip}}}}, x, v), {MW})")


def APP(a, b): return f"List.append(&2, U32, {a}, {b})"
def SA(a, b): return f"String.append({a}, {b})"
def SB(s): return f"BL.str_bytes({s})"
def SL(s): return f"String.length({s})"
def S(V): return APP(SB(V['D2']), "rest")
def BIN(V): return f"RL43.bin(B, {V['base']}, {V['n']})"
def RW(V, t=None): return f"RL37.rw({V['T']}, {t or V['t']}, {V['n']})"
def WJT(V, Sx=None): return f"XF7.WJF({V['T']}, {V['t']}, {V['n']}, {V['base']}, sz, B, {Sx or S(V)})"
def HAE(V, q="aq"): return f"{{U64.to_nat({V['base']}) == RL41.dd({q}) : Nat}}"
def EOFV(V): return f"XF4.eof(sz, {V['base']}, {V['n']})"
def HNA(V): return f"{{Bool.or({EOFV(V)}, U32.is_eq({V['n']}, Tar.wcap())) == True{{}} : Bool}}"
def HSS(V): return f"{{Hd.recs(h) == {SA(V['D1'], V['D2'])} : String}}"
def HK(V, k): return f"{{Nat.is_lt(Nat.add(RP6.nb(U32.is_lt({V['t']}, {V['n']})), Nat.double({SL(V['D2'])})), {k}) == True{{}} : Bool}}"
def HL(V, k): return f"{{Nat.is_lt(2n+RP6.k5({k}), RL29.lw({V['f']}, {V['o']})) == True{{}} : Bool}}"
def HP(V): return f"{{Arr.AR.perf(18n, {V['T']}) == True{{}} : Bool}}"
def HJ(V): return f"{{{APP(RW(V), BIN(V))} == {S(V)} : {LU}}}"
def HTN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), U32.to_nat({V['t']})) == False{{}} : Bool}}"
def HNN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}"
def HFW(V): return f"{{SK1.LA({V['T']}, U32.to_nat({V['n']}), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat({V['base']})), U32.to_nat({V['n']})) : {LU}}}"
def HLF(V): return f"{{Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat({V['base']})), U32.to_nat({V['n']})) == False{{}} : Bool}}"
def HBS(V): return f"{{Nat.is_lt(U64.to_nat(sz), U64.to_nat({V['base']})) == False{{}} : Bool}}"
def RSTT(k, V): return f"RSTF({k}, {FA}, {args(VN, V)})"


def tr(T, a, b, c, e1, e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def cong(A, B, lam, a, b, e): return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def lt(a, b): return f"Nat.is_lt({a}, {b})"


def var_sig(drop=()):
    return sig([(a, t) for a, t in VAR if a not in drop])


def IHT(p):
    bs = " -> ".join(f"@+{a}: {t}" for a, t in VAR)
    V = V0()
    return (f"{bs} -> @hW: {WJT(V)} -> @+aq: Nat -> @+ae: {HAE(V)} -> @+na: {HNA(V)} -> @+hs: {HSS(V)} -> "
            f"@+hk: {HK(V, p)} -> @+hL: {HL(V, p)} -> {RSTT(p, V)}")


V = V0()


def csig(V=V):
    return (f"+p: Nat, {FS}, {var_sig()}, {HS}, "
            f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hfw: {HFW(V)}, +hlf: {HLF(V)}, +hbs: {HBS(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, "
            f"+hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}, "
            f"+c: Nat, +f1: Nat, +o1: U64.U64, +er: {{Tar.m_steps(c, {START(V)}) == {START(dict(V, f='1n+f1', o='o1'))} : Tar.Mt}}, "
            f"+b: {{Nat.is_lt(RL29.lw(f, o), 3n+RL29.lw(f1, o1)) == True{{}} : Bool}}")


def cargs():
    return f"p, {FA}, {args(VN)}, {HA}, hp, hJ, htn, hN, hfw, hlf, hbs, aq, ae, na, hs, hk, hL, ih, c, f1, o1, er, b"


def nest(names, indent, scrut):
    out = []
    cur = scrut
    ind = indent
    for k, nm in enumerate(names[:-2]):
        out.append(" " * ind + f"match {cur}:")
        out.append(" " * (ind + 2) + f"case ({nm}, {cur}_{k}):")
        cur = f"{cur}_{k}"
        ind += 4
    out.append(" " * ind + f"match {cur}:")
    out.append(" " * (ind + 2) + f"case ({names[-2]}, {names[-1]}):")
    return out, ind + 4


L = []
P = L.append
P("""# GENERATED by proof/gen_rp6f.py (python3 proof/gen_rp6f.py > proof/rp6f.bend)
# bridge-paxrs 3, layer 6f: RSF, the record stream walk of tar x's
# streamed pax read over the archive FILE (rp6 RS's twin; window source
# CFile{n, base, sz, ip}, the look's eof flag xf4 eof(sz, base, n);
# oracle-generic, os = RP6.oqc(oc)). From a look at
# WMeta{mf(m0(l, pad), D1), t} with recs h == D1 ++ D2 and xf7's WJF over
# str_bytes(D2) ++ rest (the file's bytes B, to_nat sz == |B|, m8 B == B,
# hI: the world's file at ip is B), the walk reaches the look at
# WMeta{xhead(h, pad), t2 + pad} with WJF(.., rest) at t2.
#   RSF(k, ..): measure nb(t < n) + 2 |D2| < k, fuel 2 + 5k < lw(f, o); it
#     spends < 5k of lw (RP6.k5/nb, as RS); base alignment (aq/ae) and
#     na = or(eof(sz, base, n), n == wcap) kept (a refill at t = n = wcap
#     moves base by wcap: xf10 FALT; xf12 NALK).
#   Each look made ready with rl48 READYq; then D2 empty: rp5f DNF;
#   room: rp5f LKTF (rl38 CUT1/CUT2); no room, not at the file's end:
#   rp5f LKEF + xf2 STEP18F + xf7 WJF_IN (xf10 TLTF: room after it); at
#   the file's end with no room D2 would be empty (rp6 XE, xf3 EOF_FILE).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rx0.bend as RX0
import ./rx15.bend as R15
import ./rx21.bend as R21
import ./rx22.bend as R22
import ./rx23.bend as R23
import ./rl3.bend as RL3
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl50.bend as RL50
import ./rp5.bend as RP5
import ./rp5f.bend as RP5F
import ./rp6.bend as RP6
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf10.bend as XF10
import ./xf12.bend as XF12
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
""")

TN = "U32.to_nat(t)"
NN = "U32.to_nat(n)"
NT = f"Nat.sub({NN}, {TN})"
P(f"""# The walk's result
# -----------------

def RSTF(+k: Nat, {FS}, {var_sig()}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, XF7.WJF(T2, t2, n2, base2, sz, B, rest), j =>
  Sigma<&1, &1, Nat, aq2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, ae2 =>
  Sigma<&1, &1, {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(RP6.k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>

def MKRSTF(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2')} : Tar.Mt}},
    j: XF7.WJF(T2, t2, n2, base2, sz, B, rest), +aq2: Nat, +ae2: {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, +na2: {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(RP6.k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {RSTT('k', V)}:
  (C, (f2, (o2, (T2, (t2, (n2, (base2, (e, (j, (aq2, (ae2, (na2, fu))))))))))))
""")

V2 = {a: a + "2" for a in VN}
V2s = ", ".join(f"+{a}2: {t}" for a, t in VAR)
P(f"""def H(+p: Nat, {FS}, {var_sig()}, {V2s}, +C: Nat,
    +er: {{Tar.m_steps(C, {START(V)}) == {START(V2)} : Tar.Mt}},
    +b: {{Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{{}} : Bool}},
    q: {RSTT('p', V2)}) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+C2", "+f3", "+o3", "+T3", "+t3", "+n3", "+base3", "+e3", "j", "+aq3", "+ae3", "+na3", "+fu"], 2, "q")
L.extend(body)
I = " " * ind
fin3 = FINAL("f3", "o3", "t3", "T3", "n3", "base3")
P(f"""{I}+E = RL36.COMP(C, C2, {START(V)}, {START(V2)}, {fin3}, RL29.MS_ADD(C, C2, {START(V)}), er, e3)
{I}MKRSTF(1n+p, {FA}, {args(VN)}, Nat.add(C, C2), f3, o3, T3, t3, n3, base3, E, j, aq3, ae3, na3, RP6.FUEL2(RL29.lw(f, o), RL29.lw(f2, o2), Nat.add(RP6.k5(p), RL29.lw(f3, o3)), b, fu))
""")

LK1 = START(dict(V, f="1n+f1", o="o1"))
D2L = SL("D2")
P(f"""# D2 empty: the records' end
def DONE({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == False{{}} : Bool}}) -> {RSTT('1n+p', V)}:
  +eD = RP6.SL0(D2, hz)
  +hs0 = {tr('String', 'Hd.recs(h)', SA('D1', 'D2'), SA('D1', '""'), 'hs', cong('String', 'String', 'z => ' + SA('D1', 'z'), 'D2', '""', 'eD'))}
  +eL = {cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(V, f='1n+f1', o='o1')), 'Tar.pl_go(f1, o1, Tar.AcWin{Tar.WMeta{R23.xhead(h, pad), (t + pad : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v)', 'RP5F.DNF(h, D1, l, pad, ok, hl, hs0, T, t, n, base, sz, ip, f1, o1, x, v)')}
  +E = {tr('Tar.Mt', f'Tar.m_steps(c, {START(V)})', LK1, FINAL('f1', 'o1', 't', 'T', 'n', 'base'), 'er', 'eL')}
  +hJ0 = {tr(LU, APP(RW(V), BIN(V)), S(V), 'rest', 'hJ', cong('String', LU, 'z => ' + APP(SB('z'), 'rest'), 'D2', '""', 'eD'))}
  MKRSTF(1n+p, {FA}, {args(VN)}, c, f1, o1, T, t, n, base, E, XF7.MKWJF(T, t, n, base, sz, B, rest, hp, hJ0, htn, hN, hfw, hlf, hbs), aq, ae, na, RP6.FUEL1(RL29.lw(f, o), RL29.lw(f1, o1), RP6.k5(p), b))
""")

A_ = f"SK1.LA(T, J, {TN})"
R_ = SB("D2")
B_ = BIN(V)
AS = "R15.bstr(T, J, t)"
DR = f"List.drop(&2, U32, {R_}, List.length(&2, U32, {A_}))"
D2n = f"RL50.bs2s({DR})"
V3 = dict(V, f="f1", o="o1", t="tJ", D1=SA("D1", AS), D2=D2n)
RM = "U32.to_nat(Tar.room_at(t, n))"
P(f"""# room: J >= 1 record bytes taken
def TAKE({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, +hr: {{U32.is_lt(t, n) == True{{}} : Bool}},
    r: RP5F.LKTTF({MM(V)}, T, t, n, base, sz, ip, f1, o1, x, v, {D2L})) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+J", "+tJ", "+e", "+et", "+jp", "+jl", "+jn"], 2, "r")
L.extend(body)
I = " " * ind
X_ = APP("RL37.rw(T, tJ, n)", B_)
P(f"""{I}+hlt = {tr('Bool', lt(TN, NN), 'U32.is_lt(t, n)', 'True{}', 'RL38.LTU(t, n)', 'hr')}
{I}+eRW = RP6.RWS(T, t, n, tJ, J, et, jn)
{I}+h1 = {tr(LU, APP(A_, X_), APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP(R_, 'rest'), sym(LU, APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP(A_, X_), f"RL3.AA({A_}, RL37.rw(T, tJ, n), {B_})"), tr(LU, APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP('RL37.rw(T, t, n)', B_), APP(R_, 'rest'), cong(LU, LU, 'z => ' + APP('z', B_), APP(A_, 'RL37.rw(T, tJ, n)'), 'RL37.rw(T, t, n)', sym(LU, 'RL37.rw(T, t, n)', APP(A_, 'RL37.rw(T, tJ, n)'), 'eRW')), 'hJ'))}
{I}+hl0 = {tr('Bool', lt(f'List.length(&2, U32, {R_})', f'List.length(&2, U32, {A_})'), lt(D2L, 'J'), 'False{}', tr('Bool', lt(f'List.length(&2, U32, {R_})', f'List.length(&2, U32, {A_})'), lt(D2L, f'List.length(&2, U32, {A_})'), lt(D2L, 'J'), cong('Nat', 'Bool', f'z => Nat.is_lt(z, List.length(&2, U32, {A_}))', f'List.length(&2, U32, {R_})', D2L, 'RP6.SLEN(D2)'), cong('Nat', 'Bool', f'z => Nat.is_lt({D2L}, z)', f'List.length(&2, U32, {A_})', 'J', f'RL38.LAL(T, J, {TN})')), 'jl')}
{I}+c1 = RL38.CUT1({A_}, {X_}, {R_}, rest, h1, hl0)
{I}+c2 = RL38.CUT2({A_}, {X_}, {R_}, rest, h1, hl0)
{I}+hJN = Nt.nlt.le(J, {NT}, jn)
{I}+hbU0 = Nt.le.lt(Nat.add({TN}, J), Nat.add({TN}, {RM}), {UP32}, Nt.add.le.r({TN}, J, {RM}, Nt.le.rwb(J, {NT}, {RM}, {sym('Nat', RM, NT, 'RL45.ROOMN(t, n, hr)')}, hJN)), RL36.RB(t, n))
{I}+hbU = {tr('Bool', lt(f'Nat.add({TN}, J)', 'U'), lt(f'Nat.add({TN}, J)', UP32), 'True{}', cong('Nat', 'Bool', f'z => Nat.is_lt(Nat.add({TN}, J), z)', 'U', UP32, sym('Nat', UP32, 'U', 'eU')), 'hbU0')}
{I}+eA = RL50.BSV(T, J, t, {TN}, {{==}}, U, eU, hbU)
{I}+eD2 = {tr('String', 'D2', f'RL50.bs2s({R_})', SA(AS, D2n), sym('String', f'RL50.bs2s({R_})', 'D2', 'RL50.B2S(D2)'), tr('String', f'RL50.bs2s({R_})', f'RL50.bs2s({APP(A_, DR)})', SA(AS, D2n), cong(LU, 'String', 'z => RL50.bs2s(z)', R_, APP(A_, DR), 'c1'), tr('String', f'RL50.bs2s({APP(A_, DR)})', SA(f'RL50.bs2s({A_})', D2n), SA(AS, D2n), f'RP6.BSAPP({A_}, {DR})', cong('String', 'String', 'z => ' + SA('z', D2n), f'RL50.bs2s({A_})', AS, sym('String', AS, f'RL50.bs2s({A_})', 'eA')))))}
{I}+hs2 = {tr('String', 'Hd.recs(h)', SA('D1', 'D2'), SA(SA('D1', AS), D2n), 'hs', tr('String', SA('D1', 'D2'), SA('D1', SA(AS, D2n)), SA(SA('D1', AS), D2n), cong('String', 'String', 'z => ' + SA('D1', 'z'), 'D2', SA(AS, D2n), 'eD2'), sym('String', SA(SA('D1', AS), D2n), SA('D1', SA(AS, D2n)), f'RP6.SASSOC(D1, {AS}, {D2n})')))}
{I}+hJ2 = {tr(LU, X_, APP(DR, 'rest'), APP(SB(D2n), 'rest'), 'c2', cong(LU, LU, 'z => ' + APP('z', 'rest'), DR, SB(D2n), sym(LU, SB(D2n), DR, f'RP6.SB2({DR})')))}
{I}+hTJ = Nt.le.rwb(Nat.add({TN}, J), Nat.add({TN}, {NT}), {NN}, RL36.ADDSUB({TN}, {NN}, Arr.V.Lt.asym({TN}, {NN}, hlt)), Nt.add.le.r({TN}, J, {NT}, hJN))
{I}+htn2 = {tr('Bool', lt(NN, 'U32.to_nat(tJ)'), lt(NN, f'Nat.add({TN}, J)'), 'False{}', cong('Nat', 'Bool', f'z => Nat.is_lt({NN}, z)', 'U32.to_nat(tJ)', f'Nat.add({TN}, J)', 'et'), f'Nt.le.flip(Nat.add({TN}, J), {NN}, hTJ)')}
{I}+eM = {sym('Tar.Mx', f'R15.mf({M0}, {SA("D1", AS)})', f'R15.mf({MM(V)}, {AS})', f'R15.MFA(D1, {AS}, {M0})')}
{I}+eG = {tr('Tar.Go', LOOKG(dict(V, f='1n+f1', o='o1')), LOOKG(dict(V, f='f1', o='o1', t='tJ'), f'R15.mf({MM(V)}, {AS})'), LOOKG(V3), 'e', cong('Tar.Mx', 'Tar.Go', 'z => ' + LOOKG(dict(V, f='f1', o='o1', t='tJ'), 'z'), f'R15.mf({MM(V)}, {AS})', f'R15.mf({M0}, {SA("D1", AS)})', 'eM'))}
{I}+ER = {tr('Tar.Mt', f'Tar.m_steps(c, {START(V)})', LK1, START(V3), 'er', cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(V, f='1n+f1', o='o1')), LOOKG(V3), 'eG'))}
{I}+eL2 = {tr('Nat', SL(D2n), f'List.length(&2, U32, {DR})', f'Nat.sub({D2L}, J)', f'RP6.BSLEN({DR})', tr('Nat', f'List.length(&2, U32, {DR})', f'Nat.sub(List.length(&2, U32, {R_}), List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, J)', f'RL45.DROPLEN({R_}, List.length(&2, U32, {A_}))', tr('Nat', f'Nat.sub(List.length(&2, U32, {R_}), List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, J)', cong('Nat', 'Nat', f'z => Nat.sub(z, List.length(&2, U32, {A_}))', f'List.length(&2, U32, {R_})', D2L, 'RP6.SLEN(D2)'), cong('Nat', 'Nat', f'z => Nat.sub({D2L}, z)', f'List.length(&2, U32, {A_})', 'J', f'RL38.LAL(T, J, {TN})'))))}
{I}+hlt2 = {tr('Bool', lt(SL(D2n), D2L), lt(f'Nat.sub({D2L}, J)', D2L), 'True{}', cong('Nat', 'Bool', f'z => Nat.is_lt(z, {D2L})', SL(D2n), f'Nat.sub({D2L}, J)', 'eL2'), f'RP6.SUBLT({D2L}, J, jp, jl)')}
{I}+hdl = {tr('Bool', f'Nat.is_lt(Nat.add(RP6.nb(True{{}}), Nat.double({D2L})), 1n+p)', f'Nat.is_lt(Nat.add(RP6.nb(U32.is_lt(t, n)), Nat.double({D2L})), 1n+p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(RP6.nb(z), Nat.double({D2L})), 1n+p)', 'True{}', 'U32.is_lt(t, n)', sym('Bool', 'U32.is_lt(t, n)', 'True{}', 'hr')), 'hk')}
{I}+hk2 = RP6.MEAS(U32.is_lt(tJ, n), {SL(D2n)}, {D2L}, p, hlt2, hdl)
{I}+b5 = RP6.FUEL5(RL29.lw(f, o), RL29.lw(f1, o1), b)
{I}+hL2 = RP6.FUELH(RP6.k5(p), RL29.lw(f, o), RL29.lw(f1, o1), hL, b5)
{I}H(p, {FA}, {args(VN)}, {args(VN, V3)}, c, ER, b5,
{I}  ih(f1, o1, tJ, T, n, base, {SA('D1', AS)}, {D2n}, XF7.MKWJF(T, tJ, n, base, sz, B, {APP(SB(D2n), 'rest')}, hp, hJ2, htn2, hN, hfw, hlf, hbs), aq, ae, na, hs2, hk2, hL2))
""")

TP = "(t - XF2.ssf(sz, base, t) : U32)"
TTP = "XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t)"
NP = "XF2.kf(Tar.wcap(), sz, base, t)"
BP_ = "XF2.b2f(sz, base, t)"
VE = V0(t=TP, T=TTP, n=NP, base=BP_)
VEf = dict(VE, f="f1", o="o1")
SRCF = "Tar.CFile{n, base, sz, ip}"
REFS = f"Tar.m_turn(Tar.pl_go(f1, o1, Tar.refill(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, Arr.AR.toArr(T), {SRCF}, x, v), x, v), {MW})"
HOB = f"R21.XPRE(h, D1, D2, l, pad, ok, hl, hs)"
HRF = "+hr: {U32.is_lt(t, n) == False{} : Bool}"
EOFF_ = "+he: {XF4.eof(sz, base, n) == False{} : Bool}"
P(f"""# no room, not at the file's end: the refill
def EMP.f({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, {HRF}, {EOFF_}, wj: {WJT(VE)}) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+hp2", "+hJ2", "+htn2", "+hN2", "+hfw2", "+hl2", "+hbs2"], 2, "wj")
L.extend(body)
I = " " * ind
DL_ = f"Nat.double({D2L})"
P(f"""{I}+eL0 = {cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(V, f='1n+f1', o='o1')), f"Tar.pl_go(f1, o1, Tar.refill(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, Arr.AR.toArr(T), {SRCF}, x, v), x, v)", f'RP5F.LKEF({MM(V)}, T, t, n, base, sz, ip, f1, o1, x, v, {D2L}, {HOB}, hz, hr, he)')}
{I}+E1 = {tr('Tar.Mt', f'Tar.m_steps(c, {START(V)})', START(dict(V, f='1n+f1', o='o1')), REFS, 'er', 'eL0')}
{I}+st = XF2.STEP18F(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, T, hp, n, base, sz, ip, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log, B, hI, XF3.FULLR(Tar.wcap(), B, sz, base, t, Arr.C4.Nat.up(32n, 1n), {{==}}, hS, hbs))
{I}+E2 = RL36.COMP(c, 1n, {START(V)}, {REFS}, {START(VEf)}, RL29.MS_ADD(c, 1n, {START(V)}), E1, st)
{I}+hT = XF10.TLTF(t, n, sz, base, hbs, he, hr, htn)
{I}+hU = {tr('Bool', f'U32.is_lt({TP}, {NP})', lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})'), 'True{}', sym('Bool', lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})'), f'U32.is_lt({TP}, {NP})', f'RL38.LTU({TP}, {NP})'), 'hT')}
{I}+hk0 = {tr('Bool', f'Nat.is_lt(Nat.add(RP6.nb(True{{}}), {DL_}), p)', f'Nat.is_lt(Nat.add(RP6.nb(U32.is_lt(t, n)), {DL_}), 1n+p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(RP6.nb(z), {DL_}), 1n+p)', 'False{}', 'U32.is_lt(t, n)', sym('Bool', 'U32.is_lt(t, n)', 'False{}', 'hr')), 'hk')}
{I}+hk2 = {tr('Bool', f'Nat.is_lt(Nat.add(RP6.nb(U32.is_lt({TP}, {NP})), {DL_}), p)', f'Nat.is_lt(Nat.add(RP6.nb(True{{}}), {DL_}), p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(RP6.nb(z), {DL_}), p)', f'U32.is_lt({TP}, {NP})', 'True{}', 'hU'), 'hk0')}
{I}+b5 = RP6.FUEL5(RL29.lw(f, o), RL29.lw(f1, o1), b)
{I}+hL2 = RP6.FUELH(RP6.k5(p), RL29.lw(f, o), RL29.lw(f1, o1), hL, b5)
{I}H(p, {FA}, {args(VN)}, {args(VN, VEf)}, Nat.add(c, 1n), E2, b5,
{I}  ih(f1, o1, {TP}, {TTP}, {NP}, {BP_}, D1, D2, XF7.MKWJF({TTP}, {TP}, {NP}, {BP_}, sz, B, {S(V)}, hp2, hJ2, htn2, hN2, hfw2, hl2, hbs2),
{I}    Nat.add(aq, {WQ}), XF10.FALT(Tar.wcap(), {WQ}, XF10.WAL(), t, n, sz, base, hbs, he, hr, htn, aq, ae, na), XF12.NALK(Tar.wcap(), sz, base, t, hbs), hs, hk2, hL2))
""")
P(f"""def EMP.e({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, {HRF}, e: Bool, +he: {{XF4.eof(sz, base, n) == e : Bool}}) -> {RSTT('1n+p', V)}:
  match e:
    case True{{}}:
      RP6.XE({RSTT('1n+p', V)}, T, t, n, base, B, D2, rest, hJ, XF3.EOF_FILE(sz, base, n, B, hS, hbs, he), hr, hz)
    case False{{}}:
      EMP.f({cargs()}, hz, hr, he,
        XF7.WJF_IN(T, t, n, base, sz, B, {S(V)}, hS, h8, XF7.MKWJF(T, t, n, base, sz, B, {S(V)}, hp, hJ, htn, hN, hfw, hlf, hbs)))

def D.r({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, r: Bool, +hr: {{U32.is_lt(t, n) == r : Bool}}) -> {RSTT('1n+p', V)}:
  match r:
    case True{{}}:
      TAKE({cargs()}, hz, hr, RP5F.LKTF({MM(V)}, T, t, n, base, sz, ip, f1, o1, x, v, {D2L}, {HOB}, R22.XINV(D1, l, pad), hz, hr, hN))
    case False{{}}:
      EMP.e({cargs()}, hz, hr, XF4.eof(sz, base, n), {{==}})

def D.z({csig()}, z: Bool, +hz: {{Nat.is_lt(0n, {D2L}) == z : Bool}}) -> {RSTT('1n+p', V)}:
  match z:
    case False{{}}:
      DONE({cargs()}, hz)
    case True{{}}:
      D.r({cargs()}, hz, U32.is_lt(t, n), {{==}})
""")

HL2 = "Nt.le.lt(2n, 2n+RP6.k5(1n+p), RL29.lw(f, o), Nt.le.addr(2n, RP6.k5(1n+p)), hL)"
WC = f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hfw: {HFW(V)}, +hlf: {HLF(V)}, +hbs: {HBS(V)}"
P(f"""def DLS.a(+p: Nat, {FS}, {var_sig()}, {HS}, {WC},
    +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')},
    r: RL48.RDYq(f, o, Tar.WMeta{{{MM(V)}, t}}, Arr.AR.toArr(T), {SRCF}, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log)) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+c", "+f1", "+o1", "+er", "+b"], 2, "r")
L.extend(body)
I = " " * ind
P(f"""{I}D.z({cargs()}, Nat.is_lt(0n, {D2L}), {{==}})
""")
P(f"""def DLS(+p: Nat, {FS}, {var_sig()}, {HS}, hW: {WJT(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+hp", "+hJ", "+htn", "+hN", "+hfw", "+hlf", "+hbs"], 2, "hW")
L.extend(body)
I = " " * ind
P(f"""{I}DLS.a(p, {FA}, {args(VN)}, {HA}, hp, hJ, htn, hN, hfw, hlf, hbs, aq, ae, na, hs, hk, hL, ih,
{I}  RL48.READYq(f, o, Tar.WMeta{{{MM(V)}, t}}, Arr.AR.toArr(T), {SRCF}, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log, RL29.KZF(f, o, 2n, {HL2})))
""")
lam = " => ".join(["+" + a for a in VN] + ["hW", "+aq", "+ae", "+na", "+hs", "+hk", "+hL"])
P(f"""# The walk
# --------

def RSF(k: Nat, {FS}, {var_sig()}, {HS}, hW: {WJT(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, 'k')}, +hL: {HL(V, 'k')}) -> {RSTT('k', V)}:
  match k:
    case 0n:
      Nt.lt0.no({RSTT('0n', V)}, Nat.add(RP6.nb(U32.is_lt(t, n)), Nat.double({D2L})), hk)
    case 1n+(+p):
      DLS(p, {FA}, {args(VN)}, {HA}, hW, aq, ae, na, hs, hk, hL, {lam} => RSF(p, {FA}, {args(VN)}, {HA}, hW, aq, ae, na, hs, hk, hL))
""")
print("\n".join(L))
