#!/usr/bin/env python3
# python3 proof/gen_pz4.py > proof/pz4.bend
# px 3, layer pz4: RSZ, rp6 RS's twin over the gzip source (ks generic),
# the walk of PZ0B.RSZS(). Reads gen_rp6.py (TAKE's stream algebra) and
# xg27.bend (the refill/potential arithmetic) as text.
import os
import re
HERE = os.path.dirname(os.path.abspath(__file__))

LU = "List<&2, U32>"
def tr(T, a, b, c, e1, e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def cong(A, B, lam, a, b, e): return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def lt(a, b): return f"Nat.is_lt({a}, {b})"
def APP(a, b): return f"List.append(&2, U32, {a}, {b})"
def SA(a, b): return f"String.append({a}, {b})"
def SB(s): return f"BL.str_bytes({s})"
def SL(s): return f"String.length({s})"

FIX = [("h", "Hd.Mh"), ("l", "U64.U64"), ("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"), ("v", "Bool"), ("oc", "RP6.OC"),
       ("ps", "M.Ps"), ("inp", LU), ("z", LU), ("D", LU), ("out", LU), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"),
       ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>"), ("rest", LU), ("ks", "Bool"), ("A", "Nat")]
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
FIXH = [("gzv", "Gz.Gzip<z, D>"), ("hzz", "{Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}"),
        ("hn", '{U32.is_eq(ip, Tar.in_fd()) == Bool.not(ks) : Bool}'),
        ("hF", "{XG6.fsrc(ks, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>}"),
        ("hI", "{Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}"),
        ("eA", f"{{A == Nat.add(Nat.add({BM}, {BM}), 1n+{BM}) : Nat}}"),
        ("U", "Nat"), ("eU", "{Arr.C4.Nat.up(32n, 1n) == U : Nat}"),
        ("ok", "{RX0.mok(h) == True{} : Bool}"), ("hl", "{U64.to_nat(l) == String.length(Hd.recs(h)) : Nat}")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"), ("eof", "Bool"), ("gs", "Rr.Gs"),
       ("b", "U64.U64"), ("c", "Nat"), ("D1", "String"), ("D2", "String")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
HN = [a for a, _ in FIXH]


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
HS_ = sig(FIXH)
HA = args(HN)


def var_sig(drop=(), nonplus=("gs",)):
    return sig([(a, t) for a, t in VAR if a not in drop], nonplus)


MW = "Tar.Mw{RP6.oqc(oc), ps, inp, out, th, tr, ms, log}"
M0 = "RP5.M0(l, pad)"
UP32 = "Arr.C4.Nat.up(32n, 1n)"
def MM(V): return f"R15.mf({M0}, {V['D1']})"
def SRCZ(V): return f"Tar.CGz{{{V['gs']}, {V['n']}, {V['eof']}, ip}}"


def LOOKG(V, m=None):
    m = m or MM(V)
    return f"Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WMeta{{{m}, {V['t']}}}, Arr.AR.toArr({V['T']}), {SRCZ(V)}}}, x, v)"


def START(V, m=None): return f"Tar.m_turn({LOOKG(V, m)}, {MW})"
def FINAL(V): return START(V, "R23.xhead(h, pad)").replace(f"Tar.WMeta{{R23.xhead(h, pad), {V['t']}}}", f"Tar.WMeta{{R23.xhead(h, pad), ({V['t']} + pad : U32)}}")
def GQT(V): return f"XG3.GQ<ks, z, D, Rr.GWin{{Arr.AR.toArr({V['T']}), {V['n']}, {V['eof']}, {V['gs']}}}, {V['b']}, {V['c']}>"
def PT(V): return f"Nat.add(Nat.add({V['c']}, {V['c']}), RL29.lw({V['f']}, {V['o']}))"
def HSD(V, S=None): return f"{{List.drop(&2, U32, D, Nat.add(U64.to_nat({V['b']}), U32.to_nat({V['t']}))) == {S or APP(SB(V['D2']), 'rest')} : {LU}}}"
def HTN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), U32.to_nat({V['t']})) == False{{}} : Bool}}"
def HEB(V, q="qb"): return f"{{U64.to_nat({V['b']}) == RL41.dd({q}) : Nat}}"
def HSS(V): return f"{{Hd.recs(h) == {SA(V['D1'], V['D2'])} : String}}"
def HK(V, k): return f"{{Nat.is_lt(Nat.add(RP6.nb(U32.is_lt({V['t']}, {V['n']})), Nat.double({SL(V['D2'])})), {k}) == True{{}} : Bool}}"
def HLT(V, k): return f"{{Nat.is_lt(Nat.add(2n+RP6.k5({k}), A), {PT(V)}) == True{{}} : Bool}}"
def RSZT(k, V): return f"PZ0B.RSZT({k}, {args([a for a in FN if a != 'A'])}, {args(VN, V)})"
def SE(C, X, Y): return f"XG4.SE({C}, {X}, {Y})"
def BIN(V): return f"RL43.bin(D, {V['b']}, {V['n']})"
def WFW(V): return f"{{List.append(&2, U32, SK1.LA({V['T']}, U32.to_nat({V['n']}), 0n), {BIN(V)}) == List.drop(&2, U32, D, U64.to_nat({V['b']})) : {LU}}}"
def HBB(V): return f"{{Nat.is_lt(Nat.add(U64.to_nat({V['b']}), U32.to_nat({V['n']})), 1n+List.length(&2, U32, D)) == True{{}} : Bool}}"
def HE(V): return f"RL45.eofok({V['eof']}, {BIN(V)})"
def HNF(V): return f"XG1.nfl({V['eof']}, {V['n']})"
def HP(V): return f"{{Arr.AR.perf(18n, {V['T']}) == True{{}} : Bool}}"
def HNN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}"
def HJ(V): return f"{{{APP(f'RL37.rw({V[chr(84)]}, {V[chr(116)]}, {V[chr(110)]})', BIN(V))} == {APP(SB(V['D2']), 'rest')} : {LU}}}"
def HM(V): return f"{{Nat.is_lt({V['c']}, {BM}) == True{{}} : Bool}}"


def MVT(p, V):
    # the next round's state, measure below p, potential down by < 6
    V2 = {a: a + "2" for a in VN}
    return ("Sigma<&1, &1, Nat, C => " + " ".join(f"Sigma<&1, &1, {t}, {a}2 =>" for a, t in VAR) + "\n  "
            + f"Sigma<&1, &1, {SE('C', START(V), START(V2))}, _ =>\n  "
            + f"Sigma<&1, &1, {GQT(V2)}, _ =>\n  "
            + f"Sigma<&1, &1, {HSD(V2)}, _ =>\n  "
            + f"Sigma<&1, &1, {HTN(V2)}, _ =>\n  "
            + f"Sigma<&1, &1, Sigma<&1, &1, Nat, q => {HEB(V2, 'q')}>, _ =>\n  "
            + f"Sigma<&1, &1, {HSS(V2)}, _ =>\n  "
            + f"Sigma<&1, &1, {HK(V2, p)}, _ =>\n  "
            + f"{{Nat.is_lt({PT(V)}, 6n+{PT(V2)}) == True{{}} : Bool}}" + ">" * (len(VAR) + 1 + 7))


def EITH(p, V): return f"Either<&1, &1, {RSZT('1n+' + p, V)}, {MVT(p, V)}>"


def MKT(C, V2, se, g2, hS2, htn2, q, eq, hp):
    vs = [V2[a] for a in ["f", "o", "T", "t", "n", "eof", "gs", "b", "c"]]
    inner = f"({se}, ({g2}, ({hS2}, ({htn2}, (({q}, {eq}), {hp})))))"
    s = inner
    for a in reversed([C] + vs):
        s = f"({a}, {s})"
    return s


def MKM(C, V2, se, g2, hS2, htn2, q, eq, hs2, hk2, hp):
    vs = [C] + [V2[a] for a in VN]
    s = f"({se}, ({g2}, ({hS2}, ({htn2}, (({q}, {eq}), ({hs2}, ({hk2}, {hp})))))))"
    for a in reversed(vs):
        s = f"({a}, {s})"
    return s


def nest(names, indent, scrut):
    out = []
    cur = scrut
    ind = indent
    for k, nm in enumerate(names[:-2]):
        out.append(" " * ind + f"match {cur}:")
        if nm.startswith("@"):
            a, b2 = nm[1:].split(",")
            out.append(" " * (ind + 2) + f"case (hq_{k}, {cur}_{k}):")
            ind += 4
            out.append(" " * ind + f"match hq_{k}:")
            out.append(" " * (ind + 2) + f"case ({a}, {b2}):")
        else:
            out.append(" " * (ind + 2) + f"case ({nm}, {cur}_{k}):")
        cur = f"{cur}_{k}"
        ind += 4
    out.append(" " * ind + f"match {cur}:")
    out.append(" " * (ind + 2) + f"case ({names[-2]}, {names[-1]}):")
    return out, ind + 4


# xg27's helpers, as text
def blocks(path, names):
    lines = open(os.path.join(HERE, path)).read().split("\n")
    out = []
    for nm in names:
        st = [i for i, ln in enumerate(lines) if ln.startswith(f"def {nm}(")]
        assert len(st) == 1, nm
        i = st[0]
        j = i + 1
        while j < len(lines) and not (lines[j].startswith("def ") or lines[j].startswith("#") or lines[j].startswith("type ")):
            j += 1
        while lines[j - 1].strip() == "":
            j -= 1
        out.append("\n".join(lines[i:j]))
    return "\n\n".join(out)


# (xg27's helpers moved to wk7.bend with the generic gzip data loop, bcd6bb0)
XG27 = blocks("wk7.bend", ["Q4U", "SUBK", "HB", "PB", "TB.g", "TB", "K65", "EF", "W5", "PEF", "POTR", "LWB2", "LWK", "LW3", "FUELZ", "POTC",
                            "HJZ", "DROPZ", "NEWW.f", "NEWW"])
assert "L8." not in XG27 and "XW." not in XG27 and "L6." not in XG27

L = []
P = L.append
P(f"""# GENERATED by proof/gen_pz4.py (python3 proof/gen_pz4.py > proof/pz4.bend)
# px 3, layer pz4: RSZ : PZ0B.RSZS(), rp6 RS's twin over the gzip source
# CGz{{gs, n, eof, ip}} (ks generic: gzip'd standard input or archive file).
#   One round (RND): xg3 GQS (the window's facts wf, the moves bound) and
#   xg7 GQZ (perf, n <= wcap) at the look, xg27 HJZ (the window from t on is
#   str_bytes(D2) ++ rest), xg10 RDYW (ready at inner fuel 1 + f1). Then
#   D2 empty: pz3 DNZ, the records end (Inl, the result); room: pz3 LKTZ
#   (J >= 1 record bytes, rp6 TAKE's stream algebra, xg27 DROPZ back to D);
#   no room, eof: D2 would be empty (rp6 XE); no room, no eof: pz3 LKEZ, xg6
#   REFG + REF to the next window (xg9 BASE, xg11 POS, xg27 NEWW/TB: the
#   records' start inside it) (Inr, the next state).
#   The measure nb(t < n) + 2 |D2| < k goes down each round; the potential
#   (c + c) + lw(f, o) by less than 6 (a ready look < 2, xg27 POTR for the
#   refill), above (2 + k5(k)) + A (xg27 LWB2/LW3 give the refill's fuel).
#   xg27's arithmetic and list helpers are copied from xg27.bend's text.
import Base
import ../core.bend as Tar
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
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl50.bend as RL50
import ./rp5.bend as RP5
import ./rp6.bend as RP6
import ./pz0b.bend as PZ0B
import ./pz3.bend as PZ3
import ./xg1.bend as XG1
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ./xg7.bend as XG7
import ./xg9.bend as XG9
import ./xg10.bend as XG10
import ./xg11.bend as XG11
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# xg27's helpers (text of xg27.bend)
# ----------------------------------

{XG27}

# The round's arithmetic
# ----------------------

# a ready look: l < 2 + l1 gives l < 5 + l1
def B5(+l: Nat, +l1: Nat, +h: {{Nat.is_lt(l, 2n+l1) == True{{}} : Bool}}) -> {{Nat.is_lt(l, 5n+l1) == True{{}} : Bool}}:
  Nt.lt.le(2n+l1, l, 5n+l1, h, Nt.le.addl(3n, l1))

# a ready look, the moves kept: P < 6 + P1
def LW2(+c: Nat, +l: Nat, +l1: Nat, +h: {{Nat.is_lt(l, 2n+l1) == True{{}} : Bool}})
    -> {{Nat.is_lt(Nat.add(Nat.add(c, c), l), 6n+Nat.add(Nat.add(c, c), l1)) == True{{}} : Bool}}:
  +s = PEF(c, l, 5n+Nat.add(Nat.add(l1, c), c), 5n+Nat.add(Nat.add(c, c), l1), W5(c, l, l1, B5(l, l1, h)),
    {cong('Nat', 'Nat', 'y => 5n+y', 'Nat.add(Nat.add(l1, c), c)', 'Nat.add(Nat.add(c, c), l1)', sym('Nat', 'Nat.add(Nat.add(c, c), l1)', 'Nat.add(Nat.add(l1, c), c)', 'EF(c, l1)'))})
  Nt.lt.le1(Nat.add(Nat.add(c, c), l), 5n+Nat.add(Nat.add(c, c), l1), s)

# the last round: P < 1 + ((5 + K) + P1)
def FIN(+c: Nat, +l: Nat, +l1: Nat, +K: Nat, +h: {{Nat.is_lt(l, 2n+l1) == True{{}} : Bool}})
    -> {{Nat.is_lt(Nat.add(Nat.add(c, c), l), 1n+Nat.add(5n+K, Nat.add(Nat.add(c, c), l1))) == True{{}} : Bool}}:
  POTC(Nat.add(Nat.add(c, c), l), Nat.add(Nat.add(c, c), l1), Nat.add(Nat.add(c, c), l1), K, LW2(c, l, l1, h), Nt.le.addl(K, Nat.add(Nat.add(c, c), l1)))
""")

V = V0()
V1f = dict(V, f="1n+f1", o="o1")
VF = V0(eof="False{}")
D2L = SL("D2")
# the context after the ready look
def CTX(V, drop=(), nonplus=("gs",)):
    return (f"+p: Nat, {FS}, {HS_}, {var_sig(drop=drop, nonplus=nonplus)}, g3: {GQT(V)}, +hW: {WFW(V)}, +hB: {HBB(V)}, he: {HE(V)}, hnf: {HNF(V)}, "
            f"+hm: {HM(V)}, +hp: {HP(V)}, +hN: {HNN(V)}, +hJ: {HJ(V)}, +hlb: {{Nat.is_lt(1n+Nat.add({BM}, 2n+RP6.k5(1n+p)), RL29.lw(f, o)) == True{{}} : Bool}}, "
            f"+hS: {HSD(V)}, +htn: {HTN(V)}, +qb: Nat, +eb: {HEB(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HLT(V, '1n+p')}, "
            f"+cr: Nat, +f1: Nat, +o1: U64.U64, se1: {SE('cr', START(V), START(dict(V, f='1n+f1', o='o1')))}, +b1: {{Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(f1, o1)) == True{{}} : Bool}}")


def CARGS(V=None, drop=()):
    names = [a for a in VN if a not in drop]
    return f"p, {FA}, {HA}, {args(names)}, g3, hW, hB, he, hnf, hm, hp, hN, hJ, hlb, hS, htn, qb, eb, hs, hk, hL, cr, f1, o1, se1, b1"


# DONE
P(f"""# The round
# ---------

# D2 empty: the records' end (pz3 DNZ)
def DONE({CTX(V)}, +hz: {{Nat.is_lt(0n, {D2L}) == False{{}} : Bool}}) -> {EITH('p', V)}:
  +eD = RP6.SL0(D2, hz)
  +hs0 = {tr('String', 'Hd.recs(h)', SA('D1', 'D2'), SA('D1', '""'), 'hs', cong('String', 'String', 'y => ' + SA('D1', 'y'), 'D2', '""', 'eD'))}
  +eL = {cong('Tar.Go', 'Tar.Mt', f'y => Tar.m_turn(y, {MW})', LOOKG(V1f), LOOKG(dict(V, f='f1', o='o1'), 'R23.xhead(h, pad)').replace('Tar.WMeta{R23.xhead(h, pad), t}', 'Tar.WMeta{R23.xhead(h, pad), (t + pad : U32)}'), 'PZ3.DNZ(h, D1, l, pad, ok, hl, hs0, T, t, n, gs, eof, ip, f1, o1, x, v)')}
  +hS0 = {tr(LU, 'List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t)))', APP(SB('D2'), 'rest'), 'rest', 'hS', cong('String', LU, 'y => ' + APP(SB('y'), 'rest'), 'D2', '""', 'eD'))}
  Inl{{{MKT('cr', dict(V, f='f1', o='o1'), f"XG4.SEY(cr, {START(V)}, {START(V1f)}, {FINAL(dict(V, f='f1', o='o1'))}, eL, se1)", 'g3', 'hS0', 'htn', 'qb', 'eb', 'FIN(c, RL29.lw(f, o), RL29.lw(f1, o1), RP6.k5(p), b1)')}}}
""")

# TAKE: rp6's stream algebra, text of gen_rp6.py
TN = "U32.to_nat(t)"
NN = "U32.to_nat(n)"
NT = f"Nat.sub({NN}, {TN})"
A_ = f"SK1.LA(T, J, {TN})"
R_ = SB("D2")
B_ = BIN(V)
AS = "R15.bstr(T, J, t)"
DR = f"List.drop(&2, U32, {R_}, List.length(&2, U32, {A_}))"
D2n = f"RL50.bs2s({DR})"
V3 = dict(V, f="f1", o="o1", t="tJ", D1=SA("D1", AS), D2=D2n)
RM = "U32.to_nat(Tar.room_at(t, n))"
X_ = APP("RL37.rw(T, tJ, n)", B_)
I = " " * 0
src6 = open(os.path.join(HERE, "gen_rp6.py")).read()
a = src6.index('P(f"""{I}+hlt =') + len('P(f"""')
b = src6.index('{I}+b5 = FUEL5', a)
chunk = src6[a:b]
chunk = "\n".join(ln for ln in chunk.split("\n") if not ln.startswith("{I}+ER = "))
chunk = re.sub(r"\beA\b", "eAB", chunk)
chunk = re.sub(r"\bhl\b", "hlJ", chunk)
take = eval('f"""' + chunk + '"""', dict(globals(), I="", V=V))
take = re.sub(r"(?<![\w.])(SB2|SLEN|BSLEN|SASSOC|BSAPP|RWS|SUBLT|MEAS|SL0|nb|k5)\(", r"RP6.\1(", take)
assert "RL43.bin(inp" not in take and "base" not in take
take = "\n".join("                          " + ln for ln in take.strip("\n").split("\n"))
P(f"""# room: J >= 1 record bytes taken (pz3 LKTZ; rp6 TAKE's stream algebra)
def TAKE({CTX(V)}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, +hr: {{U32.is_lt(t, n) == True{{}} : Bool}},
    r: PZ3.LKTTZ({MM(V)}, T, t, n, gs, eof, ip, f1, o1, x, v, {D2L})) -> {EITH('p', V)}:""")
body, ind = nest(["+J", "+tJ", "+e", "+et", "+jp", "+jl", "+jn"], 2, "r")
L.extend(body)
assert ind == 26
Ii = " " * ind
P(take)
P(f"""{Ii}+hS2 = DROPZ(D, T, tJ, n, b, {APP(SB(D2n), 'rest')}, hW, htn2, hJ2)
{Ii}+eG2 = {cong('Tar.Go', 'Tar.Mt', f'y => Tar.m_turn(y, {MW})', LOOKG(V1f), LOOKG(V3), 'eG')}
{Ii}Inr{{{MKM('cr', V3, f"XG4.SEY(cr, {START(V)}, {START(V1f)}, {START(V3)}, eG2, se1)", 'g3', 'hS2', 'htn2', 'qb', 'eb', 'hs2', 'hk2', 'LW2(c, RL29.lw(f, o), RL29.lw(f1, o1), b1)')}}}
""")

# EMP: the refill
DD = "Rr.drop_for(n, t)"
TP = f"(t - {DD} : U32)"
BP_ = f"U64.add_u32(b, {DD})"
CP = f"Nat.add(c, Sc.moved(U32.is_eq({DD}, 0)))"
WM = f"Tar.WMeta{{{MM(V)}, t}}"
V4 = dict(V, f="f4", o="o4", t=TP, T="T4", n="n4", eof="e4", gs="gs4", b=BP_, c="c4")
RDQ = f"Tar.AcRd{{Tar.w_shift({WM}, {DD}), Tar.gz_next(Arr.AR.toArr(T), gs, {DD}), ip}}"
RDM = f"Tar.m_turn(Tar.pl_go(f1, o1, {RDQ}, x, v), {MW})"
REFM = f"Tar.m_turn(Tar.pl_go(f1, o1, Tar.refill(f1, o1, {WM}, t, Arr.AR.toArr(T), {SRCZ(VF)}, x, v), x, v), {MW})"
GRFT = f"XG6.GRF(f1, o1, Tar.w_shift({WM}, {DD}), Tar.gz_next(Arr.AR.toArr(T), gs, {DD}), {BP_}, {CP}, ks, ip, x, v, RP6.oqc(oc), ps, inp, z, D, out, th, tr, ms, log)"
V4W = dict(V4, t=TP)
SE4 = SE("C2", RDM, START(V4).replace(f"Tar.WMeta{{{MM(V)}, {TP}}}", f"Tar.w_shift({WM}, {DD})"))
CTXF = CTX(VF, drop=("eof",))
CAF = CARGS(drop=("eof",))
CTXG = CTXF.replace(f"g3: {GQT(VF)}, ", "")
CAG = CAF.replace(" g3,", "")
assert CTXG != CTXF and CAG != CAF
EXH = f"+hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, +hr: {{U32.is_lt(t, n) == False{{}} : Bool}}"
P(f"""# no room, eof False: the refill (pz3 LKEZ, xg6 REFG + REF), the next window
def EMP.w({CTXG}, {EXH},
    +C2: Nat, +f4: Nat, +o4: U64.U64, +T4: Arr.D.BT, +n4: U32, +e4: Bool, gs4: Rr.Gs, +c4: Nat, eS: {SE4},
    +bd: {{Nat.is_lt(Nat.add(RL29.lw(f1, o1), {CP}), 2n+Nat.add(RL29.lw(f4, o4), c4)) == True{{}} : Bool}}, +hc: {{Nat.is_lt({CP}, 1n+c4) == True{{}} : Bool}},
    pr: Pair(XG1.wf(D, T4, n4, e4, {BP_}), Pair({HM(V4)}, {GQT(V4)}))) -> {EITH('p', VF)}:
  match pr:
    case (w, pr2):
      match w:
        case (+hW4, w1):
          match w1:
            case (+hB4, w2):
              match w2:
                case (he4, hnf4):
                  match pr2:
                    case (+hm4, g5):
                      +eb2 = XG9.BASE(D, b, n, t, qb, eb, hB, hI)
                      +ePOS = XG11.POS(D, b, n, t, hB, hI)
                      +hS3 = {tr(LU, f'List.drop(&2, U32, D, Nat.add(U64.to_nat({BP_}), U32.to_nat({TP})))', 'List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t)))', APP(R_, 'rest'), cong('Nat', LU, 'y => List.drop(&2, U32, D, y)', f'Nat.add(U64.to_nat({BP_}), U32.to_nat({TP}))', 'Nat.add(U64.to_nat(b), U32.to_nat(t))', 'ePOS'), 'hS')}
                      +hpos = {tr('Bool', lt('0n', f'List.length(&2, U32, {R_})'), lt('0n', D2L), 'True{}', cong('Nat', 'Bool', 'y => Nat.is_lt(0n, y)', f'List.length(&2, U32, {R_})', D2L, 'RP6.SLEN(D2)'), 'hz')}
                      +hlt = NEWW(e4, D, T4, n4, {BP_}, {TP}, {R_}, rest, hW4, he4, hnf4, hS3, hpos, TB(n, t, htn))
                      +htn2 = Arr.V.Lt.asym(U32.to_nat({TP}), U32.to_nat(n4), hlt)
                      +eUt = {tr('Bool', f'U32.is_lt({TP}, n4)', lt(f'U32.to_nat({TP})', 'U32.to_nat(n4)'), 'True{}', sym('Bool', lt(f'U32.to_nat({TP})', 'U32.to_nat(n4)'), f'U32.is_lt({TP}, n4)', f'RL38.LTU({TP}, n4)'), 'hlt')}
                      +hk0 = {tr('Bool', f'Nat.is_lt(Nat.add(RP6.nb(True{{}}), Nat.double({D2L})), p)', f'Nat.is_lt(Nat.add(RP6.nb(U32.is_lt(t, n)), Nat.double({D2L})), 1n+p)', 'True{}', cong('Bool', 'Bool', f'y => Nat.is_lt(Nat.add(RP6.nb(y), Nat.double({D2L})), 1n+p)', 'False{}', 'U32.is_lt(t, n)', sym('Bool', 'U32.is_lt(t, n)', 'False{}', 'hr')), 'hk')}
                      +hk3 = {tr('Bool', f'Nat.is_lt(Nat.add(RP6.nb(U32.is_lt({TP}, n4)), Nat.double({D2L})), p)', f'Nat.is_lt(Nat.add(RP6.nb(True{{}}), Nat.double({D2L})), p)', 'True{}', cong('Bool', 'Bool', f'y => Nat.is_lt(Nat.add(RP6.nb(y), Nat.double({D2L})), p)', f'U32.is_lt({TP}, n4)', 'True{}', 'eUt'), 'hk0')}
                      +hP = POTR(c, RL29.lw(f, o), RL29.lw(f1, o1), {CP}, RL29.lw(f4, o4), c4, B5(RL29.lw(f, o), RL29.lw(f1, o1), b1), Nt.le.addr(c, Sc.moved(U32.is_eq({DD}, 0))), bd, hc)
                      +eL0 = {cong('Tar.Go', 'Tar.Mt', f'y => Tar.m_turn(y, {MW})', LOOKG(dict(VF, f='1n+f1', o='o1')), f"Tar.pl_go(f1, o1, Tar.refill(f1, o1, {WM}, t, Arr.AR.toArr(T), {SRCZ(VF)}, x, v), x, v)", f'PZ3.LKEZ({MM(V)}, T, t, n, gs, False{{}}, ip, f1, o1, x, v, {D2L}, R21.XPRE(h, D1, D2, l, pad, ok, hl, hs), hz, hr, {{==}})')}
                      +eR = XG6.REFG(f1, o1, {WM}, t, Arr.AR.toArr(T), gs, n, False{{}}, ks, ip, x, v, RP6.oqc(oc), ps, inp, z, D, out, th, tr, ms, log)
                      +eRD = {tr('Tar.Mt', START(dict(VF, f='1n+f1', o='o1')), REFM, RDM, 'eL0', 'eR')}
                      Inr{{{MKM(f'Nat.add(cr, C2)', V4, f"XG4.SEC(cr, C2, {START(VF)}, {RDM}, {START(V4)}, XG4.SEY(cr, {START(VF)}, {START(dict(VF, f='1n+f1', o='o1'))}, {RDM}, eRD, se1), eS)", 'g5', 'hS3', 'htn2', f'Nat.add(qb, XG9.dq(n, t))', 'eb2', 'hs', 'hk3', 'hP')}}}

def EMP.r({CTXG}, {EXH}, r: {GRFT}) -> {EITH('p', VF)}:""")
body, ind = nest(["+C2", "+f4", "+o4", "+T4", "+n4", "+e4", "gs4", "+c4", "eS", "g4", "+bd", "+hc"], 2, "r")
L.extend(body)
Ii = " " * ind
P(f"""{Ii}EMP.w({CAG}, hz, hr, C2, f4, o4, T4, n4, e4, gs4, c4, eS, bd, hc,
{Ii}  XG3.GQS(ks, z, D, gzv, Rr.GWin{{Arr.AR.toArr(T4), n4, e4, gs4}}, {BP_}, c4, g4, T4, n4, e4, gs4, {{==}}))

def EMP({CTXF}, {EXH}) -> {EITH('p', VF)}:
  +hL3 = LW3({BM}, RP6.k5(p), RL29.lw(f, o), RL29.lw(f1, o1), hlb, B5(RL29.lw(f, o), RL29.lw(f1, o1), b1))
  EMP.r({CAG}, hz, hr, XG6.REF({BM}, f1, o1, {WM}, t, T, n, gs, b, c, ks, ip, x, v, RP6.oqc(oc), ps, inp, z, D, out, th, tr, ms, log, gzv, hzz, hn, hF, g3, Nt.le.addr({BM}, c), hL3))

# no room: at the end D2 would be empty (rp6 XE), else the refill
def EMP.e({CTX(V, nonplus=('gs', 'eof'))}, {EXH}) -> {EITH('p', V)}:
  match eof:
    case True{{}}:
      RP6.XE({EITH('p', V0(eof='True{}'))}, T, t, n, b, D, D2, rest, hJ, he, hr, hz)
    case False{{}}:
      EMP({CAF}, hz, hr)

def D.r({CTX(V)}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, r: Bool, +hr: {{U32.is_lt(t, n) == r : Bool}}) -> {EITH('p', V)}:
  match r:
    case True{{}}:
      TAKE({CARGS()}, hz, hr, PZ3.LKTZ({MM(V)}, T, t, n, gs, eof, ip, f1, o1, x, v, {D2L}, R21.XPRE(h, D1, D2, l, pad, ok, hl, hs), R22.XINV(D1, l, pad), hz, hr, hN))
    case False{{}}:
      EMP.e({CARGS()}, hz, hr)

def D.z({CTX(V)}, zz: Bool, +hz: {{Nat.is_lt(0n, {D2L}) == zz : Bool}}) -> {EITH('p', V)}:
  match zz:
    case False{{}}:
      DONE({CARGS()}, hz)
    case True{{}}:
      D.r({CARGS()}, hz, U32.is_lt(t, n), {{==}})
""")

# RND: the look's facts, ready
PRE = f"+p: Nat, {FS}, {HS_}, {var_sig()}"
HYP0 = f"+hS: {HSD(V)}, +htn: {HTN(V)}, +qb: Nat, +eb: {HEB(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HLT(V, '1n+p')}"
HYA = "hS, htn, qb, eb, hs, hk, hL"
RDT = f"XG10.RDYW.t(f, o, {WM}, Arr.AR.toArr(T), {SRCZ(V)}, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log)"
P(f"""def RND.c({PRE}, g3: {GQT(V)}, +hW: {WFW(V)}, +hB: {HBB(V)}, he: {HE(V)}, hnf: {HNF(V)}, +hm: {HM(V)}, +hp: {HP(V)}, +hN: {HNN(V)}, +hJ: {HJ(V)},
    +hlb: {{Nat.is_lt(1n+Nat.add({BM}, 2n+RP6.k5(1n+p)), RL29.lw(f, o)) == True{{}} : Bool}}, {HYP0}, r: {RDT}) -> {EITH('p', V)}:""")
body, ind = nest(["+cr", "+f1", "+o1", "se1", "+b1"], 2, "r")
L.extend(body)
Ii = " " * ind
P(f"""{Ii}D.z({CARGS()}, Nat.is_lt(0n, {D2L}), {{==}})

def RND.d({PRE}, +hW: {WFW(V)}, +hB: {HBB(V)}, he: {HE(V)}, hnf: {HNF(V)}, +hm: {HM(V)}, {HYP0},
    wz: XG1.wsz(T, n), g3: {GQT(V)}) -> {EITH('p', V)}:
  match wz:
        case (+hp, +hN):
          +hJ = HJZ(D, T, t, n, b, {R_}, rest, hW, hS, htn)
          +hlb = LWB2(A, {BM}, c, RL29.lw(f, o), 2n+RP6.k5(1n+p), eA, hL, hm)
          +hl2 = Nt.le.lt(2n, 2n+RP6.k5(1n+p), RL29.lw(f, o), Nt.le.addr(2n, RP6.k5(1n+p)), LWK({BM}, 2n+RP6.k5(1n+p), RL29.lw(f, o), hlb))
          RND.c(p, {FA}, {HA}, {args(VN)}, g3, hW, hB, he, hnf, hm, hp, hN, hJ, hlb, {HYA},
            XG10.RDYW(f, o, {WM}, Arr.AR.toArr(T), {SRCZ(V)}, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log, RL29.KZF(f, o, 2n, hl2)))

def RND.b({PRE}, +hW: {WFW(V)}, +hB: {HBB(V)}, he: {HE(V)}, hnf: {HNF(V)}, +hm: {HM(V)}, {HYP0},
    pz: Pair(XG1.wsz(T, n), {GQT(V)})) -> {EITH('p', V)}:
  match pz:
    case (wz, g3):
      RND.d(p, {FA}, {HA}, {args(VN)}, hW, hB, he, hnf, hm, {HYA}, wz, g3)

def RND.a({PRE}, {HYP0}, pr: Pair(XG1.wf(D, T, n, eof, b), Pair({HM(V)}, {GQT(V)}))) -> {EITH('p', V)}:
  match pr:
    case (w, pr2):
      match w:
        case (+hW, w1):
          match w1:
            case (+hB, w2):
              match w2:
                case (he, hnf):
                  match pr2:
                    case (+hm, g2):
                      RND.b(p, {FA}, {HA}, {args(VN)}, hW, hB, he, hnf, hm, {HYA},
                        XG7.GQZ(ks, z, D, Rr.GWin{{Arr.AR.toArr(T), n, eof, gs}}, b, c, g2, T, n, eof, gs, {{==}}))

# Exported: one round: the records' end (Inl) or the next state (Inr, measure below p)
def RND({PRE}, g: {GQT(V)}, {HYP0}) -> {EITH('p', V)}:
  RND.a(p, {FA}, {HA}, {args(VN)}, {HYA}, XG3.GQS(ks, z, D, gzv, Rr.GWin{{Arr.AR.toArr(T), n, eof, gs}}, b, c, g, T, n, eof, gs, {{==}}))
""")

# The walk
PREE = PRE.replace(", gs: Rr.Gs", ", -gs: Rr.Gs")
assert PREE != PRE
V2 = {a: a + "2" for a in VN}
V3n = {a: a + "3" for a in VN}
P(f"""# The walk
# --------

def RSZ.c({PREE}, +C: Nat, {sig([(a + '2', t) for a, t in VAR], ('gs2',)).replace('gs2: Rr.Gs', '-gs2: Rr.Gs')}, se: {SE('C', START(V), START(V2))},
    +hp: {{Nat.is_lt({PT(V)}, 6n+{PT(V2)}) == True{{}} : Bool}}, d: {RSZT('p', V2)}) -> {RSZT('1n+p', V)}:""")
body, ind = nest(["+C3", "+f3", "+o3", "+T3", "+t3", "+n3", "+eof3", "gs3", "+b3", "+c3", "se3", "g3", "+hS3", "+htn3", "hq3", "+hp3"], 2, "d")
L.extend(body)
Ii = " " * ind
P(f"""{Ii}match hq3:
{Ii}  case (+q3, +eq3):
{Ii}    {MKT('Nat.add(C, C3)', V3n, f"XG4.SEC(C, C3, {START(V)}, {START(V2)}, {FINAL(V3n)}, se, se3)", 'g3', 'hS3', 'htn3', 'q3', 'eq3', f"POTC({PT(V)}, {PT(V2)}, {PT(V3n)}, RP6.k5(p), hp, hp3)")}
""")
IHT = (" -> ".join(f"@{'' if a == 'gs' else '+'}{a}: {t}" for a, t in VAR)
       + f" -> @g: {GQT(V)} -> @+hS: {HSD(V)} -> @+htn: {HTN(V)} -> @+qb: Nat -> @+eb: {HEB(V)} -> @+hs: {HSS(V)} -> @+hk: {HK(V, 'p')} -> @+hL: {HLT(V, 'p')} -> {RSZT('p', V)}")
P(f"""def RSZ.s({PREE}, +hL: {HLT(V, '1n+p')}, ih: {IHT}, r: {EITH('p', V)}) -> {RSZT('1n+p', V)}:
  match r:
    case Inl{{d}}:
      d
    case Inr{{m}}:""")
body, ind = nest(["+C"] + [("" if a == "gs" else "+") + a + "2" for a in VN] + ["se", "g2", "+hS2", "+htn2", "@+q2,+eq2", "+hs2", "+hk2", "+hp"], 6, "m")
L.extend(body)
Ii = " " * (ind - 4)
P(f"""{Ii}    +hL2 = FUELZ(Nat.add(RP6.k5(p), A), {PT(V)}, {PT(V2)}, hL, hp)
{Ii}    RSZ.c(p, {FA}, {HA}, {args(VN)}, C, {args([a + '2' for a in VN])}, se, hp,
{Ii}      ih({args([a + '2' for a in VN])}, g2, hS2, htn2, q2, eq2, hs2, hk2, hL2))
""")
# RSZ in RSZS's argument order
RS_ORDER = ["k", "h", "l", "pad", "ip", "x", "v", "oc", "ps", "inp", "z", "D", "out", "th", "tr", "ms", "log", "rest", "ks", "A",
            "gzv", "hzz", "hn", "hF", "hI", "eA", "U", "eU", "f", "o", "t", "T", "n", "eof", "gs", "b", "c", "D1", "D2", "ok", "hl",
            "g", "hS", "htn", "qb", "eb", "hs", "hk", "hL"]
TY = dict(FIX + FIXH + VAR)
TY.update({"k": "Nat", "g": GQT(V), "hS": HSD(V), "htn": HTN(V), "qb": "Nat", "eb": HEB(V), "hs": HSS(V), "hk": HK(V, "k"), "hL": HLT(V, "k")})
NONPLUS = ("k", "gs", "g")
RSIG = ", ".join(("" if a in NONPLUS else "+") + a + ": " + TY[a] for a in RS_ORDER)
lam = " => ".join([("" if a == "gs" else "+") + a for a in VN] + ["g", "+hS", "+htn", "+qb", "+eb", "+hs", "+hk", "+hL"])
P(f"""# Exported: the walk, RSZS()'s statement
def RSZ({RSIG}) -> {RSZT('k', V)}:
  match k:
    case 0n:
      Nt.lt0.no({RSZT('0n', V)}, Nat.add(RP6.nb(U32.is_lt(t, n)), Nat.double({D2L})), hk)
    case 1n+(+p):
      RSZ.s(p, {FA}, {HA}, {args(VN)}, hL,
        {lam} =>
          RSZ({args(RS_ORDER, {'k': 'p'})}),
        RND(p, {FA}, {HA}, {args(VN)}, g, {HYA}))

# Exported: RSZS() closed
def RSZ_MK() -> PZ0B.RSZS():
  {' => '.join(('' if a in NONPLUS else '+') + a for a in RS_ORDER)} => RSZ({args(RS_ORDER)})
""")
print("\n".join(L))
