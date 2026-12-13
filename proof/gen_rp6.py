#!/usr/bin/env python3
# python3 proof/gen_rp6.py > proof/rp6.bend
# bridge-paxrs, layer 6: the record stream walk RS (rl46 DL's shape) over
# the standard input, oracle-generic.
LU = "List<&2, U32>"
FIX = [("h", "Hd.Mh"), ("l", "U64.U64"), ("pad", "U32"), ("ip", "String"), ("x", "Tar.Xs"), ("v", "Bool"), ("oc", "OC"),
       ("ps", "M.Ps"), ("inp", LU), ("out", LU), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"),
       ("log", "List<&2, Fs.Xe>"), ("rest", LU), ("U", "Nat")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"), ("base", "U64.U64"), ("eof", "Bool"),
       ("D1", "String"), ("D2", "String")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
FIXH = [("ok", "{RX0.mok(h) == True{} : Bool}"), ("hl", "{U64.to_nat(l) == String.length(Hd.recs(h)) : Nat}"),
        ("hI", "{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}"), ("h8", "{RL40.m8(inp) == inp : List<&2, U32>}"),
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
MW = "Tar.Mw{oqc(oc), ps, inp, out, th, tr, ms, log}"
M0 = "RP5.M0(l, pad)"
UP32 = "Arr.C4.Nat.up(32n, 1n)"


def MM(V): return f"R15.mf({M0}, {V['D1']})"


def LOOKG(V, m=None):
    m = m or MM(V)
    return f"Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WMeta{{{m}, {V['t']}}}, Arr.AR.toArr({V['T']}), Tar.CIn{{{V['n']}, {V['base']}, {V['eof']}, ip}}}}, x, v)"


def START(V): return f"Tar.m_turn({LOOKG(V)}, {MW})"


def FINAL(f2, o2, t2, T2, n2, b2, e2):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WMeta{{R23.xhead(h, pad), ({t2} + pad : U32)}}, Arr.AR.toArr({T2}), "
            f"Tar.CIn{{{n2}, {b2}, {e2}, ip}}}}, x, v), {MW})")


def APP(a, b): return f"List.append(&2, U32, {a}, {b})"
def SA(a, b): return f"String.append({a}, {b})"
def SB(s): return f"BL.str_bytes({s})"
def SL(s): return f"String.length({s})"
def S(V): return APP(SB(V['D2']), "rest")
def BIN(V): return f"RL43.bin(inp, {V['base']}, {V['n']})"
def RW(V, t=None): return f"RL37.rw({V['T']}, {t or V['t']}, {V['n']})"
def WJT(V, Sx=None): return f"RL45.WJ({V['T']}, {V['t']}, {V['n']}, {V['base']}, {V['eof']}, inp, {Sx or S(V)})"
def HAE(V, q="aq"): return f"{{U64.to_nat({V['base']}) == RL41.dd({q}) : Nat}}"
def HNA(V): return f"{{Bool.or({V['eof']}, U32.is_eq({V['n']}, Tar.wcap())) == True{{}} : Bool}}"
def HSS(V): return f"{{Hd.recs(h) == {SA(V['D1'], V['D2'])} : String}}"
def HK(V, k): return f"{{Nat.is_lt(Nat.add(nb(U32.is_lt({V['t']}, {V['n']})), Nat.double({SL(V['D2'])})), {k}) == True{{}} : Bool}}"
def HL(V, k): return f"{{Nat.is_lt(2n+k5({k}), RL29.lw({V['f']}, {V['o']})) == True{{}} : Bool}}"
def HP(V): return f"{{Arr.AR.perf(18n, {V['T']}) == True{{}} : Bool}}"
def HJ(V): return f"{{{APP(RW(V), BIN(V))} == {S(V)} : {LU}}}"
def HTN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), U32.to_nat({V['t']})) == False{{}} : Bool}}"
def HNN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}"
def HB(V): return f"{{Nat.is_lt(Nat.add(U64.to_nat({V['base']}), U32.to_nat({V['n']})), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}}"
def HE(V): return f"RL45.eofok({V['eof']}, {BIN(V)})"
def RSTT(k, V): return f"RST({k}, {FA}, {args(VN, V)})"


def tr(T, a, b, c, e1, e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def cong(A, B, lam, a, b, e): return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def lt(a, b): return f"Nat.is_lt({a}, {b})"


def var_sig(drop=(), nonplus=()):
    return sig([(a, t) for a, t in VAR if a not in drop], nonplus)


def IHT(p):
    bs = " -> ".join(f"@+{a}: {t}" for a, t in VAR)
    V = V0()
    return (f"{bs} -> @hW: {WJT(V)} -> @+aq: Nat -> @+ae: {HAE(V)} -> @+na: {HNA(V)} -> @+hs: {HSS(V)} -> "
            f"@+hk: {HK(V, p)} -> @+hL: {HL(V, p)} -> {RSTT(p, V)}")


V = V0()
LK1V = V0(f="1n+f1", o="o1")


def csig(V=V, eof_nonplus=False, drop_eof=False):
    drop = ("eof",) if drop_eof else ()
    return (f"+p: Nat, {FS}, {var_sig(drop=drop, nonplus=('eof',) if eof_nonplus else ())}, {HS}, "
            f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hB: {HB(V)}, he: {HE(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, "
            f"+hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}, "
            f"+c: Nat, +f1: Nat, +o1: U64.U64, +er: {{Tar.m_steps(c, {START(V)}) == {START(dict(V, f='1n+f1', o='o1'))} : Tar.Mt}}, "
            f"+b: {{Nat.is_lt(RL29.lw(f, o), 3n+RL29.lw(f1, o1)) == True{{}} : Bool}}")


def cargs(drop_eof=False):
    names = [a for a in VN if not (drop_eof and a == "eof")]
    return f"p, {FA}, {args(names)}, {HA}, hp, hJ, htn, hN, hB, he, aq, ae, na, hs, hk, hL, ih, c, f1, o1, er, b"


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
P("""# GENERATED by proof/gen_rp6.py (python3 proof/gen_rp6.py > proof/rp6.bend)
# bridge-paxrs, layer 6: the record stream walk RS of tar x's streamed pax
# read on the standard input (rl46 DL's shape; oracle-generic: os a
# parameter). From a look at WMeta{mf(m0(l, pad), D1), t} with
# recs h == D1 ++ D2 and rl45's WJ over str_bytes(D2) ++ rest, the walk
# reaches the look at WMeta{xhead(h, pad), t2 + pad} with WJ(.., rest) at
# t2 (rx23's MHead state, the m_block next after the pad).
#   RS(k, ..): measure nb(t < n) + 2 |D2| < k, fuel 2 + 5k < lw(f, o); it
#     spends < 5k of lw; base alignment (aq/ae) and na = or(eof, n ==
#     wcap) kept (rl48 SJ_AL, rl54 NAB at each refill).
#   Each look is made ready with rl48 READYq; then D2 empty: rp5 DN;
#   room: rp5 LKT (J >= 1 bytes, rl38 CUT1/CUT2 split the stream); no room,
#   not at the end: rp5 LKE + rl47 STEP18q + rl45 WJ_IN; at the end with no
#   room D2 would be empty (XE).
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
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl47.bend as RL47
import ./rl48.bend as RL48
import ./rl50.bend as RL50
import ./rl54.bend as RL54
import ./rp5.bend as RP5
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# The oracle: tar x's (OqM) or tar t's (OqY{k}), as Data
type OC is Data:
  OCM{}
  OCY{k: U32}

def oqc(c: OC) -> Tar.Oq:
  match c:
    case OCM{}:
      Tar.OqM{}
    case OCY{k}:
      Tar.OqY{k}

# Measure and fuel (rl46's)
# -------------------------

def k5(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+q:
      5n+k5(q)

def nb(b: Bool) -> Nat:
  match b:
    case True{}:
      0n
    case False{}:
      1n

def FUEL1(+a: Nat, +b2: Nat, +K: Nat, h: {Nat.is_lt(a, 3n+b2) == True{} : Bool}) -> {Nat.is_lt(a, 5n+Nat.add(K, b2)) == True{} : Bool}:
  Nt.lt.le(3n+b2, a, 5n+Nat.add(K, b2), h, Nt.le.addl(2n+K, b2))

def FUEL5(+a: Nat, +b2: Nat, h: {Nat.is_lt(a, 3n+b2) == True{} : Bool}) -> {Nat.is_lt(a, 5n+b2) == True{} : Bool}:
  Nt.lt.le(3n+b2, a, 5n+b2, h, Nt.le.addl(2n, b2))

def FUEL2(+a: Nat, +b2: Nat, +X: Nat, h1: {Nat.is_lt(a, 5n+b2) == True{} : Bool}, h2: {Nat.is_lt(b2, X) == True{} : Bool}) -> {Nat.is_lt(a, 5n+X) == True{} : Bool}:
  Arr.BP.lt.trans(a, 5n+b2, 5n+X, h1, h2)

def FUELH(+K: Nat, +a: Nat, +b2: Nat, h1: {Nat.is_lt(7n+K, a) == True{} : Bool}, h2: {Nat.is_lt(a, 5n+b2) == True{} : Bool}) -> {Nat.is_lt(2n+K, b2) == True{} : Bool}:
  Arr.BP.lt.trans(7n+K, a, 5n+b2, h1, h2)

def SPOSR(a: Nat, b: Nat, h: {Nat.is_lt(0n, Nat.sub(b, a)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+q 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+q 1n+y:
      SPOSR(q, y, h)

def LTADD(a: Nat, +G: Nat, h: {Nat.is_lt(0n, G) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(a, G)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+q:
      LTADD(q, G, h)

def SUBLT(L: Nat, K: Nat, h1: {Nat.is_lt(0n, K) == True{} : Bool}, h2: {Nat.is_lt(L, K) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(L, K), L) == True{} : Bool}:
  match L K:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(0n, 0n), 0n) == True{} : Bool}, h1)
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({Nat.is_lt(Nat.sub(0n, 1n+y), 0n) == True{} : Bool}, h2)
    case 1n+q 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.sub(1n+q, 0n), 1n+q) == True{} : Bool}, h1)
    case 1n+q 1n+y:
      RL43.SUBLE(q, y)

def MEAS(b: Bool, +L2: Nat, +L: Nat, +p: Nat, +h1: {Nat.is_lt(L2, L) == True{} : Bool}, +h2: {Nat.is_lt(Nat.double(L), 1n+p) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(nb(b), Nat.double(L2)), p) == True{} : Bool}:
  match b:
    case True{}:
      +h4 = Nt.lt.le(Nat.double(L), 1n+Nat.double(L2), p, Nt.DM(1n+L2, L, h1), h2)
      Arr.BP.lt.trans(Nat.double(L2), 1n+Nat.double(L2), p, Nt.lt.self2(Nat.double(L2)), h4)
    case False{}:
      Nt.lt.le(Nat.double(L), 1n+Nat.double(L2), p, Nt.DM(1n+L2, L, h1), h2)

# Strings and byte lists
# ----------------------

def SB2(xs: List<&2, U32>) -> {BL.str_bytes(RL50.bs2s(xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, BL.str_bytes(RL50.bs2s(r)), r, SB2(r))

def BSAPP(a: List<&2, U32>, +b: List<&2, U32>) -> {RL50.bs2s(List.append(&2, U32, a, b)) == String.append(RL50.bs2s(a), RL50.bs2s(b)) : String}:
  match a:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(String, String, z => SCon{Chr{c}, z}, RL50.bs2s(List.append(&2, U32, r, b)), String.append(RL50.bs2s(r), RL50.bs2s(b)), BSAPP(r, b))

def SLEN(s: String) -> {List.length(&2, U32, BL.str_bytes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, +r}:
      match h:
        case Chr{+c}:
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, BL.str_bytes(r)), String.length(r), SLEN(r))

def BSLEN(xs: List<&2, U32>) -> {String.length(RL50.bs2s(xs)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, String.length(RL50.bs2s(r)), List.length(&2, U32, r), BSLEN(r))

def SASSOC(a: String, +b: String, +c: String) -> {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+k, +r}:
      Equal.cong(String, String, z => SCon{k, z}, String.append(String.append(r, b), c), String.append(r, String.append(b, c)), SASSOC(r, b, c))

def SL0(s: String, +h: {Nat.is_lt(0n, String.length(s)) == False{} : Bool}) -> {s == "" : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+k, +r}:
      Arr.C1.Bool.clash.tf({SCon{k, r} == "" : String}, h)
""")

TN = "U32.to_nat(t)"
NN = "U32.to_nat(n)"
NT = f"Nat.sub({NN}, {TN})"
P(f"""# the window from t: J bytes, then the window from tJ
def RWS(+T: Arr.D.BT, +t: U32, +n: U32, +tJ: U32, +J: Nat, +et: {{U32.to_nat(tJ) == Nat.add({TN}, J) : Nat}}, +jn: {{Nat.is_lt({NT}, J) == False{{}} : Bool}})
    -> {{RL37.rw(T, t, n) == {APP(f'SK1.LA(T, J, {TN})', 'RL37.rw(T, tJ, n)')} : {LU}}}:
  +e1 = {cong('Nat', LU, f'z => SK1.LA(T, z, {TN})', NT, f'Nat.add(J, Nat.sub({NT}, J))', sym('Nat', f'Nat.add(J, Nat.sub({NT}, J))', NT, f'RL36.ADDSUB(J, {NT}, jn)'))}
  +e2 = RL37.LA_SPLIT(T, J, Nat.sub({NT}, J), {TN})
  +e3 = {cong('Nat', LU, f'z => SK1.LA(T, Nat.sub({NT}, J), z)', f'Nat.add(J, {TN})', f'Nat.add({TN}, J)', f'Nt.add.comm(J, {TN})')}
  +e4 = {cong('Nat', LU, f'z => SK1.LA(T, z, Nat.add({TN}, J))', f'Nat.sub({NT}, J)', f'Nat.sub({NN}, Nat.add({TN}, J))', f'RL37.SUBSUB({NN}, {TN}, J)')}
  +e5 = {cong('Nat', LU, f'z => SK1.LA(T, Nat.sub({NN}, z), z)', f'Nat.add({TN}, J)', 'U32.to_nat(tJ)', sym('Nat', 'U32.to_nat(tJ)', f'Nat.add({TN}, J)', 'et'))}
  +e6 = {tr(LU, f'SK1.LA(T, Nat.sub({NT}, J), Nat.add(J, {TN}))', f'SK1.LA(T, Nat.sub({NT}, J), Nat.add({TN}, J))', 'RL37.rw(T, tJ, n)', 'e3', tr(LU, f'SK1.LA(T, Nat.sub({NT}, J), Nat.add({TN}, J))', f'SK1.LA(T, Nat.sub({NN}, Nat.add({TN}, J)), Nat.add({TN}, J))', 'RL37.rw(T, tJ, n)', 'e4', 'e5'))}
  {tr(LU, 'RL37.rw(T, t, n)', f'SK1.LA(T, Nat.add(J, Nat.sub({NT}, J)), {TN})', APP(f'SK1.LA(T, J, {TN})', 'RL37.rw(T, tJ, n)'), 'e1', tr(LU, f'SK1.LA(T, Nat.add(J, Nat.sub({NT}, J)), {TN})', APP(f'SK1.LA(T, J, {TN})', f'SK1.LA(T, Nat.sub({NT}, J), Nat.add(J, {TN}))'), APP(f'SK1.LA(T, J, {TN})', 'RL37.rw(T, tJ, n)'), 'e2', cong(LU, LU, f'z => List.append(&2, U32, SK1.LA(T, J, {TN}), z)', f'SK1.LA(T, Nat.sub({NT}, J), Nat.add(J, {TN}))', 'RL37.rw(T, tJ, n)', 'e6')))}

# after the refill at a full window there is room (rl46 TLT, R not empty)
""")
TP = "(t - RL43.ssv(t, n) : U32)"
TTP = "RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)"
NP = "(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)"
BP_ = "U64.add_u32(base, RL43.ssv(t, n))"
EP = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n))"
VE = V0(t=TP, T=TTP, n=NP, base=BP_, eof=EP)
SS = "U32.to_nat(RL43.ssv(t, n))"
KP = "RL43.kp(t, n)"
G = "List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))"
HRF = "+hr: {U32.is_lt(t, n) == False{} : Bool}"


def HJR(Vx, R="R"):
    return f"{{{APP(RW(Vx), BIN(Vx))} == {APP(R, 'rest')} : {LU}}}"


P(f"""def TLT(b: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +R: {LU}, +rest: {LU},
    +hb: {{{EP} == b : Bool}}, +hJ2: {HJR(VE)}, +hN: {HNN(V)}, {HRF}, +htn: {HTN(V)}, +hB: {HB(V)},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +hRp: {{Nat.is_lt(0n, List.length(&2, U32, R)) == True{{}} : Bool}})
    -> {{Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      +eb = RL43.EOF_IN(18n, {{==}}, Tar.wcap(), RL43.WB18(), inp, base, t, n, hN, RL45.EB(inp, base, n, hB, hI), RL45.EB2(inp, base, t, n, hB, hI), hb)
      +h0 = {tr(LU, APP(RW(VE), '[]'), APP(RW(VE), BIN(VE)), APP('R', 'rest'), cong(LU, LU, 'z => ' + APP(RW(VE), 'z'), '[]', BIN(VE), sym(LU, BIN(VE), '[]', 'eb')), 'hJ2')}
      +s = RL38.S_EOF({TTP}, {TP}, {NP}, R, rest, h0)
      +h5 = Nt.lt.le(List.length(&2, U32, R), 0n, Nat.sub(U32.to_nat({NP}), U32.to_nat({TP})), hRp, Nt.nlt.le(List.length(&2, U32, R), Nat.sub(U32.to_nat({NP}), U32.to_nat({TP})), s))
      SPOSR(U32.to_nat({TP}), U32.to_nat({NP}), h5)
    case False{{}}:
      +g = RL45.POS_IN(inp, base, t, n, hN, hr, hb)
      +eTN = Nt.antisym({TN}, {NN}, {tr('Bool', lt(TN, NN), 'U32.is_lt(t, n)', 'False{}', 'RL38.LTU(t, n)', 'hr')}, htn)
      +et = Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n))
      +en = RL43.NV(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
      +e1 = {tr('Nat', f'U32.to_nat({TP})', f'Nat.sub({TN}, {SS})', KP, 'et', cong('Nat', 'Nat', f'z => Nat.sub(z, {SS})', TN, NN, 'eTN'))}
      +e2 = Equal.trans(Bool, {lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})')}, {lt(KP, f'U32.to_nat({NP})')}, {lt(KP, f'Nat.add({KP}, {G})')},
        {cong('Nat', 'Bool', f'z => Nat.is_lt(z, U32.to_nat({NP}))', f'U32.to_nat({TP})', KP, 'e1')},
        {cong('Nat', 'Bool', f'z => Nat.is_lt({KP}, z)', f'U32.to_nat({NP})', f'Nat.add({KP}, {G})', 'en')})
      {tr('Bool', lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})'), lt(KP, f'Nat.add({KP}, {G})'), 'True{}', 'e2', f'LTADD({KP}, {G}, g)')}
""")

# RST
P(f"""# The walk's result
# -----------------

def RST(+k: Nat, {FS}, {var_sig()}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), j =>
  Sigma<&1, &1, Nat, aq2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, ae2 =>
  Sigma<&1, &1, {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>>

def MKRST(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2')} : Tar.Mt}},
    j: RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), +aq2: Nat, +ae2: {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, +na2: {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {RSTT('k', V)}:
  (C, (f2, (o2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (aq2, (ae2, (na2, fu)))))))))))))
""")

# H: compose
V2 = {a: a + "2" for a in VN}
V2s = ", ".join(f"+{a}2: {t}" for a, t in VAR)
P(f"""def H(+p: Nat, {FS}, {var_sig()}, {V2s}, +C: Nat,
    +er: {{Tar.m_steps(C, {START(V)}) == {START(V2)} : Tar.Mt}},
    +b: {{Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{{}} : Bool}},
    q: {RSTT('p', V2)}) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+C2", "+f3", "+o3", "+T3", "+t3", "+n3", "+base3", "+eof3", "+e3", "j", "+aq3", "+ae3", "+na3", "+fu"], 2, "q")
L.extend(body)
I = " " * ind
fin3 = FINAL("f3", "o3", "t3", "T3", "n3", "base3", "eof3")
P(f"""{I}+E = RL36.COMP(C, C2, {START(V)}, {START(V2)}, {fin3}, RL29.MS_ADD(C, C2, {START(V)}), er, e3)
{I}MKRST(1n+p, {FA}, {args(VN)}, Nat.add(C, C2), f3, o3, T3, t3, n3, base3, eof3, E, j, aq3, ae3, na3, FUEL2(RL29.lw(f, o), RL29.lw(f2, o2), Nat.add(k5(p), RL29.lw(f3, o3)), b, fu))
""")

LK1 = START(dict(V, f="1n+f1", o="o1"))
D2L = SL("D2")
# DONE
P(f"""# D2 empty: the records' end
def DONE({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == False{{}} : Bool}}) -> {RSTT('1n+p', V)}:
  +eD = SL0(D2, hz)
  +hs0 = {tr('String', 'Hd.recs(h)', SA('D1', 'D2'), SA('D1', '""'), 'hs', cong('String', 'String', 'z => ' + SA('D1', 'z'), 'D2', '""', 'eD'))}
  +eL = {cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(V, f='1n+f1', o='o1')), 'Tar.pl_go(f1, o1, Tar.AcWin{Tar.WMeta{R23.xhead(h, pad), (t + pad : U32)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v)', 'RP5.DN(h, D1, l, pad, ok, hl, hs0, T, t, n, base, eof, ip, f1, o1, x, v)')}
  +E = {tr('Tar.Mt', f'Tar.m_steps(c, {START(V)})', LK1, FINAL('f1', 'o1', 't', 'T', 'n', 'base', 'eof'), 'er', 'eL')}
  +hJ0 = {tr(LU, APP(RW(V), BIN(V)), S(V), 'rest', 'hJ', cong('String', LU, 'z => ' + APP(SB('z'), 'rest'), 'D2', '""', 'eD'))}
  MKRST(1n+p, {FA}, {args(VN)}, c, f1, o1, T, t, n, base, eof, E, RL45.MKWJ(T, t, n, base, eof, inp, rest, hp, hJ0, htn, hN, hB, he), aq, ae, na, FUEL1(RL29.lw(f, o), RL29.lw(f1, o1), k5(p), b))
""")

# TAKE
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
    r: RP5.LKTT({MM(V)}, T, t, n, base, eof, ip, f1, o1, x, v, {D2L})) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+J", "+tJ", "+e", "+et", "+jp", "+jl", "+jn"], 2, "r")
L.extend(body)
I = " " * ind
X_ = APP("RL37.rw(T, tJ, n)", B_)
P(f"""{I}+hlt = {tr('Bool', lt(TN, NN), 'U32.is_lt(t, n)', 'True{}', 'RL38.LTU(t, n)', 'hr')}
{I}+eRW = RWS(T, t, n, tJ, J, et, jn)
{I}+h1 = {tr(LU, APP(A_, X_), APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP(R_, 'rest'), sym(LU, APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP(A_, X_), f"RL3.AA({A_}, RL37.rw(T, tJ, n), {B_})"), tr(LU, APP(APP(A_, 'RL37.rw(T, tJ, n)'), B_), APP('RL37.rw(T, t, n)', B_), APP(R_, 'rest'), cong(LU, LU, 'z => ' + APP('z', B_), APP(A_, 'RL37.rw(T, tJ, n)'), 'RL37.rw(T, t, n)', sym(LU, 'RL37.rw(T, t, n)', APP(A_, 'RL37.rw(T, tJ, n)'), 'eRW')), 'hJ'))}
{I}+hl = {tr('Bool', lt(f'List.length(&2, U32, {R_})', f'List.length(&2, U32, {A_})'), lt(D2L, 'J'), 'False{}', tr('Bool', lt(f'List.length(&2, U32, {R_})', f'List.length(&2, U32, {A_})'), lt(D2L, f'List.length(&2, U32, {A_})'), lt(D2L, 'J'), cong('Nat', 'Bool', f'z => Nat.is_lt(z, List.length(&2, U32, {A_}))', f'List.length(&2, U32, {R_})', D2L, 'SLEN(D2)'), cong('Nat', 'Bool', f'z => Nat.is_lt({D2L}, z)', f'List.length(&2, U32, {A_})', 'J', f'RL38.LAL(T, J, {TN})')), 'jl')}
{I}+c1 = RL38.CUT1({A_}, {X_}, {R_}, rest, h1, hl)
{I}+c2 = RL38.CUT2({A_}, {X_}, {R_}, rest, h1, hl)
{I}+hJN = Nt.nlt.le(J, {NT}, jn)
{I}+hbU0 = Nt.le.lt(Nat.add({TN}, J), Nat.add({TN}, {RM}), {UP32}, Nt.add.le.r({TN}, J, {RM}, Nt.le.rwb(J, {NT}, {RM}, {sym('Nat', RM, NT, 'RL45.ROOMN(t, n, hr)')}, hJN)), RL36.RB(t, n))
{I}+hbU = {tr('Bool', lt(f'Nat.add({TN}, J)', 'U'), lt(f'Nat.add({TN}, J)', UP32), 'True{}', cong('Nat', 'Bool', f'z => Nat.is_lt(Nat.add({TN}, J), z)', 'U', UP32, sym('Nat', UP32, 'U', 'eU')), 'hbU0')}
{I}+eA = RL50.BSV(T, J, t, {TN}, {{==}}, U, eU, hbU)
{I}+eD2 = {tr('String', 'D2', f'RL50.bs2s({R_})', SA(AS, D2n), sym('String', f'RL50.bs2s({R_})', 'D2', 'RL50.B2S(D2)'), tr('String', f'RL50.bs2s({R_})', f'RL50.bs2s({APP(A_, DR)})', SA(AS, D2n), cong(LU, 'String', 'z => RL50.bs2s(z)', R_, APP(A_, DR), 'c1'), tr('String', f'RL50.bs2s({APP(A_, DR)})', SA(f'RL50.bs2s({A_})', D2n), SA(AS, D2n), f'BSAPP({A_}, {DR})', cong('String', 'String', 'z => ' + SA('z', D2n), f'RL50.bs2s({A_})', AS, sym('String', AS, f'RL50.bs2s({A_})', 'eA')))))}
{I}+hs2 = {tr('String', 'Hd.recs(h)', SA('D1', 'D2'), SA(SA('D1', AS), D2n), 'hs', tr('String', SA('D1', 'D2'), SA('D1', SA(AS, D2n)), SA(SA('D1', AS), D2n), cong('String', 'String', 'z => ' + SA('D1', 'z'), 'D2', SA(AS, D2n), 'eD2'), sym('String', SA(SA('D1', AS), D2n), SA('D1', SA(AS, D2n)), f'SASSOC(D1, {AS}, {D2n})')))}
{I}+hJ2 = {tr(LU, X_, APP(DR, 'rest'), APP(SB(D2n), 'rest'), 'c2', cong(LU, LU, 'z => ' + APP('z', 'rest'), DR, SB(D2n), sym(LU, SB(D2n), DR, f'SB2({DR})')))}
{I}+hTJ = Nt.le.rwb(Nat.add({TN}, J), Nat.add({TN}, {NT}), {NN}, RL36.ADDSUB({TN}, {NN}, Arr.V.Lt.asym({TN}, {NN}, hlt)), Nt.add.le.r({TN}, J, {NT}, hJN))
{I}+htn2 = {tr('Bool', lt(NN, 'U32.to_nat(tJ)'), lt(NN, f'Nat.add({TN}, J)'), 'False{}', cong('Nat', 'Bool', f'z => Nat.is_lt({NN}, z)', 'U32.to_nat(tJ)', f'Nat.add({TN}, J)', 'et'), f'Nt.le.flip(Nat.add({TN}, J), {NN}, hTJ)')}
{I}+eM = {sym('Tar.Mx', f'R15.mf({M0}, {SA("D1", AS)})', f'R15.mf({MM(V)}, {AS})', f'R15.MFA(D1, {AS}, {M0})')}
{I}+eG = {tr('Tar.Go', LOOKG(dict(V, f='1n+f1', o='o1')), LOOKG(dict(V, f='f1', o='o1', t='tJ'), f'R15.mf({MM(V)}, {AS})'), LOOKG(V3), 'e', cong('Tar.Mx', 'Tar.Go', 'z => ' + LOOKG(dict(V, f='f1', o='o1', t='tJ'), 'z'), f'R15.mf({MM(V)}, {AS})', f'R15.mf({M0}, {SA("D1", AS)})', 'eM'))}
{I}+ER = {tr('Tar.Mt', f'Tar.m_steps(c, {START(V)})', LK1, START(V3), 'er', cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(V, f='1n+f1', o='o1')), LOOKG(V3), 'eG'))}
{I}+eL2 = {tr('Nat', SL(D2n), f'List.length(&2, U32, {DR})', f'Nat.sub({D2L}, J)', f'BSLEN({DR})', tr('Nat', f'List.length(&2, U32, {DR})', f'Nat.sub(List.length(&2, U32, {R_}), List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, J)', f'RL45.DROPLEN({R_}, List.length(&2, U32, {A_}))', tr('Nat', f'Nat.sub(List.length(&2, U32, {R_}), List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, List.length(&2, U32, {A_}))', f'Nat.sub({D2L}, J)', cong('Nat', 'Nat', f'z => Nat.sub(z, List.length(&2, U32, {A_}))', f'List.length(&2, U32, {R_})', D2L, 'SLEN(D2)'), cong('Nat', 'Nat', f'z => Nat.sub({D2L}, z)', f'List.length(&2, U32, {A_})', 'J', f'RL38.LAL(T, J, {TN})'))))}
{I}+hlt2 = {tr('Bool', lt(SL(D2n), D2L), lt(f'Nat.sub({D2L}, J)', D2L), 'True{}', cong('Nat', 'Bool', f'z => Nat.is_lt(z, {D2L})', SL(D2n), f'Nat.sub({D2L}, J)', 'eL2'), f'SUBLT({D2L}, J, jp, jl)')}
{I}+hdl = {tr('Bool', f'Nat.is_lt(Nat.add(nb(True{{}}), Nat.double({D2L})), 1n+p)', f'Nat.is_lt(Nat.add(nb(U32.is_lt(t, n)), Nat.double({D2L})), 1n+p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(nb(z), Nat.double({D2L})), 1n+p)', 'True{}', 'U32.is_lt(t, n)', sym('Bool', 'U32.is_lt(t, n)', 'True{}', 'hr')), 'hk')}
{I}+hk2 = MEAS(U32.is_lt(tJ, n), {SL(D2n)}, {D2L}, p, hlt2, hdl)
{I}+b5 = FUEL5(RL29.lw(f, o), RL29.lw(f1, o1), b)
{I}+hL2 = FUELH(k5(p), RL29.lw(f, o), RL29.lw(f1, o1), hL, b5)
{I}H(p, {FA}, {args(VN)}, {args(VN, V3)}, c, ER, b5,
{I}  ih(f1, o1, tJ, T, n, base, eof, {SA('D1', AS)}, {D2n}, RL45.MKWJ(T, tJ, n, base, eof, inp, {APP(SB(D2n), 'rest')}, hp, hJ2, htn2, hN, hB, he), aq, ae, na, hs2, hk2, hL2))
""")

# EMP
VF = V0(eof="False{}")
VEf = dict(VE, f="f1", o="o1")
REFS = f"Tar.m_turn(Tar.pl_go(f1, o1, Tar.refill(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, Arr.AR.toArr(T), Tar.CIn{{n, base, False{{}}, ip}}, x, v), x, v), {MW})"
HOB = f"R21.XPRE(h, D1, D2, l, pad, ok, hl, hs)"
P(f"""# no room, not at the input's end: the refill
def EMP.f({csig(VF, drop_eof=True).replace(', he: ' + HE(VF), '')}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, {HRF}, wj: {WJT(VE)}) -> {RSTT('1n+p', VF)}:""")
body, ind = nest(["+hp2", "+hJ2", "+htn2", "+hN2", "+hB2", "he2"], 2, "wj")
L.extend(body)
I = " " * ind
P(f"""{I}+eL0 = {cong('Tar.Go', 'Tar.Mt', f'z => Tar.m_turn(z, {MW})', LOOKG(dict(VF, f='1n+f1', o='o1')), f"Tar.pl_go(f1, o1, Tar.refill(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, Arr.AR.toArr(T), Tar.CIn{{n, base, False{{}}, ip}}, x, v), x, v)", f'RP5.LKE({MM(V)}, T, t, n, base, ip, f1, o1, x, v, {D2L}, {HOB}, hz, hr)')}
{I}+E1 = {tr('Tar.Mt', f'Tar.m_steps(c, {START(VF)})', START(dict(VF, f='1n+f1', o='o1')), REFS, 'er', 'eL0')}
{I}+st = RL47.STEP18q(f1, o1, Tar.WMeta{{{MM(V)}, t}}, t, T, hp, n, base, False{{}}, ip, x, v, oqc(oc), ps, inp, out, th, tr, ms, log, hN)
{I}+E2 = RL36.COMP(c, 1n, {START(VF)}, {REFS}, {START(VEf)}, RL29.MS_ADD(c, 1n, {START(VF)}), E1, st)""")
DL_ = f"Nat.double({D2L})"
P(f"""{I}+hRp = {tr('Bool', lt('0n', f'List.length(&2, U32, {R_})'), lt('0n', D2L), 'True{}', cong('Nat', 'Bool', 'z => Nat.is_lt(0n, z)', f'List.length(&2, U32, {R_})', D2L, 'SLEN(D2)'), 'hz')}
{I}+hT = TLT({EP}, T, t, n, base, inp, {R_}, rest, {{==}}, hJ2, hN, hr, htn, hB, hI, hRp)
{I}+hU = {tr('Bool', f'U32.is_lt({TP}, {NP})', lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})'), 'True{}', sym('Bool', lt(f'U32.to_nat({TP})', f'U32.to_nat({NP})'), f'U32.is_lt({TP}, {NP})', f'RL38.LTU({TP}, {NP})'), 'hT')}
{I}+hk0 = {tr('Bool', f'Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p)', f'Nat.is_lt(Nat.add(nb(U32.is_lt(t, n)), {DL_}), 1n+p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(nb(z), {DL_}), 1n+p)', 'False{}', 'U32.is_lt(t, n)', sym('Bool', 'U32.is_lt(t, n)', 'False{}', 'hr')), 'hk')}
{I}+hk2 = {tr('Bool', f'Nat.is_lt(Nat.add(nb(U32.is_lt({TP}, {NP})), {DL_}), p)', f'Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p)', 'True{}', cong('Bool', 'Bool', f'z => Nat.is_lt(Nat.add(nb(z), {DL_}), p)', f'U32.is_lt({TP}, {NP})', 'True{}', 'hU'), 'hk0')}
{I}+b5 = FUEL5(RL29.lw(f, o), RL29.lw(f1, o1), b)
{I}+hL2 = FUELH(k5(p), RL29.lw(f, o), RL29.lw(f1, o1), hL, b5)
{I}H(p, {FA}, {args(VN, VF)}, {args(VN, VEf)}, Nat.add(c, 1n), E2, b5,
{I}  ih(f1, o1, {TP}, {TTP}, {NP}, {BP_}, {EP}, D1, D2, RL45.MKWJ({TTP}, {TP}, {NP}, {BP_}, {EP}, inp, {S(V)}, hp2, hJ2, htn2, hN2, hB2, he2), Nat.add(aq, RL43.qv(t, n)), RL48.SJ_AL(t, n, base, inp, aq, ae, hB, hI), RL54.NAB({EP}, inp, base, t, n, hN, {{==}}), hs, hk2, hL2))
""")
VT = V0(eof="True{}")
P(f"""# at the input's end with no room, D2 is empty
def XE(-A: Type, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +D2: String, +rest: {LU},
    +hJ: {HJ(V)}, +he: {{{B_} == [] : {LU}}}, {HRF}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}) -> A:
  +h0 = {tr(LU, APP(RW(V), '[]'), APP(RW(V), B_), APP(R_, 'rest'), cong(LU, LU, 'z => ' + APP(RW(V), 'z'), '[]', B_, sym(LU, B_, '[]', 'he')), 'hJ')}
  +s = RL38.S_EOF(T, t, n, {R_}, rest, h0)
  +e0 = RL38.SUB0({NN}, {TN}, {tr('Bool', lt(TN, NN), 'U32.is_lt(t, n)', 'False{}', 'RL38.LTU(t, n)', 'hr')})
  +s2 = {tr('Bool', lt('0n', f'List.length(&2, U32, {R_})'), lt(NT, f'List.length(&2, U32, {R_})'), 'False{}', cong('Nat', 'Bool', f'z => Nat.is_lt(z, List.length(&2, U32, {R_}))', '0n', NT, sym('Nat', NT, '0n', 'e0')), 's')}
  +s3 = {tr('Bool', lt('0n', D2L), lt('0n', f'List.length(&2, U32, {R_})'), 'False{}', cong('Nat', 'Bool', 'z => Nat.is_lt(0n, z)', D2L, f'List.length(&2, U32, {R_})', sym('Nat', f'List.length(&2, U32, {R_})', D2L, 'SLEN(D2)')), 's2')}
  Arr.C1.Bool.clash.tf(A, {tr('Bool', 'True{}', lt('0n', D2L), 'False{}', sym('Bool', lt('0n', D2L), 'True{}', 'hz'), 's3')})

def EMP.e({csig(eof_nonplus=True)}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, {HRF}) -> {RSTT('1n+p', V)}:
  match eof:
    case True{{}}:
      XE({RSTT('1n+p', VT)}, T, t, n, base, inp, D2, rest, hJ, he, hr, hz)
    case False{{}}:
      EMP.f({cargs(drop_eof=True).replace(', he,', ',')}, hz, hr,
        RL45.WJ_IN(T, t, n, base, False{{}}, inp, {S(V)}, hI, h8, RL45.MKWJ(T, t, n, base, False{{}}, inp, {S(V)}, hp, hJ, htn, hN, hB, Unit{{}})))

def D.r({csig()}, +hz: {{Nat.is_lt(0n, {D2L}) == True{{}} : Bool}}, r: Bool, +hr: {{U32.is_lt(t, n) == r : Bool}}) -> {RSTT('1n+p', V)}:
  match r:
    case True{{}}:
      TAKE({cargs()}, hz, hr, RP5.LKT({MM(V)}, T, t, n, base, eof, ip, f1, o1, x, v, {D2L}, {HOB}, R22.XINV(D1, l, pad), hz, hr, hN))
    case False{{}}:
      EMP.e({cargs()}, hz, hr)

def D.z({csig()}, z: Bool, +hz: {{Nat.is_lt(0n, {D2L}) == z : Bool}}) -> {RSTT('1n+p', V)}:
  match z:
    case False{{}}:
      DONE({cargs()}, hz)
    case True{{}}:
      D.r({cargs()}, hz, U32.is_lt(t, n), {{==}})
""")

HL2 = "Nt.le.lt(2n, 2n+k5(1n+p), RL29.lw(f, o), Nt.le.addr(2n, k5(1n+p)), hL)"
P(f"""def DLS.a(+p: Nat, {FS}, {var_sig()}, {HS}, +hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hB: {HB(V)}, he: {HE(V)},
    +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')},
    r: RL48.RDYq(f, o, Tar.WMeta{{{MM(V)}, t}}, Arr.AR.toArr(T), Tar.CIn{{n, base, eof, ip}}, x, v, oqc(oc), ps, inp, out, th, tr, ms, log)) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+c", "+f1", "+o1", "+er", "+b"], 2, "r")
L.extend(body)
I = " " * ind
P(f"""{I}D.z({cargs()}, Nat.is_lt(0n, {D2L}), {{==}})
""")
P(f"""def DLS(+p: Nat, {FS}, {var_sig()}, {HS}, hW: {WJT(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}) -> {RSTT('1n+p', V)}:""")
body, ind = nest(["+hp", "+hJ", "+htn", "+hN", "+hB", "he"], 2, "hW")
L.extend(body)
I = " " * ind
P(f"""{I}DLS.a(p, {FA}, {args(VN)}, {HA}, hp, hJ, htn, hN, hB, he, aq, ae, na, hs, hk, hL, ih,
{I}  RL48.READYq(f, o, Tar.WMeta{{{MM(V)}, t}}, Arr.AR.toArr(T), Tar.CIn{{n, base, eof, ip}}, x, v, oqc(oc), ps, inp, out, th, tr, ms, log, RL29.KZF(f, o, 2n, {HL2})))
""")
lam = " => ".join(["+" + a for a in VN] + ["hW", "+aq", "+ae", "+na", "+hs", "+hk", "+hL"])
P(f"""# The walk
# --------

def RS(k: Nat, {FS}, {var_sig()}, {HS}, hW: {WJT(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hs: {HSS(V)}, +hk: {HK(V, 'k')}, +hL: {HL(V, 'k')}) -> {RSTT('k', V)}:
  match k:
    case 0n:
      Nt.lt0.no({RSTT('0n', V)}, Nat.add(nb(U32.is_lt(t, n)), Nat.double({D2L})), hk)
    case 1n+(+p):
      DLS(p, {FA}, {args(VN)}, {HA}, hW, aq, ae, na, hs, hk, hL, {lam} => RS(p, {FA}, {args(VN)}, {HA}, hW, aq, ae, na, hs, hk, hL))
""")
print("\n".join(L))
