#!/usr/bin/env python3
# python3 proof/gen_pz7.py > proof/pz7.bend
# px 4, layer pz7: rp7 SPX's gzip twin (the streamed pax read from
# WMeta{M0(h), t + 512} to rl51 XQE).
LU = "List<&2, U32>"
LK = "List<&2, Tar.Kv>"
FF = "False{}"
L = "U64.from_u32(RP3.XL(h))"
PAD = f"Ustar.padding({L})"
SR = "BL.str_bytes(Hd.recs(h))"
SM = "BL.str_bytes(Hd.m_block(h))"
SMQ = f"BL.app({SM}, Q)"
RSTR = "RP7A.RSTR(h, Q)"
S1 = f"List.append(&2, U32, {SR}, {RSTR})"
XH = f"R23.xhead(h, {PAD})"
XF = "U64.zero(), " + PAD + ", U64.zero(), 0, \"\", R20.xpath(h), R20.xpl(h), R20.xhp(h), R20.xsize(h), R20.xhs(h), R14.kvs(h)"
M0X = f"Tar.Mx{{Tar.MLen{{}}, {L}, {PAD}, U64.zero(), 0, \"\", \"\", 0, False{{}}, U64.zero(), False{{}}, 0, []}}"
GK = "4294967295"
KV = "R14.kvs(h)"
KK = "RP7.kk(h)"
K5 = f"RP6.k5({KK})"
OS = "RP6.oqc(oc)"
WN = "ps, inp, out, th, tr, ms, log"
MW = f"Tar.Mw{{{OS}, {WN}}}"
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
AT = f"Nat.add(Nat.add({BM}, {BM}), 1n+{BM})"
T1 = "(t + 512 : U32)"
T2P = f"(t2 + {PAD} : U32)"


def tr(T, a, b, c, e1, e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def cong(A, B, lam, a, b, e): return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def tn(x): return f"U32.to_nat({x})"
def bn(x): return f"U64.to_nat({x})"
def lw(f, o): return f"RL29.lw({f}, {o})"
def P(c, f, o): return f"Nat.add(Nat.add({c}, {c}), {lw(f, o)})"
def LT(a, b): return f"{{Nat.is_lt({a}, {b}) == True{{}} : Bool}}"
def NLT(a, b): return f"{{Nat.is_lt({a}, {b}) == False{{}} : Bool}}"
def EQ(a, b, T): return f"{{{a} == {b} : {T}}}"
def drop(xs, k): return f"List.drop(&2, U32, {xs}, {k})"
def ln(xs): return f"List.length(&2, U32, {xs})"
FIT = lambda t, n: NLT(tn(n), f"Nat.add({tn(t)}, 512n)")
HNT = lambda n: f"{{Nat.is_lt(U32.to_nat({n}), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}"
def src(gs, n, e): return f"Tar.CGz{{{gs}, {n}, {e}, ip}}"
def win(Wm, T, gs, n, e): return f"Tar.AcWin{{{Wm}, Arr.AR.toArr({T}), {src(gs, n, e)}}}"
def go(f, o, Wm, T, gs, n, e): return f"Tar.pl_go({f}, {o}, {win(Wm, T, gs, n, e)}, x, v)"
def mt(g, mw=MW): return f"Tar.m_turn({g}, {mw})"
def WM(m, t): return f"Tar.WMeta{{{m}, {t}}}"
def XQE(T, gs, n, e, f, o, off): return f"RL51.XQE(h, Arr.AR.toArr({T}), {src(gs, n, e)}, {f}, {o}, x, v, {off}, {n}, {GK}, {KV})"
def GQ(T, n, e, gs, b, c): return f"XG3.GQ<ks, z, D, Rr.GWin{{Arr.AR.toArr({T}), {n}, {e}, {gs}}}, {b}, {c}>"
def SE(C, X, Y): return f"XG4.SE({C}, {X}, {Y})"

out = []
Pr = out.append


class Ctx:
    def __init__(self, ps=None):
        self.ps = list(ps or [])

    def add(self, name, ty, mode="+"):
        self.ps.append((name, ty, mode))
        return self

    def sig(self):
        return ", ".join(f"{m}{n}: {t}" for n, t, m in self.ps)

    def args(self):
        return ", ".join(n for n, _, _ in self.ps)

    def copy(self):
        return Ctx(self.ps)

    def mode(self, name, m):
        self.ps = [(n, t, m if n == name else mm) for n, t, mm in self.ps]
        return self


MEM = Ctx()
MEM.add("h", "Hd.Mh").add("Q", LU).add("N", "Nat").add("eN", "{1n+Lk.Bd(14n) == N : Nat}").add("ok", "{UT.h_okn(N, h) == True{} : Bool}")
MEM.add("mok", "{RX0.mok(h) == True{} : Bool}").add("hm", "{Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}")
MEM.add("hl", "{U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}").add("kb", "{U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}")
MEM.add("U", "Nat").add("eU", "{Arr.C4.Nat.up(32n, 1n) == U : Nat}")

RUN = MEM.copy()
for n_, t_ in [("f", "Nat"), ("o", "U64.U64"), ("T", "Arr.D.BT"), ("t", "U32"), ("n", "U32"), ("b", "U64.U64"), ("c", "Nat"),
               ("ks", "Bool"), ("ip", "String"), ("x", "Tar.Xs"), ("v", "Bool"), ("oc", "RP6.OC"),
               ("ps", "M.Ps"), ("inp", LU), ("z", LU), ("D", LU), ("out", LU), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]:
    RUN.add(n_, t_)
RUN.add("gs", "Rr.Gs", "")
RUN.add("gzv", "Gz.Gzip<z, D>").add("hz", "{Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}").add("hn", "{String.eq(ip, \"/dev/stdin\") == Bool.not(ks) : Bool}")
RUN.add("hF", "{XG6.fsrc(ks, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>}").add("hI", "{Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}")
RUN.add("A", "Nat").add("eA", f"{{A == {AT} : Nat}}")
RUN.add("qb", "Nat").add("eb", f"{{{bn('b')} == RL41.dd(qb) : Nat}}")
RUN.add("g", GQ("T", "n", FF, "gs", "b", "c"), "")
RUN.add("hS", f"{{{drop('D', f'Nat.add({bn(chr(98))}, {tn(chr(116))})')} == BL.app(BL.str_bytes(Hd.head(h)), Q) : {LU}}}")
RUN.add("hf", FIT("t", "n")).add("q", "Nat").add("eq", f"{{{tn('t')} == RL41.dd(q) : Nat}}")
RUN.add("he", "{List.is_empty(&2, U32, U.bsd_recs(UT.spec_of(h))) == False{} : Bool}").add("hon", "{Tar.xs_on(x) == True{} : Bool}").add("hg", "{Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}")
RUN.add("hc", LT(f"Nat.add(RP7.pc(h), A)", P("c", "f", "o")))

START = mt(go("f", "o", WM(M0X, T1), "T", "gs", "n", FF))
P0 = P("c", "f", "o")


def PXGT(k):
    return f"PXG(f, o, T, t, n, gs, b, c, ks, ip, x, v, {OS}, ps, inp, z, D, out, th, tr, ms, log, h, Q, {k})"


Pr(f"""# GENERATED by proof/gen_pz7.py (python3 proof/gen_pz7.py > proof/pz7.bend)
# px 4, layer pz7: rp7 SPX's twin over the gzip source.
#   PXG(f, o, T, t, n, gs, b, c, <src>, h, Q, k): from the look at
#     WMeta{{M0(h), t + 512}} over CGz{{gs, n, False, ip}} at fuel f, C steps
#     (xg4 SE) reach rl51 XQE's turn with xg25 HXZ's conjuncts (GQ, the
#     stream past the member block is Q, the block held, 4 | b2, 4 | off) and
#     the potential (c + c) + lw went down by at most k.
#   SPXZ(<facts>, <look>) : PXG(.., RP7.pc(h)):
#     xg8 GLK; px 3's PZ4.RSZ (k = kk(h), rest = rp7a RSTR); GLK; the member block's
#     offset t2 + pad aligned (rp7a ALN7 from the stream's lengths); px 2's PZ1.MHEADZ;
#     GLK; the block held (rl49 FIT_ROOM / FIT_EOF); xg10 RDYW (kz by xg11
#     LWB); pz6 GOCZ. Cost RP7.pc(h) = 6 + k5(kk h) (k5 for RS, 1 for RDYW's
#     look, the rest slack).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rx0.bend as RX0
import ./rx14.bend as R14
import ./rx20.bend as R20
import ./rx23.bend as R23
import ./rl29.bend as RL29
import ./rl38.bend as RL38
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl49.bend as RL49
import ./rl51.bend as RL51
import ./rl60.bend as RL60
import ./rp3.bend as RP3
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./rp7a.bend as RP7A
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ./xg8.bend as XG8
import ./xg10.bend as XG10
import ./xg11.bend as XG11
import ./pz0a.bend as PZ0A
import ./pz0b.bend as PZ0B
import ./pz1.bend as PZ1
import ./pz4.bend as PZ4
import ./pz6.bend as PZ6
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/ustar/SPEC.bend as U
import ../../bend2-libs/ustar/proof/head.bend as HE
import ../../bend2-libs/ustar/proof/bh1.bend as H1
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# The interface
# -------------

# Exported: rl51 HX's twin from the look at WMeta{{M0(h), t + 512}} over CGz
def PXG(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +ks: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: {LU}, +z: {LU}, +D: {LU}, +out: {LU}, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +h: Hd.Mh, +Q: {LU}, +k: Nat) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, Bool, eof2 => Sigma<&1, &1, Rr.Gs, gs2 => Sigma<&1, &1, U64.U64, b2 => Sigma<&1, &1, Nat, c2 =>
  Sigma<&1, &1, U32, off => Sigma<&1, &1, U32, g => Sigma<&1, &1, {LK}, kv =>
  Sigma<&1, &1, {SE('C', mt(go('f', 'o', WM(M0X, T1), 'T', 'gs', 'n', FF), 'Tar.Mw{os, ps, inp, out, th, tr, ms, log}'), "Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, eof2, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log})")}, e =>
  Sigma<&1, &1, {GQ('T2', 'n2', 'eof2', 'gs2', 'b2', 'c2')}, gq =>
  Sigma<&1, &1, {{{drop('D', 'Nat.add(U64.to_nat(b2), Nat.add(U32.to_nat(off), 512n))')} == Q : {LU}}}, hQ =>
  Sigma<&1, &1, {NLT(tn('n2'), 'Nat.add(U32.to_nat(off), 512n)')}, ho =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {{U64.to_nat(b2) == RL41.dd(q) : Nat}}>, hq =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qo => {{U32.to_nat(off) == RL41.dd(qo) : Nat}}>, hqo =>
  {LT(P('c', 'f', 'o'), '1n+Nat.add(k, ' + P('c2', 'f2', 'o2') + ')')}>>>>>>>>>>>>>>>>>>

# Lists and numbers
# -----------------

# a + (1 + b) == 1 + (a + b)
def ASR(a: Nat, +b: Nat) -> {{Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}}:
  match a:
    case 0n:
      {{==}}
    case 1n+p:
      {cong('Nat', 'Nat', 'y => 1n+y', 'Nat.add(p, 1n+b)', '1n+Nat.add(p, b)', 'ASR(p, b)')}

# (a + x) + (512 + q) == (a + (x + 512)) + q
def ASC4(+a: Nat, +x: Nat, +q: Nat) -> {{Nat.add(Nat.add(a, x), Nat.add(512n, q)) == Nat.add(Nat.add(a, Nat.add(x, 512n)), q) : Nat}}:
  {tr('Nat', 'Nat.add(Nat.add(a, x), Nat.add(512n, q))', 'Nat.add(a, Nat.add(x, Nat.add(512n, q)))', 'Nat.add(Nat.add(a, Nat.add(x, 512n)), q)', 'Arr.C4.Nat.add_assoc(a, x, Nat.add(512n, q))',
      tr('Nat', 'Nat.add(a, Nat.add(x, Nat.add(512n, q)))', 'Nat.add(a, Nat.add(Nat.add(x, 512n), q))', 'Nat.add(Nat.add(a, Nat.add(x, 512n)), q)',
         cong('Nat', 'Nat', 'y => Nat.add(a, y)', 'Nat.add(x, Nat.add(512n, q))', 'Nat.add(Nat.add(x, 512n), q)', sym('Nat', 'Nat.add(Nat.add(x, 512n), q)', 'Nat.add(x, Nat.add(512n, q))', 'Arr.C4.Nat.add_assoc(x, 512n, q)')),
         sym('Nat', 'Nat.add(Nat.add(a, Nat.add(x, 512n)), q)', 'Nat.add(a, Nat.add(Nat.add(x, 512n), q))', 'Arr.C4.Nat.add_assoc(a, Nat.add(x, 512n), q)')))}

# k <= |xs|: k + |drop(xs, k)| == |xs|
def KDL(xs: {LU}, k: Nat, +h: {NLT(ln('xs'), 'k')}) -> {{Nat.add(k, {ln(drop('xs', 'k'))}) == {ln('xs')} : Nat}}:
  match xs k:
    case Nil{{}} 0n:
      {{==}}
    case Nil{{}} 1n+p:
      Arr.C1.Bool.clash.tf({{Nat.add(1n+p, {ln(drop('[]', '1n+p'))}) == {ln('[]')} : Nat}}, h)
    case Con{{y, ys}} 0n:
      {{==}}
    case Con{{y, ys}} 1n+p:
      {cong('Nat', 'Nat', 'w => 1n+w', f"Nat.add(p, {ln(drop('ys', 'p'))})", ln('ys'), 'KDL(ys, p, h)')}

# drop(xs, k) == Y, Y not empty: k + |Y| == |xs|
def KDLE(xs: {LU}, k: Nat, +Y: {LU}, +e: {{{drop('xs', 'k')} == Y : {LU}}}, +hp: {LT('0n', ln('Y'))}) -> {{Nat.add(k, {ln('Y')}) == {ln('xs')} : Nat}}:
  match xs k:
    case Nil{{}} 0n:
      {cong(LU, 'Nat', 'w => List.length(&2, U32, w)', 'Y', '[]', sym(LU, '[]', 'Y', 'e'))}
    case Nil{{}} 1n+p:
      +e0 = {cong(LU, 'Nat', 'w => List.length(&2, U32, w)', 'Y', '[]', sym(LU, '[]', 'Y', 'e'))}
      +hb = {tr('Bool', 'True{}', 'Nat.is_lt(0n, List.length(&2, U32, Y))', 'False{}', sym('Bool', 'Nat.is_lt(0n, List.length(&2, U32, Y))', 'True{}', 'hp'), cong('Nat', 'Bool', 'w => Nat.is_lt(0n, w)', 'List.length(&2, U32, Y)', '0n', 'e0'))}
      Arr.C1.Bool.clash.tf({{Nat.add(1n+p, {ln('Y')}) == {ln('[]')} : Nat}}, hb)
    case Con{{y, ys}} 0n:
      {cong(LU, 'Nat', 'w => List.length(&2, U32, w)', 'Y', 'Con{y, ys}', sym(LU, 'Con{y, ys}', 'Y', 'e'))}
    case Con{{y, ys}} 1n+p:
      {cong('Nat', 'Nat', 'w => 1n+w', f"Nat.add(p, {ln('Y')})", ln('ys'), 'KDLE(ys, p, Y, e, hp)')}

# |H| == k: drop(H ++ Y, k) == Y
def DROPH(+H: {LU}, +Y: {LU}, +k: Nat, +hl: {{{ln('H')} == k : Nat}}) -> {{{drop('BL.app(H, Y)', 'k')} == Y : {LU}}}:
  {tr(LU, drop('BL.app(H, Y)', 'k'), drop('List.append(&2, U32, H, Y)', 'k'), 'Y', cong(LU, LU, 'w => ' + drop('w', 'k'), 'BL.app(H, Y)', 'List.append(&2, U32, H, Y)', 'RL49.APL(H, Y)'),
      tr(LU, drop('List.append(&2, U32, H, Y)', 'k'), drop('List.append(&2, U32, H, Y)', ln('H')), 'Y', cong('Nat', LU, 'w => ' + drop('List.append(&2, U32, H, Y)', 'w'), 'k', ln('H'), sym('Nat', ln('H'), 'k', 'hl')), 'RL48.DRAPP(H, Y)'))}

# |member block ++ Q| == 512 + |Q|
def LMQ(+h: Hd.Mh, +Q: {LU}) -> {{{ln(SMQ)} == Nat.add(512n, {ln('Q')}) : Nat}}:
  {tr('Nat', ln(SMQ), ln(f'List.append(&2, U32, {SM}, Q)'), f"Nat.add(512n, {ln('Q')})", cong(LU, 'Nat', 'w => List.length(&2, U32, w)', SMQ, f'List.append(&2, U32, {SM}, Q)', f'RL49.APL({SM}, Q)'),
      tr('Nat', ln(f'List.append(&2, U32, {SM}, Q)'), f"Nat.add({ln(SM)}, {ln('Q')})", f"Nat.add(512n, {ln('Q')})", f'RL38.LEN_APP({SM}, Q)',
         cong('Nat', 'Nat', f"w => Nat.add(w, {ln('Q')})", ln(SM), '512n', 'RP7.LBM(h)')))}
""")

# HS1: the stream past the x block
BR = "U.bsd_recs(UT.spec_of(h))"
REP = f"List.replicate(U32, U.pad512(List.length(&2, U32, {BR})), 0)"
BMB = "U.bsd_mblock(UT.spec_of(h))"
YB = f"BL.app({BR}, BL.app({REP}, BL.app({BMB}, Q)))"
XB = f"U.bsd_xblock(UT.spec_of(h), {BR})"
HQ = "BL.app(BL.str_bytes(Hd.head(h)), Q)"
TAIL = tr(LU, YB, f"BL.app({BR}, {RSTR})", S1,
          cong(LU, LU, f"w => BL.app({BR}, BL.app({REP}, BL.app(w, Q)))", BMB, SM, sym(LU, SM, BMB, "RP7A.MBm(h, N, eN, ok, U, eU)")),
          tr(LU, f"BL.app({BR}, {RSTR})", f"BL.app({SR}, {RSTR})", S1,
             cong(LU, LU, f"w => BL.app(w, {RSTR})", BR, SR, sym(LU, SR, BR, "RP7A.RECSm(h, N, eN, ok)")), f"RL49.APL({SR}, {RSTR})"))
KB = f"Nat.add({bn('b')}, {tn('t')})"
a = [drop('D', f"Nat.add({bn('b')}, {tn(T1)})"), drop('D', f"Nat.add({bn('b')}, Nat.add({tn('t')}, 512n))"), drop('D', f"Nat.add({KB}, 512n)"),
     drop(drop('D', KB), '512n'), drop(HQ, '512n'), drop(f"BL.app({XB}, {YB})", '512n'), YB, S1]
pf = [cong('Nat', LU, f"w => {drop('D', f'Nat.add({bn(chr(98))}, w)')}", tn(T1), f"Nat.add({tn('t')}, 512n)", "RP7A.EAK(t, n, 512, hf, hN)"),
      cong('Nat', LU, f"w => {drop('D', 'w')}", f"Nat.add({bn('b')}, Nat.add({tn('t')}, 512n))", f"Nat.add({KB}, 512n)", sym('Nat', f"Nat.add({KB}, 512n)", f"Nat.add({bn('b')}, Nat.add({tn('t')}, 512n))", f"Arr.C4.Nat.add_assoc({bn('b')}, {tn('t')}, 512n)")),
      sym(LU, drop(drop('D', KB), '512n'), drop('D', f"Nat.add({KB}, 512n)"), f"RL43.DD(D, {KB}, 512n)"),
      cong(LU, LU, f"w => {drop('w', '512n')}", drop('D', KB), HQ, "hS"),
      cong(LU, LU, f"w => {drop('w', '512n')}", HQ, f"BL.app({XB}, {YB})", "RP7A.HDEC(h, N, eN, ok, he, Q)"),
      f"DROPH({XB}, {YB}, 512n, H1.XBL(UT.spec_of(h), {BR}))",
      TAIL]
body = pf[-1]
for i in range(len(pf) - 2, -1, -1):
    body = tr(LU, a[i], a[i + 1], S1, pf[i], body)
Pr(f"""# the stream past the x block: recs ++ pad ++ member block ++ Q
def HS1(+D: {LU}, +b: U64.U64, +t: U32, +n: U32, +h: Hd.Mh, +Q: {LU}, +N: Nat, +eN: {{1n+Lk.Bd(14n) == N : Nat}}, +ok: {{UT.h_okn(N, h) == True{{}} : Bool}}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}},
    +he: {{List.is_empty(&2, U32, U.bsd_recs(UT.spec_of(h))) == False{{}} : Bool}}, +hS: {{{drop('D', KB)} == {HQ} : {LU}}}, +hf: {FIT('t', 'n')}, +hN: {HNT('n')})
    -> {{{a[0]} == {S1} : {LU}}}:
  {body}
""")

# HS2: past the padding
K2 = f"Nat.add({bn('b2')}, {tn('t2')})"
X2 = T2P
a2 = [drop('D', f"Nat.add({bn('b2')}, {tn(X2)})"), drop('D', f"Nat.add({bn('b2')}, Nat.add({tn('t2')}, {tn(PAD)}))"), drop('D', f"Nat.add({K2}, {tn(PAD)})"),
      drop(drop('D', K2), tn(PAD)), drop(RSTR, tn(PAD)), SMQ]
pf2 = [cong('Nat', LU, f"w => {drop('D', 'Nat.add(U64.to_nat(b2), w)')}", tn(X2), f"Nat.add({tn('t2')}, {tn(PAD)})", "ea"),
       cong('Nat', LU, f"w => {drop('D', 'w')}", f"Nat.add({bn('b2')}, Nat.add({tn('t2')}, {tn(PAD)}))", f"Nat.add({K2}, {tn(PAD)})", sym('Nat', f"Nat.add({K2}, {tn(PAD)})", f"Nat.add({bn('b2')}, Nat.add({tn('t2')}, {tn(PAD)}))", f"Arr.C4.Nat.add_assoc({bn('b2')}, {tn('t2')}, {tn(PAD)})")),
       sym(LU, drop(drop('D', K2), tn(PAD)), drop('D', f"Nat.add({K2}, {tn(PAD)})"), f"RL43.DD(D, {K2}, {tn(PAD)})"),
       cong(LU, LU, f"w => {drop('w', tn(PAD))}", drop('D', K2), RSTR, "hS2"),
       f"RP7A.PDROP(h, {SMQ}, {PAD}, RP7A.PADEQ(h, N, eN, ok, mok))"]
body = pf2[-1]
for i in range(len(pf2) - 2, -1, -1):
    body = tr(LU, a2[i], a2[i + 1], SMQ, pf2[i], body)
Pr(f"""# the stream past the padding: member block ++ Q
def HS2(+D: {LU}, +b2: U64.U64, +t2: U32, +h: Hd.Mh, +Q: {LU}, +N: Nat, +eN: {{1n+Lk.Bd(14n) == N : Nat}}, +ok: {{UT.h_okn(N, h) == True{{}} : Bool}}, +mok: {{RX0.mok(h) == True{{}} : Bool}},
    +hS2: {{{drop('D', K2)} == {RSTR} : {LU}}}, +ea: {{{tn(X2)} == Nat.add({tn('t2')}, {tn(PAD)}) : Nat}})
    -> {{{a2[0]} == {SMQ} : {LU}}}:
  {body}
""")

# HQ3: past the member block
K3 = f"Nat.add({bn('b3')}, {tn('t3')})"
a3 = [drop('D', f"Nat.add({bn('b3')}, Nat.add({tn('t3')}, 512n))"), drop('D', f"Nat.add({K3}, 512n)"), drop(drop('D', K3), '512n'), drop(SMQ, '512n'), 'Q']
pf3 = [cong('Nat', LU, f"w => {drop('D', 'w')}", f"Nat.add({bn('b3')}, Nat.add({tn('t3')}, 512n))", f"Nat.add({K3}, 512n)", sym('Nat', f"Nat.add({K3}, 512n)", f"Nat.add({bn('b3')}, Nat.add({tn('t3')}, 512n))", f"Arr.C4.Nat.add_assoc({bn('b3')}, {tn('t3')}, 512n)")),
       sym(LU, drop(drop('D', K3), '512n'), drop('D', f"Nat.add({K3}, 512n)"), f"RL43.DD(D, {K3}, 512n)"),
       cong(LU, LU, f"w => {drop('w', '512n')}", drop('D', K3), SMQ, "hD"),
       f"DROPH({SM}, Q, 512n, RP7.LBM(h))"]
body = pf3[-1]
for i in range(len(pf3) - 2, -1, -1):
    body = tr(LU, a3[i], a3[i + 1], 'Q', pf3[i], body)
Pr(f"""# the stream past the member block: Q
def HQ3(+D: {LU}, +b3: U64.U64, +t3: U32, +h: Hd.Mh, +Q: {LU}, +hD: {{{drop('D', K3)} == {SMQ} : {LU}}})
    -> {{{a3[0]} == Q : {LU}}}:
  {body}
""")

# HF3: the member block held
SMN = "Pk.lenn(BL.str_bytes(Hd.m_block(h)))"
Pr(f"""# the member block held: room, or the input's end (rl49 FIT_ROOM / FIT_EOF)
def HF3(e3: Bool, +T3: Arr.D.BT, +t3: U32, +n3: U32, +D: {LU}, +b3: U64.U64, +h: Hd.Mh, +Q: {LU},
    +hJ3: {{List.drop(&2, U32, List.append(&2, U32, SK1.LA(T3, U32.to_nat(n3), 0n), RL43.bin(D, b3, n3)), U32.to_nat(t3)) == {SMQ} : {LU}}},
    he3: RL45.eofok(e3, RL43.bin(D, b3, n3)), rd3: RL48.RDYH(e3, t3, n3)) -> Pair({FIT('t3', 'n3')}, RL48.RDYH(e3, t3, n3)):
  match e3:
    case True{{}}:
      +hx = RL49.FIT_EOF(T3, t3, n3, RL43.bin(D, b3, n3), {SMQ}, {SM}, Q, hJ3, he3, {{==}}, RP7.LBMP(h))
      ({tr('Bool', f"Nat.is_lt({tn('n3')}, Nat.add({tn('t3')}, 512n))", f"Nat.is_lt({tn('n3')}, Nat.add({tn('t3')}, {SMN}))", 'False{}',
          cong('Nat', 'Bool', f"w => Nat.is_lt({tn('n3')}, Nat.add({tn('t3')}, w))", '512n', SMN,
               sym('Nat', SMN, '512n', tr('Nat', SMN, ln(SM), '512n', f'RL49.LL({SM})', 'RP7.LBM(h)'))), 'hx')}, Unit{{}})
    case False{{}}:
      +r : {{RL48.hroom(t3, n3) == True{{}} : Bool}} = rd3
      (RL49.FITLE({tn('t3')}, {tn('n3')}, 512n, U32.to_nat(32768), RL49.FIT_ROOM(t3, n3, r), {{==}}), r)
""")

# cost lemmas
Pr(f"""# (6 + K) + A < P: (2 + K) + A < P (RS's hL)
def HL6(+K: Nat, +A: Nat, +P: Nat, +h: {LT('Nat.add(6n+K, A)', 'P')}) -> {LT('Nat.add(2n+K, A)', 'P')}:
  Nt.lt.addr(4n, Nat.add(2n+K, A), P, h)

# (6 + K) + A < P0, P0 <= K + P2: A < P2 (MHEADZ's hP)
def HPA(+K: Nat, +A: Nat, +P0: Nat, +P2: Nat, +h: {LT('Nat.add(6n+K, A)', 'P0')}, +r1: {LT('P0', '1n+Nat.add(K, P2)')}) -> {LT('A', 'P2')}:
  +s1 = Nt.lt.le(P0, Nat.add(6n+K, A), Nat.add(K, P2), h, r1)
  +s2 = Nt.lt.addr(6n, Nat.add(K, A), Nat.add(K, P2), s1)
  Nt.lt.addl.inv(K, A, P2, s2)

# P0 <= K + P2, P2 <= (c3 + c3) + l3, l3 <= 1 + lf: P0 < 1 + ((6 + K) + ((c3 + c3) + lf))
def FINZ(+K: Nat, +P0: Nat, +P2: Nat, +cc: Nat, +l3: Nat, +lf: Nat, +r1: {LT('P0', '1n+Nat.add(K, P2)')}, +r3: {LT('P2', '1n+Nat.add(cc, l3)')}, +r4: {LT('l3', '1n+(1n+lf)')})
    -> {LT('P0', '1n+Nat.add(6n+K, Nat.add(cc, lf))')}:
  +W = Nat.add(K, Nat.add(cc, lf))
  +u1 = Nt.add.le.r(cc, l3, 1n+lf, r4)
  +u3 = Nt.le.rwb(Nat.add(cc, l3), Nat.add(cc, 1n+lf), 1n+Nat.add(cc, lf), ASR(cc, lf), u1)
  +u4 = Nt.le.trans(P2, Nat.add(cc, l3), 1n+Nat.add(cc, lf), r3, u3)
  +u5 = Nt.add.le.r(K, P2, 1n+Nat.add(cc, lf), u4)
  +u6 = Nt.le.rwb(Nat.add(K, P2), Nat.add(K, 1n+Nat.add(cc, lf)), 1n+W, ASR(K, Nat.add(cc, lf)), u5)
  +u7 = Nt.le.trans(P0, Nat.add(K, P2), 1n+W, r1, u6)
  Nt.lt.succ(P0, 6n+W, Nt.LTLE(P0, 2n+W, 6n+W, u7, Nt.le.addl2(4n, 2n+W)))
""")

# ------------------------------------------------------------------ the stages
# SZ6: RDYW's end; GOCZ; the result
C6 = Ctx([p for p in RUN.ps if p[0] not in ("g", "rs", "mhz")])
C6.add("e1", f"{{Nat.add(Nat.add({bn('b')}, {tn(T1)}), {ln(S1)}) == {ln('D')} : Nat}}").add("hN", HNT("n"))
C6.add("C1", "Nat").add("f2", "Nat").add("o2", "U64.U64").add("t2", "U32").add("b2", "U64.U64").add("c2", "Nat")
C6.add("se1", SE("C1", START, mt(go("f2", "o2", WM(XH, T2P), "T2x", "gs2x", "n2x", "eof2x"))), "")
C6.add("r1", LT(P0, f"1n+Nat.add({K5}, {P('c2', 'f2', 'o2')})"))
C6.add("C3", "Nat").add("f3", "Nat").add("o3", "U64.U64").add("T3", "Arr.D.BT").add("t3", "U32").add("n3", "U32").add("e3", "Bool").add("gs3", "Rr.Gs", "")
C6.add("b3", "U64.U64").add("c3", "Nat")
C6.add("se3", SE("C3", mt(go("f2", "o2", WM(XH, T2P), "T2x", "gs2x", "n2x", "eof2x")), mt(go("f3", "o3", WM(XH, "t3"), "T3", "gs3", "n3", "e3"))), "")
C6.add("rd3", "RL48.RDYH(e3, t3, n3)", "").add("qb3", "Nat").add("eqb3", f"{{{bn('b3')} == RL41.dd(qb3) : Nat}}").add("qt3", "Nat").add("eqt3", f"{{{tn('t3')} == RL41.dd(qt3) : Nat}}")
C6.add("r3", LT(P('c2', 'f2', 'o2'), f"1n+{P('c3', 'f3', 'o3')}"))
C6.add("hD3", f"{{{drop('D', K3)} == {SMQ} : {LU}}}")
C6.add("hJ3", f"{{List.drop(&2, U32, List.append(&2, U32, SK1.LA(T3, U32.to_nat(n3), 0n), RL43.bin(D, b3, n3)), U32.to_nat(t3)) == {SMQ} : {LU}}}")
C6.add("hN3", HNT("n3")).add("g3", GQ("T3", "n3", "e3", "gs3", "b3", "c3"), "")
C6.ps = [p for p in C6.ps if p[0] != "rd3"]
C6.add("fr", f"Pair({FIT('t3', 'n3')}, RL48.RDYH(e3, t3, n3))", "")
# the stage-2 window names (fixed by RS's result) are passed as parameters too
C6.ps = [p for p in C6.ps]
pre2 = [("T2x", "Arr.D.BT", "+"), ("n2x", "U32", "+"), ("eof2x", "Bool", "+"), ("gs2x", "Rr.Gs", "")]
idx = [i for i, p in enumerate(C6.ps) if p[0] == "se1"][0]
C6.ps[idx:idx] = pre2
C6.mode('gs', '-').mode('gs2x', '-')

Y3a = mt(f"Tar.pl_go(1n+fc, oc2, {win(WM(XH, 't3'), 'T3', 'gs3', 'n3', 'e3')}, x, v)")
Y3b = mt(XQE("T3", "gs3", "n3", "e3", "fc", "oc2", "t3"))
Y2 = mt(go("f3", "o3", WM(XH, "t3"), "T3", "gs3", "n3", "e3"))
Y1 = mt(go("f2", "o2", WM(XH, T2P), "T2x", "gs2x", "n2x", "eof2x"))
GOC = ("PZ6.GOCZ(h, Q, T3, t3, n3, b3, e3, gs3, ip, x, v, fc, oc2, D, N, eN, ok, mok, hm, kb, hon, hg, U, eU, he, rd3, hf3, hJ3, hN3, qt3, eqt3)")
SE4 = f"XG4.SEY(c4, {Y2}, {Y3a}, {Y3b}, {cong('Tar.Go', 'Tar.Mt', 'w => Tar.m_turn(w, ' + MW + ')', 'Tar.pl_go(1n+fc, oc2, ' + win(WM(XH, 't3'), 'T3', 'gs3', 'n3', 'e3') + ', x, v)', XQE('T3', 'gs3', 'n3', 'e3', 'fc', 'oc2', 't3'), GOC)}, se4)"
SEALL = f"XG4.SEC(C1, Nat.add(C3, c4), {START}, {Y1}, {Y3b}, se1, XG4.SEC(C3, c4, {Y1}, {Y2}, {Y3b}, se3, {SE4}))"
FIN = f"FINZ({K5}, {P0}, {P('c2', 'f2', 'o2')}, Nat.add(c3, c3), {lw('f3', 'o3')}, {lw('fc', 'oc2')}, r1, r3, r4)"
RES = (f"(Nat.add(C1, Nat.add(C3, c4)), (fc, (oc2, (T3, (n3, (e3, (gs3, (b3, (c3, (t3, ({GK}, ({KV}, ({SEALL}, (g3, (HQ3(D, b3, t3, h, Q, hD3), (hf3, ((qb3, eqb3), ((qt3, eqt3), {FIN}))))))))))))))))))")
Pr(f"""# The stages
# ----------

# SZ6: RDYW's end; the member block begun (pz6 GOCZ); the result
def SZ6({C6.sig()}, y: XG10.RDYW.t(f3, o3, {WM(XH, 't3')}, Arr.AR.toArr(T3), {src('gs3', 'n3', 'e3')}, x, v, {OS}, {WN})) -> {PXGT('RP7.pc(h)')}:
  match fr:
    case (+hf3, rd3):
      match y:
        case (+c4, y1):
          match y1:
            case (+fc, y2):
              match y2:
                case (+oc2, y3):
                  match y3:
                    case (se4, +r4):
                      {RES}
""")

# SZ5: GLK at the ready look; the block held; kz; RDYW
C5 = C6.copy()
C5.ps = [p for p in C5.ps if p[0] not in ("hJ3", "hN3", "g3", "fr")]
C5.add("rd3", "RL48.RDYH(e3, t3, n3)", "")
C5.add("hP", LT(AT, P('c2', 'f2', 'o2')))
J3 = f"XG8.GLT(ks, z, D, T3, t3, n3, e3, gs3, b3, c3)"
args6 = C6.args()[:-len(', fr')] + ', HF3(e3, T3, t3, n3, D, b3, h, Q, hJ3, he3, rd3)'
Pr(f"""# SZ5: GLK at MHEADZ's ready look; the block held; kz (xg11 LWB); RDYW
def SZ5({C5.sig()}, gl: {J3}) -> {PXGT('RP7.pc(h)')}:
  match gl:
    case (j3, gl1):
      match gl1:
        case (+hm3, g3):
          match j3:
            case (+hp3, j31):
              match j31:
                case (+hJ3x, j32):
                  match j32:
                    case (+hN3, j33):
                      match j33:
                        case (+hB3, j34):
                          match j34:
                            case (j3q, he3):
                              +hJ3 = {tr(LU, f"List.drop(&2, U32, List.append(&2, U32, SK1.LA(T3, U32.to_nat(n3), 0n), RL43.bin(D, b3, n3)), U32.to_nat(t3))", drop('D', K3), SMQ, 'hJ3x', 'hD3')}
                              +kz = RL60.KZ(f3, o3, 0n, XG11.LWB({lw('f3', 'o3')}, c3, {BM}, 1n, XG26F({BM}, {P('c2', 'f2', 'o2')}, {P('c3', 'f3', 'o3')}, hP, r3), hm3))
                              SZ6({args6}, XG10.RDYW(f3, o3, {WM(XH, 't3')}, Arr.AR.toArr(T3), {src('gs3', 'n3', 'e3')}, x, v, {OS}, {WN}, kz))
""")
PRE5 = """# xg26 FP2 (copied: xg26 is not imported)
def XG26F(+B: Nat, +P: Nat, +P2: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(B, B), 1n+B), P) == True{} : Bool}, +hp: {Nat.is_lt(P, 1n+P2) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(B, B), 1n), P2) == True{} : Bool}:
  +x1 = Nt.add.le.r(Nat.add(B, B), 1n, 1n+B, Nt.le.addr(1n, B))
  Nt.LTLE(Nat.add(Nat.add(B, B), 1n), P, P2, Nt.le.lt(Nat.add(Nat.add(B, B), 1n), Nat.add(Nat.add(B, B), 1n+B), P, x1, h), hp)
"""
out.insert(len(out) - 2, PRE5)

# SZ4: HZTM taken apart; GLK
C4 = C5.copy()
C4.ps = [p for p in C4.ps if p[0] not in ("C3", "f3", "o3", "T3", "t3", "n3", "e3", "gs3", "b3", "c3", "se3", "rd3", "qb3", "eqb3", "qt3", "eqt3", "r3", "hD3")]
C4.add("hS3", f"{{{drop('D', f'Nat.add({bn(chr(98) + chr(50))}, {tn(X2)})')} == {SMQ} : {LU}}}")
HZ = (f"PZ0A.HZTM(f2, o2, {T2P}, T2x, n2x, eof2x, gs2x, b2, c2, {XF}, ks, ip, x, v, {OS}, {WN.replace('inp, out', 'inp, z, D, out')})")
args5 = C5.args()
Pr(f"""# SZ4: MHEADZ's end taken apart; GLK at its look
def SZ4({C4.sig()}, mh: {HZ}) -> {PXGT('RP7.pc(h)')}:
  match mh:
    case (+C3, m0):
      match m0:
        case (+f3, m1):
          match m1:
            case (+o3, m2):
              match m2:
                case (+T3, m3):
                  match m3:
                    case (+t3, m4):
                      match m4:
                        case (+n3, m5):
                          match m5:
                            case (+e3, m6):
                              match m6:
                                case (gs3, m7):
                                  match m7:
                                    case (+b3, m8):
                                      match m8:
                                        case (+c3, m9):
                                          match m9:
                                            case (se3, m10):
                                              match m10:
                                                case (g3, m11):
                                                  match m11:
                                                    case (rd3, m12):
                                                      match m12:
                                                        case (+eb3, m13):
                                                          match m13:
                                                            case (hq3, m14):
                                                              match hq3:
                                                                case (+qb3, +eqb3):
                                                                  match m14:
                                                                    case (ht3, +r3):
                                                                      match ht3:
                                                                        case (+qt3, +eqt3):
                                                                          +hD3 = {tr(LU, drop('D', K3), drop('D', f'Nat.add({bn("b2")}, {tn(X2)})'), SMQ, cong('Nat', LU, 'w => ' + drop('D', 'w'), K3, f'Nat.add({bn("b2")}, {tn(X2)})', 'eb3'), 'hS3')}
                                                                          SZ5({args5}, XG8.GLK(ks, z, D, gzv, T3, t3, n3, e3, gs3, b3, c3, g3, qb3, eqb3))
""")

# SZ3: GLK at RS's end; past the padding; the block's offset aligned; MHEADZ
X = tn(X2)
DN = f"Nat.add(U64.to_nat({L}), U32.to_nat({PAD}))"
QT2 = f"Nat.sub(Nat.add(Nat.add(qb, Nat.add(128n, q)), Pk.q4({DN})), q2)"
C3c = Ctx([p for p in C4.ps if p[0] not in ("hS3", "hP")])
C3c.mode("gs2x", "")
C3c.add("hS2", f"{{{drop('D', K2)} == {RSTR} : {LU}}}").add("htn2", NLT(tn('n2x'), tn('t2'))).add("q2", "Nat").add("eq2", f"{{{bn('b2')} == RL41.dd(q2) : Nat}}")
LQ = ln('Q')
POS = tr('Bool', f"Nat.is_lt(0n, {ln(SMQ)})", f"Nat.is_lt(0n, Nat.add(512n, {LQ}))", 'True{}', cong('Nat', 'Bool', 'w => Nat.is_lt(0n, w)', ln(SMQ), f"Nat.add(512n, {LQ})", 'LMQ(h, Q)'), '{==}')
KB2 = f"Nat.add({bn('b2')}, {X})"
E3A = tr('Nat', f"Nat.add({KB2}, Nat.add(512n, {LQ}))", f"Nat.add({KB2}, {ln(SMQ)})", ln('D'), cong('Nat', 'Nat', f"w => Nat.add({KB2}, w)", f"Nat.add(512n, {LQ})", ln(SMQ), sym('Nat', ln(SMQ), f"Nat.add(512n, {LQ})", 'LMQ(h, Q)')), 'k3e')
E3 = tr('Nat', f"Nat.add(Nat.add({bn('b2')}, Nat.add({X}, 512n)), {LQ})", f"Nat.add({KB2}, Nat.add(512n, {LQ}))", ln('D'), sym('Nat', f"Nat.add({KB2}, Nat.add(512n, {LQ}))", f"Nat.add(Nat.add({bn('b2')}, Nat.add({X}, 512n)), {LQ})", f"ASC4({bn('b2')}, {X}, {LQ})"), 'e3a')
args4 = C4.args()
Pr(f"""# SZ3: GLK at RS's end; past the padding (rp7a PDROP); t2 + pad aligned (rp7a ALN7); MHEADZ
def SZ3({C3c.sig()}, gl: XG8.GLT(ks, z, D, T2x, t2, n2x, eof2x, gs2x, b2, c2)) -> {PXGT('RP7.pc(h)')}:
  match gl:
    case (j2, gl1):
      match gl1:
        case (+hm2, g2):
          match j2:
            case (+hp2, j21):
              match j21:
                case (+hJ2, j22):
                  match j22:
                    case (+hN2, j23):
                      match j23:
                        case (+hB2, j24):
                          match j24:
                            case (j2q, he2):
                              +ea2 = RP7A.EA(t2, n2x, {PAD}, htn2, hN2, HE.PADL({L}))
                              +hS3 = HS2(D, b2, t2, h, Q, N, eN, ok, mok, hS2, ea2)
                              +k3e = KDLE(D, {KB2}, {SMQ}, hS3, {POS})
                              +e3a = {E3A}
                              +e3 = {E3}
                              +eqt2 = RP7A.ALN7(qb, q, q2, Pk.q4({DN}), {bn('b')}, {tn(T1)}, {tn('t')}, {bn('b2')}, {X}, Nat.add({X}, 512n), {ln(S1)}, {DN}, {LQ}, {ln('D')},
                                eb, RP7A.EAK(t, n, 512, hf, hN), eq, eq2, {{==}}, RP7A.ELS(h, Q, N, eN, ok, mok), RP7A.EPAD({L}), e1, e3)
                              +hA = HPA({K5}, A, {P0}, {P('c2', 'f2', 'o2')}, hc, r1)
                              +hP = Nt.lt.rw({AT}, A, {P('c2', 'f2', 'o2')}, {sym('Nat', 'A', AT, 'eA')}, hA)
                              SZ4({args4}, PZ1.MHEADZ(f2, o2, {T2P}, T2x, n2x, eof2x, gs2x, b2, c2, {XF}, ks, ip, x, v, RP6.oqc(oc), ps, inp, z, D, out, th, tr, ms, log, gzv, hz, hn, hF, hI, g2, q2, eq2, {QT2}, eqt2, hP))
""")

# SZ2: RS's end taken apart
C2c = Ctx([p for p in C6.ps if p[0] in [q[0] for q in RUN.ps] or p[0] in ("e1", "hN")])
RSZ = f"PZ0B.RSZT({KK}, h, {L}, {PAD}, ip, x, v, oc, ps, inp, z, D, out, th, tr, ms, log, {RSTR}, ks, f, o, {T1}, T, n, {FF}, gs, b, c, \"\", Hd.recs(h))"
args3 = C3c.args().replace("T2x", "T2").replace("n2x", "n2").replace("eof2x", "eof2").replace("gs2x", "gs2")
Pr(f"""# SZ2: RS's end taken apart; GLK at its look
def SZ2({C2c.sig()}, rr: {RSZ}) -> {PXGT('RP7.pc(h)')}:
  match rr:
    case (+C1, r0):
      match r0:
        case (+f2, r1x):
          match r1x:
            case (+o2, r2x):
              match r2x:
                case (+T2, r3x):
                  match r3x:
                    case (+t2, r4x):
                      match r4x:
                        case (+n2, r5x):
                          match r5x:
                            case (+eof2, r6x):
                              match r6x:
                                case (gs2, r7x):
                                  match r7x:
                                    case (+b2, r8x):
                                      match r8x:
                                        case (+c2, r9x):
                                          match r9x:
                                            case (se1, r10x):
                                              match r10x:
                                                case (g2, r11x):
                                                  match r11x:
                                                    case (+hS2, r12x):
                                                      match r12x:
                                                        case (+htn2, r13x):
                                                          match r13x:
                                                            case (hq2, +r1):
                                                              match hq2:
                                                                case (+q2, +eq2):
                                                                  SZ3({args3}, XG8.GLK(ks, z, D, gzv, T2, t2, n2, eof2, gs2, b2, c2, g2, q2, eq2))
""")

# SZ1: GLK at the start; RS
C1c = Ctx([p for p in RUN.ps if p[0] != "g"])
K1 = f"Nat.add({bn('b')}, {tn(T1)})"
BND = (f"Nt.le.nlt({K1}, {ln('D')}, Nt.le.trans({K1}, Nat.add({bn('b')}, {tn('n')}), {ln('D')}, "
       f"Nt.add.le.r({bn('b')}, {tn(T1)}, {tn('n')}, Nt.nlt.le({tn(T1)}, {tn('n')}, htn1)), hB))")
E1 = tr('Nat', f"Nat.add({K1}, {ln(S1)})", f"Nat.add({K1}, {ln(drop('D', K1))})", ln('D'),
        cong(LU, 'Nat', f"w => Nat.add({K1}, List.length(&2, U32, w))", S1, drop('D', K1), sym(LU, drop('D', K1), S1, 'hS1')), f"KDL(D, {K1}, {BND})")
args2 = C2c.args()
Pr(f"""# SZ1: GLK at the start; the stream past the x block (HS1); RS (k = kk(h), rest = RSTR)
def SZ1({C1c.sig()}, gl: XG8.GLT(ks, z, D, T, t, n, {FF}, gs, b, c)) -> {PXGT('RP7.pc(h)')}:
  match gl:
    case (j, gl1):
      match gl1:
        case (+hm0, g1):
          match j:
            case (+hp, j1):
              match j1:
                case (+hJ, j2):
                  match j2:
                    case (+hN, j3):
                      match j3:
                        case (+hB, j4):
                          match j4:
                            case (jq, he0):
                              +hS1 = HS1(D, b, t, n, h, Q, N, eN, ok, U, eU, he, hS, hf, hN)
                              +htn1 = RP7A.T5N(t, n, hf, hN)
                              +hl1 = {tr('Nat', bn(L), tn('RP3.XL(h)'), 'String.length(Hd.recs(h))', 'RP7A.FU32(RP3.XL(h))', 'RP3.XLN(h, N, eN, ok, mok)')}
                              +hk = RP7A.NBK(U32.is_lt({T1}, n), Nat.double(String.length(Hd.recs(h))))
                              +hL = HL6({K5}, A, {P0}, hc)
                              +e1 = {E1}
                              SZ2({args2}, PZ4.RSZ({KK}, h, {L}, {PAD}, ip, x, v, oc, ps, inp, z, D, out, th, tr, ms, log, {RSTR}, ks, A, gzv, hz, hn, hF, hI, eA, U, eU,
                                f, o, {T1}, T, n, {FF}, gs, b, c, "", Hd.recs(h), mok, hl1, g1, hS1, htn1, qb, eb, {{==}}, hk, hL))
""")

Pr(f"""# The exit
# --------

# Exported: rp7 SPX's twin over the gzip source
def SPXZ({RUN.sig()}) -> {PXGT('RP7.pc(h)')}:
  SZ1({C1c.args()}, XG8.GLK(ks, z, D, gzv, T, t, n, {FF}, gs, b, c, g, qb, eb))
""")
import re
# a pair's later binder is matched only after its first one: move
# `match gl1/p1` below the first component's match chain
def fixmatch(text):
    L = text.split("\n")
    out = []
    i = 0
    while i < len(L):
        m = re.match(r'^(\s*)match (gl1|p1):$', L[i])
        if m and i + 2 < len(L) and re.match(r'^\s*case \(.*\):$', L[i+1]) and re.match(r'^\s*match \w+:$', L[i+2]):
            c1 = L[i+1].strip()
            m1 = L[i].strip()
            i += 2
            while L[i].strip().startswith("match ") or L[i].strip().startswith("case "):
                out.append(L[i][4:])
                i += 1
            ind = len(L[i]) - len(L[i].lstrip())
            out.append(" " * (ind - 4) + m1)
            out.append(" " * (ind - 2) + c1)
            continue
        out.append(L[i])
        i += 1
    return "\n".join(out)

print(fixmatch("\n".join(out)), end="")
