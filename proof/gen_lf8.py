#!/usr/bin/env python3
# python3 proof/gen_lf8.py > proof/lf8.bend
# tar t of an archive FILE, layer 8: the member data loop's result type over
# the file under OqY (the Mw is ls6's mwl: the log head's data D moves,
# nothing else). The loop itself is wk5's (walk kit), at the sink SkY in
# wkfy.

FIX = [("fd", "U32"), ("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"),
       ("size", "U64.U64"), ("mtime", "U64.U64"), ("ns", "U32"), ("uname", "String"), ("gname", "String"),
       ("link", "String"), ("maj", "U32"), ("min", "U32"), ("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"),
       ("v", "Bool"), ("ky", "U32"), ("ps", "M.Ps"), ("Ee", "Fs.Xe"), ("Lg", "List<&2, Fs.Xe>"), ("inp", "List<&2, U32>"), ("sz", "U64.U64"), ("B", "List<&2, U32>"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"),
       ("base", "U64.U64"), ("D", "List<&2, U32>")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
LU = "List<&2, U32>"
FIXH = [("hS", "{U64.to_nat(sz) == List.length(&2, U32, B) : Nat}"),
        ("h8", "{RL40.m8(B) == B : List<&2, U32>}"),
        ("hI", "{inp == B : List<&2, U32>}")]
HN_ = [a for a, _ in FIXH]
MH = "RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)"
MHA = "path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min"
FD = "U32.to_nat(fd)"


def V0(**k):
    d = {a: a for a in VN}
    d.update(k)
    return d


def sig(pairs, nonplus=()):
    return ", ".join(("" if a in nonplus else "+") + a + ": " + t for a, t in pairs)


def var_sig(V=None, drop=(), nonplus=()):
    return sig([(a, t) for a, t in VAR if a not in drop], nonplus)


def args(names, V=None):
    V = V or {}
    return ", ".join(V.get(a, a) for a in names)


FS = sig(FIX)
FA = args(FN)
HS = sig(FIXH)
HA = args(HN_)


LOG = "Con{Tar.xe_data(Ee, D), Lg}"


def START(V):
    return (f"Tar.m_turn(Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WData{{fd, {MH}, {V['left']}, {V['t']}, pad}}, Arr.AR.toArr({V['T']}), "
            f"Tar.CFile{{{V['n']}, {V['base']}, sz, ip}}}}, x, v), L6.mwl(ky, ps, Ee, Lg, {V['D']}, inp, out, th, tr, ms))")


def FINAL(f2, o2, t2, T2, n2, b2, DFx="DF"):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WHead{{({t2} + pad : U32)}}, Arr.AR.toArr({T2}), Tar.CFile{{{n2}, {b2}, sz, ip}}}}, x, v), "
            f"L6.mwl(ky, ps, Ee, Lg, {DFx}, inp, out, th, tr, ms))")


def BIN(V):
    return f"RL43.bin(B, {V['base']}, {V['n']})"


def RW(V):
    return f"RL37.rw({V['T']}, {V['t']}, {V['n']})"


def APP(a, b):
    return f"List.append(&2, U32, {a}, {b})"


def HP(V): return f"{{Arr.AR.perf(18n, {V['T']}) == True{{}} : Bool}}"
def HJ(V, R="R"): return f"{{{APP(RW(V), BIN(V))} == {APP(R, 'rest')} : {LU}}}"
def HTN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), U32.to_nat({V['t']})) == False{{}} : Bool}}"
def HNN(V): return f"{{Nat.is_lt(U32.to_nat({V['n']}), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}"
def HB(V): return f"{{Nat.is_lt(Nat.add(U64.to_nat({V['base']}), U32.to_nat({V['n']})), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}}"
def HE(V): return f"RL45.eofok({V['eof']}, {BIN(V)})"
def HR(V, R="R"): return f"{{List.length(&2, U32, {R}) == U64.to_nat({V['left']}) : Nat}}"
def HDF(V, R="R"): return f"{{{APP(V['D'], R)} == DF : {LU}}}"
def HK(V, k): return f"{{Nat.is_lt(Nat.add(nb(U32.is_lt({V['t']}, {V['n']})), Nat.double(U64.to_nat({V['left']}))), {k}) == True{{}} : Bool}}"
def HL(V, k): return f"{{Nat.is_lt(2n+k5({k}), RL29.lw({V['f']}, {V['o']})) == True{{}} : Bool}}"
def WJT(V, S): return f"XF7.WJF({V['T']}, {V['t']}, {V['n']}, {V['base']}, sz, B, {S})"
def HFW(V): return f"{{SK1.LA({V['T']}, U32.to_nat({V['n']}), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat({V['base']})), U32.to_nat({V['n']})) : {LU}}}"
def HLF(V): return f"{{Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat({V['base']})), U32.to_nat({V['n']})) == False{{}} : Bool}}"
def HBS(V): return f"{{Nat.is_lt(U64.to_nat(sz), U64.to_nat({V['base']})) == False{{}} : Bool}}"
def HAE(V, q="aq"): return f"{{U64.to_nat({V['base']}) == RL41.dd({q}) : Nat}}"
def HNA(V): return f"{{Bool.or(XF4.eof(sz, {V['base']}, {V['n']}), U32.is_eq({V['n']}, Tar.wcap())) == True{{}} : Bool}}"
WQ = "Pk.q4(U32.to_nat(Tar.wcap()))"
def HFDW(V, S): return f"hI, XF3.FULLR(Tar.wcap(), B, sz, {V['base']}, {S}, Arr.C4.Nat.up(32n, 1n), {{==}}, hS, hbs)"


def DLTT(k, V):
    return f"DLT({k}, {FA}, {args(VN, V)})"


def IHT(p):
    bs = " -> ".join(f"@+{a}: {t}" for a, t in VAR)
    V = V0()
    return (f"{bs} -> @+R: {LU} -> @hW: {WJT(V, APP('R', 'rest'))} -> @+aq: Nat -> @+ae: {HAE(V)} -> @+na: {HNA(V)} -> @+hR: {HR(V)} -> @+hDF: {HDF(V)} -> "
            f"@+hk: {HK(V, p)} -> @+hL: {HL(V, p)} -> {DLTT(p, V)}")


# common parameters of a case helper at k = 1 + p (the window facts split out)
def common_sig(V, eof_nonplus=False, drop_eof=False, with_he=True, with_ih=True):
    drop = ("eof",) if drop_eof else ()
    s = f"+p: Nat, {FS}, {var_sig(drop=drop, nonplus=('eof',) if eof_nonplus else ())}, +R: {LU}, {HS}, "
    s += f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hfw: {HFW(V)}, +hl: {HLF(V)}, +hbs: {HBS(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, "
    s += f"+hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}"
    if with_ih:
        s += f", ih: {IHT('p')}"
    return s


def common_args(V=None, drop_eof=False, with_he=True, with_ih=True):
    V = V or V0()
    names = [a for a in VN if not (drop_eof and a == "eof")]
    s = f"p, {FA}, {args(names, V)}, R, {HA}, hp, hJ, htn, hN, hfw, hl, hbs, aq, ae, na, "
    s += "hR, hDF, hk, hL"
    if with_ih:
        s += ", ih"
    return s


def nest(name_list, last, indent, scrut):
    # match scrut: case (+a, r1): match r1: ... innermost (a, b) ; returns (text, indent)
    out = []
    cur = scrut
    ind = indent
    for k, nm in enumerate(name_list[:-2]):
        out.append(" " * ind + f"match {cur}:")
        out.append(" " * (ind + 2) + f"case ({nm}, {cur}_{k}):")
        cur = f"{cur}_{k}"
        ind += 4
    out.append(" " * ind + f"match {cur}:")
    out.append(" " * (ind + 2) + f"case ({name_list[-2]}, {name_list[-1]}):")
    ind += 4
    return out, ind


L = []
P = L.append

P("""# GENERATED by proof/gen_lf8.py (python3 proof/gen_lf8.py > proof/lf8.bend)
# tar t of an archive FILE, layer 8: the member data loop's result type over
# the file (CFile) under OqY, to the member's end: xf10's twin with ls8's Mw (ls6's
# mwl(ky, ps, Ee, Lg, D, ..): the log head xe_data(Ee, D) holds the data
# written so far; only D moves).
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CFile{n, base, sz, ip} with D written so far, the window
#     holding xf7 WJF(.., R ++ rest) of the file's bytes B with |R| == left
#     and D ++ R == DF, reaches the look at the next head WHead{t2 + pad}
#     over a window with WJF(.., rest), the log head xe_data(Ee, DF); the
#     machine reads the archive's bytes inp == B (hI), each refill whole
#     (xf3 FULLR); to_nat(sz) == |B| (hS), m8(B) == B (h8). Measure
#     nb(t < n) + 2 left < k, fuel lw(f, o) > 2 + 5k; it spends < 5k of lw.
#     base stays a multiple of 4 and hna holds (aq/ae/na in, aq2/ae2/na2 out).
#   The loop is proved once, at any oracle: wk5's DL (walk kit); wkfy's DL
#     is this statement, wk5's at the sink SkY. Kept here: DLT / MKDLT.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl3.bend as RL3
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./ls6.bend as L6
import ./ls8.bend as L8
import ./rl45.bend as RL45
import ./sk1.bend as SK1
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ./xf4.bend as XF4
import ./xf6.bend as XF6
import ./xf7.bend as XF7
import ./xf12.bend as XF12
import ./rl41.bend as RL41
import ../hdr.bend as Hs
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

""")

V = V0()
# DLT and its constructor
P(f"""# The loop's result
# ----------------

def DLT(+k: Nat, {FS}, {var_sig()}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, XF7.WJF(T2, t2, n2, base2, sz, B, rest), j =>
  Sigma<&1, &1, Nat, aq2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, ae2 =>
  Sigma<&1, &1, {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>

def MKDLT(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64,
    +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2')} : Tar.Mt}},
    j: XF7.WJF(T2, t2, n2, base2, sz, B, rest), +aq2: Nat, +ae2: {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}},
    +na2: {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {DLTT('k', V)}:
  (C, (f2, (o2, (T2, (t2, (n2, (base2, (e, (j, (aq2, (ae2, (na2, fu))))))))))))
""")

import re as _re
_o = "\n".join(L)
_o = _re.sub(r"(?<![\w.])(k5|nb)\(", r"L8.\1(", _o)
print(_o)
