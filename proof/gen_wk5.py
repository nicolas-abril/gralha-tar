#!/usr/bin/env python3
# python3 proof/gen_wk5.py > proof/wk5.bend
# walk kit, part 5: the member data loop over the archive FILE at ANY sink
# sk (wk0), made from gen_xf10.py (the model's file loop): the windows are
# wk1's, the refills wk4's, the oracle-free helpers xf10's.

FIX = [("fd", "U32"), ("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"),
       ("size", "U64.U64"), ("mtime", "U64.U64"), ("ns", "U32"), ("uname", "String"), ("gname", "String"),
       ("link", "String"), ("maj", "U32"), ("min", "U32"), ("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"),
       ("v", "Bool"), ("sk", "WK0.Sk"), ("inp", "List<&2, U32>"), ("sz", "U64.U64"), ("B", "List<&2, U32>"), ("iF", "Nat"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"),
       ("base", "U64.U64"), ("D", "List<&2, U32>"), ("tr", "List<&2, Ft.Ev>"),
       ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
LU = "List<&2, U32>"
FIXH = [("hd", "{WK0.sfd(sk, fd) == fd : U32}"),
        ("hS", "{U64.to_nat(sz) == List.length(&2, U32, B) : Nat}"),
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


def PS(V):
    return f"sk, {V['D']}"


def START(V):
    return (f"Tar.m_turn(Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WData{{fd, {MH}, {V['left']}, {V['t']}, pad}}, Arr.AR.toArr({V['T']}), "
            f"Tar.CFile{{{V['n']}, {V['base']}, sz, ip}}}}, x, v), WK0.smw(sk, fd, {V['D']}, inp, out, th, {V['tr']}, {V['ms']}, {V['log']}))")


def FINAL(f2, o2, t2, T2, n2, b2, tr2, ms2, log2, DFx="DF"):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WHead{{({t2} + pad : U32)}}, Arr.AR.toArr({T2}), Tar.CFile{{{n2}, {b2}, sz, ip}}}}, x, v), "
            f"WK0.send(sk, fd, {DFx}, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, inp, out, th, {tr2}, {ms2}, {log2}))")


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

P("""# GENERATED by proof/gen_wk5.py (python3 proof/gen_wk5.py > proof/wk5.bend)
# walk kit, part 5: the member data loop over the archive FILE F at ANY
# sink sk (wk0: the model's file, OqM, or tar t's entry log, OqY), proved
# once; xf10 / lf8 are its instances (wkfm, wkfy). wk1's windows, wk4's
# refills, xf10's oracle-free helpers.
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CFile{n, base, sz, ip}, at the sink sk (hd: its descriptor
#     is fd) with D written so far (wk0 smw), the window holding
#     xf7 WJF(.., R ++ rest) of F's bytes B with |R| == left and D ++ R ==
#     DF, reaches the look at the next head WHead{t2 + pad} over a window
#     with WJF(.., rest), the member's data being DF; the model reads the
#     archive's bytes inp == B (hI; ip its descriptor), each refill whole
#     (xf3 FULLR); to_nat(sz) == |B| (hS), m8(B) == B (h8). Measure
#     nb(t < n) + 2 left < k, fuel lw(f, o) > 2 + 5k; it spends < 5k of lw.
#     base stays a multiple of 4 and hna (Bool.or(eof, n == wcap)) holds
#     (aq/ae/na in, aq2/ae2/na2 out; rl46's DLT alignment conjunct, plus
#     hna: a file refill at n moves base by n, a multiple of 4 as wcap is;
#     xf12 NALK after each refill): xf12 SJF_WJF needs them.
#   Cases: left 0 (DONE), all of it in the window (ALL), no room (EMP: wk4
#     EMPTY_FILE, xf7 WJF_IN; the refill at t = n leaves t' = 0 < k:
#     xf10 TLTF), part of it (PRT: wk4 PART_FILE + S_PART + WJF_IN). At the
#     file's end (xf4 eof) the walk never refills (xf10 XE/XP: xf3
#     EOF_FILE, rl38 S_EOF).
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
import ./rl45.bend as RL45
import ./sk1.bend as SK1
import ./xf2.bend as XF2
import ./xf3.bend as XF3
import ./xf4.bend as XF4
import ./xf10.bend as XF10
import ./wk0.bend as WK0
import ./wk1.bend as WK1
import ./wk4.bend as WK4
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

# Measure and fuel
# ----------------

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

def FUEL1(+a: Nat, +b2: Nat, +K: Nat, h: {Nat.is_lt(a, 5n+b2) == True{} : Bool}) -> {Nat.is_lt(a, 5n+Nat.add(K, b2)) == True{} : Bool}:
  Nt.lt.le(5n+b2, a, 5n+Nat.add(K, b2), h, Nt.le.addl(K, b2))

def FUEL2(+a: Nat, +b2: Nat, +X: Nat, h1: {Nat.is_lt(a, 5n+b2) == True{} : Bool}, h2: {Nat.is_lt(b2, X) == True{} : Bool}) -> {Nat.is_lt(a, 5n+X) == True{} : Bool}:
  Arr.BP.lt.trans(a, 5n+b2, 5n+X, h1, h2)

def FUELH(+K: Nat, +a: Nat, +b2: Nat, h1: {Nat.is_lt(7n+K, a) == True{} : Bool}, h2: {Nat.is_lt(a, 5n+b2) == True{} : Bool}) -> {Nat.is_lt(2n+K, b2) == True{} : Bool}:
  Arr.BP.lt.trans(7n+K, a, 5n+b2, h1, h2)

def NZ(L: Nat, h: {Nat.is_eq(L, 0n) == False{} : Bool}) -> {Nat.is_lt(0n, L) == True{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+q:
      {==}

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

# the measure drops when left does (by at least 1), whatever nb is next
def MEAS(b: Bool, +L2: Nat, +L: Nat, +p: Nat, +h1: {Nat.is_lt(L2, L) == True{} : Bool}, +h2: {Nat.is_lt(Nat.double(L), 1n+p) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(nb(b), Nat.double(L2)), p) == True{} : Bool}:
  match b:
    case True{}:
      +h4 = Nt.lt.le(Nat.double(L), 1n+Nat.double(L2), p, Nt.DM(1n+L2, L, h1), h2)
      Arr.BP.lt.trans(Nat.double(L2), 1n+Nat.double(L2), p, Nt.lt.self2(Nat.double(L2)), h4)
    case False{}:
      Nt.lt.le(Nat.double(L), 1n+Nat.double(L2), p, Nt.DM(1n+L2, L, h1), h2)
""")

V = V0()
# DLT and its constructor
P(f"""# The loop's result
# ----------------

def DLT(+k: Nat, {FS}, {var_sig()}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'tr2', 'ms2', 'log2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, XF7.WJF(T2, t2, n2, base2, sz, B, rest), j =>
  Sigma<&1, &1, Nat, aq2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, ae2 =>
  Sigma<&1, &1, {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>>>>

def MKDLT(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64, +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>,
    +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'tr2', 'ms2', 'log2')} : Tar.Mt}},
    j: XF7.WJF(T2, t2, n2, base2, sz, B, rest), +aq2: Nat, +ae2: {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}},
    +na2: {{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {DLTT('k', V)}:
  (C, (f2, (o2, (tr2, (ms2, (log2, (T2, (t2, (n2, (base2, (e, (j, (aq2, (ae2, (na2, fu)))))))))))))))
""")

HL2 = "Nt.le.lt(2n, 2n+k5(1n+p), RL29.lw(f, o), Nt.le.addr(2n, k5(1n+p)), hL)"
K = "U64.clamp(left, Tar.room_at(t, n))"
WB = f"RL33.wb(T, t, {K})"
RNs = "U32.to_nat(Tar.room_at(t, n))"
Ls = "U64.to_nat(left)"
TNs = "U32.to_nat(t)"
NNs = "U32.to_nat(n)"
KNs = f"U32.to_nat({K})"

# ---------------- DONE
WDR = (f"WK1.WDR(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, x, v, {PS(V)}, inp, out, th, tr, ms, log)")
cs = common_sig(V, with_ih=False)
P(f"""# Left 0: the member done
# -----------------------

def DONE.a({cs}, +hz: {{U64.is_zero(left) == True{{}} : Bool}}, r: {WDR}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C", "+f2", "+o2", "+tr2", "+ms2", "+log2", "+e", "+b"], None, 2, "r")
L.extend(body)
I = " " * ind
fin_D = FINAL("f2", "o2", "t", "T", "n", "base", "tr2", "ms2", "log2", DFx="D")
fin_z = FINAL("f2", "o2", "t", "T", "n", "base", "tr2", "ms2", "log2", DFx="z")
fin_DF = FINAL("f2", "o2", "t", "T", "n", "base", "tr2", "ms2", "log2")
P(f"""{I}+eR = RL45.LEN0(R, {Ls}, hR, RL45.ZINV(left, True{{}}, hz))
{I}+eD = Equal.trans({LU}, D, {APP('D', 'R')}, DF, Equal.trans({LU}, D, {APP('D', '[]')}, {APP('D', 'R')}, Equal.sym({LU}, {APP('D', '[]')}, D, RL3.AN(D)), Equal.cong({LU}, {LU}, z => {APP('D', 'z')}, [], R, Equal.sym({LU}, R, [], eR))), hDF)
{I}+E = Equal.trans(Tar.Mt, Tar.m_steps(C, {START(V)}), {fin_D}, {fin_DF}, e, Equal.cong({LU}, Tar.Mt, z => {fin_z}, D, DF, eD))
{I}+hJ0 = Equal.trans({LU}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, rest, hJ, Equal.cong({LU}, {LU}, z => {APP('z', 'rest')}, R, [], eR))
{I}MKDLT(1n+p, {FA}, {args(VN)}, C, f2, o2, tr2, ms2, log2, T, t, n, base, E, XF7.MKWJF(T, t, n, base, sz, B, rest, hp, hJ0, htn, hN, hfw, hl, hbs), aq, ae, na, FUEL1(RL29.lw(f, o), RL29.lw(f2, o2), k5(p), b))
""")
P(f"""def DONE({cs}, +hz: {{U64.is_zero(left) == True{{}} : Bool}}) -> {DLTT('1n+p', V)}:
  DONE.a({common_args(with_ih=False)}, hz, WK1.WIN_DONE(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, {PS(V)}, inp, out, th, tr, ms, log, {{==}}, {HL2}, hz))
""")

# ---------------- ALL
WAR = f"WK1.WAR(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, x, v, sk, D, inp, out, th, tr, ms, log)"
TK = f"(t + {K} : U32)"
SALLT = (f"Sigma<&1, &1, {{{WB} == R : {LU}}}, e => {{{APP(f'RL37.rw(T, {TK}, n)', BIN(V))} == {APP('[]', 'rest')} : {LU}}}>")
HZF = "+hz: {U64.is_zero(left) == False{} : Bool}"
HRT = "+hr: {U32.is_lt(t, n) == True{} : Bool}"
HRF = "+hr: {U32.is_lt(t, n) == False{} : Bool}"
HAF = f"+ha: {{Nat.is_lt({RNs}, {Ls}) == False{{}} : Bool}}"
HAT = f"+ha: {{Nat.is_lt({RNs}, {Ls}) == True{{}} : Bool}}"
UP32 = "Arr.C4.Nat.up(32n, 1n)"
P(f"""# All that is left in the window
# ------------------------------

def ALL.a({cs}, {HZF}, {HRT}, {HAF}, r: {WAR}, s: {SALLT}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C", "+f3", "+o3", "+tr2", "+ms2", "+log2", "+e", "+b"], None, 2, "r")
L.extend(body)
I = " " * ind
P(f"{I}match s:")
P(f"{I}  case (+s1, +s2):")
I = " " * (ind + 4)
D2 = APP("D", WB)
fin_D2 = FINAL("f3", "o3", TK, "T", "n", "base", "tr2", "ms2", "log2", DFx=D2)
fin_z = FINAL("f3", "o3", TK, "T", "n", "base", "tr2", "ms2", "log2", DFx="z")
fin_DF = FINAL("f3", "o3", TK, "T", "n", "base", "tr2", "ms2", "log2")
P(f"""{I}+hm = Nt.le.rw({KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL36.MINLE({Ls}, {RNs}))
{I}+hm2 = Nt.le.rwb({KNs}, {RNs}, Nat.sub({NNs}, {TNs}), RL45.ROOMN(t, n, hr), hm)
{I}+hb = Nt.le.lt(Nat.add({TNs}, {KNs}), Nat.add({TNs}, {RNs}), {UP32}, Nt.add.le.r({TNs}, {KNs}, {RNs}, hm), RL36.RB(t, n))
{I}+ge = Arr.V.Lt.asym({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), True{{}}, RL38.LTU(t, n), hr))
{I}+h6 = Nt.le.rwb(Nat.add({TNs}, {KNs}), Nat.add({TNs}, Nat.sub({NNs}, {TNs})), {NNs}, RL36.ADDSUB({TNs}, {NNs}, ge), Nt.add.le.r({TNs}, {KNs}, Nat.sub({NNs}, {TNs}), hm2))
{I}+h7 = Nt.le.flip(Nat.add({TNs}, {KNs}), {NNs}, h6)
{I}+htn2 = Equal.trans(Bool, Nat.is_lt({NNs}, U32.to_nat({TK})), Nat.is_lt({NNs}, Nat.add({TNs}, {KNs})), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({NNs}, z), U32.to_nat({TK}), Nat.add({TNs}, {KNs}), Arr.BP.U.add(t, {K}, hb)), h7)
{I}+eD = Equal.trans({LU}, {D2}, {APP('D', 'R')}, DF, Equal.cong({LU}, {LU}, z => {APP('D', 'z')}, {WB}, R, s1), hDF)
{I}+E = Equal.trans(Tar.Mt, Tar.m_steps(C, {START(V)}), {fin_D2}, {fin_DF}, e, Equal.cong({LU}, Tar.Mt, z => {fin_z}, {D2}, DF, eD))
{I}MKDLT(1n+p, {FA}, {args(VN)}, C, f3, o3, tr2, ms2, log2, T, {TK}, n, base, E, XF7.MKWJF(T, {TK}, n, base, sz, B, rest, hp, s2, htn2, hN, hfw, hl, hbs), aq, ae, na, FUEL1(RL29.lw(f, o), RL29.lw(f3, o3), k5(p), b))
""")
P(f"""def ALL({cs}, {HZF}, {HRT}, {HAF}) -> {DLTT('1n+p', V)}:
  +hle = Nt.nlt.le({Ls}, {RNs}, ha)
  +hm = Nt.le.rw({KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL36.MINLE({Ls}, {RNs}))
  +hm2 = Nt.le.rwb({KNs}, {RNs}, Nat.sub({NNs}, {TNs}), RL45.ROOMN(t, n, hr), hm)
  +hk2 = Nt.le.flip({KNs}, Nat.sub({NNs}, {TNs}), hm2)
  +hb = Nt.le.lt(Nat.add({TNs}, {KNs}), Nat.add({TNs}, {RNs}), {UP32}, Nt.add.le.r({TNs}, {KNs}, {RNs}, hm), RL36.RB(t, n))
  +ek = Equal.trans(Nat, {KNs}, Nat.min({Ls}, {RNs}), {Ls}, RL35.CLAMP(left, Tar.room_at(t, n)), RL35.MLE({Ls}, {RNs}, hle))
  +hRK = Equal.trans(Nat, List.length(&2, U32, R), {Ls}, {KNs}, hR, Equal.sym(Nat, {KNs}, {Ls}, ek))
  ALL.a({common_args(with_ih=False)}, hz, hr, ha,
    WK1.WIN_ALL(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, sk, D, inp, out, th, tr, ms, log, {{==}}, hd, {HL2}, hz, hle),
    RL38.S_ALL(T, t, n, {K}, {BIN(V)}, R, rest, hJ, hk2, hb, hRK))
""")

# ---------------- the generic composition with the hypothesis
V2 = {a: a + "2" for a in VN}
V2s = ", ".join(f"+{a}2: {t}" for a, t in VAR)
P(f"""# A window then the rest of the loop
# ----------------------------------

def H(+p: Nat, {FS}, {var_sig()}, {V2s}, +C: Nat,
    +er: {{Tar.m_steps(C, {START(V)}) == {START(V2)} : Tar.Mt}},
    +b: {{Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{{}} : Bool}},
    q: {DLTT('p', V2)}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C2", "+f3", "+o3", "+tr3", "+ms3", "+log3", "+T3", "+t3", "+n3", "+base3", "+e3", "j", "+aq3", "+ae3", "+na3", "+fu"], None, 2, "q")
L.extend(body)
I = " " * ind
fin3 = FINAL("f3", "o3", "t3", "T3", "n3", "base3", "tr3", "ms3", "log3")
P(f"""{I}+E = RL36.COMP(C, C2, {START(V)}, {START(V2)}, {fin3}, RL29.MS_ADD(C, C2, {START(V)}), er, e3)
{I}MKDLT(1n+p, {FA}, {args(VN)}, Nat.add(C, C2), f3, o3, tr3, ms3, log3, T3, t3, n3, base3, E, j, aq3, ae3, na3, FUEL2(RL29.lw(f, o), RL29.lw(f2, o2), Nat.add(k5(p), RL29.lw(f3, o3)), b, fu))
""")

# ---------------- EMPTY
TP = "(t - XF2.ssf(sz, base, t) : U32)"
TTP = "XF2.ntf(18n, Tar.wcap(), T, B, sz, base, t)"
NP = "XF2.kf(Tar.wcap(), sz, base, t)"
BP_ = "XF2.b2f(sz, base, t)"
VE = V0(t=TP, T=TTP, n=NP, base=BP_)
VEf = dict(VE, f="f2", o="o2")
EOFT = "{XF4.eof(sz, base, n) == True{} : Bool}"
EOFF_ = "+he: {XF4.eof(sz, base, n) == False{} : Bool}"
def GZ(z):
    return f"Nat.is_lt(U32.to_nat(({z} - XF2.ssf(sz, base, {z}) : U32)), U32.to_nat(XF2.kf(Tar.wcap(), sz, base, {z})))"
P(f"""# No room: the refill, then room
# ------------------------------

# at the file's end with no room, R is empty: left 0
def XE(-A: Type, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +B: {LU}, +R: {LU}, +rest: {LU}, +left: U64.U64,
    +hJ: {HJ(V)}, +he: {{{BIN(V)} == [] : {LU}}}, {HRF}, +hR: {HR(V)}, {HZF}) -> A:
  +h0 = Equal.trans({LU}, {APP(RW(V), '[]')}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, Equal.cong({LU}, {LU}, z => {APP(RW(V), 'z')}, [], {BIN(V)}, Equal.sym({LU}, {BIN(V)}, [], he)), hJ)
  +s = RL38.S_EOF(T, t, n, R, rest, h0)
  +e0 = RL38.SUB0({NNs}, {TNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), False{{}}, RL38.LTU(t, n), hr))
  +s2 = Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, R)), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, List.length(&2, U32, R)), 0n, Nat.sub({NNs}, {TNs}), Equal.sym(Nat, Nat.sub({NNs}, {TNs}), 0n, e0)), s)
  +z2 = Equal.trans(Bool, Nat.is_eq({Ls}, 0n), Nat.is_eq(List.length(&2, U32, R), 0n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), {Ls}, List.length(&2, U32, R), Equal.sym(Nat, List.length(&2, U32, R), {Ls}, hR)), RL45.Z0(List.length(&2, U32, R), s2))
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{{}}, U64.is_zero(left), True{{}}, Equal.sym(Bool, U64.is_zero(left), False{{}}, hz), RL35.ZV(left, True{{}}, z2)))

def SUBSELF(n: Nat) -> {{Nat.sub(n, n) == 0n : Nat}}:
  match n:
    case 0n:
      {{==}}
    case 1n+q:
      SUBSELF(q)

# not at the file's end, the refill at s = n skips the window and reads >= 1 byte: t' = 0 < k
def TLTN(+n: U32, +sz: U64.U64, +base: U64.U64, +hbs: {HBS(V)}, {EOFF_}) -> {{{GZ('n')} == True{{}} : Bool}}:
  +N = U32.to_nat(n)
  +SS = U32.to_nat(XF2.ssf(sz, base, n))
  +K = U32.to_nat(XF2.kf(Tar.wcap(), sz, base, n))
  +TZ = U32.to_nat((n - XF2.ssf(sz, base, n) : U32))
  +e1 = Arr.BP.U.sub(n, XF2.ssf(sz, base, n), XF6.SS_S(sz, base, n, hbs))
  +e2 = Equal.trans(Nat, TZ, Nat.sub(N, SS), 0n, e1, Equal.trans(Nat, Nat.sub(N, SS), Nat.sub(N, N), 0n, Equal.cong(Nat, Nat, z => Nat.sub(N, z), SS, N, XF3.SSN(sz, base, n, hbs, he)), SUBSELF(N)))
  Equal.trans(Bool, Nat.is_lt(TZ, K), Nat.is_lt(0n, K), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), TZ, 0n, e2), XF7.POSF(sz, base, n, hbs, he))

# with no room (t = n) the same at s = t
def TLTF(+t: U32, +n: U32, +sz: U64.U64, +base: U64.U64, +hbs: {HBS(V)}, {EOFF_}, {HRF}, +htn: {HTN(V)}) -> {{{GZ('t')} == True{{}} : Bool}}:
  +eTN = Nt.antisym({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), False{{}}, RL38.LTU(t, n), hr), htn)
  Equal.trans(Bool, {GZ('t')}, {GZ('n')}, True{{}}, Equal.cong(U32, Bool, z => {GZ('z')}, t, n, Nt.uinj(t, n, eTN)), TLTN(n, sz, base, hbs, he))

# not at the file's end, hna (generic in the cap c): the window is c bytes
def NW(+c: U32, +sz: U64.U64, +base: U64.U64, +n: U32, {EOFF_}, +na: {{Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, c)) == True{{}} : Bool}}) -> {{n == c : U32}}:
  +h = Equal.trans(Bool, U32.is_eq(n, c), Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, c)), True{{}},
    Equal.sym(Bool, Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, c)), U32.is_eq(n, c), Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(n, c)), XF4.eof(sz, base, n), False{{}}, he)), na)
  Nt.ueq(n, c, h)

# wcap is a multiple of 4
def WAL() -> {{U32.to_nat(Tar.wcap()) == RL41.dd({WQ}) : Nat}}:
  Equal.trans(Nat, U32.to_nat(Tar.wcap()), U32.to_nat((Tar.wcap() .&. 4294967292 : U32)), RL41.dd({WQ}),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Tar.wcap(), (Tar.wcap() .&. 4294967292 : U32), {{==}}), RL42.MASK(Tar.wcap()))

# the refill at s = n not at the file's end: base' = base + c, aligned (c == dd(W))
def FAL(+c: U32, +W: Nat, +eW: {{U32.to_nat(c) == RL41.dd(W) : Nat}}, +sz: U64.U64, +base: U64.U64, +n: U32, +hbs: {HBS(V)}, {EOFF_}, +aq: Nat, +ae: {HAE(V)},
    +na: {{Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, c)) == True{{}} : Bool}})
    -> {{U64.to_nat(XF2.b2f(sz, base, n)) == RL41.dd(Nat.add(aq, W)) : Nat}}:
  +BS = U64.to_nat(base)
  +SS = U32.to_nat(XF2.ssf(sz, base, n))
  +N = U32.to_nat(n)
  +en = Equal.trans(Nat, N, U32.to_nat(c), RL41.dd(W), Equal.cong(U32, Nat, z => U32.to_nat(z), n, c, NW(c, sz, base, n, he, na)), eW)
  Equal.trans(Nat, U64.to_nat(XF2.b2f(sz, base, n)), Nat.add(BS, SS), RL41.dd(Nat.add(aq, W)), XF3.B2V(sz, base, n, hbs),
    Equal.trans(Nat, Nat.add(BS, SS), Nat.add(BS, N), RL41.dd(Nat.add(aq, W)), Equal.cong(Nat, Nat, z => Nat.add(BS, z), SS, N, XF3.SSN(sz, base, n, hbs, he)),
      Equal.trans(Nat, Nat.add(BS, N), Nat.add(RL41.dd(aq), N), RL41.dd(Nat.add(aq, W)), Equal.cong(Nat, Nat, z => Nat.add(z, N), BS, RL41.dd(aq), ae),
        Equal.trans(Nat, Nat.add(RL41.dd(aq), N), Nat.add(RL41.dd(aq), RL41.dd(W)), RL41.dd(Nat.add(aq, W)), Equal.cong(Nat, Nat, z => Nat.add(RL41.dd(aq), z), N, RL41.dd(W), en),
          Equal.sym(Nat, RL41.dd(Nat.add(aq, W)), Nat.add(RL41.dd(aq), RL41.dd(W)), Nt.DDA(aq, W))))))

# the same at s = t (no room: t = n)
def FALT(+c: U32, +W: Nat, +eW: {{U32.to_nat(c) == RL41.dd(W) : Nat}}, +t: U32, +n: U32, +sz: U64.U64, +base: U64.U64, +hbs: {HBS(V)}, {EOFF_}, {HRF}, +htn: {HTN(V)}, +aq: Nat, +ae: {HAE(V)},
    +na: {{Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, c)) == True{{}} : Bool}})
    -> {{U64.to_nat(XF2.b2f(sz, base, t)) == RL41.dd(Nat.add(aq, W)) : Nat}}:
  +eTN = Nt.antisym({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), False{{}}, RL38.LTU(t, n), hr), htn)
  Equal.trans(Nat, U64.to_nat(XF2.b2f(sz, base, t)), U64.to_nat(XF2.b2f(sz, base, n)), RL41.dd(Nat.add(aq, W)),
    Equal.cong(U32, Nat, z => U64.to_nat(XF2.b2f(sz, base, z)), t, n, Nt.uinj(t, n, eTN)), FAL(c, W, eW, sz, base, n, hbs, he, aq, ae, na))
""")

csF = common_sig(V)
ERT = f"WK4.ERT(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log, B)"
P(f"""def EMP.f({csF}, {HZF}, {HRF}, {EOFF_}, r: {ERT}, wj: {WJT(VE, APP('R', 'rest'))}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C", "+f2", "+o2", "+er", "+b"], None, 2, "r")
L.extend(body)
body2, ind2 = nest(["+hp2", "+hJ2", "+htn2", "+hN2", "+hfw2", "+hl2", "+hbs2"], None, ind, "wj")
L.extend(body2)
I = " " * ind2
DL_ = f"Nat.double({Ls})"
P(f"""{I}+hT = TLTF(t, n, sz, base, hbs, he, hr, htn)
{I}+hU = Equal.trans(Bool, U32.is_lt({TP}, {NP}), Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), True{{}}, Equal.sym(Bool, Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), U32.is_lt({TP}, {NP}), RL38.LTU({TP}, {NP})), hT)
{I}+hk0 = Equal.trans(Bool, Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p), Nat.is_lt(Nat.add(nb(U32.is_lt(t, n)), {DL_}), 1n+p), True{{}},
{I}  Equal.cong(Bool, Bool, z => Nat.is_lt(Nat.add(nb(z), {DL_}), 1n+p), False{{}}, U32.is_lt(t, n), Equal.sym(Bool, U32.is_lt(t, n), False{{}}, hr)), hk)
{I}+hk2 = Equal.trans(Bool, Nat.is_lt(Nat.add(nb(U32.is_lt({TP}, {NP})), {DL_}), p), Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p), True{{}},
{I}  Equal.cong(Bool, Bool, z => Nat.is_lt(Nat.add(nb(z), {DL_}), p), U32.is_lt({TP}, {NP}), True{{}}, hU), hk0)
{I}+hL2 = FUELH(k5(p), RL29.lw(f, o), RL29.lw(f2, o2), hL, b)
{I}H(p, {FA}, {args(VN, V)}, {args(VN, VEf)}, C, er, b,
{I}  ih(f2, o2, left, {TP}, {TTP}, {NP}, {BP_}, D, tr, ms, log, R, XF7.MKWJF({TTP}, {TP}, {NP}, {BP_}, sz, B, {APP('R', 'rest')}, hp2, hJ2, htn2, hN2, hfw2, hl2, hbs2),
{I}    Nat.add(aq, {WQ}), FALT(Tar.wcap(), {WQ}, WAL(), t, n, sz, base, hbs, he, hr, htn, aq, ae, na), XF12.NALK(Tar.wcap(), sz, base, t, hbs), hR, hDF, hk2, hL2))
""")
cse = common_sig(V)
P(f"""def EMP.e({cse}, {HZF}, {HRF}, e: Bool, +he: {{XF4.eof(sz, base, n) == e : Bool}}) -> {DLTT('1n+p', V)}:
  match e:
    case True{{}}:
      XE({DLTT('1n+p', V)}, T, t, n, base, B, R, rest, left, hJ, XF3.EOF_FILE(sz, base, n, B, hS, hbs, he), hr, hR, hz)
    case False{{}}:
      EMP.f({common_args()}, hz, hr, he,
        WK4.EMPTY_FILE(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log, {HL2}, hz, hr, he, B, {HFDW(V, 't')}),
        XF7.WJF_IN(T, t, n, base, sz, B, {APP('R', 'rest')}, hS, h8, XF7.MKWJF(T, t, n, base, sz, B, {APP('R', 'rest')}, hp, hJ, htn, hN, hfw, hl, hbs)))
""")

# ---------------- PART
DROP = f"List.drop(&2, U32, R, {KNs})"
TPn = "(n - XF2.ssf(sz, base, n) : U32)"
TTPn = "XF2.ntf(18n, Tar.wcap(), T, B, sz, base, n)"
NPn = "XF2.kf(Tar.wcap(), sz, base, n)"
BPn = "XF2.b2f(sz, base, n)"
LP = f"U64.sub_u32(left, {K})"
VP = V0(f="f3", o="o3", left=LP, t=TPn, T=TTPn, n=NPn, base=BPn, D=D2, tr="tr2", ms="ms2", log="log2")
PRT = f"WK4.PRT(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, sk, D, inp, out, th, tr, ms, log, B)"
SPT = f"Sigma<&1, &1, {{R == {APP(WB, DROP)} : {LU}}}, e => {{{BIN(V)} == {APP(DROP, 'rest')} : {LU}}}>"
P(f"""# Part of it: the window's room written, the refill
# -------------------------------------------------

# at the file's end the window holds all of R: room < left is impossible
def XP(-A: Type, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +B: {LU}, +R: {LU}, +rest: {LU}, +left: U64.U64,
    +hJ: {HJ(V)}, +he: {{{BIN(V)} == [] : {LU}}}, {HRT}, {HAT}, +hR: {HR(V)}) -> A:
  +h0 = Equal.trans({LU}, {APP(RW(V), '[]')}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, Equal.cong({LU}, {LU}, z => {APP(RW(V), 'z')}, [], {BIN(V)}, Equal.sym({LU}, {BIN(V)}, [], he)), hJ)
  +s = RL38.S_EOF(T, t, n, R, rest, h0)
  +s2 = Equal.trans(Bool, Nat.is_lt({RNs}, {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)), False{{}},
    Equal.trans(Bool, Nat.is_lt({RNs}, {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, {Ls}), {RNs}, Nat.sub({NNs}, {TNs}), RL45.ROOMN(t, n, hr)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub({NNs}, {TNs}), z), {Ls}, List.length(&2, U32, R), Equal.sym(Nat, List.length(&2, U32, R), {Ls}, hR))), s)
  Arr.C1.Bool.clash.tf(A, Equal.trans(Bool, True{{}}, Nat.is_lt({RNs}, {Ls}), False{{}}, Equal.sym(Bool, Nat.is_lt({RNs}, {Ls}), True{{}}, ha), s2))

def PRT.f({csF}, {HZF}, {HRT}, {HAT}, {EOFF_}, r: {PRT}, s: {SPT}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C", "+f3", "+o3", "+tr2", "+ms2", "+log2", "+er", "+b"], None, 2, "r")
L.extend(body)
P(" " * ind + "match s:")
P(" " * ind + "  case (+c1, +c2):")
I = " " * (ind + 4)
LPN = f"U64.to_nat({LP})"
P(f"""{I}+ek = Equal.trans(Nat, {KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL35.MGE({Ls}, {RNs}, Arr.V.Lt.asym({RNs}, {Ls}, ha)))
{I}+eKN = Equal.trans(Nat, {KNs}, {RNs}, Nat.sub({NNs}, {TNs}), ek, RL45.ROOMN(t, n, hr))
{I}+hKpos = Equal.trans(Bool, Nat.is_lt(0n, {KNs}), Nat.is_lt(0n, Nat.sub({NNs}, {TNs})), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), {KNs}, Nat.sub({NNs}, {TNs}), eKN),
{I}  RL45.SPOS({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), True{{}}, RL38.LTU(t, n), hr)))
{I}+hLK = Equal.trans(Bool, Nat.is_lt({Ls}, {KNs}), Nat.is_lt({Ls}, {RNs}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({Ls}, z), {KNs}, {RNs}, ek), Arr.V.Lt.asym({RNs}, {Ls}, ha))
{I}+eL2 = UP.SUBU32LE(left, {K}, hLK)
{I}+hR2 = Equal.trans(Nat, List.length(&2, U32, {DROP}), Nat.sub(List.length(&2, U32, R), {KNs}), {LPN}, RL45.DROPLEN(R, {KNs}),
{I}  Equal.trans(Nat, Nat.sub(List.length(&2, U32, R), {KNs}), Nat.sub({Ls}, {KNs}), {LPN}, Equal.cong(Nat, Nat, z => Nat.sub(z, {KNs}), List.length(&2, U32, R), {Ls}, hR), Equal.sym(Nat, {LPN}, Nat.sub({Ls}, {KNs}), eL2)))
{I}+hDF2 = Equal.trans({LU}, {APP(D2, DROP)}, {APP('D', APP(WB, DROP))}, DF, RL3.AA(D, {WB}, {DROP}),
{I}  Equal.trans({LU}, {APP('D', APP(WB, DROP))}, {APP('D', 'R')}, DF, Equal.cong({LU}, {LU}, z => {APP('D', 'z')}, {APP(WB, DROP)}, R, Equal.sym({LU}, R, {APP(WB, DROP)}, c1)), hDF))
{I}+hL2 = FUELH(k5(p), RL29.lw(f, o), RL29.lw(f3, o3), hL, b)
{I}+hlt2 = Equal.trans(Bool, Nat.is_lt({LPN}, {Ls}), Nat.is_lt(Nat.sub({Ls}, {KNs}), {Ls}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {Ls}), {LPN}, Nat.sub({Ls}, {KNs}), eL2), SUBLT({Ls}, {KNs}, hKpos, hLK))
{I}+hdl = Equal.trans(Bool, Nat.is_lt(Nat.add(nb(True{{}}), Nat.double({Ls})), 1n+p), Nat.is_lt(Nat.add(nb(U32.is_lt(t, n)), Nat.double({Ls})), 1n+p), True{{}},
{I}  Equal.cong(Bool, Bool, z => Nat.is_lt(Nat.add(nb(z), Nat.double({Ls})), 1n+p), True{{}}, U32.is_lt(t, n), Equal.sym(Bool, U32.is_lt(t, n), True{{}}, hr)), hk)
{I}+hk2 = MEAS(U32.is_lt({TPn}, {NPn}), {LPN}, {Ls}, p, hlt2, hdl)
{I}+hJn = Equal.trans({LU}, {APP('RL37.rw(T, n, n)', BIN(V))}, {BIN(V)}, {APP(DROP, 'rest')}, Equal.cong({LU}, {LU}, z => {APP('z', BIN(V))}, RL37.rw(T, n, n), [], RL37.RW_END(T, n)), c2)
{I}H(p, {FA}, {args(VN, V)}, {args(VN, VP)}, C, er, b,
{I}  ih(f3, o3, {LP}, {TPn}, {TTPn}, {NPn}, {BPn}, {D2}, tr2, ms2, log2, {DROP},
{I}    XF7.WJF_IN(T, n, n, base, sz, B, {APP(DROP, 'rest')}, hS, h8, XF7.MKWJF(T, n, n, base, sz, B, {APP(DROP, 'rest')}, hp, hJn, Pk.lt.irrefl({NNs}), hN, hfw, hl, hbs)),
{I}    Nat.add(aq, {WQ}), FAL(Tar.wcap(), {WQ}, WAL(), sz, base, n, hbs, he, aq, ae, na), XF12.NALK(Tar.wcap(), sz, base, n, hbs),
{I}    hR2, hDF2, hk2, hL2))
""")
VD2 = V0(D=D2)
P(f"""def PRT.e({cse}, {HZF}, {HRT}, {HAT}, e: Bool, +he: {{XF4.eof(sz, base, n) == e : Bool}}) -> {DLTT('1n+p', V)}:
  match e:
    case True{{}}:
      XP({DLTT('1n+p', V)}, T, t, n, base, B, R, rest, left, hJ, XF3.EOF_FILE(sz, base, n, B, hS, hbs, he), hr, ha, hR)
    case False{{}}:
      +ek = Equal.trans(Nat, {KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL35.MGE({Ls}, {RNs}, Arr.V.Lt.asym({RNs}, {Ls}, ha)))
      +eKN = Equal.trans(Nat, {KNs}, {RNs}, Nat.sub({NNs}, {TNs}), ek, RL45.ROOMN(t, n, hr))
      +hRK = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, R), {KNs}), Nat.is_lt({Ls}, {KNs}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {KNs}), List.length(&2, U32, R), {Ls}, hR),
        Equal.trans(Bool, Nat.is_lt({Ls}, {KNs}), Nat.is_lt({Ls}, {RNs}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({Ls}, z), {KNs}, {RNs}, ek), Arr.V.Lt.asym({RNs}, {Ls}, ha)))
      PRT.f({common_args()}, hz, hr, ha, he,
        WK4.PART_FILE(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, sk, D, inp, out, th, tr, ms, log, hd, {HL2}, hz, hr, ha, he, B, {HFDW(VD2, 'n')}),
        RL38.S_PART(T, t, n, {K}, {BIN(V)}, R, rest, hJ, hr, eKN, hRK))
""")


# ---------------- dispatch
P(f"""# The case split
# --------------

def D.a({common_sig(V)}, {HZF}, {HRT}, a: Bool, +ha: {{Nat.is_lt({RNs}, {Ls}) == a : Bool}}) -> {DLTT('1n+p', V)}:
  match a:
    case False{{}}:
      ALL({common_args(with_ih=False)}, hz, hr, ha)
    case True{{}}:
      PRT.e({common_args()}, hz, hr, ha, XF4.eof(sz, base, n), {{==}})

def D.r({common_sig(V)}, {HZF}, r: Bool, +hr: {{U32.is_lt(t, n) == r : Bool}}) -> {DLTT('1n+p', V)}:
  match r:
    case False{{}}:
      EMP.e({common_args()}, hz, hr, XF4.eof(sz, base, n), {{==}})
    case True{{}}:
      D.a({common_args()}, hz, hr, Nat.is_lt({RNs}, {Ls}), {{==}})

def D.z({common_sig(V)}, z: Bool, +hz: {{U64.is_zero(left) == z : Bool}}) -> {DLTT('1n+p', V)}:
  match z:
    case True{{}}:
      DONE({common_args(with_ih=False)}, hz)
    case False{{}}:
      D.r({common_args()}, hz, U32.is_lt(t, n), {{==}})

def DLS(+p: Nat, {FS}, {var_sig()}, +R: {LU}, {HS}, hW: {WJT(V, APP('R', 'rest'))}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+hp", "+hJ", "+htn", "+hN", "+hfw", "+hl", "+hbs"], None, 2, "hW")
L.extend(body)
I = " " * ind
P(f"{I}D.z({common_args()}, U64.is_zero(left), {{==}})")
P("")
lam = " => ".join(["+" + a for a in VN] + ["+R", "hW", "+aq", "+ae", "+na", "+hR", "+hDF", "+hk", "+hL"])
P(f"""# The loop
# --------

def DL(k: Nat, {FS}, {var_sig()}, +R: {LU}, {HS}, hW: {WJT(V, APP('R', 'rest'))}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, 'k')}, +hL: {HL(V, 'k')}) -> {DLTT('k', V)}:
  match k:
    case 0n:
      Nt.lt0.no({DLTT('0n', V)}, Nat.add(nb(U32.is_lt(t, n)), Nat.double({Ls})), hk)
    case 1n+(+p):
      DLS(p, {FA}, {args(VN)}, R, {HA}, hW, aq, ae, na, hR, hDF, hk, hL, {lam} => DL(p, {FA}, {args(VN)}, R, {HA}, hW, aq, ae, na, hR, hDF, hk, hL))
""")

import re
# the oracle-free helpers are xf10's: drop their defs (and their comments), call XF10's
SHARED = ["k5", "nb", "FUEL1", "FUEL2", "FUELH", "NZ", "SPOSR", "LTADD", "SUBLT", "MEAS", "XE", "SUBSELF", "TLTN", "TLTF", "NW", "WAL", "FAL", "FALT", "XP"]
out = "\n".join(L)
chunks = re.split(r"(?m)^(?=def |# )", out)
keep = []
for j, c in enumerate(chunks):
    m = re.match(r"def ([\w.]+)\(", c)
    if m and m.group(1) in SHARED:
        continue
    if c.startswith("# ") and not re.match(r"# [^\n]*\n# --", c) and j + 1 < len(chunks):
        m2 = re.match(r"def ([\w.]+)\(", chunks[j + 1])
        if m2 and m2.group(1) in SHARED:
            continue
    keep.append(c)
out = "".join(keep)
out = out.replace("# Measure and fuel\n# ----------------\n\n", "").replace("# Measure and fuel\n", "")
lines = out.split("\n")
for h in SHARED:
    lines = [l if l.startswith("#") else re.sub(r"(?<![\w.])%s\(" % h, "XF10.%s(" % h, l) for l in lines]
out = "\n".join(lines)
out = re.sub(r"\n{3,}", "\n\n", out)
print(out)
