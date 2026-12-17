#!/usr/bin/env python3
# python3 proof/gen_wk3.py > proof/wk3.bend
# walk kit, part 3: the stdin member data loop at ANY sink s (wk0), by
# induction on a bound k for the measure nb(t < n) + 2 left; made from
# gen_rl46.py (the model's loop): the windows are wk1's, the refills wk2's,
# the oracle-free helpers (k5, nb, fuel, XE/TLT/XP) rl46's. One def DL
# recursing on k; the cases are helpers that take the induction hypothesis
# ih (continuation style).

FIX = [("fd", "U32"), ("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"),
       ("size", "U64.U64"), ("mtime", "U64.U64"), ("ns", "U32"), ("uname", "String"), ("gname", "String"),
       ("link", "String"), ("maj", "U32"), ("min", "U32"), ("pad", "U32"), ("ip", "String"), ("x", "Tar.Xs"),
       ("v", "Bool"), ("sk", "WK0.Sk"), ("inp", "List<&2, U32>"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"),
       ("base", "U64.U64"), ("eof", "Bool"), ("D", "List<&2, U32>"), ("tr", "List<&2, Ft.Ev>"),
       ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
LU = "List<&2, U32>"
FIXH = [("hd", "{WK0.sfd(sk, fd) == fd : U32}"),
        ("hI", "{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}"),
        ("h8", "{RL40.m8(inp) == inp : List<&2, U32>}")]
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
            f"Tar.CIn{{{V['n']}, {V['base']}, {V['eof']}, ip}}}}, x, v), WK0.smw(sk, fd, {V['D']}, inp, out, th, {V['tr']}, {V['ms']}, {V['log']}))")


def FINAL(f2, o2, t2, T2, n2, b2, e2, tr2, ms2, log2, DFx="DF"):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WHead{{({t2} + pad : U32)}}, Arr.AR.toArr({T2}), Tar.CIn{{{n2}, {b2}, {e2}, ip}}}}, x, v), "
            f"WK0.send(sk, fd, {DFx}, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, inp, out, th, {tr2}, {ms2}, {log2}))")


def BIN(V):
    return f"RL43.bin(inp, {V['base']}, {V['n']})"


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
def HNA(V): return f"{{Bool.or({V['eof']}, U32.is_eq({V['n']}, Tar.wcap())) == True{{}} : Bool}}"
def HAE(V, q="aq"): return f"{{U64.to_nat({V['base']}) == RL41.dd({q}) : Nat}}"
def WJT(V, S): return f"RL45.WJ({V['T']}, {V['t']}, {V['n']}, {V['base']}, {V['eof']}, inp, {S})"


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
    s += f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hB: {HB(V)}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, "
    if with_he:
        s += f"he: {HE(V)}, "
    s += f"+hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}"
    if with_ih:
        s += f", ih: {IHT('p')}"
    return s


def common_args(V=None, drop_eof=False, with_he=True, with_ih=True):
    V = V or V0()
    names = [a for a in VN if not (drop_eof and a == "eof")]
    s = f"p, {FA}, {args(names, V)}, R, {HA}, hp, hJ, htn, hN, hB, aq, ae, na, "
    if with_he:
        s += "he, "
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

P("""# GENERATED by proof/gen_wk3.py (python3 proof/gen_wk3.py > proof/wk3.bend)
# walk kit, part 3: the member data loop over the standard input, to the
# member's end, at ANY sink s (wk0: the model's file, OqM, or tar t's
# entry log, OqY), proved once; rl46 / ls8 are its instances (wkm, wky).
# wk1's windows, wk2's refills, rl38's stream facts, rl45's window
# invariant WJ.
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CIn{n, base, eof, ip}, at the sink s (hd: its descriptor
#     is fd) with D written so far (wk0 smw), the window holding
#     WJ(.., R ++ rest) with |R| == left and D ++ R == DF, reaches the look
#     at the next head WHead{t2 + pad} over a window with WJ(.., rest), the
#     data written being DF (then QFMeta + QClose: wk0 send); measure
#     nb(t < n) + 2 left < k, fuel lw(f, o) > 2 + 5k; it spends < 5k of lw.
#     base stays a multiple of 4 (aq/ae: to_nat base == dd(aq) in, the
#     same for base2 out, via rl48 SJ_AL at each refill): rl48 SJ_WJ needs it.
#     na2 = or(eof2, n2 == wcap) out (na in; rl54 NAB at each refill).
#   Cases (helpers, the induction hypothesis ih passed in): left 0 (DONE,
#     wk1 WIN_DONE), all of it in the window (ALL, WIN_ALL + rl38 S_ALL),
#     no room (EMP: wk2 EMPTY_IN, rl45 WJ_IN, then the refill read >= 1
#     byte or the input ended with R in the window: rl46 TLT), part of it
#     (PRT: wk2 PART_IN + S_PART + WJ_IN). At the input's end the walk never
#     refills (rl46 XE/XP: rl38 S_EOF).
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
import ./rl46.bend as RL46
import ./wk0.bend as WK0
import ./wk1.bend as WK1
import ./wk2.bend as WK2
import ./rl45.bend as RL45
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./rl54.bend as RL54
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
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2', 'tr2', 'ms2', 'log2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), j =>
  Sigma<&1, &1, Nat, aq2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, ae2 =>
  Sigma<&1, &1, {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>>>>>

def MKDLT(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64, +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>,
    +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2', 'tr2', 'ms2', 'log2')} : Tar.Mt}},
    j: RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), +aq2: Nat, +ae2: {{U64.to_nat(base2) == RL41.dd(aq2) : Nat}}, +na2: {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {DLTT('k', V)}:
  (C, (f2, (o2, (tr2, (ms2, (log2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (aq2, (ae2, (na2, fu))))))))))))))))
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
WDR = (f"WK1.WDR(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CIn{{n, base, eof, ip}}, x, v, {PS(V)}, inp, out, th, tr, ms, log)")
cs = common_sig(V, with_ih=False)
P(f"""# Left 0: the member done
# -----------------------

def DONE.a({cs}, +hz: {{U64.is_zero(left) == True{{}} : Bool}}, r: {WDR}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+C", "+f2", "+o2", "+tr2", "+ms2", "+log2", "+e", "+b"], None, 2, "r")
L.extend(body)
I = " " * ind
fin_D = FINAL("f2", "o2", "t", "T", "n", "base", "eof", "tr2", "ms2", "log2", DFx="D")
fin_z = FINAL("f2", "o2", "t", "T", "n", "base", "eof", "tr2", "ms2", "log2", DFx="z")
fin_DF = FINAL("f2", "o2", "t", "T", "n", "base", "eof", "tr2", "ms2", "log2")
P(f"""{I}+eR = RL45.LEN0(R, {Ls}, hR, RL45.ZINV(left, True{{}}, hz))
{I}+eD = Equal.trans({LU}, D, {APP('D', 'R')}, DF, Equal.trans({LU}, D, {APP('D', '[]')}, {APP('D', 'R')}, Equal.sym({LU}, {APP('D', '[]')}, D, RL3.AN(D)), Equal.cong({LU}, {LU}, z => {APP('D', 'z')}, [], R, Equal.sym({LU}, R, [], eR))), hDF)
{I}+E = Equal.trans(Tar.Mt, Tar.m_steps(C, {START(V)}), {fin_D}, {fin_DF}, e, Equal.cong({LU}, Tar.Mt, z => {fin_z}, D, DF, eD))
{I}+hJ0 = Equal.trans({LU}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, rest, hJ, Equal.cong({LU}, {LU}, z => {APP('z', 'rest')}, R, [], eR))
{I}MKDLT(1n+p, {FA}, {args(VN)}, C, f2, o2, tr2, ms2, log2, T, t, n, base, eof, E, RL45.MKWJ(T, t, n, base, eof, inp, rest, hp, hJ0, htn, hN, hB, he), aq, ae, na, FUEL1(RL29.lw(f, o), RL29.lw(f2, o2), k5(p), b))
""")
P(f"""def DONE({cs}, +hz: {{U64.is_zero(left) == True{{}} : Bool}}) -> {DLTT('1n+p', V)}:
  DONE.a({common_args(with_ih=False)}, hz, WK1.WIN_DONE(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CIn{{n, base, eof, ip}}, n, eof, x, v, {PS(V)}, inp, out, th, tr, ms, log, {{==}}, {HL2}, hz))
""")

# ---------------- ALL
WAR = f"WK1.WAR(T, f, o, fd, {MHA}, left, t, pad, Tar.CIn{{n, base, eof, ip}}, n, x, v, sk, D, inp, out, th, tr, ms, log)"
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
fin_D2 = FINAL("f3", "o3", TK, "T", "n", "base", "eof", "tr2", "ms2", "log2", DFx=D2)
fin_z = FINAL("f3", "o3", TK, "T", "n", "base", "eof", "tr2", "ms2", "log2", DFx="z")
fin_DF = FINAL("f3", "o3", TK, "T", "n", "base", "eof", "tr2", "ms2", "log2")
P(f"""{I}+hm = Nt.le.rw({KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL36.MINLE({Ls}, {RNs}))
{I}+hm2 = Nt.le.rwb({KNs}, {RNs}, Nat.sub({NNs}, {TNs}), RL45.ROOMN(t, n, hr), hm)
{I}+hb = Nt.le.lt(Nat.add({TNs}, {KNs}), Nat.add({TNs}, {RNs}), {UP32}, Nt.add.le.r({TNs}, {KNs}, {RNs}, hm), RL36.RB(t, n))
{I}+ge = Arr.V.Lt.asym({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), True{{}}, RL38.LTU(t, n), hr))
{I}+h6 = Nt.le.rwb(Nat.add({TNs}, {KNs}), Nat.add({TNs}, Nat.sub({NNs}, {TNs})), {NNs}, RL36.ADDSUB({TNs}, {NNs}, ge), Nt.add.le.r({TNs}, {KNs}, Nat.sub({NNs}, {TNs}), hm2))
{I}+h7 = Nt.le.flip(Nat.add({TNs}, {KNs}), {NNs}, h6)
{I}+htn2 = Equal.trans(Bool, Nat.is_lt({NNs}, U32.to_nat({TK})), Nat.is_lt({NNs}, Nat.add({TNs}, {KNs})), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({NNs}, z), U32.to_nat({TK}), Nat.add({TNs}, {KNs}), Arr.BP.U.add(t, {K}, hb)), h7)
{I}+eD = Equal.trans({LU}, {D2}, {APP('D', 'R')}, DF, Equal.cong({LU}, {LU}, z => {APP('D', 'z')}, {WB}, R, s1), hDF)
{I}+E = Equal.trans(Tar.Mt, Tar.m_steps(C, {START(V)}), {fin_D2}, {fin_DF}, e, Equal.cong({LU}, Tar.Mt, z => {fin_z}, {D2}, DF, eD))
{I}MKDLT(1n+p, {FA}, {args(VN)}, C, f3, o3, tr2, ms2, log2, T, {TK}, n, base, eof, E, RL45.MKWJ(T, {TK}, n, base, eof, inp, rest, hp, s2, htn2, hN, hB, he), aq, ae, na, FUEL1(RL29.lw(f, o), RL29.lw(f3, o3), k5(p), b))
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
    WK1.WIN_ALL(T, f, o, fd, {MHA}, left, t, pad, Tar.CIn{{n, base, eof, ip}}, n, eof, x, v, sk, D, inp, out, th, tr, ms, log, {{==}}, hd, {HL2}, hz, hle),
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
body, ind = nest(["+C2", "+f3", "+o3", "+tr3", "+ms3", "+log3", "+T3", "+t3", "+n3", "+base3", "+eof3", "+e3", "j", "+aq3", "+ae3", "+na3", "+fu"], None, 2, "q")
L.extend(body)
I = " " * ind
fin3 = FINAL("f3", "o3", "t3", "T3", "n3", "base3", "eof3", "tr3", "ms3", "log3")
P(f"""{I}+E = RL36.COMP(C, C2, {START(V)}, {START(V2)}, {fin3}, RL29.MS_ADD(C, C2, {START(V)}), er, e3)
{I}MKDLT(1n+p, {FA}, {args(VN)}, Nat.add(C, C2), f3, o3, tr3, ms3, log3, T3, t3, n3, base3, eof3, E, j, aq3, ae3, na3, FUEL2(RL29.lw(f, o), RL29.lw(f2, o2), Nat.add(k5(p), RL29.lw(f3, o3)), b, fu))
""")

# ---------------- EMPTY
TP = "(t - RL43.ssv(t, n) : U32)"
TTP = "RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)"
NP = "(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)"
BP_ = "U64.add_u32(base, RL43.ssv(t, n))"
EP = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n))"
VE = V0(t=TP, T=TTP, n=NP, base=BP_, eof=EP)
VEf = dict(VE, f="f2", o="o2")
SS = "U32.to_nat(RL43.ssv(t, n))"
KP = "RL43.kp(t, n)"
G = "List.length(&2, U32, RL43.bsr(Tar.wcap(), inp, base, t, n))"
P(f"""# No room: the refill, then room (or the input's end, R in the window)
# --------------------------------------------------------------------

# at the input's end with no room, R is empty: left 0
def XE(-A: Type, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +R: {LU}, +rest: {LU}, +left: U64.U64,
    +hJ: {HJ(V)}, +he: {{{BIN(V)} == [] : {LU}}}, {HRF}, +hR: {HR(V)}, {HZF}) -> A:
  +h0 = Equal.trans({LU}, {APP(RW(V), '[]')}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, Equal.cong({LU}, {LU}, z => {APP(RW(V), 'z')}, [], {BIN(V)}, Equal.sym({LU}, {BIN(V)}, [], he)), hJ)
  +s = RL38.S_EOF(T, t, n, R, rest, h0)
  +e0 = RL38.SUB0({NNs}, {TNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), False{{}}, RL38.LTU(t, n), hr))
  +s2 = Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, R)), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, List.length(&2, U32, R)), 0n, Nat.sub({NNs}, {TNs}), Equal.sym(Nat, Nat.sub({NNs}, {TNs}), 0n, e0)), s)
  +z2 = Equal.trans(Bool, Nat.is_eq({Ls}, 0n), Nat.is_eq(List.length(&2, U32, R), 0n), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), {Ls}, List.length(&2, U32, R), Equal.sym(Nat, List.length(&2, U32, R), {Ls}, hR)), RL45.Z0(List.length(&2, U32, R), s2))
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{{}}, U64.is_zero(left), True{{}}, Equal.sym(Bool, U64.is_zero(left), False{{}}, hz), RL35.ZV(left, True{{}}, z2)))

# after the refill at a full window there is room: the read got >= 1 byte,
# or the input ended and R (not empty) is in the new window
def TLT(b: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +R: {LU}, +rest: {LU}, +left: U64.U64,
    +hb: {{{EP} == b : Bool}}, +hJ2: {HJ(VE)}, +hN: {HNN(V)}, {HRF}, +htn: {HTN(V)}, +hB: {HB(V)},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +hR: {HR(V)}, {HZF})
    -> {{Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      +eb = RL43.EOF_IN(18n, {{==}}, Tar.wcap(), RL43.WB18(), inp, base, t, n, hN, RL45.EB(inp, base, n, hB, hI), RL45.EB2(inp, base, t, n, hB, hI), hb)
      +h0 = Equal.trans({LU}, {APP(RW(VE), '[]')}, {APP(RW(VE), BIN(VE))}, {APP('R', 'rest')}, Equal.cong({LU}, {LU}, z => {APP(RW(VE), 'z')}, [], {BIN(VE)}, Equal.sym({LU}, {BIN(VE)}, [], eb)), hJ2)
      +s = RL38.S_EOF({TTP}, {TP}, {NP}, R, rest, h0)
      +hRp = Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, R)), Nat.is_lt(0n, {Ls}), True{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), List.length(&2, U32, R), {Ls}, hR), NZ({Ls}, RL45.ZINV(left, False{{}}, hz)))
      +h5 = Nt.lt.le(List.length(&2, U32, R), 0n, Nat.sub(U32.to_nat({NP}), U32.to_nat({TP})), hRp, Nt.nlt.le(List.length(&2, U32, R), Nat.sub(U32.to_nat({NP}), U32.to_nat({TP})), s))
      SPOSR(U32.to_nat({TP}), U32.to_nat({NP}), h5)
    case False{{}}:
      +g = RL45.POS_IN(inp, base, t, n, hN, hr, hb)
      +eTN = Nt.antisym({TNs}, {NNs}, Equal.trans(Bool, Nat.is_lt({TNs}, {NNs}), U32.is_lt(t, n), False{{}}, RL38.LTU(t, n), hr), htn)
      +et = Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n))
      +en = RL43.NV(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
      +e1 = Equal.trans(Nat, U32.to_nat({TP}), Nat.sub({TNs}, {SS}), {KP}, et, Equal.cong(Nat, Nat, z => Nat.sub(z, {SS}), {TNs}, {NNs}, eTN))
      +e2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), Nat.is_lt({KP}, U32.to_nat({NP})), Nat.is_lt({KP}, Nat.add({KP}, {G})),
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat({NP})), U32.to_nat({TP}), {KP}, e1),
        Equal.cong(Nat, Bool, z => Nat.is_lt({KP}, z), U32.to_nat({NP}), Nat.add({KP}, {G}), en))
      Equal.trans(Bool, Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), Nat.is_lt({KP}, Nat.add({KP}, {G})), True{{}}, e2, LTADD({KP}, {G}, g))
""")

VF = V0(eof="False{}")
csF = common_sig(VF, drop_eof=True, with_he=False)
ERT = f"WK2.ERT(T, f, o, fd, {MH}, left, t, pad, n, base, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log)"
P(f"""def EMP.f({csF}, {HZF}, {HRF}, r: {ERT}, wj: {WJT(VE, APP('R', 'rest'))}) -> {DLTT('1n+p', VF)}:""")
body, ind = nest(["+C", "+f2", "+o2", "+er", "+b"], None, 2, "r")
L.extend(body)
body2, ind2 = nest(["+hp2", "+hJ2", "+htn2", "+hN2", "+hB2", "he2"], None, ind, "wj")
L.extend(body2)
I = " " * ind2
DL_ = f"Nat.double({Ls})"
P(f"""{I}+hT = TLT({EP}, T, t, n, base, inp, R, rest, left, {{==}}, hJ2, hN, hr, htn, hB, hI, hR, hz)
{I}+hU = Equal.trans(Bool, U32.is_lt({TP}, {NP}), Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), True{{}}, Equal.sym(Bool, Nat.is_lt(U32.to_nat({TP}), U32.to_nat({NP})), U32.is_lt({TP}, {NP}), RL38.LTU({TP}, {NP})), hT)
{I}+hk0 = Equal.trans(Bool, Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p), Nat.is_lt(Nat.add(nb(U32.is_lt(t, n)), {DL_}), 1n+p), True{{}},
{I}  Equal.cong(Bool, Bool, z => Nat.is_lt(Nat.add(nb(z), {DL_}), 1n+p), False{{}}, U32.is_lt(t, n), Equal.sym(Bool, U32.is_lt(t, n), False{{}}, hr)), hk)
{I}+hk2 = Equal.trans(Bool, Nat.is_lt(Nat.add(nb(U32.is_lt({TP}, {NP})), {DL_}), p), Nat.is_lt(Nat.add(nb(True{{}}), {DL_}), p), True{{}},
{I}  Equal.cong(Bool, Bool, z => Nat.is_lt(Nat.add(nb(z), {DL_}), p), U32.is_lt({TP}, {NP}), True{{}}, hU), hk0)
{I}+hL2 = FUELH(k5(p), RL29.lw(f, o), RL29.lw(f2, o2), hL, b)
{I}H(p, {FA}, {args(VN, VF)}, {args(VN, VEf)}, C, er, b,
{I}  ih(f2, o2, left, {TP}, {TTP}, {NP}, {BP_}, {EP}, D, tr, ms, log, R, RL45.MKWJ({TTP}, {TP}, {NP}, {BP_}, {EP}, inp, {APP('R', 'rest')}, hp2, hJ2, htn2, hN2, hB2, he2), Nat.add(aq, RL43.qv(t, n)), RL48.SJ_AL(t, n, base, inp, aq, ae, hB, hI), RL54.NAB({EP}, inp, base, t, n, hN, {{==}}), hR, hDF, hk2, hL2))
""")
cse = common_sig(V, eof_nonplus=True)
VT = V0(eof="True{}")
P(f"""def EMP.e({cse}, {HZF}, {HRF}) -> {DLTT('1n+p', V)}:
  match eof:
    case True{{}}:
      XE({DLTT('1n+p', VT)}, T, t, n, base, inp, R, rest, left, hJ, he, hr, hR, hz)
    case False{{}}:
      EMP.f({common_args(drop_eof=True, with_he=False)}, hz, hr,
        WK2.EMPTY_IN(T, hp, f, o, fd, {MH}, left, t, pad, n, base, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log, {HL2}, hz, hr, hN),
        RL45.WJ_IN(T, t, n, base, False{{}}, inp, {APP('R', 'rest')}, hI, h8, RL45.MKWJ(T, t, n, base, False{{}}, inp, {APP('R', 'rest')}, hp, hJ, htn, hN, hB, he)))
""")

# ---------------- PART
KNs_ = KNs
DROP = f"List.drop(&2, U32, R, {KNs})"
TPn = "(n - RL43.ssv(n, n) : U32)"
TTPn = "RL43.ntv(18n, Tar.wcap(), T, inp, base, n, n)"
NPn = "(RL43.kv(n, n) + RL43.gv(Tar.wcap(), inp, base, n, n) : U32)"
BPn = "U64.add_u32(base, RL43.ssv(n, n))"
EPn = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, n, n), RL43.wv(Tar.wcap(), n, n))"
LP = f"U64.sub_u32(left, {K})"
VP = V0(f="f3", o="o3", left=LP, t=TPn, T=TTPn, n=NPn, base=BPn, eof=EPn, D=D2, tr="tr2", ms="ms2", log="log2")
PRT = f"WK2.PRT(T, f, o, fd, {MH}, left, t, pad, n, base, ip, x, v, sk, D, inp, out, th, tr, ms, log)"
SPT = f"Sigma<&1, &1, {{R == {APP(WB, DROP)} : {LU}}}, e => {{{BIN(V)} == {APP(DROP, 'rest')} : {LU}}}>"
VNn = V0(t="n")
P(f"""# Part of it: the window's room written, the refill
# -------------------------------------------------

# at the input's end the window holds all of R: room < left is impossible
def XP(-A: Type, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +R: {LU}, +rest: {LU}, +left: U64.U64,
    +hJ: {HJ(V)}, +he: {{{BIN(V)} == [] : {LU}}}, {HRT}, {HAT}, +hR: {HR(V)}) -> A:
  +h0 = Equal.trans({LU}, {APP(RW(V), '[]')}, {APP(RW(V), BIN(V))}, {APP('R', 'rest')}, Equal.cong({LU}, {LU}, z => {APP(RW(V), 'z')}, [], {BIN(V)}, Equal.sym({LU}, {BIN(V)}, [], he)), hJ)
  +s = RL38.S_EOF(T, t, n, R, rest, h0)
  +s2 = Equal.trans(Bool, Nat.is_lt({RNs}, {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)), False{{}},
    Equal.trans(Bool, Nat.is_lt({RNs}, {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), {Ls}), Nat.is_lt(Nat.sub({NNs}, {TNs}), List.length(&2, U32, R)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, {Ls}), {RNs}, Nat.sub({NNs}, {TNs}), RL45.ROOMN(t, n, hr)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub({NNs}, {TNs}), z), {Ls}, List.length(&2, U32, R), Equal.sym(Nat, List.length(&2, U32, R), {Ls}, hR))), s)
  Arr.C1.Bool.clash.tf(A, Equal.trans(Bool, True{{}}, Nat.is_lt({RNs}, {Ls}), False{{}}, Equal.sym(Bool, Nat.is_lt({RNs}, {Ls}), True{{}}, ha), s2))

def PRT.f({csF}, {HZF}, {HRT}, {HAT}, r: {PRT}, s: {SPT}) -> {DLTT('1n+p', VF)}:""")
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
{I}H(p, {FA}, {args(VN, VF)}, {args(VN, VP)}, C, er, b,
{I}  ih(f3, o3, {LP}, {TPn}, {TTPn}, {NPn}, {BPn}, {EPn}, {D2}, tr2, ms2, log2, {DROP},
{I}    RL45.WJ_IN(T, n, n, base, False{{}}, inp, {APP(DROP, 'rest')}, hI, h8, RL45.MKWJ(T, n, n, base, False{{}}, inp, {APP(DROP, 'rest')}, hp, hJn, Pk.lt.irrefl({NNs}), hN, hB, Unit{{}})),
{I}    Nat.add(aq, RL43.qv(n, n)), RL48.SJ_AL(n, n, base, inp, aq, ae, hB, hI), RL54.NAB({EPn}, inp, base, n, n, hN, {{==}}),
{I}    hR2, hDF2, hk2, hL2))
""")
P(f"""def PRT.e({cse}, {HZF}, {HRT}, {HAT}) -> {DLTT('1n+p', V)}:
  match eof:
    case True{{}}:
      XP({DLTT('1n+p', VT)}, T, t, n, base, inp, R, rest, left, hJ, he, hr, ha, hR)
    case False{{}}:
      +ek = Equal.trans(Nat, {KNs}, Nat.min({Ls}, {RNs}), {RNs}, RL35.CLAMP(left, Tar.room_at(t, n)), RL35.MGE({Ls}, {RNs}, Arr.V.Lt.asym({RNs}, {Ls}, ha)))
      +eKN = Equal.trans(Nat, {KNs}, {RNs}, Nat.sub({NNs}, {TNs}), ek, RL45.ROOMN(t, n, hr))
      +hRK = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, R), {KNs}), Nat.is_lt({Ls}, {KNs}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, {KNs}), List.length(&2, U32, R), {Ls}, hR),
        Equal.trans(Bool, Nat.is_lt({Ls}, {KNs}), Nat.is_lt({Ls}, {RNs}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({Ls}, z), {KNs}, {RNs}, ek), Arr.V.Lt.asym({RNs}, {Ls}, ha)))
      PRT.f({common_args(drop_eof=True, with_he=False)}, hz, hr, ha,
        WK2.PART_IN(T, hp, f, o, fd, {MH}, left, t, pad, n, base, ip, x, v, sk, D, inp, out, th, tr, ms, log, hd, {HL2}, hz, hr, ha, hN),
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
      PRT.e({common_args()}, hz, hr, ha)

def D.r({common_sig(V)}, {HZF}, r: Bool, +hr: {{U32.is_lt(t, n) == r : Bool}}) -> {DLTT('1n+p', V)}:
  match r:
    case False{{}}:
      EMP.e({common_args()}, hz, hr)
    case True{{}}:
      D.a({common_args()}, hz, hr, Nat.is_lt({RNs}, {Ls}), {{==}})

def D.z({common_sig(V)}, z: Bool, +hz: {{U64.is_zero(left) == z : Bool}}) -> {DLTT('1n+p', V)}:
  match z:
    case True{{}}:
      DONE({common_args(with_ih=False)}, hz)
    case False{{}}:
      D.r({common_args()}, hz, U32.is_lt(t, n), {{==}})

def DLS(+p: Nat, {FS}, {var_sig()}, +R: {LU}, {HS}, hW: {WJT(V, APP('R', 'rest'))}, +aq: Nat, +ae: {HAE(V)}, +na: {HNA(V)}, +hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}, ih: {IHT('p')}) -> {DLTT('1n+p', V)}:""")
body, ind = nest(["+hp", "+hJ", "+htn", "+hN", "+hB", "he"], None, 2, "hW")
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
# the oracle-free helpers are rl46's: drop their defs, call RL46's
SHARED = ["k5", "nb", "FUEL1", "FUEL2", "FUELH", "NZ", "SPOSR", "LTADD", "SUBLT", "MEAS", "XE", "TLT", "XP"]
out = "\n".join(L)
chunks = re.split(r"(?m)^(?=def |# )", out)
keep = []
for c in chunks:
    m = re.match(r"def ([\w.]+)\(", c)
    if m and m.group(1) in SHARED:
        continue
    keep.append(c)
out = "".join(keep)
for h in SHARED:
    out = re.sub(r"(?<![\w.])%s\(" % h, "RL46.%s(" % h, out)
for c in ["# Measure and fuel\n# ----------------\n\n", "# the measure drops when left does (by at least 1), whatever nb is next\n",
          "# at the input's end with no room, R is empty: left 0\n",
          "# after the refill at a full window there is room: the read got >= 1 byte,\n# or the input ended and R (not empty) is in the new window\n",
          "# at the input's end the window holds all of R: room < left is impossible\n"]:
    assert c in out, c
    out = out.replace(c, "")
out = re.sub(r"\n{3,}", "\n\n", out)
print(out)
