#!/usr/bin/env python3
# python3 proof/gen_ls8.py > proof/ls8.bend
# bridge-list, layer 8: tar t's stdin member data loop under OqY: its
# result type DLT (the twin of rl46's: the Mw is ls6's mwl; under OqY only
# the log head's data D moves) and the loop's oracle-free helpers. The loop
# DL itself is wk3's (walk kit), at the sink SkY in wky.

FIX = [("fd", "U32"), ("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"),
       ("size", "U64.U64"), ("mtime", "U64.U64"), ("ns", "U32"), ("uname", "String"), ("gname", "String"),
       ("link", "String"), ("maj", "U32"), ("min", "U32"), ("pad", "U32"), ("ip", "String"), ("x", "Tar.Xs"),
       ("v", "Bool"), ("ky", "U32"), ("ps", "M.Ps"), ("Ee", "Fs.Xe"), ("Lg", "List<&2, Fs.Xe>"), ("inp", "List<&2, U32>"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"),
       ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"),
       ("base", "U64.U64"), ("qa", "Nat"), ("eof", "Bool"), ("D", "List<&2, U32>")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
LU = "List<&2, U32>"
FIXH = [("hI", "{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}"),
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


LOG = "Con{Tar.xe_data(Ee, D), Lg}"


def START(V):
    return (f"Tar.m_turn(Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WData{{fd, {MH}, {V['left']}, {V['t']}, pad}}, Arr.AR.toArr({V['T']}), "
            f"Tar.CIn{{{V['n']}, {V['base']}, {V['eof']}, ip}}}}, x, v), L6.mwl(ky, ps, Ee, Lg, {V['D']}, inp, out, th, tr, ms))")


def FINAL(f2, o2, t2, T2, n2, b2, e2, DFx="DF"):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WHead{{({t2} + pad : U32)}}, Arr.AR.toArr({T2}), Tar.CIn{{{n2}, {b2}, {e2}, ip}}}}, x, v), "
            f"L6.mwl(ky, ps, Ee, Lg, {DFx}, inp, out, th, tr, ms))")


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
def HQ(V): return f"{{U64.to_nat({V['base']}) == RL41.dd({V['qa']}) : Nat}}"
def HNA(V): return f"{{Bool.or({V['eof']}, U32.is_eq({V['n']}, Tar.wcap())) == True{{}} : Bool}}"
def HE(V): return f"RL45.eofok({V['eof']}, {BIN(V)})"
def HR(V, R="R"): return f"{{List.length(&2, U32, {R}) == U64.to_nat({V['left']}) : Nat}}"
def HDF(V, R="R"): return f"{{{APP(V['D'], R)} == DF : {LU}}}"
def HK(V, k): return f"{{Nat.is_lt(Nat.add(nb(U32.is_lt({V['t']}, {V['n']})), Nat.double(U64.to_nat({V['left']}))), {k}) == True{{}} : Bool}}"
def HL(V, k): return f"{{Nat.is_lt(2n+k5({k}), RL29.lw({V['f']}, {V['o']})) == True{{}} : Bool}}"
def WJT(V, S): return f"RL45.WJ({V['T']}, {V['t']}, {V['n']}, {V['base']}, {V['eof']}, inp, {S})"


def DLTT(k, V):
    return f"DLT({k}, {FA}, {args(VN, V)})"


def IHT(p):
    bs = " -> ".join(f"@+{a}: {t}" for a, t in VAR)
    V = V0()
    return (f"{bs} -> @+R: {LU} -> @hW: {WJT(V, APP('R', 'rest'))} -> @+hQ: {HQ(V)} -> @+na: {HNA(V)} -> @+hR: {HR(V)} -> @+hDF: {HDF(V)} -> "
            f"@+hk: {HK(V, p)} -> @+hL: {HL(V, p)} -> {DLTT(p, V)}")


# common parameters of a case helper at k = 1 + p (the window facts split out)
def common_sig(V, eof_nonplus=False, drop_eof=False, with_he=True, with_ih=True):
    drop = ("eof",) if drop_eof else ()
    s = f"+p: Nat, {FS}, {var_sig(drop=drop, nonplus=('eof',) if eof_nonplus else ())}, +R: {LU}, {HS}, "
    s += f"+hp: {HP(V)}, +hJ: {HJ(V)}, +htn: {HTN(V)}, +hN: {HNN(V)}, +hB: {HB(V)}, +hQ: {HQ(V)}, +na: {HNA(V)}, "
    if with_he:
        s += f"he: {HE(V)}, "
    s += f"+hR: {HR(V)}, +hDF: {HDF(V)}, +hk: {HK(V, '1n+p')}, +hL: {HL(V, '1n+p')}"
    if with_ih:
        s += f", ih: {IHT('p')}"
    return s


def common_args(V=None, drop_eof=False, with_he=True, with_ih=True):
    V = V or V0()
    names = [a for a in VN if not (drop_eof and a == "eof")]
    s = f"p, {FA}, {args(names, V)}, R, {HA}, hp, hJ, htn, hN, hB, hQ, na, "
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

P("""# GENERATED by proof/gen_ls8.py (python3 proof/gen_ls8.py > proof/ls8.bend)
# tar t (run_list), part 8: the member data loop over the standard input
# under OqY, to the member's end: rl46's twin. The Mw is ls6's
# mwl(ky, ps, Ee, Lg, D, ..) (the log head xe_data(Ee, D) holds the data
# written so far); only D moves.
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CIn{n, base, eof, ip} with D written so far, the window
#     holding WJ(.., R ++ rest) with |R| == left and D ++ R == DF, reaches
#     the look at the next head WHead{t2 + pad} over a window with
#     WJ(.., rest) and base2 a multiple of 4 (base is: qa, hQ; rl48
#     SJ_AL at each refill) and na2 = or(eof2, n2 == wcap) (na given;
#     rl54 NAB at each refill), the log head being xe_data(Ee, DF); measure
#     nb(t < n) + 2 left < k, fuel lw(f, o) > 2 + 5k; it spends < 5k of lw.
#   The loop is proved once, at any oracle: wk3's DL (walk kit); wky's DL
#     is this statement, wk3's at the sink SkY. Kept here: DLT / MKDLT and
#     the oracle-free helpers (measure, fuel, XE/TLT/XP: at the input's end
#     the walk never refills, rl38 S_EOF), used by the gzip and file loops.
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
import ./rl41.bend as RL41
import ./rl45.bend as RL45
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
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), j =>
  Sigma<&1, &1, Nat, qa2 => Sigma<&1, &1, {{U64.to_nat(base2) == RL41.dd(qa2) : Nat}}, eq2 =>
  Sigma<&1, &1, {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}, na2 =>
  {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}>>>>>>>>>>>>>

def MKDLT(+k: Nat, {FS}, {var_sig()}, +C: Nat, +f2: Nat, +o2: U64.U64,
    +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e: {{Tar.m_steps(C, {START(V)}) == {FINAL('f2', 'o2', 't2', 'T2', 'n2', 'base2', 'eof2')} : Tar.Mt}},
    j: RL45.WJ(T2, t2, n2, base2, eof2, inp, rest), +qa2: Nat, +eq2: {{U64.to_nat(base2) == RL41.dd(qa2) : Nat}}, +na2: {{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}},
    +fu: {{Nat.is_lt(RL29.lw(f, o), Nat.add(k5(k), RL29.lw(f2, o2))) == True{{}} : Bool}}) -> {DLTT('k', V)}:
  (C, (f2, (o2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (qa2, (eq2, (na2, fu)))))))))))))
""")

K = "U64.clamp(left, Tar.room_at(t, n))"
WB = f"RL33.wb(T, t, {K})"
RNs = "U32.to_nat(Tar.room_at(t, n))"
Ls = "U64.to_nat(left)"
TNs = "U32.to_nat(t)"
NNs = "U32.to_nat(n)"
KNs = f"U32.to_nat({K})"
HZF = "+hz: {U64.is_zero(left) == False{} : Bool}"
HRT = "+hr: {U32.is_lt(t, n) == True{} : Bool}"
HRF = "+hr: {U32.is_lt(t, n) == False{} : Bool}"
HAF = f"+ha: {{Nat.is_lt({RNs}, {Ls}) == False{{}} : Bool}}"
HAT = f"+ha: {{Nat.is_lt({RNs}, {Ls}) == True{{}} : Bool}}"
UP32 = "Arr.C4.Nat.up(32n, 1n)"
# ---------------- EMPTY
TP = "(t - RL43.ssv(t, n) : U32)"
TTP = "RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)"
NP = "(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)"
BP_ = "U64.add_u32(base, RL43.ssv(t, n))"
EP = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n))"
QE = "Nat.add(qa, RL43.qv(t, n))"
VE = V0(t=TP, T=TTP, n=NP, base=BP_, qa=QE, eof=EP)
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

# ---------------- PART
DROP = f"List.drop(&2, U32, R, {KNs})"
TPn = "(n - RL43.ssv(n, n) : U32)"
TTPn = "RL43.ntv(18n, Tar.wcap(), T, inp, base, n, n)"
NPn = "(RL43.kv(n, n) + RL43.gv(Tar.wcap(), inp, base, n, n) : U32)"
BPn = "U64.add_u32(base, RL43.ssv(n, n))"
EPn = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, n, n), RL43.wv(Tar.wcap(), n, n))"
LP = f"U64.sub_u32(left, {K})"
QP = "Nat.add(qa, RL43.qv(n, n))"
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
""")

print("\n".join(L))
