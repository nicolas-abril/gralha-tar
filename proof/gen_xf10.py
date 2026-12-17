#!/usr/bin/env python3
# python3 proof/gen_xf10.py > proof/xf10.bend
# bridge-xfile, layer 10: the member data loop over the archive FILE (tar x
# of F), rl46's twin (generator copied from gen_rl46.py, bridge-real 15's,
# and changed): CFile{n, base, sz, ip} windows, xf7's WJF, xf4's
# PART_FILE/EMPTY_FILE; the archive's bytes are inp (hI: inp == B), each
# refill's read whole by xf3 FULLR.

FIX = [("fd", "U32"), ("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"),
       ("size", "U64.U64"), ("mtime", "U64.U64"), ("ns", "U32"), ("uname", "String"), ("gname", "String"),
       ("link", "String"), ("maj", "U32"), ("min", "U32"), ("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"),
       ("v", "Bool"), ("w", "Fs.World"), ("fds", "List<&2, M.Fd>"), ("i", "Nat"), ("md", "U32"), ("t0", "U64.U64"),
       ("x0", "U32"), ("u0", "U32"), ("g0", "U32"), ("data", "List<&2, U32>"), ("inp", "List<&2, U32>"), ("sz", "U64.U64"), ("B", "List<&2, U32>"), ("iF", "Nat"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]
VAR = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"),
       ("base", "U64.U64"), ("D", "List<&2, U32>"), ("tr", "List<&2, Ft.Ev>"),
       ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]
VN = [a for a, _ in VAR]
FN = [a for a, _ in FIX]
LU = "List<&2, U32>"
FIXH = [("hf", "{M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}"),
        ("hn", "{M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}"),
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
    return f"M.pr_ps(M.write(M.Ps{{w, fds}}, {FD}, {V['D']}))"


def START(V):
    return (f"Tar.m_turn(Tar.pl_go({V['f']}, {V['o']}, Tar.AcWin{{Tar.WData{{fd, {MH}, {V['left']}, {V['t']}, pad}}, Arr.AR.toArr({V['T']}), "
            f"Tar.CFile{{{V['n']}, {V['base']}, sz, ip}}}}, x, v), RL36.mwd(w, fds, {FD}, {V['D']}, inp, out, th, {V['tr']}, {V['ms']}, {V['log']}))")


def FINAL(f2, o2, t2, T2, n2, b2, tr2, ms2, log2, DFx="DF"):
    return (f"Tar.m_turn(Tar.pl_go({f2}, {o2}, Tar.AcWin{{Tar.WHead{{({t2} + pad : U32)}}, Arr.AR.toArr({T2}), Tar.CFile{{{n2}, {b2}, sz, ip}}}}, x, v), "
            f"Tar.Mw{{Tar.OqM{{}}, RL6.fmc(M.pr_ps(M.write(M.Ps{{w, fds}}, {FD}, {DFx})), {FD}, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns), inp, out, th, {tr2}, {ms2}, {log2}}})")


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

P("""# GENERATED by proof/gen_xf10.py (python3 proof/gen_xf10.py > proof/xf10.bend)
# bridge-xfile, layer 10: the member data loop's result type over the
# archive FILE F (tar x of a file; rl46's twin) and its oracle-free helpers.
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CFile{n, base, sz, ip}, on the descriptor fd open at the end
#     of a regular file (hf/hn) with D written so far, the window holding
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
#   The loop is proved once, at any oracle: wk5's DL (walk kit); wkfm's DL
#     is this statement, wk5's at the sink SkM. Kept here: DLT / MKDLT and
#     the oracle-free helpers (measure, fuel, TLTF/FAL/FALT, XE/XP: at the
#     file's end, xf4 eof, the walk never refills: xf3 EOF_FILE, rl38 S_EOF),
#     which wk5 uses.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl3.bend as RL3
import ./rl6.bend as RL6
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

# ---------------- PART
DROP = f"List.drop(&2, U32, R, {KNs})"
TPn = "(n - XF2.ssf(sz, base, n) : U32)"
TTPn = "XF2.ntf(18n, Tar.wcap(), T, B, sz, base, n)"
NPn = "XF2.kf(Tar.wcap(), sz, base, n)"
BPn = "XF2.b2f(sz, base, n)"
LP = f"U64.sub_u32(left, {K})"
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
""")

print("\n".join(L))
