#!/usr/bin/env python3
# python3 proof/gen_rl48.py > proof/rl48.bend
# bridge-real, layer 48: HEAD, the header look on the standard input.

LU = "List<&2, U32>"


def trans(T, a, b, c, p1, p2):
    return f"Equal.trans({T}, {a}, {b}, {c}, {p1}, {p2})"


def chain(T, terms, proofs):
    # proofs[i] : terms[i] == terms[i+1]
    if len(proofs) == 1:
        return proofs[0]
    return trans(T, terms[0], terms[1], terms[-1], proofs[0], chain(T, terms[1:], proofs[1:]))


def cong(A, B, lam, a, b, p):
    return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {p})"


def sym(T, a, b, p):
    return f"Equal.sym({T}, {a}, {b}, {p})"


def APP(a, b):
    return f"List.append(&2, U32, {a}, {b})"


def DROP(a, k):
    return f"List.drop(&2, U32, {a}, {k})"


def LA(T, k, P):
    return f"SK1.LA({T}, {k}, {P})"



def GEN_D(txt):
    txt = txt.replace("RL42.BYTES(18n, {==}, {==},", "RL42.BYTES(d, hd, h2,")
    txt = txt.replace("(18n, {==}, Tar.wcap()", "(d, h2, c")
    txt = txt.replace("Tar.wcap()", "c").replace("RL43.WB18()", "hc").replace("perf(18n, T)", "perf(d, T)").replace("ntv(18n,", "ntv(d,")
    txt = txt.replace("def SJ_ST(", "def SJ_ST(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},\n    ", 1)
    return txt


def GEN_R(txt):
    txt = txt.replace("(18n, {==}, Tar.wcap()", "(d, h2, c")
    txt = txt.replace("Tar.wcap()", "c").replace("RL43.WB18()", "hc")
    txt = txt.replace("def ROOMA(", "def ROOMA(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},\n    +hk1: {U32.is_lt(32768, c) == True{} : Bool}, +hk2: {U32.is_lt(c, 32768) == False{} : Bool}, +hk3: {U32.is_lt(516, (c - 32768 : U32)) == True{} : Bool},\n    ", 1)
    return """# 516 < Z as Nats, from the words
def W516(+Z: U32, +h: {U32.is_lt(516, Z) == True{} : Bool}) -> {Nat.is_lt(516n, U32.to_nat(Z)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(516), U32.to_nat(Z)), U32.is_lt(516, Z), True{}, RL38.LTU(516, Z), h)
  Equal.trans(Bool, Nat.is_lt(516n, U32.to_nat(Z)), Nat.is_lt(U32.to_nat(516), U32.to_nat(Z)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Z)), 516n, U32.to_nat(516), {==}), e1)

""" + txt

out = []
P = out.append

P("""# bridge-real, layer 48: HEAD, the walk's look at a header on the standard
# input (python3 proof/gen_rl48.py > proof/rl48.bend). Oracle-free: every
# lemma takes the oracle os as a parameter (tar x runs under OqM, tar t
# under OqY).
#   SJ(T, t, n, base, eof, inp, S): the header window invariant. Unlike
#      rl45's WJ the look's t may pass the window's end n (after a member's
#      padding): the window toArr(T) is perfect (18), the stream from t is
#      drop(LA(T, n, 0) ++ bin(inp, base, n), t) == S, n <= wcap, base + n
#      <= |inp|, base is a multiple of 4 (so a header's t is: tar's stream
#      offsets of headers are multiples of 512), and at the input's end
#      (eof) nothing is past the window. SJ_WJ: WJ (with base aligned) is
#      SJ; SJ_PAD: SJ at t gives SJ at t + pad for the stream less pad
#      bytes (the walk's WHead{t2 + pad} after rl46's data loop).
#   SJ_IN: the refill at s = t keeps SJ for ANY t (ss = umin(t, n) & ~3).
#   HSTEP: a look at WHead{t} not at the input's end whose window does not
#      hold 32 KiB past t (hroom false) refills (rl47 STEP18q).
#   RDY_AFTER: after that refill, at t < n + 512, the look is ready: the
#      input ended, or the window holds 32 KiB past t' (t' < 516).
#   HEAD: from a look at WHead{t} at fuel 1 + f with SJ and t < n + 512,
#      at most one step (C in {0, 1}) reaches a ready look (RDYH: eof, or
#      hroom true) at fuel f2 >= f with SJ for the same stream S; there
#      hd_go reads the header at once (hd_live / hd_fit of header_at_x).
#   READYq: rl35's READY for any oracle (a park, when f = 0).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./tm2.bend as T2
import ./rl3.bend as RL3
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl47.bend as RL47
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Lists and Nats
# --------------

# nothing dropped
def DR0(ys: List<&2, U32>) -> {List.drop(&2, U32, ys, 0n) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# a list's own length dropped from it with more after it: the rest
def DRAPP(xs: List<&2, U32>, +ys: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      DR0(ys)
    case Con{h, t}:
      DRAPP(t, ys)

# a <= b, not a < b: a == b
def LEQ(a: Nat, b: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({0n == 1n+y : Nat}, h2)
    case 1n+x 0n:
      Nt.lt0.no({1n+x == 0n : Nat}, x, h1)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, LEQ(x, y, h1, h2))

# N < Q + 1 + K: N - Q < 1 + K
def SUBLTK(N: Nat, Q: Nat, +K: Nat, h: {Nat.is_lt(N, Nat.add(Q, 1n+K)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, Q), 1n+K) == True{} : Bool}:
  match N Q:
    case 0n _:
      {==}
    case 1n+a 0n:
      h
    case 1n+a 1n+b:
      SUBLTK(a, b, K, h)
""")

# DSPLIT
X = LA("T", "Nat.sub(N, a)", "a")
P0 = LA("T", "a", "0n")
LN = LA("T", "N", "0n")
F = APP(LN, "B")
e1 = chain(LU, [LN, LA("T", "Nat.add(a, Nat.sub(N, a))", "0n"), APP(P0, LA("T", "Nat.sub(N, a)", "Nat.add(a, 0n)")), APP(P0, X)], [
    cong("Nat", LU, "z => SK1.LA(T, z, 0n)", "N", "Nat.add(a, Nat.sub(N, a))", sym("Nat", "Nat.add(a, Nat.sub(N, a))", "N", "RL36.ADDSUB(a, N, h)")),
    "RL37.LA_SPLIT(T, a, Nat.sub(N, a), 0n)",
    cong("Nat", LU, f"z => {APP(P0, LA('T', 'Nat.sub(N, a)', 'z'))}", "Nat.add(a, 0n)", "a", "Arr.C4.Nat.add_zero(a)")])
Y = APP(X, "B")
dsplit = chain(LU, [DROP(F, "a"), DROP(APP(APP(P0, X), "B"), "a"), DROP(APP(P0, Y), "a"), DROP(APP(P0, Y), f"List.length(&2, U32, {P0})"), Y], [
    cong(LU, LU, f"z => {DROP(APP('z', 'B'), 'a')}", LN, APP(P0, X), "e1"),
    cong(LU, LU, f"z => {DROP('z', 'a')}", APP(APP(P0, X), "B"), APP(P0, Y), f"RL3.AA({P0}, {X}, B)"),
    cong("Nat", LU, f"z => {DROP(APP(P0, Y), 'z')}", "a", f"List.length(&2, U32, {P0})", sym("Nat", f"List.length(&2, U32, {P0})", "a", "RL42.LA_LEN(T, a, 0n)")),
    f"DRAPP({P0}, {Y})"])
P(f"""# the window's bytes from a (a <= N) with more after them
def DSPLIT(+T: Arr.D.BT, +a: Nat, +N: Nat, +B: {LU}, +h: {{Nat.is_lt(N, a) == False{{}} : Bool}})
    -> {{{DROP(F, 'a')} == {Y} : {LU}}}:
  +e1 = {e1}
  {dsplit}
""")

# SJ
BIN = "RL43.bin(inp, base, n)"
STREAM = DROP(APP(LA("T", "U32.to_nat(n)", "0n"), BIN), "U32.to_nat(t)")
SJT = (f"""  Sigma<&1, &1, {{Arr.AR.perf(18n, T) == True{{}} : Bool}}, hp =>
  Sigma<&1, &1, {{{STREAM} == S : {LU}}}, hJ =>
  Sigma<&1, &1, {{Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}}, hN =>
  Sigma<&1, &1, {{Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}}, hB =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {{U64.to_nat(base) == RL41.dd(q) : Nat}}>, hq =>
  RL45.eofok(eof, {BIN})>>>>>""")
SJP = f"+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: {LU}, +S: {LU}"
SJH = (f"""+hp: {{Arr.AR.perf(18n, T) == True{{}} : Bool}},
    +hJ: {{{STREAM} == S : {LU}}},
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}},
    +hB: {{Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}},
    +q: Nat, +eq: {{U64.to_nat(base) == RL41.dd(q) : Nat}}""")
P(f"""# The header window invariant
# ---------------------------

def SJ({SJP}) -> Type:
{SJT}

# SJ from its parts
def MKSJ({SJP},
    {SJH},
    he: RL45.eofok(eof, {BIN})) -> SJ(T, t, n, base, eof, inp, S):
  (hp, (hJ, (hN, (hB, ((q, eq), he)))))
""")

# SJ_WJ
P(f"""# WJ is SJ (t <= n: the window from t is rw), base aligned
def SJ_WJ({SJP}, +q: Nat, +eq: {{U64.to_nat(base) == RL41.dd(q) : Nat}}, w: RL45.WJ(T, t, n, base, eof, inp, S)) -> SJ(T, t, n, base, eof, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      +hJ2 = {trans(LU, STREAM, APP('RL37.rw(T, t, n)', BIN), 'S', f'DSPLIT(T, U32.to_nat(t), U32.to_nat(n), {BIN}, htn)', 'hJ')}
                      MKSJ(T, t, n, base, eof, inp, S, hp, hJ2, hN, hB, q, eq, he)
""")

# SJ_PAD
FF = APP(LA("T", "U32.to_nat(n)", "0n"), BIN)
pad = chain(LU, [DROP(FF, "U32.to_nat((t + pad : U32))"), DROP(FF, "Nat.add(U32.to_nat(t), U32.to_nat(pad))"), DROP(DROP(FF, "U32.to_nat(t)"), "U32.to_nat(pad)"), DROP("S", "U32.to_nat(pad)")], [
    cong("Nat", LU, f"z => {DROP(FF, 'z')}", "U32.to_nat((t + pad : U32))", "Nat.add(U32.to_nat(t), U32.to_nat(pad))", "ea"),
    sym(LU, DROP(DROP(FF, "U32.to_nat(t)"), "U32.to_nat(pad)"), DROP(FF, "Nat.add(U32.to_nat(t), U32.to_nat(pad))"), f"RL43.DD({FF}, U32.to_nat(t), U32.to_nat(pad))"),
    cong(LU, LU, f"z => {DROP('z', 'U32.to_nat(pad)')}", DROP(FF, "U32.to_nat(t)"), "S", "hJ")])
P(f"""# SJ at t + pad (no wrap: ea), the stream less pad bytes
def SJ_PAD({SJP}, +pad: U32, +ea: {{U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}}, j: SJ(T, t, n, base, eof, inp, S))
    -> SJ(T, (t + pad : U32), n, base, eof, inp, {DROP('S', 'U32.to_nat(pad)')}):
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hB, j4):
                  match j4:
                    case (hq, he):
                      match hq:
                        case (+q, +eq):
                          MKSJ(T, (t + pad : U32), n, base, eof, inp, {DROP('S', 'U32.to_nat(pad)')}, hp, {pad}, hN, hB, q, eq, he)
""")

# SJ_IN
SSV = "RL43.ssv(t, n)"
NT2 = "RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)"
T2_ = f"(t - {SSV} : U32)"
N2 = "(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)"
B2_ = f"U64.add_u32(base, {SSV})"
E2 = "U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n))"
N = "U32.to_nat(n)"
SS = f"U32.to_nat({SSV})"
KP = "RL43.kp(t, n)"
BS = "RL43.bsr(Tar.wcap(), inp, base, t, n)"
G = f"List.length(&2, U32, {BS})"
BIN2 = f"RL43.bin(inp, {B2_}, {N2})"
BS0 = "RL43.bs0(inp, base, n)"
WV = "U32.to_nat(RL43.wv(Tar.wcap(), t, n))"
XX = LA("T", KP, SS)
LN2 = LA(NT2, f"U32.to_nat({N2})", "0n")
D = f"Nat.sub(U32.to_nat(t), {SS})"
FF0 = APP(LA("T", N, "0n"), BIN)
eBS = trans(LU, APP(BS, BIN2), APP(BS, DROP(BS0, G)), BIN,
            cong(LU, LU, f"z => {APP(BS, 'z')}", BIN2, DROP(BS0, G), "eb"),
            trans(LU, APP(BS, DROP(BS0, G)), BS0, BIN, f"RL43.TDL({BS0}, {WV})", "e0"))
ST_TERMS = [
    DROP(APP(LN2, BIN2), f"U32.to_nat({T2_})"),
    DROP(APP(LN2, BIN2), D),
    DROP(APP(LA(NT2, f"Nat.add({KP}, {G})", "0n"), BIN2), D),
    DROP(APP(APP(XX, f"RL40.m8({BS})"), BIN2), D),
    DROP(APP(APP(XX, BS), BIN2), D),
    DROP(APP(XX, APP(BS, BIN2)), D),
    DROP(APP(XX, BIN), D),
    DROP(DROP(FF0, SS), D),
    DROP(FF0, f"Nat.add({SS}, {D})"),
    DROP(FF0, "U32.to_nat(t)"),
    "S"]
ST_PROOFS = [
    cong("Nat", LU, f"z => {DROP(APP(LN2, BIN2), 'z')}", f"U32.to_nat({T2_})", D, "eTT"),
    cong("Nat", LU, f"z => {DROP(APP(LA(NT2, 'z', '0n'), BIN2), D)}", f"U32.to_nat({N2})", f"Nat.add({KP}, {G})", "eNV"),
    cong(LU, LU, f"z => {DROP(APP('z', BIN2), D)}", LA(NT2, f"Nat.add({KP}, {G})", "0n"), APP(XX, f"RL40.m8({BS})"), "eby"),
    cong(LU, LU, f"z => {DROP(APP(APP(XX, 'z'), BIN2), D)}", f"RL40.m8({BS})", BS, "r2"),
    cong(LU, LU, f"z => {DROP('z', D)}", APP(APP(XX, BS), BIN2), APP(XX, APP(BS, BIN2)), f"RL3.AA({XX}, {BS}, {BIN2})"),
    cong(LU, LU, f"z => {DROP(APP(XX, 'z'), D)}", APP(BS, BIN2), BIN, "eBS"),
    cong(LU, LU, f"z => {DROP('z', D)}", APP(XX, BIN), DROP(FF0, SS), sym(LU, DROP(FF0, SS), APP(XX, BIN), "eD")),
    f"RL43.DD({FF0}, {SS}, {D})",
    cong("Nat", LU, f"z => {DROP(FF0, 'z')}", f"Nat.add({SS}, {D})", "U32.to_nat(t)", "eAS"),
    "hJ"]
stream = chain(LU, ST_TERMS, ST_PROOFS)
ST_GOAL = ST_TERMS[-1]
QV = "RL43.qv(t, n)"
eqA = chain("Nat", [f"U64.to_nat({B2_})", f"Nat.add(U64.to_nat(base), {SS})", f"Nat.add(RL41.dd(q), RL41.dd({QV}))",
                    f"Nat.add(Nat.double(Nat.double(q)), Nat.double(Nat.double({QV})))", f"Nat.double(Nat.add(Nat.double(q), Nat.double({QV})))",
                    f"RL41.dd(Nat.add(q, {QV}))"], [
    "eB2",
    trans("Nat", f"Nat.add(U64.to_nat(base), {SS})", f"Nat.add(RL41.dd(q), {SS})", f"Nat.add(RL41.dd(q), RL41.dd({QV}))",
          cong("Nat", "Nat", f"z => Nat.add(z, {SS})", "U64.to_nat(base)", "RL41.dd(q)", "eq"),
          cong("Nat", "Nat", "z => Nat.add(RL41.dd(q), z)", SS, f"RL41.dd({QV})", f"RL42.SS_Q(t, n)")),
    "{==}",
    sym("Nat", f"Nat.double(Nat.add(Nat.double(q), Nat.double({QV})))", f"Nat.add(Nat.double(Nat.double(q)), Nat.double(Nat.double({QV})))", f"Arr.C4.Nat.double_add(Nat.double(q), Nat.double({QV}))"),
    cong("Nat", "Nat", "z => Nat.double(z)", f"Nat.add(Nat.double(q), Nat.double({QV}))", f"Nat.double(Nat.add(q, {QV}))", sym("Nat", f"Nat.double(Nat.add(q, {QV}))", f"Nat.add(Nat.double(q), Nat.double({QV}))", f"Arr.C4.Nat.double_add(q, {QV})"))])
SJOUT = f"SJ({NT2}, {T2_}, {N2}, {B2_}, {E2}, inp, S)"
P(f"""# The refill at s = t keeps SJ, for any t
# ----------------------------------------

def SJ_AL(+t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +q: Nat, +eq: {{U64.to_nat(base) == RL41.dd(q) : Nat}},
    +hB: {{Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}})
    -> {{U64.to_nat({B2_}) == RL41.dd(Nat.add(q, {QV})) : Nat}}:
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  {eqA}

""")
P(GEN_D(f'''def SJ_ST(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +S: {LU},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +h8: {{RL40.m8(inp) == inp : {LU}}},
    +hp: {{Arr.AR.perf(18n, T) == True{{}} : Bool}},
    +hJ: {{{STREAM} == S : {LU}}},
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{{}} : Bool}},
    +hB: {{Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}})
    -> {{{DROP(APP(LN2, BIN2), f"U32.to_nat({T2_})")} == {ST_GOAL} : {LU}}}:
  +eB = RL45.EB(inp, base, n, hB, hI)
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  +eNV = RL43.NV(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
  +eTT = Arr.BP.U.sub(t, {SSV}, RL42.SS_S(t, n))
  +eby = RL42.BYTES(18n, {{==}}, {{==}}, {BS}, T, hp, {N}, {SS}, {QV}, RL42.SS_Q(t, n), RL42.SS_N(t, n), RL43.NBd(18n, {{==}}, Tar.wcap(), n, hN, RL43.WB18()), RL43.KGBd(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18()))
  +r2 = RL43.M8B(inp, U64.to_nat(U64.add_u32(base, n)), {WV}, h8)
  +eb = RL43.BIN2(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18(), eB, eB2)
  +e0 = {cong('Nat', LU, 'z => List.drop(&2, U32, inp, z)', 'U64.to_nat(U64.add_u32(base, n))', 'Nat.add(U64.to_nat(base), U32.to_nat(n))', 'eB')}
  +eBS = {eBS}
  +eD = DSPLIT(T, {SS}, {N}, {BIN}, RL42.SS_N(t, n))
  +eAS = RL36.ADDSUB({SS}, U32.to_nat(t), RL42.SS_S(t, n))
  {stream}

'''))
P(f"""def SJ_IN.a({SJP},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +h8: {{RL40.m8(inp) == inp : {LU}}},
    {SJH}) -> {SJOUT}:
  +eB = RL45.EB(inp, base, n, hB, hI)
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  MKSJ({NT2}, {T2_}, {N2}, {B2_}, {E2}, inp, S,
    RL42.NT_PERF(18n, T, {QV}, {KP}, {BS}, hp), SJ_ST(18n, {{==}}, {{==}}, Tar.wcap(), RL43.WB18(), T, t, n, base, inp, S, hI, h8, hp, hJ, hN, hB),
    RL43.NW(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18()),
    RL45.HB_IN(inp, base, t, n, hN, hB, hI),
    Nat.add(q, {QV}), SJ_AL(t, n, base, inp, q, eq, hB, hI),
    RL45.EOFOK({E2}, inp, base, t, n, hN, eB, eB2, {{==}}))

def SJ_IN({SJP},
    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +h8: {{RL40.m8(inp) == inp : {LU}}},
    j: SJ(T, t, n, base, eof, inp, S)) -> {SJOUT}:
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hB, j4):
                  match j4:
                    case (hq, he):
                      match hq:
                        case (+q, +eq):
                          SJ_IN.a(T, t, n, base, eof, inp, S, hI, h8, hp, hJ, hN, hB, q, eq)
""")

UM = "U32.to_nat(Tar.umin(t, n))"
P(f"""# Ready after the refill
# ----------------------

# the window holds 32 KiB past t
def hroom(+t: U32, +n: U32) -> Bool:
  U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))

# a ready look: at the input's end, or room
def RDYH(e: Bool, +t: U32, +n: U32) -> Type:
  match e:
    case True{{}}:
      Unit
    case False{{}}:
      {{hroom(t, n) == True{{}} : Bool}}

# 4 + X <= X + 516
def L516(+a: Nat, +X: Nat, +h: {{Nat.is_lt(a, 4n+X) == True{{}} : Bool}}) -> {{Nat.is_lt(a, Nat.add(X, 516n)) == True{{}} : Bool}}:
  Nt.lt.le(4n+X, a, Nat.add(X, 516n), h, Nt.le.rw(4n+X, Nat.add(X, 4n), Nat.add(X, 516n), Equal.sym(Nat, Nat.add(X, 4n), Nat.add(4n, X), Nt.add.comm(X, 4n)), Nt.add.le.r(X, 4n, 516n, {{==}})))

# umin(t, n) < 4 + ss
def TSQ(+t: U32, +n: U32) -> {{Nat.is_lt({UM}, 4n+{SS}) == True{{}} : Bool}}:
  +eS = Equal.sym(Nat, {SS}, RL41.dd(Pk.q4({UM})), RL42.SS_Q(t, n))
  Equal.trans(Bool, Nat.is_lt({UM}, 4n+{SS}), Nat.is_lt({UM}, 4n+RL41.dd(Pk.q4({UM}))), True{{}},
    Equal.cong(Nat, Bool, z => Nat.is_lt({UM}, 4n+z), {SS}, RL41.dd(Pk.q4({UM})), Equal.sym(Nat, RL41.dd(Pk.q4({UM})), {SS}, eS)), RL45.Q4UP({UM}))

# t < ss + 516 (t < n + 512)
def TSM.b(b: Bool, +t: U32, +n: U32, +hb: {{U32.is_lt(t, n) == b : Bool}}, +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}})
    -> {{Nat.is_lt(U32.to_nat(t), Nat.add({SS}, 516n)) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      +eU = Equal.cong(Bool, Nat, z => U32.to_nat(Tar.pick(z, t, n)), U32.is_lt(t, n), True{{}}, hb)
      +h1 = Nt.lt.rw(U32.to_nat(t), {UM}, 4n+{SS}, Equal.sym(Nat, {UM}, U32.to_nat(t), eU), TSQ(t, n))
      L516(U32.to_nat(t), {SS}, h1)
    case False{{}}:
      +eU = Equal.cong(Bool, Nat, z => U32.to_nat(Tar.pick(z, t, n)), U32.is_lt(t, n), False{{}}, hb)
      +h1 = Nt.lt.rw(U32.to_nat(n), {UM}, 4n+{SS}, Equal.sym(Nat, {UM}, U32.to_nat(n), eU), TSQ(t, n))
      +h2 = Nt.lt.addl(512n, U32.to_nat(n), 4n+{SS}, h1)
      +h3 = Arr.BP.lt.trans(U32.to_nat(t), 512n+U32.to_nat(n), 516n+{SS}, ht, h2)
      Nt.lt.sub2(U32.to_nat(t), Nat.add({SS}, 516n), 516n+{SS}, Nt.add.comm({SS}, 516n), h3)

# the new look's t is below 516
def TSMALL(+t: U32, +n: U32, +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}})
    -> {{Nat.is_lt(U32.to_nat({T2_}), 516n) == True{{}} : Bool}}:
  +h = TSM.b(U32.is_lt(t, n), t, n, {{==}}, ht)
  Nt.lt.rw(U32.to_nat({T2_}), {D}, 516n, Arr.BP.U.sub(t, {SSV}, RL42.SS_S(t, n)), SUBLTK(U32.to_nat(t), {SS}, 515n, h))
""")

GVv = "RL43.gv(Tar.wcap(), inp, base, t, n)"
WVv = "RL43.wv(Tar.wcap(), t, n)"
KV = "RL43.kv(t, n)"
Wc = "U32.to_nat(Tar.wcap())"
NN2 = f"U32.to_nat({N2})"
Z2 = f"({N2} - 32768 : U32)"
Zc = "(Tar.wcap() - 32768 : U32)"
TT = f"U32.to_nat({T2_})"
eN2 = chain("Nat", [NN2, f"Nat.add({KP}, {G})", f"Nat.add({KP}, {WV})", f"Nat.add({KP}, Nat.sub({Wc}, U32.to_nat({KV})))", f"Nat.add({KP}, Nat.sub({Wc}, {KP}))", Wc], [
    "RL43.NV(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())",
    cong("Nat", "Nat", f"z => Nat.add({KP}, z)", G, WV, "eGW"),
    cong("Nat", "Nat", f"z => Nat.add({KP}, z)", WV, f"Nat.sub({Wc}, U32.to_nat({KV}))", "eW"),
    cong("Nat", "Nat", f"z => Nat.add({KP}, Nat.sub({Wc}, z))", f"U32.to_nat({KV})", KP, "eK"),
    f"RL36.ADDSUB({KP}, {Wc}, Nt.le.flip({KP}, {Wc}, hKP))"])
hAN = trans("Bool", f"Nat.is_lt(U32.to_nat(32768), {NN2})", f"Nat.is_lt(U32.to_nat(32768), {Wc})", "True{}",
            cong("Nat", "Bool", "z => Nat.is_lt(U32.to_nat(32768), z)", NN2, Wc, "eN2"),
            trans("Bool", f"Nat.is_lt(U32.to_nat(32768), {Wc})", "U32.is_lt(32768, Tar.wcap())", "True{}", "RL38.LTU(32768, Tar.wcap())", "hk1"))
hA = trans("Bool", f"U32.is_lt(32768, {N2})", f"Nat.is_lt(U32.to_nat(32768), {NN2})", "True{}",
           sym("Bool", f"Nat.is_lt(U32.to_nat(32768), {NN2})", f"U32.is_lt(32768, {N2})", f"RL38.LTU(32768, {N2})"), "hAN")
eZ = chain("Nat", [f"U32.to_nat({Z2})", f"Nat.sub({NN2}, U32.to_nat(32768))", f"Nat.sub({Wc}, U32.to_nat(32768))", f"U32.to_nat({Zc})"], [
    f"Arr.BP.U.sub({N2}, 32768, Arr.V.Lt.asym(U32.to_nat(32768), {NN2}, hAN))",
    cong("Nat", "Nat", "z => Nat.sub(z, U32.to_nat(32768))", NN2, Wc, "eN2"),
    sym("Nat", f"U32.to_nat({Zc})", f"Nat.sub({Wc}, U32.to_nat(32768))", f"Arr.BP.U.sub(Tar.wcap(), 32768, {trans('Bool', f'Nat.is_lt({Wc}, U32.to_nat(32768))', 'U32.is_lt(Tar.wcap(), 32768)', 'False{}', 'RL38.LTU(Tar.wcap(), 32768)', 'hk2')})")])
P(GEN_R(f"""# not at the input's end: the window is full (wcap bytes), with 32 KiB past t'
def ROOMA(+inp: {LU}, +base: U64.U64, +t: U32, +n: U32,
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+{Wc}) == True{{}} : Bool}},
    +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}},
    +he: {{{E2} == False{{}} : Bool}}) -> {{hroom({T2_}, {N2}) == True{{}} : Bool}}:
  +eK = RL42.KEEP(n, {SSV}, RL42.SS_N(t, n))
  +hKP = Nt.le.trans({KP}, {N}, {Wc}, RL43.SUBLE({N}, {SS}), hN)
  +hKV = Equal.trans(Bool, Nat.is_lt({Wc}, U32.to_nat({KV})), Nat.is_lt({Wc}, {KP}), False{{}}, Equal.cong(Nat, Bool, z => Nat.is_lt({Wc}, z), U32.to_nat({KV}), {KP}, eK), Nt.le.flip({KP}, {Wc}, hKP))
  +eW = Arr.BP.U.sub(Tar.wcap(), {KV}, hKV)
  +eG = RL43.GV(18n, {{==}}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18())
  +hle = RL43.TKLE({BS0}, {WV})
  +hnlt = Equal.trans(Bool, Nat.is_lt({G}, {WV}), Nat.is_lt(U32.to_nat({GVv}), {WV}), False{{}},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, {WV}), {G}, U32.to_nat({GVv}), Equal.sym(Nat, U32.to_nat({GVv}), {G}, eG)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat({GVv}), {WV}), {E2}, False{{}}, RL38.LTU({GVv}, {WVv}), he))
  +eGW = LEQ({G}, {WV}, hle, hnlt)
  +eN2 = {eN2}
  +hAN = {hAN}
  +hA = {hA}
  +eZ = {eZ}
  +h516 = W516({Zc}, hk3)
  +htz = Nt.lt.sub2({TT}, U32.to_nat({Z2}), U32.to_nat({Zc}), eZ, Arr.BP.lt.trans({TT}, 516n, U32.to_nat({Zc}), TSMALL(t, n, ht), h516))
  +eC = Equal.trans(Bool, U32.is_le({T2_}, {Z2}), Bool.not(Nat.is_lt(U32.to_nat({Z2}), {TT})), True{{}}, Arr.BP.U.le({T2_}, {Z2}),
    Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(U32.to_nat({Z2}), {TT}), False{{}}, Arr.V.Lt.asym({TT}, U32.to_nat({Z2}), htz)))
  Equal.trans(Bool, hroom({T2_}, {N2}), U32.is_le({T2_}, {Z2}), True{{}},
    Equal.cong(Bool, Bool, z => (z && U32.is_le({T2_}, {Z2})), U32.is_lt(32768, {N2}), True{{}}, hA), eC)
"""))
P(f"""def RA.b(b: Bool, +inp: {LU}, +base: U64.U64, +t: U32, +n: U32,
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+{Wc}) == True{{}} : Bool}},
    +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}},
    +hb: {{{E2} == b : Bool}}) -> RDYH(b, {T2_}, {N2}):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      ROOMA(18n, {{==}}, Tar.wcap(), RL43.WB18(), {{==}}, {{==}}, {{==}}, inp, base, t, n, hN, ht, hb)

def RDY_AFTER(+inp: {LU}, +base: U64.U64, +t: U32, +n: U32,
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+{Wc}) == True{{}} : Bool}},
    +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}}) -> RDYH({E2}, {T2_}, {N2}):
  RA.b({E2}, inp, base, t, n, hN, ht, {{==}})
""")


def MW():
    return "Tar.Mw{os, ps, inp, out, th, tr, ms, log}"


def LOOK(f, T, t, n, b, e):
    return f"Tar.m_turn(Tar.pl_go({f}, o, Tar.AcWin{{Tar.WHead{{{t}}}, Arr.AR.toArr({T}), Tar.CIn{{{n}, {b}, {e}, ip}}}}, x, v), {MW()})"


MWP = f"os: Tar.Oq, +ps: M.Ps, +inp: {LU}, +out: {LU}, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
MWA = "os, ps, inp, out, th, tr, ms, log"
REF = f"Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, Tar.WHead{{t}}, t, Arr.AR.toArr(T), Tar.CIn{{n, base, False{{}}, ip}}, x, v), x, v), {MW()}))"
hstep = trans("Tar.Mt", f"Tar.m_steps(1n, {LOOK('1n+f', 'T', 't', 'n', 'base', 'False{}')})", REF, LOOK("f", NT2, T2_, N2, B2_, E2),
              cong("Bool", "Tar.Mt", f"z => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.hd_go(False{{}}, z, Arr.AR.toArr(T), t, n, Tar.CIn{{n, base, False{{}}, ip}}, f, o, x, v), x, v), {MW()}))", "hroom(t, n)", "False{}", "hr"),
              f"RL47.STEP18q(f, o, Tar.WHead{{t}}, t, T, hp, n, base, False{{}}, ip, x, v, {MWA}, hN)")
P(f"""# The step: a look not at the input's end, no room: the refill
# -----------------------------------------------------------

def HSTEP(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +hp: {{Arr.AR.perf(18n, T) == True{{}} : Bool}}, +n: U32, +base: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    {MWP},
    +hN: {{Nat.is_lt(U32.to_nat(n), 1n+{Wc}) == True{{}} : Bool}},
    +hr: {{hroom(t, n) == False{{}} : Bool}})
    -> {{Tar.m_steps(1n, {LOOK('1n+f', 'T', 't', 'n', 'base', 'False{}')}) == {LOOK('f', NT2, T2_, N2, B2_, E2)} : Tar.Mt}}:
  {hstep}
""")

# READYq
P(f"""# Any look at fuel 1 + f2 (a park at f = 0), any oracle
# -----------------------------------------------------

def PARKq(+o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    {MWP},
    +hz: {{U64.is_zero(o) == False{{}} : Bool}})
    -> {{Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{{W, a, src}}, x, v), {MW()}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{{W, a, src}}, x, v), {MW()}) : Tar.Mt}}:
  %Equal.sym(Bool, U64.is_zero(o), False{{}}, hz) : {{Tar.m_steps(1n, Tar.m_turn(Tar.park_win(_, o, W, a, src, x, v), {MW()})) == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{{W, a, src}}, x, v), {MW()}) : Tar.Mt}}
  {{==}}

def RDYq(+f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    {MWP}) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
    Sigma<&1, &1, {{Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{{W, a, src}}, x, v), {MW()}))
        == Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{{W, a, src}}, x, v), {MW()}) : Tar.Mt}},
      e => {{Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{{}} : Bool}}>>>>

def READYq(f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    {MWP},
    +hz: {{RL28.kz(f, o) == False{{}} : Bool}}) -> RDYq(f, o, W, a, src, x, v, {MWA}):
  match f:
    case 1n+(+q):
      (0n, (q, (o, ({{==}}, Nt.lt.succ(RL29.lw(1n+q, o), 1n+RL29.lw(1n+q, o), Nt.lt.self2(RL29.lw(1n+q, o)))))))
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +X = Tar.xinner(o2)
      +O2 = U64.to_nat(o2)
      +eq = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{{W, a, src}}, x, v), {MW()})),
        Tar.m_turn(Tar.pl_go(X, o2, Tar.AcWin{{W, a, src}}, x, v), {MW()}),
        Tar.m_turn(Tar.pl_go(1n+RL34.pf(X), o2, Tar.AcWin{{W, a, src}}, x, v), {MW()}),
        PARKq(o, W, a, src, x, v, {MWA}, hz),
        Equal.cong(Nat, Tar.Mt, k => Tar.m_turn(Tar.pl_go(k, o2, Tar.AcWin{{W, a, src}}, x, v), {MW()}), X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2))))
      +bd = Equal.trans(Bool, Nat.is_lt(U64.to_nat(o), 3n+Nat.add(RL34.pf(X), O2)), Nat.is_lt(1n+O2, 3n+Nat.add(RL34.pf(X), O2)), True{{}},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n+Nat.add(RL34.pf(X), O2)), U64.to_nat(o), 1n+O2, T2.YE(o, hz)),
        Nt.lt.succ(O2, 1n+Nat.add(RL34.pf(X), O2), Nt.le.addl(RL34.pf(X), O2)))
      (1n, (RL34.pf(X), (o2, (eq, bd))))
""")

# HEAD
HP = f"+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, {MWP}, +S: {LU}"
HA = f"f, o, T, t, n, base, eof, ip, x, v, {MWA}, S"


def HAe(e):
    return f"f, o, T, t, n, base, {e}, ip, x, v, {MWA}, S"


HYP = (f"+hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +h8: {{RL40.m8(inp) == inp : {LU}}},\n"
       f"    +ht: {{Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{{}} : Bool}}")
P(f"""# HEAD: the header look made ready
# --------------------------------

def HDT({HP.replace("os: Tar.Oq", "-os: Tar.Oq")}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {{Tar.m_steps(C, {LOOK('1n+f', 'T', 't', 'n', 'base', 'eof')}) == {LOOK('f2', 'T2', 't2', 'n2', 'base2', 'eof2')} : Tar.Mt}}, e =>
  Sigma<&1, &1, SJ(T2, t2, n2, base2, eof2, inp, S), j =>
  Sigma<&1, &1, RDYH(eof2, t2, n2), r =>
  {{Nat.is_lt(f, 1n+f2) == True{{}} : Bool}}>>>>>>>>>>

def MKHDT({HP.replace("os: Tar.Oq", "-os: Tar.Oq")}, +C: Nat, +f2: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, eof2: Bool,
    +e: {{Tar.m_steps(C, {LOOK('1n+f', 'T', 't', 'n', 'base', 'eof')}) == {LOOK('f2', 'T2', 't2', 'n2', 'base2', 'eof2')} : Tar.Mt}},
    j: SJ(T2, t2, n2, base2, eof2, inp, S), r: RDYH(eof2, t2, n2), +hf: {{Nat.is_lt(f, 1n+f2) == True{{}} : Bool}}) -> HDT({HA}):
  (C, (f2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (r, hf))))))))))

def HEAD.r({HP.replace('+eof: Bool, ', '')}, r: Bool, +hr: {{hroom(t, n) == r : Bool}},
    {HYP},
    j: SJ(T, t, n, base, False{{}}, inp, S)) -> HDT({HAe('False{}')}):
  match r:
    case True{{}}:
      MKHDT({HAe('False{}')}, 0n, 1n+f, T, t, n, base, False{{}}, {{==}}, j, hr, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{{}}:
      match j:
        case (+hp, j1):
          match j1:
            case (+hJ, j2):
              match j2:
                case (+hN, j3):
                  match j3:
                    case (+hB, j4):
                      match j4:
                        case (hq, he):
                          match hq:
                            case (+q, +eq):
                              MKHDT({HAe('False{}')}, 1n, f, {NT2}, {T2_}, {N2}, {B2_}, {E2},
                                HSTEP(f, o, t, T, hp, n, base, ip, x, v, {MWA}, hN, hr),
                                SJ_IN.a(T, t, n, base, False{{}}, inp, S, hI, h8, hp, hJ, hN, hB, q, eq),
                                RDY_AFTER(inp, base, t, n, hN, ht),
                                Nt.lt.self(f))

def HEAD({HP.replace('+eof: Bool', 'eof: Bool')},
    {HYP},
    j: SJ(T, t, n, base, eof, inp, S)) -> HDT({HA}):
  match eof:
    case True{{}}:
      MKHDT({HAe('True{}')}, 0n, 1n+f, T, t, n, base, True{{}}, {{==}}, j, Unit{{}}, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{{}}:
      HEAD.r({HAe('False{}').replace(', False{}', '', 1)}, hroom(t, n), {{==}}, hI, h8, ht, j)
""")

print("\n".join(out))
