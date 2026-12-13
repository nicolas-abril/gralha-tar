# L1 (session 3a), part 1. The walks are folds over their events (VW_EV,
# VROOTS_EV: each kid met, with its path, in walk order), and over any
# event list where every inode comes up no more often than its link count
# the countdown (cd = True) gives the plain walk's entries (CD). L1_EV: the
# two root walks agree when the root walk's events satisfy that count.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Events
# ------

# a kid met by a walk: its inode and path
type Ev is Data:
  Ev{i: Nat, p: String}

# the walk's events below kids (vw's order)
def evs(+fuel: Nat, kids: List<&2, Fs.Kid>, +w: Fs.World, +pre: String) -> List<&2, Ev>:
  match fuel, kids:
    case f, Nil{}:
      []
    case 0n, Con{k, r}:
      []
    case 1n+f, Con{Fs.Kid{+name, +i}, +rest}:
      +p = String.append(pre, name)
      Ev{i, p} <> List.append(&2, Ev, evs(f, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(p, "/")), evs(1n+f, rest, w, pre))

def evroot(rv: M.Rv, +w: Fs.World, +p: String) -> List<&2, Ev>:
  match rv:
    case M.VHit{d, nm, +i}:
      Ev{i, p} <> evs(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(p, "/"))
    case M.VMiss{d, nm}:
      []
    case M.VErr{e}:
      []

# the root walk's events (vroots' order)
def evr(roots: List<&2, String>, +w: Fs.World) -> List<&2, Ev>:
  match roots:
    case Nil{}:
      []
    case Con{+b, +t}:
      List.append(&2, Ev, evroot(M.res(w, Fs.cwd(w), b, False{}), w, M.root_path(b)), evr(t, w))

# the walk's accumulator over events
def efold(+cd: Bool, +w: Fs.World, es: List<&2, Ev>, acc: M.Va) -> M.Va:
  match es:
    case Nil{}:
      acc
    case Con{Ev{+i, +p}, t}:
      efold(cd, w, t, M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, acc))

def EF_APP(xs: List<&2, Ev>, +ys: List<&2, Ev>, +cd: Bool, +w: Fs.World, +acc: M.Va) -> {efold(cd, w, List.append(&2, Ev, xs, ys), acc) == efold(cd, w, ys, efold(cd, w, xs, acc)) : M.Va}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ev{+i, +p}, t}:
      EF_APP(t, ys, cd, w, M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, acc))

# VW_EV: the walk below kids is the fold over its events
def VW_EV(+fuel: Nat, kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {M.vw(fuel, kids, cd, w, pre, acc) == efold(cd, w, evs(fuel, kids, w, pre), acc) : M.Va}:
  match fuel, kids:
    case 0n, Nil{}:
      {==}
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      {==}
    case 1n+g, Con{Fs.Kid{+name, +i}, +rest}:
      +p = String.append(pre, name)
      +sk = M.subkids(M.nget(Fs.nodes(w), i))
      +q = String.append(p, "/")
      +A = M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, acc)
      +E1 = evs(g, sk, w, q)
      +E2 = evs(1n+g, rest, w, pre)
      +B = M.vw(g, sk, cd, w, q, A)
      Equal.trans(M.Va, M.vw(1n+g, rest, cd, w, pre, B), efold(cd, w, E2, efold(cd, w, E1, A)), efold(cd, w, List.append(&2, Ev, E1, E2), A),
        Equal.trans(M.Va, M.vw(1n+g, rest, cd, w, pre, B), efold(cd, w, E2, B), efold(cd, w, E2, efold(cd, w, E1, A)),
          VW_EV(1n+g, rest, cd, w, pre, B),
          Equal.cong(M.Va, M.Va, z => efold(cd, w, E2, z), B, efold(cd, w, E1, A), VW_EV(g, sk, cd, w, q, A))),
        Equal.sym(M.Va, efold(cd, w, List.append(&2, Ev, E1, E2), A), efold(cd, w, E2, efold(cd, w, E1, A)), EF_APP(E1, E2, cd, w, A)))

def VROOT_EV(rv: M.Rv, +cd: Bool, +w: Fs.World, +p: String, +acc: M.Va) -> {M.vroot(rv, cd, w, p, acc) == efold(cd, w, evroot(rv, w, p), acc) : M.Va}:
  match rv:
    case M.VHit{d, nm, +i}:
      +n = M.nget(Fs.nodes(w), i)
      VW_EV(M.nlen(Fs.nodes(w)), M.subkids(n), cd, w, String.append(p, "/"), M.vemit(cd, n, i, p, w, acc))
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

# VROOTS_EV: the root walk is the fold over its events
def VROOTS_EV(roots: List<&2, String>, +cd: Bool, +w: Fs.World, +acc: M.Va) -> {M.vroots(roots, cd, w, acc) == efold(cd, w, evr(roots, w), acc) : M.Va}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +rv = M.res(w, Fs.cwd(w), b, False{})
      +R = evroot(rv, w, M.root_path(b))
      +A = M.vroot(rv, cd, w, M.root_path(b), acc)
      Equal.trans(M.Va, M.vroots(t, cd, w, A), efold(cd, w, evr(t, w), efold(cd, w, R, acc)), efold(cd, w, List.append(&2, Ev, R, evr(t, w)), acc),
        Equal.trans(M.Va, M.vroots(t, cd, w, A), efold(cd, w, evr(t, w), A), efold(cd, w, evr(t, w), efold(cd, w, R, acc)),
          VROOTS_EV(t, cd, w, A),
          Equal.cong(M.Va, M.Va, z => efold(cd, w, evr(t, w), z), A, efold(cd, w, R, acc), VROOT_EV(rv, cd, w, M.root_path(b), acc))),
        Equal.sym(M.Va, efold(cd, w, List.append(&2, Ev, R, evr(t, w)), acc), efold(cd, w, evr(t, w), efold(cd, w, R, acc)), EF_APP(R, evr(t, w), cd, w, acc)))

# Small facts
# -----------

def AND_TT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

def ORR(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def NEQ_R(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      NEQ_R(p)

def NEQ_S(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, h)
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({1n+p == 0n : Nat}, h)
    case 1n+p, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, NEQ_S(p, q, h))

def SUB0(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def ISN(m: Maybe<&2, String>, +h: {Maybe.is_none(&2, String, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, String>}:
  match m:
    case None{}:
      {==}
    case Some{x}:
      Arr.C1.Bool.clash.ft({Some{x} == None{} : Maybe<&2, String>}, h)

# c <= c2 and c2 <= l: c <= l
def NLT_MONO(c: Nat, c2: Nat, l: Nat, +hle: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, +h: {Bool.not(Nat.is_lt(l, c2)) == True{} : Bool}) -> {Bool.not(Nat.is_lt(l, c)) == True{} : Bool}:
  match c, c2, l:
    case 0n, c2, l:
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(l, 0n), False{}, Nt.lt0(l))
    case 1n+a, 0n, l:
      Nt.nolt0({Bool.not(Nat.is_lt(l, 1n+a)) == True{} : Bool}, a, hle)
    case 1n+a, 1n+b, 0n:
      Arr.C1.Bool.clash.ft({Bool.not(Nat.is_lt(0n, 1n+a)) == True{} : Bool}, h)
    case 1n+a, 1n+b, 1n+k:
      NLT_MONO(a, b, k, hle, h)

# 1 + c <= nl: c <= nl - 1
def SUB1(nl: Nat, +c: Nat, +h: {Bool.not(Nat.is_lt(nl, 1n+c)) == True{} : Bool}) -> {Bool.not(Nat.is_lt(Nat.sub(nl, 1n), c)) == True{} : Bool}:
  match nl:
    case 0n:
      Arr.C1.Bool.clash.ft({Bool.not(Nat.is_lt(0n, c)) == True{} : Bool}, h)
    case 1n+n0:
      Equal.trans(Bool, Bool.not(Nat.is_lt(Nat.sub(n0, 0n), c)), Bool.not(Nat.is_lt(n0, c)), True{},
        Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, c)), Nat.sub(n0, 0n), n0, SUB0(n0)), h)

def C0.b(n0: Nat, +c0: Nat, +h1: {Bool.not(Nat.is_lt(n0, 1n+c0)) == True{} : Bool}, +h2: {Nat.is_lt(0n, n0) == False{} : Bool}) -> {1n+c0 == 0n : Nat}:
  match n0:
    case 0n:
      Arr.C1.Bool.clash.ft({1n+c0 == 0n : Nat}, h1)
    case 1n+m:
      Arr.C1.Bool.clash.tf({1n+c0 == 0n : Nat}, h2)

# 1 + c <= nl <= 1: c = 0
def C0(c: Nat, nl: Nat, +h1: {Bool.not(Nat.is_lt(nl, 1n+c)) == True{} : Bool}, +h2: {Nat.is_lt(1n, nl) == False{} : Bool}) -> {c == 0n : Nat}:
  match c, nl:
    case 0n, nl:
      {==}
    case 1n+c0, 0n:
      Arr.C1.Bool.clash.ft({1n+c0 == 0n : Nat}, h1)
    case 1n+c0, 1n+n0:
      C0.b(n0, c0, h1, h2)

# The count invariant
# -------------------

# the events naming x
def ec(es: List<&2, Ev>, +x: Nat) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{Ev{j, p}, t}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(j, x), 1n, 0n), ec(t, x))

# hl's first entry for x has path q and at least c links left
def hok(hl: List<&2, M.Hl>, +x: Nat, +q: String, +c: Nat) -> Bool:
  match hl:
    case Nil{}:
      False{}
    case Con{M.Hl{j, +p, +l}, t}:
      Bool.pick(Bool, Nat.is_eq(j, x), Bool.and(String.eq(p, q), Bool.not(Nat.is_lt(l, c))), hok(t, x, q, c))

# x still to come c times, the plain walk's memory of x being f: the
# countdown's memory agrees and lasts (or x is new to both and c <= nl)
def okf(f: Maybe<&2, String>, +T: List<&2, M.Hl>, +x: Nat, +c: Nat, +nl: Nat) -> Bool:
  match f:
    case None{}:
      Bool.and(Maybe.is_none(&2, String, M.hfind(T, x)), Bool.not(Nat.is_lt(nl, c)))
    case Some{q}:
      hok(T, x, q, c)

def okc(+x: Nat, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +c: Nat, +ns: List<&2, Fs.Node>) -> Bool:
  Bool.or(Nat.is_eq(c, 0n), okf(M.hfind(F, x), T, x, c, M.nlink(ns, x)))

# okc for every inode of ys, counted in es
def invl(ys: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +es: List<&2, Ev>, +ns: List<&2, Fs.Node>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{Ev{+y, py}, t}:
      Bool.and(okc(y, T, F, ec(es, y), ns), invl(t, T, F, es, ns))

def EC_EQ(+i: Nat, +p: String, +t: List<&2, Ev>) -> {ec(Ev{i, p} <> t, i) == 1n+ec(t, i) : Nat}:
  Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), ec(t, i)), Nat.is_eq(i, i), True{}, NEQ_R(i))

def EC_NE(+i: Nat, +p: String, +t: List<&2, Ev>, +y: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {ec(Ev{i, p} <> t, y) == ec(t, y) : Nat}:
  Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), ec(t, y)), Nat.is_eq(i, y), False{}, hb)

def EC_LE(+i: Nat, +p: String, +t: List<&2, Ev>, +y: Nat) -> {Nat.is_lt(ec(t, y), 1n+ec(Ev{i, p} <> t, y)) == True{} : Bool}:
  Nt.le.addl(Bool.pick(Nat, Nat.is_eq(i, y), 1n, 0n), ec(t, y))

def HOK_MONO.b(b: Bool, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +y: Nat, +q: String, +c: Nat, +c2: Nat, +hle: {Nat.is_lt(c, 1n+c2) == True{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, c2))), hok(t, y, q, c2)) == True{} : Bool},
    ih: @+h3: {hok(t, y, q, c2) == True{} : Bool} -> {hok(t, y, q, c) == True{} : Bool})
    -> {Bool.pick(Bool, b, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, c))), hok(t, y, q, c)) == True{} : Bool}:
  match b:
    case True{}:
      AND_TT(String.eq(pj, q), Bool.not(Nat.is_lt(l, c)), F1.andl(String.eq(pj, q), Bool.not(Nat.is_lt(l, c2)), h),
        NLT_MONO(c, c2, l, hle, F1.andr(String.eq(pj, q), Bool.not(Nat.is_lt(l, c2)), h)))
    case False{}:
      ih(h)

def HOK_MONO(T: List<&2, M.Hl>, +y: Nat, +q: String, +c: Nat, +c2: Nat, +hle: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, +h: {hok(T, y, q, c2) == True{} : Bool}) -> {hok(T, y, q, c) == True{} : Bool}:
  match T:
    case Nil{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case Con{M.Hl{+j, +pj, +l}, +t}:
      HOK_MONO.b(Nat.is_eq(j, y), pj, l, t, y, q, c, c2, hle, h, +h3 => HOK_MONO(t, y, q, c, c2, hle, h3))

def OKF_MONO(f: Maybe<&2, String>, +T: List<&2, M.Hl>, +y: Nat, +c: Nat, +c2: Nat, +nl: Nat, +hle: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, +h: {okf(f, T, y, c2, nl) == True{} : Bool}) -> {okf(f, T, y, c, nl) == True{} : Bool}:
  match f:
    case None{}:
      +a = Maybe.is_none(&2, String, M.hfind(T, y))
      AND_TT(a, Bool.not(Nat.is_lt(nl, c)), F1.andl(a, Bool.not(Nat.is_lt(nl, c2)), h), NLT_MONO(c, c2, nl, hle, F1.andr(a, Bool.not(Nat.is_lt(nl, c2)), h)))
    case Some{q}:
      HOK_MONO(T, y, q, c, c2, hle, h)

def OKC_MONO(c: Nat, c2: Nat, +y: Nat, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +hle: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, +h: {okc(y, T, F, c2, ns) == True{} : Bool}) -> {okc(y, T, F, c, ns) == True{} : Bool}:
  match c, c2:
    case 0n, c2:
      {==}
    case 1n+a, 0n:
      Nt.nolt0({okc(y, T, F, 1n+a, ns) == True{} : Bool}, a, hle)
    case 1n+a, 1n+b:
      OKF_MONO(M.hfind(F, y), T, y, 1n+a, 1n+b, M.nlink(ns, y), hle, h)

def OK_TL(+y: Nat, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +h: {okc(y, T, F, ec(Ev{i, p} <> t, y), ns) == True{} : Bool}) -> {okc(y, T, F, ec(t, y), ns) == True{} : Bool}:
  OKC_MONO(ec(t, y), ec(Ev{i, p} <> t, y), y, T, F, ns, EC_LE(i, p, t, y), h)

def INVL_TL(ys: List<&2, Ev>, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +h: {invl(ys, T, F, Ev{i, p} <> t, ns) == True{} : Bool}) -> {invl(ys, T, F, t, ns) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev{+y, py}, +ty}:
      +a = okc(y, T, F, ec(Ev{i, p} <> t, y), ns)
      +b = invl(ty, T, F, Ev{i, p} <> t, ns)
      AND_TT(okc(y, T, F, ec(t, y), ns), invl(ty, T, F, t, ns), OK_TL(y, i, p, t, T, F, ns, F1.andl(a, b, h)), INVL_TL(ty, i, p, t, T, F, ns, F1.andr(a, b, h)))

# okc depends on F only through hfind(F, y) and on T only through okf
def OKC_EQ(+y: Nat, +T2: List<&2, M.Hl>, +F2: List<&2, M.Hl>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +c: Nat, +ns: List<&2, Fs.Node>,
    +hf: {M.hfind(F2, y) == M.hfind(F, y) : Maybe<&2, String>},
    +ho: {okf(M.hfind(F, y), T2, y, c, M.nlink(ns, y)) == okf(M.hfind(F, y), T, y, c, M.nlink(ns, y)) : Bool})
    -> {okc(y, T2, F2, c, ns) == okc(y, T, F, c, ns) : Bool}:
  +nl = M.nlink(ns, y)
  Equal.trans(Bool, Bool.or(Nat.is_eq(c, 0n), okf(M.hfind(F2, y), T2, y, c, nl)), Bool.or(Nat.is_eq(c, 0n), okf(M.hfind(F, y), T2, y, c, nl)), Bool.or(Nat.is_eq(c, 0n), okf(M.hfind(F, y), T, y, c, nl)),
    Equal.cong(Maybe<&2, String>, Bool, z => Bool.or(Nat.is_eq(c, 0n), okf(z, T2, y, c, nl)), M.hfind(F2, y), M.hfind(F, y), hf),
    Equal.cong(Bool, Bool, z => Bool.or(Nat.is_eq(c, 0n), z), okf(M.hfind(F, y), T2, y, c, nl), okf(M.hfind(F, y), T, y, c, nl), ho))

# a step whose inode i is not y leaves y's okc as it was (counts in t)
def OK_NE(+y: Nat, +i: Nat, +p: String, +t: List<&2, Ev>, +T2: List<&2, M.Hl>, +F2: List<&2, M.Hl>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>,
    +hb: {Nat.is_eq(i, y) == False{} : Bool},
    +hf: {M.hfind(F2, y) == M.hfind(F, y) : Maybe<&2, String>},
    +ho: {okf(M.hfind(F, y), T2, y, ec(t, y), M.nlink(ns, y)) == okf(M.hfind(F, y), T, y, ec(t, y), M.nlink(ns, y)) : Bool},
    +h: {okc(y, T, F, ec(Ev{i, p} <> t, y), ns) == True{} : Bool})
    -> {okc(y, T2, F2, ec(t, y), ns) == True{} : Bool}:
  Equal.trans(Bool, okc(y, T2, F2, ec(t, y), ns), okc(y, T, F, ec(t, y), ns), True{}, OKC_EQ(y, T2, F2, T, F, ec(t, y), ns, hf, ho),
    Equal.trans(Bool, okc(y, T, F, ec(t, y), ns), okc(y, T, F, ec(Ev{i, p} <> t, y), ns), True{},
      Equal.cong(Nat, Bool, z => okc(y, T, F, z, ns), ec(t, y), ec(Ev{i, p} <> t, y), Equal.sym(Nat, ec(Ev{i, p} <> t, y), ec(t, y), EC_NE(i, p, t, y, hb))), h))

# y's okc proved at i = y
def OK_AT(+y: Nat, +i: Nat, +T2: List<&2, M.Hl>, +F2: List<&2, M.Hl>, +t: List<&2, Ev>, +ns: List<&2, Fs.Node>, +hb: {Nat.is_eq(i, y) == True{} : Bool}, +hi: {okc(i, T2, F2, ec(t, i), ns) == True{} : Bool}) -> {okc(y, T2, F2, ec(t, y), ns) == True{} : Bool}:
  Equal.trans(Bool, okc(y, T2, F2, ec(t, y), ns), okc(i, T2, F2, ec(t, i), ns), True{},
    Equal.cong(Nat, Bool, z => okc(z, T2, F2, ec(t, z), ns), y, i, Equal.sym(Nat, i, y, NEQ_S(i, y, hb))), hi)

# New entries: hl gains Hl{i, p, L}
# ---------------------------------

def HF_CONS_NE(+i: Nat, +p: String, +L: Nat, +F: List<&2, M.Hl>, +y: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {M.hfind(M.Hl{i, p, L} <> F, y) == M.hfind(F, y) : Maybe<&2, String>}:
  Equal.cong(Bool, Maybe<&2, String>, z => Bool.pick(Maybe<&2, String>, z, Some{p}, M.hfind(F, y)), Nat.is_eq(i, y), False{}, hb)

def OKF_CONS_NE(f: Maybe<&2, String>, +i: Nat, +p: String, +L: Nat, +T: List<&2, M.Hl>, +y: Nat, +c: Nat, +nl: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {okf(f, M.Hl{i, p, L} <> T, y, c, nl) == okf(f, T, y, c, nl) : Bool}:
  match f:
    case None{}:
      Equal.cong(Maybe<&2, String>, Bool, z => Bool.and(Maybe.is_none(&2, String, z), Bool.not(Nat.is_lt(nl, c))), M.hfind(M.Hl{i, p, L} <> T, y), M.hfind(T, y), HF_CONS_NE(i, p, L, T, y, hb))
    case Some{q}:
      Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, Bool.and(String.eq(p, q), Bool.not(Nat.is_lt(L, c))), hok(T, y, q, c)), Nat.is_eq(i, y), False{}, hb)

# at i itself, both remember p and the countdown has L >= c left
def OK_NEW1_I(+i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +L: Nat, +ns: List<&2, Fs.Node>, +hL: {Bool.not(Nat.is_lt(L, ec(t, i))) == True{} : Bool})
    -> {okc(i, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, ec(t, i), ns) == True{} : Bool}:
  +c = ec(t, i)
  +nl = M.nlink(ns, i)
  +HT = {M.Hl{i, p, L} <> T : List<&2, M.Hl>}
  +A = Bool.and(String.eq(p, p), Bool.not(Nat.is_lt(L, c)))
  +hA = AND_TT(String.eq(p, p), Bool.not(Nat.is_lt(L, c)), F1.seq(p), hL)
  +hk = Equal.trans(Bool, Bool.pick(Bool, Nat.is_eq(i, i), A, hok(T, i, p, c)), A, True{},
    Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, A, hok(T, i, p, c)), Nat.is_eq(i, i), True{}, NEQ_R(i)), hA)
  +hf = Equal.trans(Bool, okf(Bool.pick(Maybe<&2, String>, Nat.is_eq(i, i), Some{p}, M.hfind(F, i)), HT, i, c, nl), okf(Some{p}, HT, i, c, nl), True{},
    Equal.cong(Bool, Bool, z => okf(Bool.pick(Maybe<&2, String>, z, Some{p}, M.hfind(F, i)), HT, i, c, nl), Nat.is_eq(i, i), True{}, NEQ_R(i)), hk)
  ORR(Nat.is_eq(c, 0n), okf(M.hfind(M.Hl{i, p, L} <> F, i), HT, i, c, nl), hf)

def OK_NEW1.b(b: Bool, +y: Nat, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +L: Nat, +ns: List<&2, Fs.Node>,
    +hb: {Nat.is_eq(i, y) == b : Bool}, +hL: {Bool.not(Nat.is_lt(L, ec(t, i))) == True{} : Bool}, +h: {okc(y, T, F, ec(Ev{i, p} <> t, y), ns) == True{} : Bool})
    -> {okc(y, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, ec(t, y), ns) == True{} : Bool}:
  match b:
    case True{}:
      OK_AT(y, i, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, t, ns, hb, OK_NEW1_I(i, p, t, T, F, L, ns, hL))
    case False{}:
      OK_NE(y, i, p, t, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, T, F, ns, hb, HF_CONS_NE(i, p, L, F, y, hb), OKF_CONS_NE(M.hfind(F, y), i, p, L, T, y, ec(t, y), M.nlink(ns, y), hb), h)

def INVL_NEW1(ys: List<&2, Ev>, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +L: Nat, +ns: List<&2, Fs.Node>,
    +hL: {Bool.not(Nat.is_lt(L, ec(t, i))) == True{} : Bool}, +h: {invl(ys, T, F, Ev{i, p} <> t, ns) == True{} : Bool})
    -> {invl(ys, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, t, ns) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev{+y, py}, +ty}:
      +a = okc(y, T, F, ec(Ev{i, p} <> t, y), ns)
      +b = invl(ty, T, F, Ev{i, p} <> t, ns)
      AND_TT(okc(y, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, ec(t, y), ns), invl(ty, M.Hl{i, p, L} <> T, M.Hl{i, p, L} <> F, t, ns),
        OK_NEW1.b(Nat.is_eq(i, y), y, i, p, t, T, F, L, ns, {==}, hL, F1.andl(a, b, h)),
        INVL_NEW1(ty, i, p, t, T, F, L, ns, hL, F1.andr(a, b, h)))

def OK_NEW0.b(b: Bool, +y: Nat, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +L: Nat, +ns: List<&2, Fs.Node>,
    +hb: {Nat.is_eq(i, y) == b : Bool}, +hc0: {ec(t, i) == 0n : Nat}, +h: {okc(y, T, F, ec(Ev{i, p} <> t, y), ns) == True{} : Bool})
    -> {okc(y, T, M.Hl{i, p, L} <> F, ec(t, y), ns) == True{} : Bool}:
  match b:
    case True{}:
      OK_AT(y, i, T, M.Hl{i, p, L} <> F, t, ns, hb,
        Equal.cong(Nat, Bool, z => okc(i, T, M.Hl{i, p, L} <> F, z, ns), ec(t, i), 0n, hc0))
    case False{}:
      OK_NE(y, i, p, t, T, M.Hl{i, p, L} <> F, T, F, ns, hb, HF_CONS_NE(i, p, L, F, y, hb), {==}, h)

def INVL_NEW0(ys: List<&2, Ev>, +i: Nat, +p: String, +t: List<&2, Ev>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +L: Nat, +ns: List<&2, Fs.Node>,
    +hc0: {ec(t, i) == 0n : Nat}, +h: {invl(ys, T, F, Ev{i, p} <> t, ns) == True{} : Bool})
    -> {invl(ys, T, M.Hl{i, p, L} <> F, t, ns) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev{+y, py}, +ty}:
      +a = okc(y, T, F, ec(Ev{i, p} <> t, y), ns)
      +b = invl(ty, T, F, Ev{i, p} <> t, ns)
      AND_TT(okc(y, T, M.Hl{i, p, L} <> F, ec(t, y), ns), invl(ty, T, M.Hl{i, p, L} <> F, t, ns),
        OK_NEW0.b(Nat.is_eq(i, y), y, i, p, t, T, F, L, ns, {==}, hc0, F1.andl(a, b, h)),
        INVL_NEW0(ty, i, p, t, T, F, L, ns, hc0, F1.andr(a, b, h)))

# Links met again: the countdown decrements i
# -------------------------------------------

def HDF.l(b2: Bool, +j: Nat, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +y: Nat, +hjy: {Nat.is_eq(j, y) == False{} : Bool})
    -> {M.hfind(Bool.pick(List<&2, M.Hl>, b2, t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), y) == M.hfind(t, y) : Maybe<&2, String>}:
  match b2:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bool, Maybe<&2, String>, z => Bool.pick(Maybe<&2, String>, z, Some{pj}, M.hfind(t, y)), Nat.is_eq(j, y), False{}, hjy)

def JY(+j: Nat, +i: Nat, +y: Nat, +hj: {Nat.is_eq(j, i) == True{} : Bool}, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {Nat.is_eq(j, y) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(j, y), Nat.is_eq(i, y), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, y), j, i, NEQ_S(j, i, hj)), hb)

def HDF.b(b: Bool, +j: Nat, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +y: Nat, +hj: {Nat.is_eq(j, i) == b : Bool}, +hb: {Nat.is_eq(i, y) == False{} : Bool},
    +ih: {M.hfind(M.hdec(t, i), y) == M.hfind(t, y) : Maybe<&2, String>})
    -> {M.hfind(Bool.pick(List<&2, M.Hl>, b, Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), M.Hl{j, pj, l} <> M.hdec(t, i)), y) == M.hfind(M.Hl{j, pj, l} <> t, y) : Maybe<&2, String>}:
  match b:
    case True{}:
      +hjy = JY(j, i, y, hj, hb)
      Equal.trans(Maybe<&2, String>, M.hfind(Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), y), M.hfind(t, y), M.hfind(M.Hl{j, pj, l} <> t, y),
        HDF.l(Nat.is_eq(l, 1n), j, pj, l, t, y, hjy),
        Equal.sym(Maybe<&2, String>, M.hfind(M.Hl{j, pj, l} <> t, y), M.hfind(t, y), Equal.cong(Bool, Maybe<&2, String>, z => Bool.pick(Maybe<&2, String>, z, Some{pj}, M.hfind(t, y)), Nat.is_eq(j, y), False{}, hjy)))
    case False{}:
      Equal.cong(Maybe<&2, String>, Maybe<&2, String>, z => Bool.pick(Maybe<&2, String>, Nat.is_eq(j, y), Some{pj}, z), M.hfind(M.hdec(t, i), y), M.hfind(t, y), ih)

def HDEC_FIND_NE(T: List<&2, M.Hl>, +i: Nat, +y: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {M.hfind(M.hdec(T, i), y) == M.hfind(T, y) : Maybe<&2, String>}:
  match T:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +pj, +l}, +t}:
      HDF.b(Nat.is_eq(j, i), j, pj, l, t, i, y, {==}, hb, HDEC_FIND_NE(t, i, y, hb))

def HHN.l(b2: Bool, +j: Nat, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +y: Nat, +q: String, +c: Nat, +hjy: {Nat.is_eq(j, y) == False{} : Bool})
    -> {hok(Bool.pick(List<&2, M.Hl>, b2, t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), y, q, c) == hok(t, y, q, c) : Bool}:
  match b2:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(Nat.sub(l, 1n), c))), hok(t, y, q, c)), Nat.is_eq(j, y), False{}, hjy)

def HHN.b(b: Bool, +j: Nat, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +y: Nat, +q: String, +c: Nat, +hj: {Nat.is_eq(j, i) == b : Bool}, +hb: {Nat.is_eq(i, y) == False{} : Bool},
    +ih: {hok(M.hdec(t, i), y, q, c) == hok(t, y, q, c) : Bool})
    -> {hok(Bool.pick(List<&2, M.Hl>, b, Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), M.Hl{j, pj, l} <> M.hdec(t, i)), y, q, c) == hok(M.Hl{j, pj, l} <> t, y, q, c) : Bool}:
  match b:
    case True{}:
      +hjy = JY(j, i, y, hj, hb)
      Equal.trans(Bool, hok(Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), y, q, c), hok(t, y, q, c), hok(M.Hl{j, pj, l} <> t, y, q, c),
        HHN.l(Nat.is_eq(l, 1n), j, pj, l, t, y, q, c, hjy),
        Equal.sym(Bool, hok(M.Hl{j, pj, l} <> t, y, q, c), hok(t, y, q, c), Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, c))), hok(t, y, q, c)), Nat.is_eq(j, y), False{}, hjy)))
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.pick(Bool, Nat.is_eq(j, y), Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, c))), z), hok(M.hdec(t, i), y, q, c), hok(t, y, q, c), ih)

def HDEC_HOK_NE(T: List<&2, M.Hl>, +i: Nat, +y: Nat, +q: String, +c: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {hok(M.hdec(T, i), y, q, c) == hok(T, y, q, c) : Bool}:
  match T:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +pj, +l}, +t}:
      HHN.b(Nat.is_eq(j, i), j, pj, l, t, i, y, q, c, {==}, hb, HDEC_HOK_NE(t, i, y, q, c, hb))

def OKF_DEC_NE(f: Maybe<&2, String>, +T: List<&2, M.Hl>, +i: Nat, +y: Nat, +c: Nat, +nl: Nat, +hb: {Nat.is_eq(i, y) == False{} : Bool}) -> {okf(f, M.hdec(T, i), y, c, nl) == okf(f, T, y, c, nl) : Bool}:
  match f:
    case None{}:
      Equal.cong(Maybe<&2, String>, Bool, z => Bool.and(Maybe.is_none(&2, String, z), Bool.not(Nat.is_lt(nl, c))), M.hfind(M.hdec(T, i), y), M.hfind(T, y), HDEC_FIND_NE(T, i, y, hb))
    case Some{q}:
      HDEC_HOK_NE(T, i, y, q, c, hb)

def HOF.b(b: Bool, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +q: String, +c: Nat,
    +h: {Bool.pick(Bool, b, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, c))), hok(t, i, q, c)) == True{} : Bool},
    ih: @+h3: {hok(t, i, q, c) == True{} : Bool} -> {M.hfind(t, i) == Some{q} : Maybe<&2, String>})
    -> {Bool.pick(Maybe<&2, String>, b, Some{pj}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>}:
  match b:
    case True{}:
      Equal.cong(String, Maybe<&2, String>, z => Some{z}, pj, q, F1.seqs(pj, q, F1.andl(String.eq(pj, q), Bool.not(Nat.is_lt(l, c)), h)))
    case False{}:
      ih(h)

# hok finds x first with path q
def HOK_FIND(T: List<&2, M.Hl>, +i: Nat, +q: String, +c: Nat, +h: {hok(T, i, q, c) == True{} : Bool}) -> {M.hfind(T, i) == Some{q} : Maybe<&2, String>}:
  match T:
    case Nil{}:
      Arr.C1.Bool.clash.ft({None{} == Some{q} : Maybe<&2, String>}, h)
    case Con{M.Hl{+j, +pj, +l}, +t}:
      HOF.b(Nat.is_eq(j, i), pj, l, t, i, q, c, h, +h3 => HOK_FIND(t, i, q, c, h3))

def HDH.l2(l0: Nat, +j: Nat, +pj: String, +t: List<&2, M.Hl>, +i: Nat, +q: String, +c0: Nat, +hj: {Nat.is_eq(j, i) == True{} : Bool},
    +h: {Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(1n+l0, 2n+c0))) == True{} : Bool})
    -> {hok(Bool.pick(List<&2, M.Hl>, Nat.is_eq(1n+l0, 1n), t, M.Hl{j, pj, Nat.sub(1n+l0, 1n)} <> t), i, q, 1n+c0) == True{} : Bool}:
  match l0:
    case 0n:
      Arr.C1.Bool.clash.ft({hok(t, i, q, 1n+c0) == True{} : Bool}, F1.andr(String.eq(pj, q), False{}, h))
    case 1n+l1:
      +A = Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(1n+l1, 1n+c0)))
      Equal.trans(Bool, Bool.pick(Bool, Nat.is_eq(j, i), A, hok(t, i, q, 1n+c0)), A, True{},
        Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, A, hok(t, i, q, 1n+c0)), Nat.is_eq(j, i), True{}, hj), h)

def HDH.l(l: Nat, +j: Nat, +pj: String, +t: List<&2, M.Hl>, +i: Nat, +q: String, +c0: Nat, +hj: {Nat.is_eq(j, i) == True{} : Bool},
    +h: {Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, 2n+c0))) == True{} : Bool})
    -> {hok(Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), i, q, 1n+c0) == True{} : Bool}:
  match l:
    case 0n:
      Arr.C1.Bool.clash.ft({hok(Bool.pick(List<&2, M.Hl>, Nat.is_eq(0n, 1n), t, M.Hl{j, pj, Nat.sub(0n, 1n)} <> t), i, q, 1n+c0) == True{} : Bool}, F1.andr(String.eq(pj, q), False{}, h))
    case 1n+l0:
      HDH.l2(l0, j, pj, t, i, q, c0, hj, h)

def HDH.b(b: Bool, +j: Nat, +pj: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +q: String, +c0: Nat, +hj: {Nat.is_eq(j, i) == b : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, 2n+c0))), hok(t, i, q, 2n+c0)) == True{} : Bool},
    ih: @+h3: {hok(t, i, q, 2n+c0) == True{} : Bool} -> {hok(M.hdec(t, i), i, q, 1n+c0) == True{} : Bool})
    -> {hok(Bool.pick(List<&2, M.Hl>, b, Bool.pick(List<&2, M.Hl>, Nat.is_eq(l, 1n), t, M.Hl{j, pj, Nat.sub(l, 1n)} <> t), M.Hl{j, pj, l} <> M.hdec(t, i)), i, q, 1n+c0) == True{} : Bool}:
  match b:
    case True{}:
      HDH.l(l, j, pj, t, i, q, c0, hj, h)
    case False{}:
      +A = Bool.and(String.eq(pj, q), Bool.not(Nat.is_lt(l, 1n+c0)))
      Equal.trans(Bool, Bool.pick(Bool, Nat.is_eq(j, i), A, hok(M.hdec(t, i), i, q, 1n+c0)), hok(M.hdec(t, i), i, q, 1n+c0), True{},
        Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, A, hok(M.hdec(t, i), i, q, 1n+c0)), Nat.is_eq(j, i), False{}, hj), ih(h))

# a link with two or more still to come keeps the countdown's entry
def HDEC_HOK(T: List<&2, M.Hl>, +i: Nat, +q: String, +c0: Nat, +h: {hok(T, i, q, 2n+c0) == True{} : Bool}) -> {hok(M.hdec(T, i), i, q, 1n+c0) == True{} : Bool}:
  match T:
    case Nil{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case Con{M.Hl{+j, +pj, +l}, +t}:
      HDH.b(Nat.is_eq(j, i), j, pj, l, t, i, q, c0, {==}, h, +h3 => HDEC_HOK(t, i, q, c0, h3))

def OK_DEC_I(c: Nat, +i: Nat, +q: String, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>,
    +hf: {M.hfind(F, i) == Some{q} : Maybe<&2, String>}, +hT: {hok(T, i, q, 1n+c) == True{} : Bool})
    -> {okc(i, M.hdec(T, i), F, c, ns) == True{} : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+c0:
      +nl = M.nlink(ns, i)
      Equal.trans(Bool, okf(M.hfind(F, i), M.hdec(T, i), i, 1n+c0, nl), okf(Some{q}, M.hdec(T, i), i, 1n+c0, nl), True{},
        Equal.cong(Maybe<&2, String>, Bool, z => okf(z, M.hdec(T, i), i, 1n+c0, nl), M.hfind(F, i), Some{q}, hf),
        HDEC_HOK(T, i, q, c0, hT))

def OK_DEC.b(b: Bool, +y: Nat, +i: Nat, +p: String, +t: List<&2, Ev>, +q: String, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>,
    +hb: {Nat.is_eq(i, y) == b : Bool}, +hf: {M.hfind(F, i) == Some{q} : Maybe<&2, String>}, +hT: {hok(T, i, q, 1n+ec(t, i)) == True{} : Bool},
    +h: {okc(y, T, F, ec(Ev{i, p} <> t, y), ns) == True{} : Bool})
    -> {okc(y, M.hdec(T, i), F, ec(t, y), ns) == True{} : Bool}:
  match b:
    case True{}:
      OK_AT(y, i, M.hdec(T, i), F, t, ns, hb, OK_DEC_I(ec(t, i), i, q, T, F, ns, hf, hT))
    case False{}:
      OK_NE(y, i, p, t, M.hdec(T, i), F, T, F, ns, hb, {==}, OKF_DEC_NE(M.hfind(F, y), T, i, y, ec(t, y), M.nlink(ns, y), hb), h)

def INVL_DEC(ys: List<&2, Ev>, +i: Nat, +p: String, +t: List<&2, Ev>, +q: String, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +ns: List<&2, Fs.Node>,
    +hf: {M.hfind(F, i) == Some{q} : Maybe<&2, String>}, +hT: {hok(T, i, q, 1n+ec(t, i)) == True{} : Bool},
    +h: {invl(ys, T, F, Ev{i, p} <> t, ns) == True{} : Bool})
    -> {invl(ys, M.hdec(T, i), F, t, ns) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev{+y, py}, +ty}:
      +a = okc(y, T, F, ec(Ev{i, p} <> t, y), ns)
      +b = invl(ty, T, F, Ev{i, p} <> t, ns)
      AND_TT(okc(y, M.hdec(T, i), F, ec(t, y), ns), invl(ty, M.hdec(T, i), F, t, ns),
        OK_DEC.b(Nat.is_eq(i, y), y, i, p, t, q, T, F, ns, {==}, hf, hT, F1.andl(a, b, h)),
        INVL_DEC(ty, i, p, t, q, T, F, ns, hf, hT, F1.andr(a, b, h)))

# The countdown against the plain walk
# ------------------------------------

def IH(+t: List<&2, Ev>, +w: Fs.World) -> Type:
  @+xs2: List<&2, Fs.Xe> -> @+T2: List<&2, M.Hl> -> @+F2: List<&2, M.Hl> -> @+hh: {invl(t, T2, F2, t, Fs.nodes(w)) == True{} : Bool} -> {M.va_xs(efold(True{}, w, t, M.Va{xs2, T2})) == M.va_xs(efold(False{}, w, t, M.Va{xs2, F2})) : List<&2, Fs.Xe>}

# the entries after one non-directory step, as a function of its lookup z
def LF(z: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +t: List<&2, Ev>, +k: Fs.EKind, +mm: Fs.Meta, +i: Nat, +p: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>) -> List<&2, Fs.Xe>:
  M.va_xs(efold(cd, w, t, M.v_seen(z, cd, w, k, mm, i, p, M.nlink(Fs.nodes(w), i), xs, hl)))

def CD.b(b: Bool, +X: List<&2, Fs.Xe>, +i: Nat, +p: String, +t: List<&2, Ev>, +w: Fs.World, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>,
    +hb: {Nat.is_lt(1n, M.nlink(Fs.nodes(w), i)) == b : Bool}, +hc: {Bool.not(Nat.is_lt(M.nlink(Fs.nodes(w), i), 1n+ec(t, i))) == True{} : Bool},
    +h2: {invl(t, T, F, Ev{i, p} <> t, Fs.nodes(w)) == True{} : Bool}, ih: IH(t, w))
    -> {M.va_xs(efold(True{}, w, t, M.Va{X, Bool.pick(List<&2, M.Hl>, b, M.Hl{i, p, Nat.sub(M.nlink(Fs.nodes(w), i), 1n)} <> T, T)})) == M.va_xs(efold(False{}, w, t, M.Va{X, M.Hl{i, p, Nat.sub(M.nlink(Fs.nodes(w), i), 1n)} <> F})) : List<&2, Fs.Xe>}:
  match b:
    case True{}:
      +nl = M.nlink(Fs.nodes(w), i)
      ih(X, M.Hl{i, p, Nat.sub(nl, 1n)} <> T, M.Hl{i, p, Nat.sub(nl, 1n)} <> F, INVL_NEW1(t, i, p, t, T, F, Nat.sub(nl, 1n), Fs.nodes(w), SUB1(nl, ec(t, i), hc), h2))
    case False{}:
      +nl = M.nlink(Fs.nodes(w), i)
      ih(X, T, M.Hl{i, p, Nat.sub(nl, 1n)} <> F, INVL_NEW0(t, i, p, t, T, F, Nat.sub(nl, 1n), Fs.nodes(w), C0(ec(t, i), nl, hc, hb), h2))

def CD.f(f: Maybe<&2, String>, +k: Fs.EKind, +mm: Fs.Meta, +i: Nat, +p: String, +t: List<&2, Ev>, +w: Fs.World, +xs: List<&2, Fs.Xe>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>,
    +hf: {M.hfind(F, i) == f : Maybe<&2, String>}, +hk: {okf(f, T, i, 1n+ec(t, i), M.nlink(Fs.nodes(w), i)) == True{} : Bool},
    +h2: {invl(t, T, F, Ev{i, p} <> t, Fs.nodes(w)) == True{} : Bool}, ih: IH(t, w))
    -> {M.va_xs(efold(True{}, w, t, M.v_nd(True{}, w, k, mm, i, p, M.Va{xs, T}))) == M.va_xs(efold(False{}, w, t, M.v_nd(False{}, w, k, mm, i, p, M.Va{xs, F}))) : List<&2, Fs.Xe>}:
  match f:
    case None{}:
      +nl = M.nlink(Fs.nodes(w), i)
      +a = Maybe.is_none(&2, String, M.hfind(T, i))
      +hT = ISN(M.hfind(T, i), F1.andl(a, Bool.not(Nat.is_lt(nl, 1n+ec(t, i))), hk))
      +hc = F1.andr(a, Bool.not(Nat.is_lt(nl, 1n+ec(t, i))), hk)
      Equal.trans(List<&2, Fs.Xe>, LF(M.hfind(T, i), True{}, w, t, k, mm, i, p, xs, T), LF(None{}, True{}, w, t, k, mm, i, p, xs, T), LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F),
        Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => LF(z, True{}, w, t, k, mm, i, p, xs, T), M.hfind(T, i), None{}, hT),
        Equal.trans(List<&2, Fs.Xe>, LF(None{}, True{}, w, t, k, mm, i, p, xs, T), LF(None{}, False{}, w, t, k, mm, i, p, xs, F), LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F),
          CD.b(Nat.is_lt(1n, nl), M.xe(w, p, k, mm) <> xs, i, p, t, w, T, F, {==}, hc, h2, ih),
          Equal.sym(List<&2, Fs.Xe>, LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F), LF(None{}, False{}, w, t, k, mm, i, p, xs, F),
            Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => LF(z, False{}, w, t, k, mm, i, p, xs, F), M.hfind(F, i), None{}, hf))))
    case Some{+q}:
      Equal.trans(List<&2, Fs.Xe>, LF(M.hfind(T, i), True{}, w, t, k, mm, i, p, xs, T), LF(Some{q}, True{}, w, t, k, mm, i, p, xs, T), LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F),
        Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => LF(z, True{}, w, t, k, mm, i, p, xs, T), M.hfind(T, i), Some{q}, HOK_FIND(T, i, q, 1n+ec(t, i), hk)),
        Equal.trans(List<&2, Fs.Xe>, LF(Some{q}, True{}, w, t, k, mm, i, p, xs, T), LF(Some{q}, False{}, w, t, k, mm, i, p, xs, F), LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F),
          ih(M.xe(w, p, Fs.ELink{q}, mm) <> xs, M.hdec(T, i), F, INVL_DEC(t, i, p, t, q, T, F, Fs.nodes(w), hf, hk, h2)),
          Equal.sym(List<&2, Fs.Xe>, LF(M.hfind(F, i), False{}, w, t, k, mm, i, p, xs, F), LF(Some{q}, False{}, w, t, k, mm, i, p, xs, F),
            Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => LF(z, False{}, w, t, k, mm, i, p, xs, F), M.hfind(F, i), Some{q}, hf))))

def CD.k(+k: Fs.EKind, +mm: Fs.Meta, +i: Nat, +p: String, +t: List<&2, Ev>, +w: Fs.World, +xs: List<&2, Fs.Xe>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>,
    +h: {invl(Ev{i, p} <> t, T, F, Ev{i, p} <> t, Fs.nodes(w)) == True{} : Bool}, ih: IH(t, w))
    -> {M.va_xs(efold(True{}, w, t, M.v_nd(True{}, w, k, mm, i, p, M.Va{xs, T}))) == M.va_xs(efold(False{}, w, t, M.v_nd(False{}, w, k, mm, i, p, M.Va{xs, F}))) : List<&2, Fs.Xe>}:
  +ns = Fs.nodes(w)
  +E = {Ev{i, p} <> t : List<&2, Ev>}
  +a = okc(i, T, F, ec(E, i), ns)
  +b = invl(t, T, F, E, ns)
  +hk = Equal.trans(Bool, okc(i, T, F, 1n+ec(t, i), ns), a, True{},
    Equal.cong(Nat, Bool, z => okc(i, T, F, z, ns), 1n+ec(t, i), ec(E, i), Equal.sym(Nat, ec(E, i), 1n+ec(t, i), EC_EQ(i, p, t))), F1.andl(a, b, h))
  CD.f(M.hfind(F, i), k, mm, i, p, t, w, xs, T, F, {==}, hk, F1.andr(a, b, h), ih)

def CD.n(n: Fs.Node, +i: Nat, +p: String, +t: List<&2, Ev>, +w: Fs.World, +xs: List<&2, Fs.Xe>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>,
    +h: {invl(Ev{i, p} <> t, T, F, Ev{i, p} <> t, Fs.nodes(w)) == True{} : Bool}, ih: IH(t, w))
    -> {M.va_xs(efold(True{}, w, t, M.vemit(True{}, n, i, p, w, M.Va{xs, T}))) == M.va_xs(efold(False{}, w, t, M.vemit(False{}, n, i, p, w, M.Va{xs, F}))) : List<&2, Fs.Xe>}:
  match n:
    case Fs.NReg{+m, +d}:
      CD.k(M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), i, p, t, w, xs, T, F, h, ih)
    case Fs.NDir{+m, ks}:
      +E = {Ev{i, p} <> t : List<&2, Ev>}
      ih(M.xe(w, p, Fs.EDir{m}, m) <> xs, T, F, INVL_TL(t, i, p, t, T, F, Fs.nodes(w), F1.andr(okc(i, T, F, ec(E, i), Fs.nodes(w)), invl(t, T, F, E, Fs.nodes(w)), h)))
    case Fs.NSym{+m, +tg}:
      CD.k(M.ekind(Fs.NSym{m, tg}), M.meta_of(Fs.NSym{m, tg}), i, p, t, w, xs, T, F, h, ih)
    case Fs.NFifo{+m}:
      CD.k(M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, t, w, xs, T, F, h, ih)
    case Fs.NDev{+m, +bk, +x, +y}:
      CD.k(M.ekind(Fs.NDev{m, bk, x, y}), M.meta_of(Fs.NDev{m, bk, x, y}), i, p, t, w, xs, T, F, h, ih)
    case Fs.NFree{}:
      +E = {Ev{i, p} <> t : List<&2, Ev>}
      ih(xs, T, F, INVL_TL(t, i, p, t, T, F, Fs.nodes(w), F1.andr(okc(i, T, F, ec(E, i), Fs.nodes(w)), invl(t, T, F, E, Fs.nodes(w)), h)))

# CD: under the invariant, the countdown's entries are the plain walk's
def CD(es: List<&2, Ev>, +w: Fs.World, +xs: List<&2, Fs.Xe>, +T: List<&2, M.Hl>, +F: List<&2, M.Hl>, +h: {invl(es, T, F, es, Fs.nodes(w)) == True{} : Bool})
    -> {M.va_xs(efold(True{}, w, es, M.Va{xs, T})) == M.va_xs(efold(False{}, w, es, M.Va{xs, F})) : List<&2, Fs.Xe>}:
  match es:
    case Nil{}:
      {==}
    case Con{Ev{+i, +p}, +t}:
      CD.n(M.nget(Fs.nodes(w), i), i, p, t, w, xs, T, F, h, +xs2 => +T2 => +F2 => +hh => CD(t, w, xs2, T2, F2, hh))

# every inode of ys comes up in es no more often than its link count
def cnt(ys: List<&2, Ev>, +es: List<&2, Ev>, +ns: List<&2, Fs.Node>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{Ev{+y, py}, t}:
      Bool.and(Bool.not(Nat.is_lt(M.nlink(ns, y), ec(es, y))), cnt(t, es, ns))

def CNT_INV(ys: List<&2, Ev>, +es: List<&2, Ev>, +ns: List<&2, Fs.Node>, +h: {cnt(ys, es, ns) == True{} : Bool}) -> {invl(ys, [], [], es, ns) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{Ev{+y, py}, +t}:
      +a = Bool.not(Nat.is_lt(M.nlink(ns, y), ec(es, y)))
      AND_TT(okc(y, [], [], ec(es, y), ns), invl(t, [], [], es, ns), ORR(Nat.is_eq(ec(es, y), 0n), a, F1.andl(a, cnt(t, es, ns), h)), CNT_INV(t, es, ns, F1.andr(a, cnt(t, es, ns), h)))

# L1_EV: if the root walk meets no inode more often than its link count,
# the countdown walk's entries are the plain walk's
def L1_EV(+roots: List<&2, String>, +w: Fs.World, +h: {cnt(evr(roots, w), evr(roots, w), Fs.nodes(w)) == True{} : Bool})
    -> {M.va_xs(M.vroots(roots, True{}, w, M.Va{[], []})) == M.va_xs(M.vroots(roots, False{}, w, M.Va{[], []})) : List<&2, Fs.Xe>}:
  +E = evr(roots, w)
  +A0 = {M.Va{[], []} : M.Va}
  Equal.trans(List<&2, Fs.Xe>, M.va_xs(M.vroots(roots, True{}, w, A0)), M.va_xs(efold(True{}, w, E, A0)), M.va_xs(M.vroots(roots, False{}, w, A0)),
    Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), M.vroots(roots, True{}, w, A0), efold(True{}, w, E, A0), VROOTS_EV(roots, True{}, w, A0)),
    Equal.trans(List<&2, Fs.Xe>, M.va_xs(efold(True{}, w, E, A0)), M.va_xs(efold(False{}, w, E, A0)), M.va_xs(M.vroots(roots, False{}, w, A0)),
      CD(E, w, [], [], [], CNT_INV(E, E, Fs.nodes(w), h)),
      Equal.sym(List<&2, Fs.Xe>, M.va_xs(M.vroots(roots, False{}, w, A0)), M.va_xs(efold(False{}, w, E, A0)),
        Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), M.vroots(roots, False{}, w, A0), efold(False{}, w, E, A0), VROOTS_EV(roots, False{}, w, A0)))))
