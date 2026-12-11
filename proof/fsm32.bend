# SIM: the extraction simulates the source walk (root case).
# Part A: the image/memory invariants and small helpers.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm27.bend as F27
import ./fsm28.bend as F28
import ./fsm30.bend as F30
import ./fsm31.bend as F31
import ./fsm39.bend as F39
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# Nat order
# ---------

def NLT_TR(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(b, a) == False{} : Bool}, +h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(c, a) == False{} : Bool}:
  Nt.le.flip(a, c, Nt.le.trans(a, b, c, Nt.nlt.le(a, b, h1), Nt.nlt.le(b, c, h2)))

def LT_NLT(+k: Nat, +e: Nat, +h: {Nat.is_lt(k, e) == True{} : Bool}) -> {Nat.is_lt(e, k) == False{} : Bool}:
  Nt.le.flip(k, e, F3.LT_TR(k, e, 1n+e, h, F27.NLT_SUC(e)))

def NLT_R(+a: Nat) -> {Nat.is_lt(a, a) == False{} : Bool}:
  F3.NLT_REFL(a)

def DIR_NF(n: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}) -> {M.is_free(n) == False{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NFree{}) == False{} : Bool}, h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

# The memory's keys
# -----------------

def PICK_SOME(c: Bool, +a: String, +b: Maybe<&2, String>, +h: {Maybe.is_some(&2, String, b) == True{} : Bool})
    -> {Maybe.is_some(&2, String, Bool.pick(Maybe<&2, String>, c, Some{a}, b)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def HF_CONS(+hl: List<&2, M.Hl>, x: M.Hl, +k: Nat, +h: {Maybe.is_some(&2, String, M.hfind(hl, k)) == True{} : Bool})
    -> {Maybe.is_some(&2, String, M.hfind(x <> hl, k)) == True{} : Bool}:
  match x:
    case M.Hl{+j, +p, l}:
      PICK_SOME(Nat.is_eq(j, k), p, M.hfind(hl, k), h)

def HF_HEAD(+hl: List<&2, M.Hl>, +i: Nat, +p: String, +l: Nat) -> {Maybe.is_some(&2, String, M.hfind(M.Hl{i, p, l} <> hl, i)) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Maybe.is_some(&2, String, Bool.pick(Maybe<&2, String>, z, Some{p}, M.hfind(hl, i))), Nat.is_eq(i, i), True{}, F11.NEQ_R(i))

# every image key is in the memory
def imh(im: List<&2, F13.Ip>, +hl: List<&2, M.Hl>) -> Bool:
  match im:
    case Nil{}:
      True{}
    case Con{F13.Ip{+i, j}, t}:
      Bool.and(Maybe.is_some(&2, String, M.hfind(hl, i)), imh(t, hl))

def IMH_GROW(im: List<&2, F13.Ip>, +hl: List<&2, M.Hl>, +x: M.Hl, +h: {imh(im, hl) == True{} : Bool}) -> {imh(im, x <> hl) == True{} : Bool}:
  match im:
    case Nil{}:
      {==}
    case Con{F13.Ip{+i, j}, +t}:
      +A = Maybe.is_some(&2, String, M.hfind(hl, i))
      F11.ANDT(Maybe.is_some(&2, String, M.hfind(x <> hl, i)), imh(t, x <> hl),
        HF_CONS(hl, x, i, F1.andl(A, imh(t, hl), h)), IMH_GROW(t, hl, x, F1.andr(A, imh(t, hl), h)))

def IMH_APP(im: List<&2, F13.Ip>, +hl: List<&2, M.Hl>, +i: Nat, +L: Nat, +h: {imh(im, hl) == True{} : Bool},
    +hi: {Maybe.is_some(&2, String, M.hfind(hl, i)) == True{} : Bool}) -> {imh(F17.iapp(im, F13.Ip{i, L}), hl) == True{} : Bool}:
  match im:
    case Nil{}:
      F11.ANDT(Maybe.is_some(&2, String, M.hfind(hl, i)), True{}, hi, {==})
    case Con{F13.Ip{+s, +j}, +t}:
      +A = Maybe.is_some(&2, String, M.hfind(hl, s))
      F11.ANDT(A, imh(F17.iapp(t, F13.Ip{i, L}), hl), F1.andl(A, imh(t, hl), h), IMH_APP(t, hl, i, L, F1.andr(A, imh(t, hl), h), hi))

def IMN.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +hl: List<&2, M.Hl>, +i: Nat, +hc: {Nat.is_eq(s, i) == c : Bool},
    +hs: {Maybe.is_some(&2, String, M.hfind(hl, s)) == True{} : Bool}, +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>},
    ih: {F17.ilook(r, i) == None{} : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{t}, F17.ilook(r, i)) == None{} : Maybe<&2, Nat>}:
  match c:
    case True{}:
      +e = F11.NEQ_S(s, i, hc)
      Arr.C1.Bool.clash.tf({Some{t} == None{} : Maybe<&2, Nat>},
        Equal.trans(Bool, True{}, Maybe.is_some(&2, String, M.hfind(hl, i)), False{},
          Equal.trans(Bool, True{}, Maybe.is_some(&2, String, M.hfind(hl, s)), Maybe.is_some(&2, String, M.hfind(hl, i)), Equal.sym(Bool, Maybe.is_some(&2, String, M.hfind(hl, s)), True{}, hs),
            Equal.cong(Nat, Bool, z => Maybe.is_some(&2, String, M.hfind(hl, z)), s, i, e)),
          Equal.cong(Maybe<&2, String>, Bool, z => Maybe.is_some(&2, String, z), M.hfind(hl, i), None{}, hf)))
    case False{}:
      ih

# a first visit's inode has no image yet
def IMH_NONE(im: List<&2, F13.Ip>, +hl: List<&2, M.Hl>, +i: Nat, +h: {imh(im, hl) == True{} : Bool}, +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>})
    -> {F17.ilook(im, i) == None{} : Maybe<&2, Nat>}:
  match im:
    case Nil{}:
      {==}
    case Con{F13.Ip{+s, +t}, +r}:
      +A = Maybe.is_some(&2, String, M.hfind(hl, s))
      IMN.c(Nat.is_eq(s, i), s, t, r, hl, i, {==}, F1.andl(A, imh(r, hl), h), hf, IMH_NONE(r, hl, i, F1.andr(A, imh(r, hl), h), hf))

# Images are non-directories
# --------------------------

def ndnf(+n: Fs.Node) -> Bool:
  Bool.and(Bool.not(M.is_dir(n)), Bool.not(M.is_free(n)))

def itok(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>) -> Bool:
  match im:
    case Nil{}:
      True{}
    case Con{F13.Ip{s, +j}, t}:
      Bool.and(ndnf(M.nget(NS, j)), itok(t, NS))

def NDNF_GROW(+a: Fs.Node, +b: Fs.Node, +hg: {F11.ngrow(a, b) == True{} : Bool}, +h: {ndnf(a) == True{} : Bool}) -> {ndnf(b) == True{} : Bool}:
  F11.NG_NF(a, b, hg, F1.nott(M.is_dir(a), F1.andl(Bool.not(M.is_dir(a)), Bool.not(M.is_free(a)), h)), F1.nott(M.is_free(a), F1.andr(Bool.not(M.is_dir(a)), Bool.not(M.is_free(a)), h)))

def ITOK_GROW(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +hg: {F11.grows(NS, NS2) == True{} : Bool}, +h: {itok(im, NS) == True{} : Bool})
    -> {itok(im, NS2) == True{} : Bool}:
  match im:
    case Nil{}:
      {==}
    case Con{F13.Ip{s, +j}, +t}:
      +A = ndnf(M.nget(NS, j))
      F11.ANDT(ndnf(M.nget(NS2, j)), itok(t, NS2), NDNF_GROW(M.nget(NS, j), M.nget(NS2, j), F11.GROWS_NG(NS, NS2, j, hg), F1.andl(A, itok(t, NS), h)),
        ITOK_GROW(t, NS, NS2, hg, F1.andr(A, itok(t, NS), h)))

def ITOK_APP(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +i: Nat, +L: Nat, +h: {itok(im, NS) == True{} : Bool}, +hL: {ndnf(M.nget(NS, L)) == True{} : Bool})
    -> {itok(F17.iapp(im, F13.Ip{i, L}), NS) == True{} : Bool}:
  match im:
    case Nil{}:
      F11.ANDT(ndnf(M.nget(NS, L)), True{}, hL, {==})
    case Con{F13.Ip{s, +j}, +t}:
      +A = ndnf(M.nget(NS, j))
      F11.ANDT(A, itok(F17.iapp(t, F13.Ip{i, L}), NS), F1.andl(A, itok(t, NS), h), ITOK_APP(t, NS, i, L, F1.andr(A, itok(t, NS), h), hL))

def IL.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +ht: {ndnf(M.nget(NS, t)) == True{} : Bool}, +hl: {Bool.pick(Maybe<&2, Nat>, c, Some{t}, F17.ilook(r, i)) == Some{j} : Maybe<&2, Nat>},
    ih: @+e: {F17.ilook(r, i) == Some{j} : Maybe<&2, Nat>} -> {ndnf(M.nget(NS, j)) == True{} : Bool})
    -> {ndnf(M.nget(NS, j)) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, ndnf(M.nget(NS, j)), ndnf(M.nget(NS, t)), True{},
        Equal.cong(Nat, Bool, z => ndnf(M.nget(NS, z)), j, t, Equal.sym(Nat, t, j, F16.SOME_INJ(t, j, hl))), ht)
    case False{}:
      ih(hl)

def ITOK_LOOK(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +i: Nat, +j: Nat, +h: {itok(im, NS) == True{} : Bool}, +hl: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>})
    -> {ndnf(M.nget(NS, j)) == True{} : Bool}:
  match im:
    case Nil{}:
      F11.MCL({ndnf(M.nget(NS, j)) == True{} : Bool}, j, hl)
    case Con{F13.Ip{+s, +t}, +r}:
      +A = ndnf(M.nget(NS, t))
      IL.c(Nat.is_eq(s, i), s, t, r, NS, i, j, F1.andl(A, itok(r, NS), h), hl, +e => ITOK_LOOK(r, NS, i, j, F1.andr(A, itok(r, NS), h), e))

# a non-free node lies below the length
def NDNF_LT(+NS: List<&2, Fs.Node>, +j: Nat, +h: {ndnf(M.nget(NS, j)) == True{} : Bool}) -> {Nat.is_lt(j, M.nlen(NS)) == True{} : Bool}:
  F31.NF_LT(NS, j, F1.nott(M.is_free(M.nget(NS, j)), F1.andr(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))), h)))

def TF_APP(r: List<&2, F13.Ip>, +u: Nat, +i: Nat, +L: Nat, +h: {F19.tfresh(r, u) == True{} : Bool}, +hne: {Nat.is_eq(L, u) == False{} : Bool})
    -> {F19.tfresh(F17.iapp(r, F13.Ip{i, L}), u) == True{} : Bool}:
  match r:
    case Nil{}:
      F11.ANDT(Bool.not(Nat.is_eq(L, u)), True{}, F14.NOTF(Nat.is_eq(L, u), hne), {==})
    case Con{F13.Ip{s, +v}, +t}:
      +A = Bool.not(Nat.is_eq(v, u))
      F11.ANDT(A, F19.tfresh(F17.iapp(t, F13.Ip{i, L}), u), F1.andl(A, F19.tfresh(t, u), h), TF_APP(t, u, i, L, F1.andr(A, F19.tfresh(t, u), h), hne))

# appending an image at the next free index keeps the targets distinct
def TDIST_APP(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +i: Nat, +h: {itok(im, NS) == True{} : Bool}, +ht: {F19.tdist(im) == True{} : Bool})
    -> {F19.tdist(F17.iapp(im, F13.Ip{i, M.nlen(NS)})) == True{} : Bool}:
  match im:
    case Nil{}:
      {==}
    case Con{F13.Ip{s, +u}, +r}:
      +L = M.nlen(NS)
      +A = ndnf(M.nget(NS, u))
      +hu = NDNF_LT(NS, u, F1.andl(A, itok(r, NS), h))
      F11.ANDT(F19.tfresh(F17.iapp(r, F13.Ip{i, L}), u), F19.tdist(F17.iapp(r, F13.Ip{i, L})),
        TF_APP(r, u, i, L, F1.andl(F19.tfresh(r, u), F19.tdist(r), ht), F3.LT_NE2(u, L, hu)),
        TDIST_APP(r, NS, i, F1.andr(A, itok(r, NS), h), F1.andr(F19.tfresh(r, u), F19.tdist(r), ht)))

# annotated targets (directories) lie below the length
def ADIR_TF(ans: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +h: {F24.adir(ans, NS) == True{} : Bool}) -> {F19.tfresh(ans, M.nlen(NS)) == True{} : Bool}:
  match ans:
    case Nil{}:
      {==}
    case Con{F13.Ip{p, +i}, +r}:
      +A = M.is_dir(M.nget(NS, i))
      F11.ANDT(Bool.not(Nat.is_eq(i, M.nlen(NS))), F19.tfresh(r, M.nlen(NS)),
        F14.NOTF(Nat.is_eq(i, M.nlen(NS)), F3.LT_NE(i, M.nlen(NS), F31.NF_LT(NS, i, DIR_NF(M.nget(NS, i), F1.andl(A, F24.adir(r, NS), h))))),
        ADIR_TF(r, NS, F1.andr(A, F24.adir(r, NS), h)))

def KABS_NIL(ks: List<&2, Fs.Kid>) -> {F28.kabs(ks, []) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, i}, +t}:
      KABS_NIL(t)

# Frames
# ------

def NT_NDL(L: Nat, xs: List<&2, Fs.Node>) -> {F14.ntake(L, F17.ndl(xs)) == F17.ndl(F14.ntake(L, xs)) : List<&2, Fs.Node>}:
  match L, xs:
    case 0n, xs:
      {==}
    case 1n+p, Nil{}:
      {==}
    case 1n+p, Con{+h, +t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => F17.nd(h) <> z, F14.ntake(p, F17.ndl(t)), F17.ndl(F14.ntake(p, t)), NT_NDL(p, t))

# a frame step at a directory keeps the non-directories
def FR_NDF(+NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +td: Nat,
    +h: {F14.ntake(M.nlen(NS), NS2) == M.nset(NS, td, M.nget(NS2, td)) : List<&2, Fs.Node>},
    +hd1: {M.is_dir(M.nget(NS, td)) == True{} : Bool}, +hd2: {M.is_dir(M.nget(NS2, td)) == True{} : Bool})
    -> {F14.ntake(M.nlen(NS), F17.ndl(NS2)) == F17.ndl(NS) : List<&2, Fs.Node>}:
  -L = List<&2, Fs.Node>
  Equal.trans(L, F14.ntake(M.nlen(NS), F17.ndl(NS2)), F17.ndl(F14.ntake(M.nlen(NS), NS2)), F17.ndl(NS), NT_NDL(M.nlen(NS), NS2),
    Equal.trans(L, F17.ndl(F14.ntake(M.nlen(NS), NS2)), F17.ndl(M.nset(NS, td, M.nget(NS2, td))), F17.ndl(NS),
      Equal.cong(L, L, z => F17.ndl(z), F14.ntake(M.nlen(NS), NS2), M.nset(NS, td, M.nget(NS2, td)), h),
      F17.ND_SET(NS, td, M.nget(NS2, td), hd1, hd2)))

def VW_NIL(+g: Nat, +w: Fs.World, +pre: String, +acc: M.Va) -> {M.vw(g, [], False{}, w, pre, acc) == acc : M.Va}:
  match g:
    case 0n:
      {==}
    case 1n+h:
      {==}

def VHL_EQ(v: M.Va) -> {F30.vhl(v) == F21A.va_hl(v) : List<&2, M.Hl>}:
  match v:
    case M.Va{xs, hl}:
      {==}

# Part B: the simulation's state and its invariants
# -------------------------------------------------

# the target side: nodes, deferred list, its annotations, the directory
# pairs and their paths, the image list
type TS is Data:
  TS{nodes: List<&2, Fs.Node>, dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, dp: List<&2, F13.Ip>, dpp: List<&2, String>, im: List<&2, F13.Ip>}

def tN(t: TS) -> List<&2, Fs.Node>:
  match t:
    case TS{a, b, c, d, e, f}:
      a

def tD(t: TS) -> List<&2, M.Df>:
  match t:
    case TS{a, b, c, d, e, f}:
      b

def tA(t: TS) -> List<&2, F13.Ip>:
  match t:
    case TS{a, b, c, d, e, f}:
      c

def tP(t: TS) -> List<&2, F13.Ip>:
  match t:
    case TS{a, b, c, d, e, f}:
      d

def tQ(t: TS) -> List<&2, String>:
  match t:
    case TS{a, b, c, d, e, f}:
      e

def tI(t: TS) -> List<&2, F13.Ip>:
  match t:
    case TS{a, b, c, d, e, f}:
      f

# the global invariants (Bool part)
def gi(+hl: List<&2, M.Hl>, T: TS, +ns: List<&2, Fs.Node>, +c0: Nat) -> Bool:
  match T:
    case TS{+NS, +dfs, +ans, +dp, dpp, +im}:
      Bool.and(Bool.and(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im))),
        Bool.and(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns))))

def GI_MK(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat,
    +h1: {F28.hok(hl, im, NS, c0) == True{} : Bool}, +h2: {imh(im, hl) == True{} : Bool}, +h3: {itok(im, NS) == True{} : Bool}, +h4: {F19.tdist(im) == True{} : Bool},
    +h5: {F13.dfs_ok(dfs, ans, NS, c0) == True{} : Bool}, +h6: {F25.dja(dfs, ans, dp) == True{} : Bool}, +h7: {F19.tdist(ans) == True{} : Bool}, +h8: {F25.mok(dp, ns) == True{} : Bool})
    -> {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, ns, c0) == True{} : Bool}:
  F11.ANDT(Bool.and(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im))),
    Bool.and(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns))),
    F11.ANDT(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)),
      F11.ANDT(F28.hok(hl, im, NS, c0), imh(im, hl), h1, h2), F11.ANDT(itok(im, NS), F19.tdist(im), h3, h4)),
    F11.ANDT(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)),
      F11.ANDT(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp), h5, h6), F11.ANDT(F19.tdist(ans), F25.mok(dp, ns), h7, h8)))

# the eight parts (a literal state)
def GIL(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat) -> Bool:
  Bool.and(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)))

def GIR(+NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat) -> Bool:
  Bool.and(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)))

def GI_L(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +h: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, ns, c0) == True{} : Bool}) -> {GIL(hl, NS, dfs, ans, dp, im, ns, c0) == True{} : Bool}:
  F1.andl(GIL(hl, NS, dfs, ans, dp, im, ns, c0), GIR(NS, dfs, ans, dp, ns, c0), h)

def GI_R(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +ns: List<&2, Fs.Node>, +c0: Nat, +h: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, ns, c0) == True{} : Bool}) -> {GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}:
  F1.andr(GIL(hl, NS, dfs, ans, dp, im, ns, c0), GIR(NS, dfs, ans, dp, ns, c0), h)

def G1(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIL(hl, NS, dfs, ans, dp, im, ns, c0) == True{} : Bool}) -> {F28.hok(hl, im, NS, c0) == True{} : Bool}:
  F1.andl(F28.hok(hl, im, NS, c0), imh(im, hl), F1.andl(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)), h))

def G2(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIL(hl, NS, dfs, ans, dp, im, ns, c0) == True{} : Bool}) -> {imh(im, hl) == True{} : Bool}:
  F1.andr(F28.hok(hl, im, NS, c0), imh(im, hl), F1.andl(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)), h))

def G3(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIL(hl, NS, dfs, ans, dp, im, ns, c0) == True{} : Bool}) -> {itok(im, NS) == True{} : Bool}:
  F1.andl(itok(im, NS), F19.tdist(im), F1.andr(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)), h))

def G4(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIL(hl, NS, dfs, ans, dp, im, ns, c0) == True{} : Bool}) -> {F19.tdist(im) == True{} : Bool}:
  F1.andr(itok(im, NS), F19.tdist(im), F1.andr(Bool.and(F28.hok(hl, im, NS, c0), imh(im, hl)), Bool.and(itok(im, NS), F19.tdist(im)), h))

def G5(+NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}) -> {F13.dfs_ok(dfs, ans, NS, c0) == True{} : Bool}:
  F1.andl(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp), F1.andl(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)), h))

def G6(+NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}) -> {F25.dja(dfs, ans, dp) == True{} : Bool}:
  F1.andr(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp), F1.andl(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)), h))

def G7(+NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}) -> {F19.tdist(ans) == True{} : Bool}:
  F1.andl(F19.tdist(ans), F25.mok(dp, ns), F1.andr(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)), h))

def G8(+NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat,
    +h: {GIR(NS, dfs, ans, dp, ns, c0) == True{} : Bool}) -> {F25.mok(dp, ns) == True{} : Bool}:
  F1.andr(F19.tdist(ans), F25.mok(dp, ns), F1.andr(Bool.and(F13.dfs_ok(dfs, ans, NS, c0), F25.dja(dfs, ans, dp)), Bool.and(F19.tdist(ans), F25.mok(dp, ns)), h))

# a growing world (same lists) keeps them
def GI_GROW(+hl: List<&2, M.Hl>, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +c0: Nat, +hg: {F11.grows(NS, NS1) == True{} : Bool},
    +h: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, ns, c0) == True{} : Bool}) -> {gi(hl, TS{NS1, dfs, ans, dp, dpp, im}, ns, c0) == True{} : Bool}:
  +hL = GI_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, h)
  +hR = GI_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, h)
  GI_MK(hl, NS1, dfs, ans, dp, dpp, im, ns, c0,
    F28.HOK_GROW(hl, im, im, NS, NS1, c0, hg, F17.IPRE_REFL(im), G1(hl, NS, dfs, ans, dp, im, ns, c0, hL)),
    G2(hl, NS, dfs, ans, dp, im, ns, c0, hL),
    ITOK_GROW(im, NS, NS1, hg, G3(hl, NS, dfs, ans, dp, im, ns, c0, hL)),
    G4(hl, NS, dfs, ans, dp, im, ns, c0, hL),
    F13.DFS_GROW(dfs, ans, NS, NS1, c0, hg, G5(NS, dfs, ans, dp, ns, c0, hR)),
    G6(NS, dfs, ans, dp, ns, c0, hR), G7(NS, dfs, ans, dp, ns, c0, hR), G8(NS, dfs, ans, dp, ns, c0, hR))

# the lists only grow
def mv(T: TS, T2: TS) -> Bool:
  match T, T2:
    case TS{a, b, c, +dp, +dpp, +im}, TS{a2, b2, c2, +dp2, +dpp2, +im2}:
      Bool.and(F17.ipre(im, im2), Bool.and(F26.psub(dp, dp2), F21B.ppsub(dp, dpp, dp2, dpp2)))

def MV_REFL(T: TS) -> {mv(T, T) == True{} : Bool}:
  match T:
    case TS{a, b, c, +dp, +dpp, +im}:
      F11.ANDT(F17.ipre(im, im), Bool.and(F26.psub(dp, dp), F21B.ppsub(dp, dpp, dp, dpp)), F17.IPRE_REFL(im),
        F11.ANDT(F26.psub(dp, dp), F21B.ppsub(dp, dpp, dp, dpp), F26.PSUB_REFL(dp), F21B.PPSUB_REFL(dp, dpp)))

def MV_MK(+dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>, +im2: List<&2, F13.Ip>,
    +h1: {F17.ipre(im, im2) == True{} : Bool}, +h2: {F26.psub(dp, dp2) == True{} : Bool}, +h3: {F21B.ppsub(dp, dpp, dp2, dpp2) == True{} : Bool})
    -> {Bool.and(F17.ipre(im, im2), Bool.and(F26.psub(dp, dp2), F21B.ppsub(dp, dpp, dp2, dpp2))) == True{} : Bool}:
  F11.ANDT(F17.ipre(im, im2), Bool.and(F26.psub(dp, dp2), F21B.ppsub(dp, dpp, dp2, dpp2)), h1, F11.ANDT(F26.psub(dp, dp2), F21B.ppsub(dp, dpp, dp2, dpp2), h2, h3))

def MV_TR(T1: TS, T2: TS, T3: TS, +h1: {mv(T1, T2) == True{} : Bool}, +h2: {mv(T2, T3) == True{} : Bool}) -> {mv(T1, T3) == True{} : Bool}:
  match T1, T2, T3:
    case TS{a1, b1, c1, +p1, +q1, +i1}, TS{a2, b2, c2, +p2, +q2, +i2}, TS{a3, b3, c3, +p3, +q3, +i3}:
      +A1 = F17.ipre(i1, i2)
      +B1 = Bool.and(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2))
      +A2 = F17.ipre(i2, i3)
      +B2 = Bool.and(F26.psub(p2, p3), F21B.ppsub(p2, q2, p3, q3))
      +b1 = F1.andr(A1, B1, h1)
      +b2 = F1.andr(A2, B2, h2)
      MV_MK(p1, q1, i1, p3, q3, i3, F17.IPRE_TR(i1, i2, i3, F1.andl(A1, B1, h1), F1.andl(A2, B2, h2)),
        F26.PSUB_TR(p1, p2, p3, F1.andl(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2), b1), F1.andl(F26.psub(p2, p3), F21B.ppsub(p2, q2, p3, q3), b2)),
        F21B.PPSUB_TR(p1, q1, p2, q2, p3, q3, F1.andr(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2), b1), F1.andr(F26.psub(p2, p3), F21B.ppsub(p2, q2, p3, q3), b2)))

def MV_I(T1: TS, T2: TS, +h: {mv(T1, T2) == True{} : Bool}) -> {F17.ipre(tI(T1), tI(T2)) == True{} : Bool}:
  match T1, T2:
    case TS{a1, b1, c1, +p1, +q1, +i1}, TS{a2, b2, c2, +p2, +q2, +i2}:
      F1.andl(F17.ipre(i1, i2), Bool.and(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2)), h)

def MV_P(T1: TS, T2: TS, +h: {mv(T1, T2) == True{} : Bool}) -> {F26.psub(tP(T1), tP(T2)) == True{} : Bool}:
  match T1, T2:
    case TS{a1, b1, c1, +p1, +q1, +i1}, TS{a2, b2, c2, +p2, +q2, +i2}:
      F1.andl(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2), F1.andr(F17.ipre(i1, i2), Bool.and(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2)), h))

def MV_Q(T1: TS, T2: TS, +h: {mv(T1, T2) == True{} : Bool}) -> {F21B.ppsub(tP(T1), tQ(T1), tP(T2), tQ(T2)) == True{} : Bool}:
  match T1, T2:
    case TS{a1, b1, c1, +p1, +q1, +i1}, TS{a2, b2, c2, +p2, +q2, +i2}:
      F1.andr(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2), F1.andr(F17.ipre(i1, i2), Bool.and(F26.psub(p1, p2), F21B.ppsub(p1, q1, p2, q2)), h))

# what a walk segment leaves (V: the source walk after it; T -> T2 the
# target state; td's final kid list KK; RK/RD the segment's certificate
# rows; SR the new kids sorted)
def SOB(+V: M.Va, +A0: M.Va, +X0: M.Xs, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +T2: TS, +td: Nat, +dm2: Fs.Meta, +KK: List<&2, Fs.Kid>, +RK: Bool, +RD: Bool, +SR: Bool, +ns: List<&2, Fs.Node>) -> Type:
  Sigma<&1, &1, F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), Fs.World{tN(T2), r, c0, us, gs, eu, eg, um, tn}, tD(T2)), a =>
  Sigma<&1, &1, {M.nget(tN(T2), td) == Fs.NDir{dm2, KK} : Fs.Node}, b =>
  Sigma<&1, &1, {F14.ntake(M.nlen(tN(T)), tN(T2)) == M.nset(tN(T), td, M.nget(tN(T2), td)) : List<&2, Fs.Node>}, c =>
  Sigma<&1, &1, {F11.grows(tN(T), tN(T2)) == True{} : Bool}, d =>
  Sigma<&1, &1, {Nat.is_lt(M.nlen(tN(T2)), M.nlen(tN(T))) == False{} : Bool}, e =>
  Sigma<&1, &1, {RK == True{} : Bool}, f =>
  Sigma<&1, &1, {RD == True{} : Bool}, g =>
  Sigma<&1, &1, {SR == True{} : Bool}, h =>
  Sigma<&1, &1, {mv(T, T2) == True{} : Bool}, i =>
  Sigma<&1, &1, {gi(F21A.va_hl(V), T2, ns, c0) == True{} : Bool}, j =>
  Sigma<&1, &1, {F21A.hkt(F21A.va_hl(V), tI(T2), tN(T2)) == F21A.hks(F21A.va_hl(V), ns, us, gs) : List<&2, Fs.EKind>}, k =>
  Sigma<&1, &1, {F25.dfx(tD(T2)) == F25.dfy(tP(T2), tQ(T2), ns, us, gs) : List<&2, M.Df>}, l =>
  {F39.ta(V, X0) == F39.ta(A0, X0) : Bool}>>>>>>>>>>>>

# SIM's result for the kids ks
def SO(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +td: Nat, +K: List<&2, Fs.Kid>) -> Type:
  Sigma<&1, &1, TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, List<&2, Fs.Kid>, kt =>
    SOB(M.vw(f, ks, False{}, w, pre, As), As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, F26.kcat(K, kt),
      F18.krel(f, ks, kt, Fs.nodes(w), tN(T2), tI(T2), tP(T2), M.nlen(tN(T)), M.nlen(tN(T2))),
      F21A.kdp(f, ks, kt, pre, Fs.nodes(w), tN(T2), tP(T2), tQ(T2)), Bool.or(Bool.not(F9.ksorted(ks)), F9.ksorted(kt)), Fs.nodes(w))>>>

# one kid's result (its subtree included): its image j
def KV(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +As: M.Va) -> M.Va:
  M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, As))

def KO(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +td: Nat, +K: List<&2, Fs.Kid>) -> Type:
  Sigma<&1, &1, TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, Nat, j =>
    SOB(KV(g, n, i, w, pre, As), As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, M.kapp(K, Fs.Kid{n, j}),
      F18.krel(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], Fs.nodes(w), tN(T2), tI(T2), tP(T2), M.nlen(tN(T)), M.nlen(tN(T2))),
      F21A.kdp(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, Fs.nodes(w), tN(T2), tP(T2), tQ(T2)), True{}, Fs.nodes(w))>>>

# SIM's statement at a level, as a hypothesis (the recursive calls)
def SIH(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64) -> Type:
  @+As: M.Va -> @+T: TS -> @+td: Nat -> @+dm: Fs.Meta -> @+K: List<&2, Fs.Kid> ->
  @+hks: {M.kids_ok(ks, Fs.nodes(w)) == True{} : Bool} ->
  @+hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps} -> @+hac: {F7.all_cn(cs) == True{} : Bool} ->
  @+htr: {F16.tres(cs, tN(T), c0) == Some{td} : Maybe<&2, Nat>} -> @+htd: {M.nget(tN(T), td) == Fs.NDir{dm, K} : Fs.Node} ->
  @+hab: {F28.kabs(ks, K) == True{} : Bool} -> @+hgi: {gi(F21A.va_hl(As), T, Fs.nodes(w), c0) == True{} : Bool} ->
  @+hE: {F21A.hkt(F21A.va_hl(As), tI(T), tN(T)) == F21A.hks(F21A.va_hl(As), Fs.nodes(w), us, gs) : List<&2, Fs.EKind>} ->
  @+hF: {F25.dfx(tD(T)) == F25.dfy(tP(T), tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>} ->
  @hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{tN(T), r, c0, us, gs, eu, eg, um, tn}, tD(T)) ->
  SO(f, ks, w, pre, As, X0, r, c0, us, gs, eu, eg, um, tn, T, td, K)

def EXM(a: Bool) -> {Bool.or(Bool.not(a), a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def ORNT(a: Bool, +b: Bool, +h: {Bool.or(Bool.not(a), b) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, ha)

# Part C: the walk's base cases and a kid followed by the rest
# -----------------------------------------------------------

def SO_B(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hk: {F18.krel(f, ks, [], Fs.nodes(w), tN(T), tI(T), tP(T), M.nlen(tN(T)), M.nlen(tN(T))) == True{} : Bool},
    +hd: {F21A.kdp(f, ks, [], pre, Fs.nodes(w), tN(T), tP(T), tQ(T)) == True{} : Bool},
    +htd: {M.nget(tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hgi: {gi(F21A.va_hl(As), T, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(F21A.va_hl(As), tI(T), tN(T)) == F21A.hks(F21A.va_hl(As), Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(tD(T)) == F25.dfy(tP(T), tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{tN(T), r, c0, us, gs, eu, eg, um, tn}, tD(T)))
    -> Sigma<&1, &1, TS, T2 => Sigma<&1, &1, Fs.Meta, dm2 => Sigma<&1, &1, List<&2, Fs.Kid>, kt =>
    SOB(As, As, X0, r, c0, us, gs, eu, eg, um, tn, T, T2, td, dm2, F26.kcat(K, kt),
      F18.krel(f, ks, kt, Fs.nodes(w), tN(T2), tI(T2), tP(T2), M.nlen(tN(T)), M.nlen(tN(T2))),
      F21A.kdp(f, ks, kt, pre, Fs.nodes(w), tN(T2), tP(T2), tQ(T2)), Bool.or(Bool.not(F9.ksorted(ks)), F9.ksorted(kt)), Fs.nodes(w))>>>:
  +b = Equal.trans(Fs.Node, M.nget(tN(T), td), Fs.NDir{dm, K}, Fs.NDir{dm, F26.kcat(K, [])}, htd,
    Equal.cong(List<&2, Fs.Kid>, Fs.Node, z => Fs.NDir{dm, z}, K, F26.kcat(K, []), Equal.sym(List<&2, Fs.Kid>, F26.kcat(K, []), K, F26.KCAT_NIL(K))))
  (T, (dm, ([], (hs, (b, (F27.FR_REFL(tN(T), td), (F11.GROWS_REFL(tN(T)), (NLT_R(M.nlen(tN(T))), (hk, (hd, (F18.ORT2(Bool.not(F9.ksorted(ks)), True{}, {==}), (MV_REFL(T), (hgi, (hE, (hF, {==})))))))))))))))

def SC.c(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +T2: TS, +td: Nat, +K: List<&2, Fs.Kid>, +j: Nat,
    +hlt: {Nat.is_lt(td, M.nlen(tN(T))) == True{} : Bool},
    +c1: {F14.ntake(M.nlen(tN(T)), tN(T2)) == M.nset(tN(T), td, M.nget(tN(T2), td)) : List<&2, Fs.Node>},
    +d1: {F11.grows(tN(T), tN(T2)) == True{} : Bool},
    +e1: {Nat.is_lt(M.nlen(tN(T2)), M.nlen(tN(T))) == False{} : Bool},
    +f1: {F18.krel(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], Fs.nodes(w), tN(T2), tI(T2), tP(T2), M.nlen(tN(T)), M.nlen(tN(T2))) == True{} : Bool},
    +g1: {F21A.kdp(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, Fs.nodes(w), tN(T2), tP(T2), tQ(T2)) == True{} : Bool},
    +mv1: {mv(T, T2) == True{} : Bool},
    +t1: {F39.ta(KV(g, n, i, w, pre, As), X0) == F39.ta(As, X0) : Bool},
    so: SO(1n+g, r, w, pre, KV(g, n, i, w, pre, As), X0, rr, c0, us, gs, eu, eg, um, tn, T2, td, M.kapp(K, Fs.Kid{n, j})))
    -> SO(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K):
  match so:
    case (+T3, (+dm3, (+kt, (a3, (+b3, (+c3, (+d3, (+e3, (+f3, (+g3, (+h3, (+mv3, (+gi3, (+hE3, (+hF3, +hT3))))))))))))))):
      -LK = List<&2, Fs.Kid>
      +ns = Fs.nodes(w)
      +N = tN(T)
      +N2 = tN(T2)
      +N3 = tN(T3)
      +A = M.nlen(N)
      +A2 = M.nlen(N2)
      +A3 = M.nlen(N3)
      +x = {Fs.Kid{n, i} : Fs.Kid}
      +y = {Fs.Kid{n, j} : Fs.Kid}
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +b = Equal.trans(Fs.Node, M.nget(N3, td), Fs.NDir{dm3, F26.kcat(M.kapp(K, y), kt)}, Fs.NDir{dm3, F26.kcat(K, y <> kt)}, b3,
        Equal.cong(LK, Fs.Node, z => Fs.NDir{dm3, z}, F26.kcat(M.kapp(K, y), kt), F26.kcat(K, y <> kt), F26.KCAT_KAPP(K, y, kt)))
      +hs2 = F27.FR_SL(N2, N3, td, A, A2, hlt, NLT_R(A2), c3)
      +rk3 = F24.KREL_WIDEN(1n+g, [x], [y], ns, N3, tI(T3), tP(T3), A, A2, A, A3, NLT_R(A), e3,
        F26.KREL_TR2(1n+g, [x], [y], ns, N2, N3, tI(T2), tI(T3), tP(T2), tP(T3), A, A2, hs2, MV_I(T2, T3, mv3), MV_P(T2, T3, mv3), f1))
      +P = Bool.pick(Bool, M.is_dir(nn), Bool.and(F18.kd0(j, N3, A, A3, tP(T3), i), F18.krel(g, M.subkids(nn), M.kids_of(M.nget(N3, j)), ns, N3, tI(T3), tP(T3), A, A3)), F18.knd(i, j, ns, tI(T3)))
      +X = Bool.and(String.eq(n, n), P)
      +hx = F1.andl(X, F18.krel(1n+g, [], [], ns, N3, tI(T3), tP(T3), A, A3), rk3)
      +rr3 = F24.KREL_WIDEN(1n+g, r, kt, ns, N3, tI(T3), tP(T3), A2, A3, A, A3, e1, NLT_R(A3), f3)
      +kd3 = F21B.KDP_TR2(1n+g, [x], [y], pre, ns, N2, N3, tP(T2), tQ(T2), tP(T3), tQ(T3), tI(T2), tP(T2), A, A2, hs2, MV_Q(T2, T3, mv3), f1, g1)
      +Pd = Bool.pick(Bool, M.is_dir(nn), Bool.and(F21A.ppm(tP(T3), tQ(T3), i, j, p), F21A.kdp(g, M.subkids(nn), M.kids_of(M.nget(N3, j)), String.append(p, "/"), ns, N3, tP(T3), tQ(T3))), True{})
      +hpd = F1.andl(Pd, F21A.kdp(1n+g, [], [], pre, ns, N3, tP(T3), tQ(T3)), kd3)
      +en = F24.KREL_NAMES(g, r, kt, ns, N3, tI(T3), tP(T3), A2, A3, f3)
      +KS = F9.ksorted(x <> r)
      +hsrt0 = Equal.trans(Bool, F9.ksorted(y <> kt), F24.ssorted(F24.knm(y <> kt)), KS, F24.KSN(y <> kt),
        Equal.trans(Bool, F24.ssorted(F24.knm(y <> kt)), F24.ssorted(F24.knm(x <> r)), KS,
          Equal.cong(List<&2, String>, Bool, z => F24.ssorted(n <> z), F24.knm(kt), F24.knm(r), en),
          Equal.sym(Bool, KS, F24.ssorted(F24.knm(x <> r)), F24.KSN(x <> r))))
      +hsrt = Equal.trans(Bool, Bool.or(Bool.not(KS), F9.ksorted(y <> kt)), Bool.or(Bool.not(KS), KS), True{},
        Equal.cong(Bool, Bool, z => Bool.or(Bool.not(KS), z), F9.ksorted(y <> kt), KS, hsrt0), EXM(KS))
      (T3, (dm3, (y <> kt, (a3, (b, (F27.FR_TR(N, N2, N3, td, e1, c1, c3), (F11.GROWS_TR(N, N2, N3, d1, d3), (NLT_TR(A, A2, A3, e1, e3),
        (F11.ANDT(X, F18.krel(1n+g, r, kt, ns, N3, tI(T3), tP(T3), A, A3), hx, rr3),
        (F11.ANDT(Pd, F21A.kdp(1n+g, r, kt, pre, ns, N3, tP(T3), tQ(T3)), hpd, g3),
        (hsrt, (MV_TR(T, T2, T3, mv1, mv3), (gi3, (hE3, (hF3, Equal.trans(Bool, F39.ta(M.vw(1n+g, r, False{}, w, pre, KV(g, n, i, w, pre, As)), X0), F39.ta(KV(g, n, i, w, pre, As), X0), F39.ta(As, X0), hT3, t1))))))))))))))))

def SIM_CONS(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +td: Nat, +K: List<&2, Fs.Kid>,
    +hksr: {M.kids_ok(r, Fs.nodes(w)) == True{} : Bool},
    +hfr: {M.kfresh(r, n) == True{} : Bool}, +habr: {F28.kabs(r, K) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +hlt: {Nat.is_lt(td, M.nlen(tN(T))) == True{} : Bool},
    ko: KO(g, n, i, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K),
    ih: SIH(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> SO(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K):
  match ko:
    case (+T2, (+dm2, (+j, (a, (+b, (+c, (+d, (+e, (+f, (+gg, (+h, (+mv1, (+hgi, (+hE, (+hF, +hT))))))))))))))):
      SC.c(g, n, i, r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, T2, td, K, j, hlt, c, d, e, f, gg, mv1, hT,
        ih(KV(g, n, i, w, pre, As), T2, td, dm2, M.kapp(K, Fs.Kid{n, j}), hksr, hvp, hac,
          F16.TRES_GROW(cs, tN(T), tN(T2), c0, td, d, htr), b, F28.KABS_APP(r, K, n, j, hfr, habr), hgi, hE, hF, a))

# Part D: one kid
# ---------------

def DT(+NS: List<&2, Fs.Node>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}) -> {M.is_dir(M.nget(NS, td)) == True{} : Bool}:
  Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(NS, td), Fs.NDir{dm, K}, htd)

def KFT(+NS: List<&2, Fs.Node>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +n: String, +L: Nat, +htd: {M.nget(NS, td) == Fs.NDir{dm, M.kapp(K, Fs.Kid{n, L})} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.kids_of(M.nget(NS, td)), n) == Some{L} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(NS, td)), n), M.kfind(M.kapp(K, Fs.Kid{n, L}), n), Some{L},
    Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), n), M.nget(NS, td), Fs.NDir{dm, M.kapp(K, Fs.Kid{n, L})}, htd), F4.KF_APP(K, n, L, hk))

def EQ_HL(+a: List<&2, M.Hl>, +b: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +e: {a == b : List<&2, M.Hl>}, +h: {F21A.hkt(b, im, NS) == F21A.hks(b, ns, us, gs) : List<&2, Fs.EKind>})
    -> {F21A.hkt(a, im, NS) == F21A.hks(a, ns, us, gs) : List<&2, Fs.EKind>}:
  -LE = List<&2, Fs.EKind>
  -LH = List<&2, M.Hl>
  Equal.trans(LE, F21A.hkt(a, im, NS), F21A.hkt(b, im, NS), F21A.hks(a, ns, us, gs), Equal.cong(LH, LE, z => F21A.hkt(z, im, NS), a, b, e),
    Equal.trans(LE, F21A.hkt(b, im, NS), F21A.hks(b, ns, us, gs), F21A.hks(a, ns, us, gs), h, Equal.cong(LH, LE, z => F21A.hks(z, ns, us, gs), b, a, Equal.sym(LH, a, b, e))))

def GI_HL(+a: List<&2, M.Hl>, +b: List<&2, M.Hl>, +T: TS, +ns: List<&2, Fs.Node>, +c0: Nat, +e: {a == b : List<&2, M.Hl>}, +h: {gi(b, T, ns, c0) == True{} : Bool})
    -> {gi(a, T, ns, c0) == True{} : Bool}:
  Equal.trans(Bool, gi(a, T, ns, c0), gi(b, T, ns, c0), True{}, Equal.cong(List<&2, M.Hl>, Bool, z => gi(z, T, ns, c0), a, b, e), h)

def NOK_META(n: Fs.Node, +ns: List<&2, Fs.Node>, +h: {M.node_ok(n, ns) == True{} : Bool}, +hfr: {M.is_free(n) == False{} : Bool}) -> {M.meta_ok(M.meta_of(n)) == True{} : Bool}:
  match n:
    case Fs.NReg{+m, +d}:
      F1.andl(M.meta_ok(m), M.data_ok(d), h)
    case Fs.NDir{+m, +ks}:
      F1.andl(M.meta_ok(m), M.kids_ok(ks, ns), h)
    case Fs.NSym{+m, +t}:
      F1.andl(M.meta_ok(m), Bool.and(Bool.not(String.is_empty(t)), M.str_ok(t)), h)
    case Fs.NFifo{m}:
      h
    case Fs.NDev{m, b, x, y}:
      h
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.meta_ok(M.meta_of(Fs.NFree{})) == True{} : Bool}, hfr)

# a non-directory's walk below it is empty
def VEQ(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +As: M.Va, +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool})
    -> {KV(g, n, i, w, pre, As) == M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, As) : M.Va}:
  +nn = M.nget(Fs.nodes(w), i)
  +p = String.append(pre, n)
  +E = M.vemit(False{}, nn, i, p, w, As)
  Equal.trans(M.Va, KV(g, n, i, w, pre, As), M.vw(g, [], False{}, w, String.append(p, "/"), E), E,
    Equal.cong(List<&2, Fs.Kid>, M.Va, z => M.vw(g, z, False{}, w, String.append(p, "/"), E), M.subkids(nn), [], F20.KO_ND(nn, hd)),
    VW_NIL(g, w, String.append(p, "/"), E))

def XRV(+V: M.Va, +E: M.Va, +X0: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, +e: {V == E : M.Va},
    r: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(E)), X0), W, dfs)) -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), W, dfs):
  F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(E)), X0), W, dfs,
    Equal.cong(M.Va, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(z)), X0), V, E, e), r)

# the row of a non-directory kid with image j
def ROW_ND(+g: Nat, +n: String, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hd: {M.is_dir(M.nget(ns, i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(ns, i)) == False{} : Bool}, +hl: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>})
    -> {F18.krel(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], ns, NS, im, dp, A, B) == True{} : Bool}:
  +X = Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B))
  +kn = F18.knd(i, j, ns, im)
  +hk = F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), F14.NOTF(M.is_free(M.nget(ns, i)), hfr),
    Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hl), F11.NEQ_R(j)))
  Equal.trans(Bool, Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), Bool.and(Bool.and(String.eq(n, n), kn), True{}), True{},
    Equal.cong(Bool, Bool, z => Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, z, X, kn)), True{}), M.is_dir(M.nget(ns, i)), False{}, hd),
    F11.ANDT(Bool.and(String.eq(n, n), kn), True{}, F11.ANDT(String.eq(n, n), kn, F1.seq(n), hk), {==}))

def ROWD_ND(+g: Nat, +n: String, +i: Nat, +j: Nat, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +hd: {M.is_dir(M.nget(ns, i)) == False{} : Bool})
    -> {F21A.kdp(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp) == True{} : Bool}:
  +p = String.append(pre, n)
  +Y = Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp))
  Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, z, Y, True{}), True{}), M.is_dir(M.nget(ns, i)), False{}, hd)

# a new memory entry's facts (its path names the new image)
def HQ_NEW(mc: Maybe<&2, List<&2, String>>, mj: Maybe<&2, Nat>, +cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +L: Nat,
    +ec: {mc == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}, +ej: {mj == Some{L} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +hdt: {M.is_dir(M.nget(NS, td)) == True{} : Bool},
    +hkf: {M.kfind(M.kids_of(M.nget(NS, td)), n) == Some{L} : Maybe<&2, Nat>}, +hN: {ndnf(M.nget(NS, L)) == True{} : Bool})
    -> {F28.hq(mc, mj, NS, c0) == True{} : Bool}:
  +S = M.sapp(cs, [n])
  +e0 = Equal.trans(Bool, F28.hq(mc, mj, NS, c0), F28.hq(Some{S}, mj, NS, c0), F28.hq(Some{S}, Some{L}, NS, c0),
    Equal.cong(Maybe<&2, List<&2, String>>, Bool, z => F28.hq(z, mj, NS, c0), mc, Some{S}, ec),
    Equal.cong(Maybe<&2, Nat>, Bool, z => F28.hq(Some{S}, z, NS, c0), mj, Some{L}, ej))
  +e1 = Equal.cong(String, Bool, z => Bool.and(M.cname_ok(z), F28.hq2(F16.tres(M.sinit(S), NS, c0), z, L, NS)), M.slast(S), n, F7.SLAST_SNOC(cs, n))
  +e2 = Equal.cong(List<&2, String>, Bool, z => Bool.and(M.cname_ok(n), F28.hq2(F16.tres(z, NS, c0), n, L, NS)), M.sinit(S), cs, F7.SINIT_SNOC(cs, n))
  +e3 = Equal.cong(Maybe<&2, Nat>, Bool, z => Bool.and(M.cname_ok(n), F28.hq2(z, n, L, NS)), F16.tres(cs, NS, c0), Some{td}, htr)
  +hm = Equal.trans(Bool, F13.meq(M.kfind(M.kids_of(M.nget(NS, td)), n), L), F13.meq(Some{L}, L), True{},
    Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, L), M.kfind(M.kids_of(M.nget(NS, td)), n), Some{L}, hkf), F11.NEQ_R(L))
  +fin = F11.ANDT(M.cname_ok(n), F28.hq2(Some{td}, n, L, NS), hcn,
    F11.ANDT(M.is_dir(M.nget(NS, td)), Bool.and(F13.meq(M.kfind(M.kids_of(M.nget(NS, td)), n), L), ndnf(M.nget(NS, L))), hdt,
      F11.ANDT(F13.meq(M.kfind(M.kids_of(M.nget(NS, td)), n), L), ndnf(M.nget(NS, L)), hm, hN)))
  Equal.trans(Bool, F28.hq(mc, mj, NS, c0), F28.hq(Some{S}, Some{L}, NS, c0), True{}, e0,
    Equal.trans(Bool, Bool.and(M.cname_ok(M.slast(S)), F28.hq2(F16.tres(M.sinit(S), NS, c0), M.slast(S), L, NS)), Bool.and(M.cname_ok(n), F28.hq2(F16.tres(M.sinit(S), NS, c0), n, L, NS)), True{}, e1,
      Equal.trans(Bool, Bool.and(M.cname_ok(n), F28.hq2(F16.tres(M.sinit(S), NS, c0), n, L, NS)), Bool.and(M.cname_ok(n), F28.hq2(F16.tres(cs, NS, c0), n, L, NS)), True{}, e2,
        Equal.trans(Bool, Bool.and(M.cname_ok(n), F28.hq2(F16.tres(cs, NS, c0), n, L, NS)), Bool.and(M.cname_ok(n), F28.hq2(Some{td}, n, L, NS)), True{}, e3, fin))))

# a non-directory seen before at q: a hard link to q's image
def LK.go(+g: Nat, +n: String, +i: Nat, +q: String, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(hl, im, NS) == F21A.hks(hl, Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    lk: F30.LKS(q, i, im, NS, c0))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  match lk:
    case (+tcs, (+tq, (+j, (+ec, (+ej, (+hc, (+et, (+hdq, (+hkq, (+hjd, +hjf)))))))))):
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +X = M.n_addkid(M.nget(NS, td), tn, Fs.Kid{n, j})
      +NS1 = M.nset(NS, td, X)
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +V = KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      s = F30.STEP_LINK(nn, w, i, q, pre, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, tcs, tq, j, hd, hfr, hf, hvp, hac, hcn, htr, htd, hk,
        ec, hc, et, hdq, hkq, hjd, hjf, hs)
      +hlE = Equal.trans(List<&2, M.Hl>, F21A.va_hl(V), F21A.va_hl(E), hl, Equal.cong(M.Va, List<&2, M.Hl>, z => F21A.va_hl(z), V, E, eV),
        Equal.trans(List<&2, M.Hl>, F21A.va_hl(E), F30.vhl(E), hl, Equal.sym(List<&2, M.Hl>, F30.vhl(E), F21A.va_hl(E), VHL_EQ(E)), F30.HL_LK(nn, w, i, q, p, xs, hl, hd, hfr, hf)))
      +hdt = DT(NS, td, dm, K, htd)
      +hlt = F4.ND_LT(NS, td, hdt)
      +b = Equal.trans(Fs.Node, M.nget(NS1, td), X, Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, j})}, F1.ngs_eq(NS, td, X, hlt),
        Equal.cong(Fs.Node, Fs.Node, z => M.n_addkid(z, tn, Fs.Kid{n, j}), M.nget(NS, td), Fs.NDir{dm, K}, htd))
      +c = F27.FR_ADD(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, j, hlt)
      +d = F11.GROWS_ADD(W, td, n, j)
      +e = Equal.trans(Bool, Nat.is_lt(M.nlen(NS1), M.nlen(NS)), Nat.is_lt(M.nlen(NS), M.nlen(NS)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, M.nlen(NS)), M.nlen(NS1), M.nlen(NS), F1.nlen_set(NS, td, X)), NLT_R(M.nlen(NS)))
      +hdt1 = Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(NS1, td), Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, j})}, b)
      +hok = G1(hl, NS, dfs, ans, dp, im, ns, c0, GI_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, hgi))
      +ndf = FR_NDF(NS, NS1, td, c, hdt, hdt1)
      +hE1 = Equal.trans(List<&2, Fs.EKind>, F21A.hkt(hl, im, NS1), F21A.hkt(hl, im, NS), F21A.hks(hl, ns, us, gs), F31.HKT_GROW(hl, im, im, NS, NS1, c0, F17.IPRE_REFL(im), ndf, hok), hE)
      +tT = Equal.trans(Bool, F39.ta(V, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), V, E, eV),
        F39.TA_LK(nn, w, i, q, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hf, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk,
          F39.TMK_LKD(q, cs, n, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, tcs, tq, j, htr, htd, hk, ec, et, hdq, hkq, hjd, hjf), hw))
      (TS{NS1, dfs, ans, dp, dpp, im}, (M.m_time(dm, tn), (j, (XRV(V, E, X0, Fs.World{NS1, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, s), (b, (c, (d, (e,
        (ROW_ND(g, n, i, j, ns, NS1, im, dp, M.nlen(NS), M.nlen(NS1), hd, hfr, ej), (ROWD_ND(g, n, i, j, pre, ns, NS1, dp, dpp, hd), ({==},
        (MV_MK(dp, dpp, im, dp, dpp, im, F17.IPRE_REFL(im), F26.PSUB_REFL(dp), F21B.PPSUB_REFL(dp, dpp)),
        (GI_HL(F21A.va_hl(V), hl, TS{NS1, dfs, ans, dp, dpp, im}, ns, c0, hlE, GI_GROW(hl, NS, NS1, dfs, ans, dp, dpp, im, ns, c0, d, hgi)),
        (EQ_HL(F21A.va_hl(V), hl, im, NS1, ns, us, gs, hlE, hE1), (hF, tT)))))))))))))))

# a first visit of a non-directory: a new image at the next index
def ND.go(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(hl, im, NS) == F21A.hks(hl, Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    nr: F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}))), X0),
      Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, td, n, dfs,
      M.kx(M.ekind(M.nget(Fs.nodes(w), i)), String.append(pre, n), M.acct_name(Fs.users(w), M.m_uid(M.meta_of(M.nget(Fs.nodes(w), i)))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(M.nget(Fs.nodes(w), i)))))))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  match nr:
    case (+N, (r1, (+ek, +hnd))):
      -LH = List<&2, M.Hl>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +mm = M.meta_of(nn)
      +p = String.append(pre, n)
      +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +NS1 = Fs.nodes(F4.mk(W, td, n, N))
      +L = M.nlen(NS)
      +l = Nat.sub(M.nlink(ns, i), 1n)
      +hl1 = {M.Hl{i, p, l} <> hl : List<&2, M.Hl>}
      +im1 = F17.iapp(im, F13.Ip{i, L})
      +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
      +V = KV(g, n, i, w, pre, M.Va{xs, hl})
      +eV = VEQ(g, n, i, w, pre, M.Va{xs, hl}, hd)
      +hlE = Equal.trans(LH, F21A.va_hl(V), F21A.va_hl(E), hl1, Equal.cong(M.Va, LH, z => F21A.va_hl(z), V, E, eV),
        Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl1, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), VHL_EQ(E)), F30.HL_ND(nn, w, i, p, xs, hl, hd, hfr, hf)))
      +hdt = DT(NS, td, dm, K, htd)
      +hlt = F4.ND_LT(NS, td, hdt)
      +b = F4.MK_GD(W, td, n, N, dm, K, htd, hlt)
      +c = F27.FR_MK(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, N, hlt)
      +d = F11.GROWS_MK(W, td, n, N)
      +hLT = F4.MK_LT(W, td, n, N)
      +hdt1 = DT(NS1, td, M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L}), b)
      +hNL = F4.MK_GL(W, td, n, N, hlt)
      +hnN = Equal.trans(Bool, ndnf(M.nget(NS1, L)), ndnf(N), True{}, Equal.cong(Fs.Node, Bool, z => ndnf(z), M.nget(NS1, L), N, hNL), hnd)
      +hL = GI_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, hgi)
      +hR = GI_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, hgi)
      +hok = G1(hl, NS, dfs, ans, dp, im, ns, c0, hL)
      +ilk = F17.ILOOK_NEW(im, i, L, IMH_NONE(im, hl, i, G2(hl, NS, dfs, ans, dp, im, ns, c0, hL), hf))
      +hq = HQ_NEW(M.clean(p), F17.ilook(im1, i), cs, n, NS1, c0, td, L, F30.KCL(pre, cs, n, hvp, hac, hcn), ilk, hcn,
        F16.TRES_GROW(cs, NS, NS1, c0, td, d, htr), hdt1, KFT(NS1, td, M.m_time(dm, tn), K, n, L, b, hk), hnN)
      +g1 = GI_MK(hl1, NS1, dfs, ans, dp, dpp, im1, ns, c0,
        F11.ANDT(F28.hq(M.clean(p), F17.ilook(im1, i), NS1, c0), F28.hok(hl, im1, NS1, c0), hq, F28.HOK_GROW(hl, im, im1, NS, NS1, c0, d, F17.IPRE_APP(im, F13.Ip{i, L}), hok)),
        IMH_APP(im, hl1, i, L, IMH_GROW(im, hl, M.Hl{i, p, l}, G2(hl, NS, dfs, ans, dp, im, ns, c0, hL)), HF_HEAD(hl, i, p, l)),
        ITOK_APP(im, NS1, i, L, ITOK_GROW(im, NS, NS1, d, G3(hl, NS, dfs, ans, dp, im, ns, c0, hL)), hnN),
        TDIST_APP(im, NS, i, G3(hl, NS, dfs, ans, dp, im, ns, c0, hL), G4(hl, NS, dfs, ans, dp, im, ns, c0, hL)),
        F13.DFS_GROW(dfs, ans, NS, NS1, c0, d, G5(NS, dfs, ans, dp, ns, c0, hR)),
        G6(NS, dfs, ans, dp, ns, c0, hR), G7(NS, dfs, ans, dp, ns, c0, hR), G8(NS, dfs, ans, dp, ns, c0, hR))
      +hkN = Equal.trans(Fs.EKind, M.ekind(N), M.kx(M.ekind(nn), p, M.acct_name(Fs.users(w), M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm))), F21A.xk(M.ekind(nn), mm, p, us, gs), ek,
        Equal.trans(Fs.EKind, M.kx(M.ekind(nn), p, M.acct_name(Fs.users(w), M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm))), M.kx(M.ekind(nn), p, M.acct_name(us, M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm))), F21A.xk(M.ekind(nn), mm, p, us, gs),
          Equal.cong(List<&2, Fs.Acct>, Fs.EKind, z => M.kx(M.ekind(nn), p, M.acct_name(z, M.m_uid(mm)), M.acct_name(Fs.groups(w), M.m_gid(mm))), Fs.users(w), us, hU),
          Equal.cong(List<&2, Fs.Acct>, Fs.EKind, z => M.kx(M.ekind(nn), p, M.acct_name(us, M.m_uid(mm)), M.acct_name(z, M.m_gid(mm))), Fs.groups(w), gs, hG)))
      +hdN = F1.nott(M.is_dir(N), F1.andl(Bool.not(M.is_dir(N)), Bool.not(M.is_free(N)), hnd))
      +ndf = FR_NDF(NS, NS1, td, c, hdt, hdt1)
      +hE1 = F31.HKT_PUSH(hl, im, im1, NS, NS1, ns, us, gs, i, p, l, L, N, ilk, hNL, hdN, hkN,
        F31.HKT_GROW(hl, im, im1, NS, NS1, c0, F17.IPRE_APP(im, F13.Ip{i, L}), ndf, hok), hE)
      +tT = Equal.trans(Bool, F39.ta(V, X0), F39.ta(E, X0), F39.ta(M.Va{xs, hl}, X0), Equal.cong(M.Va, Bool, z => F39.ta(z, X0), V, E, eV),
        F39.TA_ND(nn, w, i, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hd, hfr, hf, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk, hw))
      (TS{NS1, dfs, ans, dp, dpp, im1}, (M.m_time(dm, tn), (L, (XRV(V, E, X0, Fs.World{NS1, rr, c0, us, gs, eu, eg, um, tn}, dfs, eV, r1), (b, (c, (d, (LT_NLT(L, M.nlen(NS1), hLT),
        (ROW_ND(g, n, i, L, ns, NS1, im1, dp, L, M.nlen(NS1), hd, hfr, ilk), (ROWD_ND(g, n, i, L, pre, ns, NS1, dp, dpp, hd), ({==},
        (MV_MK(dp, dpp, im, dp, dpp, im1, F17.IPRE_APP(im, F13.Ip{i, L}), F26.PSUB_REFL(dp), F21B.PPSUB_REFL(dp, dpp)),
        (GI_HL(F21A.va_hl(V), hl1, TS{NS1, dfs, ans, dp, dpp, im1}, ns, c0, hlE, g1),
        (EQ_HL(F21A.va_hl(V), hl1, im1, NS1, ns, us, gs, hlE, hE1), (hF, tT)))))))))))))))

def MV_FROM(T: TS, T2: TS, +h1: {F17.ipre(tI(T), tI(T2)) == True{} : Bool}, +h2: {F26.psub(tP(T), tP(T2)) == True{} : Bool},
    +h3: {F21B.ppsub(tP(T), tQ(T), tP(T2), tQ(T2)) == True{} : Bool}) -> {mv(T, T2) == True{} : Bool}:
  match T, T2:
    case TS{a1, b1, c1, +p1, +q1, +i1}, TS{a2, b2, c2, +p2, +q2, +i2}:
      MV_MK(p1, q1, i1, p2, q2, i2, h1, h2, h3)

# a new deferred directory's annotation
def DFOK_NEW(+cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +L: Nat, +m: Fs.Meta, +un: String, +gn: String,
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +hkf: {M.kfind(M.kids_of(M.nget(NS, td)), n) == Some{L} : Maybe<&2, Nat>},
    +hdL: {M.is_dir(M.nget(NS, L)) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool})
    -> {F13.df_ok(M.Df{M.sapp(cs, [n]), m, un, gn}, F13.Ip{td, L}, NS, c0) == True{} : Bool}:
  +S = M.sapp(cs, [n])
  +KS = M.kids_of(M.nget(NS, td))
  +D = M.is_dir(M.nget(NS, L))
  +e1 = Equal.cong(String, Bool, z => Bool.and(Bool.and(F11.cpb(M.sinit(S), NS, c0, td), F13.meq(M.kfind(KS, z), L)), Bool.and(D, M.cname_ok(z))), M.slast(S), n, F7.SLAST_SNOC(cs, n))
  +e2 = Equal.cong(List<&2, String>, Bool, z => Bool.and(Bool.and(F11.cpb(z, NS, c0, td), F13.meq(M.kfind(KS, n), L)), Bool.and(D, M.cname_ok(n))), M.sinit(S), cs, F7.SINIT_SNOC(cs, n))
  +hm = Equal.trans(Bool, F13.meq(M.kfind(KS, n), L), F13.meq(Some{L}, L), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, L), M.kfind(KS, n), Some{L}, hkf), F11.NEQ_R(L))
  +fin = F11.ANDT(Bool.and(F11.cpb(cs, NS, c0, td), F13.meq(M.kfind(KS, n), L)), Bool.and(D, M.cname_ok(n)),
    F11.ANDT(F11.cpb(cs, NS, c0, td), F13.meq(M.kfind(KS, n), L), F16.TRES_CPB(cs, NS, c0, td, htr), hm), F11.ANDT(D, M.cname_ok(n), hdL, hcn))
  Equal.trans(Bool, Bool.and(Bool.and(F11.cpb(M.sinit(S), NS, c0, td), F13.meq(M.kfind(KS, M.slast(S)), L)), Bool.and(D, M.cname_ok(M.slast(S)))),
    Bool.and(Bool.and(F11.cpb(M.sinit(S), NS, c0, td), F13.meq(M.kfind(KS, n), L)), Bool.and(D, M.cname_ok(n))), True{}, e1,
    Equal.trans(Bool, Bool.and(Bool.and(F11.cpb(M.sinit(S), NS, c0, td), F13.meq(M.kfind(KS, n), L)), Bool.and(D, M.cname_ok(n))),
      Bool.and(Bool.and(F11.cpb(cs, NS, c0, td), F13.meq(M.kfind(KS, n), L)), Bool.and(D, M.cname_ok(n))), True{}, e2, fin))

# the row of a directory kid
def ROW_D(+g: Nat, +n: String, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool}, +hk0: {F18.kd0(j, NS, A, B, dp, i) == True{} : Bool},
    +hkr: {F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool})
    -> {F18.krel(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], ns, NS, im, dp, A, B) == True{} : Bool}:
  +X = Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B))
  +kn = F18.knd(i, j, ns, im)
  Equal.trans(Bool, Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), Bool.and(Bool.and(String.eq(n, n), X), True{}), True{},
    Equal.cong(Bool, Bool, z => Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, z, X, kn)), True{}), M.is_dir(M.nget(ns, i)), True{}, hd),
    F11.ANDT(Bool.and(String.eq(n, n), X), True{}, F11.ANDT(String.eq(n, n), X, F1.seq(n), F11.ANDT(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), hk0, hkr)), {==}))

def ROWD_D(+g: Nat, +n: String, +i: Nat, +j: Nat, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool}, +hpp: {F21A.ppm(dp, dpp, i, j, String.append(pre, n)) == True{} : Bool},
    +hkd: {F21A.kdp(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(String.append(pre, n), "/"), ns, NS, dp, dpp) == True{} : Bool})
    -> {F21A.kdp(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp) == True{} : Bool}:
  +p = String.append(pre, n)
  +Y = Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp))
  Equal.trans(Bool, Bool.and(Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Y, True{}), True{}), Bool.and(Y, True{}), True{},
    Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, z, Y, True{}), True{}), M.is_dir(M.nget(ns, i)), True{}, hd),
    F11.ANDT(Y, True{}, F11.ANDT(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp), hpp, hkd), {==}))

# after the directory's subtree
def DIR.fin(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +pre: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +T1: TS,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == True{} : Bool},
    +hlt: {Nat.is_lt(td, M.nlen(NS)) == True{} : Bool},
    +hLT: {Nat.is_lt(M.nlen(NS), M.nlen(tN(T1))) == True{} : Bool},
    +eP: {tP(T1) == F13.Ip{i, M.nlen(NS)} <> dp : List<&2, F13.Ip>},
    +eQ: {tQ(T1) == String.append(pre, n) <> dpp : List<&2, String>},
    +eI: {tI(T1) == im : List<&2, F13.Ip>},
    +b1: {M.nget(tN(T1), td) == Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, M.nlen(NS)})} : Fs.Node},
    +c1: {F14.ntake(M.nlen(NS), tN(T1)) == M.nset(NS, td, M.nget(tN(T1), td)) : List<&2, Fs.Node>},
    +d1: {F11.grows(NS, tN(T1)) == True{} : Bool},
    +tE: {F39.ta(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}), X0) == F39.ta(M.Va{xs, hl}, X0) : Bool},
    so: SO(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, M.Va{xs, hl}),
      X0, rr, c0, us, gs, eu, eg, um, tn, T1, M.nlen(NS), []))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  match so:
    case (+T2, (+dm2, (+ktc, (a2, (+b2, (+c2, (+d2, (+e2, (+f2, (+g2, (+h2, (+mv2, (+gi2, (+hE2, (+hF2, +hT2))))))))))))))):
      -LK = List<&2, Fs.Kid>
      -LI = List<&2, F13.Ip>
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      +p = String.append(pre, n)
      +L = M.nlen(NS)
      +N1 = tN(T1)
      +N2 = tN(T2)
      +A1 = M.nlen(N1)
      +A2 = M.nlen(N2)
      +hA1 = LT_NLT(L, A1, hLT)
      +bb = Equal.trans(Fs.Node, M.nget(N2, td), M.nget(N1, td), Fs.NDir{M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L})},
        F27.FR_GET(N1, N2, L, td, F3.LT_TR(td, L, A1, hlt, hA1), F3.LT_NE2(td, L, hlt), c2), b1)
      +ek = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(N2, L), Fs.NDir{dm2, ktc}, b2)
      +hppm = F21B.PPM_SUB(tP(T1), tQ(T1), tP(T2), tQ(T2), i, L, p, MV_Q(T1, T2, mv2),
        Equal.trans(Bool, F21A.ppm(tP(T1), tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, p <> dpp, i, L, p), True{},
          Equal.trans(Bool, F21A.ppm(tP(T1), tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, tQ(T1), i, L, p), F21A.ppm(F13.Ip{i, L} <> dp, p <> dpp, i, L, p),
            Equal.cong(LI, Bool, z => F21A.ppm(z, tQ(T1), i, L, p), tP(T1), F13.Ip{i, L} <> dp, eP),
            Equal.cong(List<&2, String>, Bool, z => F21A.ppm(F13.Ip{i, L} <> dp, z, i, L, p), tQ(T1), p <> dpp, eQ)),
          F21B.PPM_HD(dp, dpp, i, L, p)))
      +hk0 = F11.ANDT(Bool.and(M.is_dir(M.nget(N2, L)), F18.inr(L, L, A2)), Bool.and(F18.pmem(tP(T2), i, L), F9.ksorted(M.kids_of(M.nget(N2, L)))),
        F11.ANDT(M.is_dir(M.nget(N2, L)), F18.inr(L, L, A2), DT(N2, L, dm2, ktc, b2),
          F11.ANDT(Bool.not(Nat.is_lt(L, L)), Nat.is_lt(L, A2), F14.NOTF(Nat.is_lt(L, L), NLT_R(L)), F3.LT_TR(L, A1, A2, hLT, e2))),
        F11.ANDT(F18.pmem(tP(T2), i, L), F9.ksorted(M.kids_of(M.nget(N2, L))), F21B.PPM_PMEM(tP(T2), tQ(T2), i, L, p, hppm),
          Equal.trans(Bool, F9.ksorted(M.kids_of(M.nget(N2, L))), F9.ksorted(ktc), True{}, Equal.cong(LK, Bool, z => F9.ksorted(z), M.kids_of(M.nget(N2, L)), ktc, ek), ORNT(F9.ksorted(M.subkids(nn)), F9.ksorted(ktc), h2, F9.SORTED_KSORT(M.kids_of(nn))))))
      +S = M.subkids(nn)
      +hkr = Equal.trans(Bool, F18.krel(g, S, M.kids_of(M.nget(N2, L)), ns, N2, tI(T2), tP(T2), L, A2), F18.krel(g, S, ktc, ns, N2, tI(T2), tP(T2), L, A2), True{},
        Equal.cong(LK, Bool, z => F18.krel(g, S, z, ns, N2, tI(T2), tP(T2), L, A2), M.kids_of(M.nget(N2, L)), ktc, ek),
        F24.KREL_WIDEN(g, S, ktc, ns, N2, tI(T2), tP(T2), A1, A2, L, A2, hA1, NLT_R(A2), f2))
      +hkd = Equal.trans(Bool, F21A.kdp(g, S, M.kids_of(M.nget(N2, L)), String.append(p, "/"), ns, N2, tP(T2), tQ(T2)), F21A.kdp(g, S, ktc, String.append(p, "/"), ns, N2, tP(T2), tQ(T2)), True{},
        Equal.cong(LK, Bool, z => F21A.kdp(g, S, z, String.append(p, "/"), ns, N2, tP(T2), tQ(T2)), M.kids_of(M.nget(N2, L)), ktc, ek), g2)
      +hI = Equal.trans(Bool, F17.ipre(im, tI(T2)), F17.ipre(tI(T1), tI(T2)), True{},
        Equal.cong(LI, Bool, z => F17.ipre(z, tI(T2)), im, tI(T1), Equal.sym(LI, tI(T1), im, eI)), MV_I(T1, T2, mv2))
      +hP0 = Equal.trans(Bool, F26.psub(F13.Ip{i, L} <> dp, tP(T2)), F26.psub(tP(T1), tP(T2)), True{},
        Equal.cong(LI, Bool, z => F26.psub(z, tP(T2)), F13.Ip{i, L} <> dp, tP(T1), Equal.sym(LI, tP(T1), F13.Ip{i, L} <> dp, eP)), MV_P(T1, T2, mv2))
      +hQ0 = Equal.trans(Bool, F21B.ppsub(F13.Ip{i, L} <> dp, p <> dpp, tP(T2), tQ(T2)), F21B.ppsub(tP(T1), tQ(T1), tP(T2), tQ(T2)), True{},
        Equal.trans(Bool, F21B.ppsub(F13.Ip{i, L} <> dp, p <> dpp, tP(T2), tQ(T2)), F21B.ppsub(tP(T1), p <> dpp, tP(T2), tQ(T2)), F21B.ppsub(tP(T1), tQ(T1), tP(T2), tQ(T2)),
          Equal.cong(LI, Bool, z => F21B.ppsub(z, p <> dpp, tP(T2), tQ(T2)), F13.Ip{i, L} <> dp, tP(T1), Equal.sym(LI, tP(T1), F13.Ip{i, L} <> dp, eP)),
          Equal.cong(List<&2, String>, Bool, z => F21B.ppsub(tP(T1), z, tP(T2), tQ(T2)), p <> dpp, tQ(T1), Equal.sym(List<&2, String>, tQ(T1), p <> dpp, eQ))),
        MV_Q(T1, T2, mv2))
      +hmv = MV_FROM(TS{NS, dfs, ans, dp, dpp, im}, T2, hI,
        F26.PSUB_TR(dp, F13.Ip{i, L} <> dp, tP(T2), F26.PSUB_WK(dp, dp, F13.Ip{i, L}, F26.PSUB_REFL(dp)), hP0),
        F21B.PPSUB_TR(dp, dpp, F13.Ip{i, L} <> dp, p <> dpp, tP(T2), tQ(T2), F21B.PPSUB_PUSH(dp, dpp, F13.Ip{i, L}, p), hQ0))
      (T2, (M.m_time(dm, tn), (L, (a2, (bb, (F27.FR_CHILD(NS, N1, N2, td, L, hA1, NLT_R(L), hlt, c1, c2), (F11.GROWS_TR(NS, N1, N2, d1, d2), (NLT_TR(L, A1, A2, hA1, e2),
        (ROW_D(g, n, i, L, ns, N2, tI(T2), tP(T2), L, A2, hd, hk0, hkr), (ROWD_D(g, n, i, L, pre, ns, N2, tP(T2), tQ(T2), hd, hppm, hkd), ({==}, (hmv, (gi2, (hE2, (hF2, Equal.trans(Bool, F39.ta(KV(g, n, i, w, pre, M.Va{xs, hl}), X0), F39.ta(M.vemit(False{}, nn, i, p, w, M.Va{xs, hl}), X0), F39.ta(M.Va{xs, hl}, X0), hT2, tE))))))))))))))))

# a directory: mkdirat, its metadata deferred, then its subtree
def DIR.go(+g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(hl, im, NS) == F21A.hks(hl, Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ih: SIH(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  -LA = List<&2, Fs.Acct>
  -LD = List<&2, M.Df>
  -LH = List<&2, M.Hl>
  +ns = Fs.nodes(w)
  +nn = M.nget(ns, i)
  +m = M.meta_of(nn)
  +sks = M.kids_of(nn)
  +hn = F30.DIRE(nn, hd)
  +p = String.append(pre, n)
  +W = {Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +L = M.nlen(NS)
  +ND0 = {Fs.NDir{M.new_meta(W, 448), []} : Fs.Node}
  +NS1 = Fs.nodes(F4.mk(W, td, n, ND0))
  +Df1 = {M.Df{M.sapp(cs, [n]), F30.ddm(w, m, p), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +T1 = {TS{NS1, Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp, p <> dpp, im} : TS}
  +E = M.vemit(False{}, nn, i, p, w, M.Va{xs, hl})
  s1 = F30.STEP_DIR(w, i, m, sks, n, pre, cs, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, hn, hvp, hac, hcn, htr, htd, hk, hs)
  +hlE = Equal.trans(LH, F21A.va_hl(E), F30.vhl(E), hl, Equal.sym(LH, F30.vhl(E), F21A.va_hl(E), VHL_EQ(E)), F30.HL_DIR(w, i, m, sks, p, xs, hl, hn))
  +hdt = DT(NS, td, dm, K, htd)
  +hlt = F4.ND_LT(NS, td, hdt)
  +b1 = F4.MK_GD(W, td, n, ND0, dm, K, htd, hlt)
  +c1 = F27.FR_MK(NS, rr, c0, us, gs, eu, eg, um, tn, td, n, ND0, hlt)
  +d1 = F11.GROWS_MK(W, td, n, ND0)
  +hLT = F4.MK_LT(W, td, n, ND0)
  +hNL = F4.MK_GL(W, td, n, ND0, hlt)
  +hdL = DT(NS1, L, M.new_meta(W, 448), [], hNL)
  +hdt1 = DT(NS1, td, M.m_time(dm, tn), M.kapp(K, Fs.Kid{n, L}), b1)
  +hkf1 = KFT(NS1, td, M.m_time(dm, tn), K, n, L, b1, hk)
  +htr1 = F16.TRES_GROW(cs, NS, NS1, c0, td, d1, htr)
  +hnok = Equal.trans(Bool, M.node_ok(Fs.NDir{m, sks}, ns), M.node_ok(nn, ns), True{},
    Equal.cong(Fs.Node, Bool, z => M.node_ok(z, ns), Fs.NDir{m, sks}, nn, Equal.sym(Fs.Node, nn, Fs.NDir{m, sks}, hn)), H1.NOK(ns, ns, 0n, rt, i, hno))
  +hmok = F1.andl(M.meta_ok(m), M.kids_ok(sks, ns), hnok)
  +hkok = F1.andr(M.meta_ok(m), M.kids_ok(sks, ns), hnok)
  +hL = GI_L(hl, NS, dfs, ans, dp, dpp, im, ns, c0, hgi)
  +hR = GI_R(hl, NS, dfs, ans, dp, dpp, im, ns, c0, hgi)
  +hok = G1(hl, NS, dfs, ans, dp, im, ns, c0, hL)
  +h5 = G5(NS, dfs, ans, dp, ns, c0, hR)
  +hgi1 = GI_HL(F21A.va_hl(E), hl, T1, ns, c0, hlE, GI_MK(hl, NS1, Df1 <> dfs, F13.Ip{td, L} <> ans, F13.Ip{i, L} <> dp, p <> dpp, im, ns, c0,
    F28.HOK_GROW(hl, im, im, NS, NS1, c0, d1, F17.IPRE_REFL(im), hok),
    G2(hl, NS, dfs, ans, dp, im, ns, c0, hL),
    ITOK_GROW(im, NS, NS1, d1, G3(hl, NS, dfs, ans, dp, im, ns, c0, hL)),
    G4(hl, NS, dfs, ans, dp, im, ns, c0, hL),
    F11.ANDT(F13.df_ok(Df1, F13.Ip{td, L}, NS1, c0), F13.dfs_ok(dfs, ans, NS1, c0),
      DFOK_NEW(cs, n, NS1, c0, td, L, F30.ddm(w, m, p), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)), htr1, hkf1, hdL, hcn),
      F13.DFS_GROW(dfs, ans, NS, NS1, c0, d1, h5)),
    F11.ANDT(Nat.is_eq(L, L), F25.dja(dfs, ans, dp), F11.NEQ_R(L), G6(NS, dfs, ans, dp, ns, c0, hR)),
    F11.ANDT(F19.tfresh(ans, L), F19.tdist(ans), ADIR_TF(ans, NS, F24.ADIR_DFS(dfs, ans, NS, c0, h5)), G7(NS, dfs, ans, dp, ns, c0, hR)),
    F11.ANDT(M.meta_ok(m), F25.mok(dp, ns), hmok, G8(NS, dfs, ans, dp, ns, c0, hR))))
  +hE1 = EQ_HL(F21A.va_hl(E), hl, im, NS1, ns, us, gs, hlE,
    Equal.trans(List<&2, Fs.EKind>, F21A.hkt(hl, im, NS1), F21A.hkt(hl, im, NS), F21A.hks(hl, ns, us, gs),
      F31.HKT_GROW(hl, im, im, NS, NS1, c0, F17.IPRE_REFL(im), FR_NDF(NS, NS1, td, c1, hdt, hdt1), hok), hE))
  +D0 = {M.Df{[], F21A.dkx(m, p, Fs.users(w), Fs.groups(w)), M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +D1 = {M.Df{[], F21A.dkx(m, p, us, Fs.groups(w)), M.acct_name(us, M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} : M.Df}
  +D2 = {M.Df{[], F21A.dkx(m, p, us, gs), M.acct_name(us, M.m_uid(m)), M.acct_name(gs, M.m_gid(m))} : M.Df}
  +hF1 = Equal.trans(LD, D0 <> F25.dfx(dfs), D1 <> F25.dfx(dfs), D2 <> F25.dfy(dp, dpp, ns, us, gs),
    Equal.cong(LA, LD, z => M.Df{[], F21A.dkx(m, p, z, Fs.groups(w)), M.acct_name(z, M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))} <> F25.dfx(dfs), Fs.users(w), us, hU),
    Equal.trans(LD, D1 <> F25.dfx(dfs), D2 <> F25.dfx(dfs), D2 <> F25.dfy(dp, dpp, ns, us, gs),
      Equal.cong(LA, LD, z => M.Df{[], F21A.dkx(m, p, us, z), M.acct_name(us, M.m_uid(m)), M.acct_name(z, M.m_gid(m))} <> F25.dfx(dfs), Fs.groups(w), gs, hG),
      Equal.cong(LD, LD, z => D2 <> z, F25.dfx(dfs), F25.dfy(dp, dpp, ns, us, gs), hF)))
  +tE = F39.TA_DIR(w, i, m, sks, p, cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hn, F30.KCL(pre, cs, n, hvp, hac, hcn), htr, htd, hk, hw)
  DIR.fin(g, n, i, w, pre, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, T1, hd, hlt, hLT, {==}, {==}, {==}, b1, c1, d1, tE,
    ih(E, T1, L, M.new_meta(W, 448), [], F28.KOK_KSORT(sks, ns, hkok), F16.VPDS(pre, cs, n, hcn, hvp), F7.ALLC_SNOC(cs, n, hac, hcn),
      H1.TRES_SNOC(cs, NS1, c0, td, n, L, htr1, hkf1, hcn, hdL), hNL, KABS_NIL(M.subkids(nn)), hgi1, hE1, hF1, s1))

# a non-directory kid: first visit or a link
def SIM.h(mq: Maybe<&2, String>, +g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hq: {M.hfind(hl, i) == mq : Maybe<&2, String>},
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(hl, im, NS) == F21A.hks(hl, Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn} : Fs.World},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  match mq:
    case None{}:
      +ns = Fs.nodes(w)
      +nn = M.nget(ns, i)
      ND.go(g, n, i, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, hU, hG, hd, hfr, hq, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw,
        F30.STEP_ND.k(nn, w, i, String.append(pre, n), cs, n, xs, hl, X0, NS, rr, c0, us, gs, eu, eg, um, tn, dfs, td, dm, K, hd, hfr,
          NOK_META(nn, ns, H1.NOK(ns, ns, 0n, rt, i, hno), hfr), hq, hU, hG, hr, hus, hgs,
          F30.KCL(pre, cs, n, hvp, hac, hcn), F30.KCP(cs, n, NS, c0, td, htr), htd, F30.KSL_KF(cs, n, K, hk), F30.KSL_CN(cs, n, hcn), hs))
    case Some{+q}:
      +hok = G1(hl, NS, dfs, ans, dp, im, Fs.nodes(w), c0, GI_L(hl, NS, dfs, ans, dp, dpp, im, Fs.nodes(w), c0, hgi))
      LK.go(g, n, i, q, w, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, hd, hfr, hq, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw, hs,
        F30.LINK_FACTS(hl, i, q, im, NS, c0, hok, hq))

# one kid by kind
def SIM.k(c: Bool, +g: Nat, +n: String, +i: Nat, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +NS: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im: List<&2, F13.Ip>,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hc: {M.is_dir(M.nget(Fs.nodes(w), i)) == c : Bool}, +hfr: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hgi: {gi(hl, TS{NS, dfs, ans, dp, dpp, im}, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(hl, im, NS) == F21A.hks(hl, Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(dfs) == F25.dfy(dp, dpp, Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, rr, c0, us, gs, eu, eg, um, tn}, dfs),
    ih: SIH(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn))
    -> KO(g, n, i, w, pre, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K):
  match c:
    case True{}:
      match hs:
        case (+hw, +hdf):
          DIR.go(g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, hno, hU, hG, hc, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw, (hw, hdf), ih)
    case False{}:
      match hs:
        case (+hw, +hdf):
          SIM.h(M.hfind(hl, i), g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K, hno, hU, hG, hr, hus, hgs, {==},
            hc, hfr, hcn, hvp, hac, htr, htd, hk, hgi, hE, hF, hw, (hw, hdf))

def SIM.a(As: M.Va, T: TS, +g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hks: {M.kids_ok(Fs.Kid{n, i} <> r, Fs.nodes(w)) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hab: {F28.kabs(Fs.Kid{n, i} <> r, K) == True{} : Bool}, +hgi: {gi(F21A.va_hl(As), T, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(F21A.va_hl(As), tI(T), tN(T)) == F21A.hks(F21A.va_hl(As), Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(tD(T)) == F25.dfy(tP(T), tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{tN(T), rr, c0, us, gs, eu, eg, um, tn}, tD(T)),
    ihc: SIH(g, M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), X0, rr, c0, us, gs, eu, eg, um, tn),
    ihr: SIH(1n+g, r, w, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn))
    -> SO(1n+g, Fs.Kid{n, i} <> r, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K):
  match As, T:
    case M.Va{+xs, +hl}, TS{+NS, +dfs, +ans, +dp, +dpp, +im}:
      +ns = Fs.nodes(w)
      +A1 = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +A2 = Bool.and(M.kfresh(r, n), M.kids_ok(r, ns))
      +a1 = F1.andl(A1, A2, hks)
      +a2 = F1.andr(A1, A2, hks)
      +hk = F26.NONE_OF(M.kfind(K, n), F1.andl(Maybe.is_none(&2, Nat, M.kfind(K, n)), F28.kabs(r, K), hab))
      +hlt = F4.ND_LT(NS, td, DT(NS, td, dm, K, htd))
      ko = SIM.k(M.is_dir(M.nget(ns, i)), g, n, i, w, rt, pre, cs, xs, hl, X0, rr, c0, us, gs, eu, eg, um, tn, NS, dfs, ans, dp, dpp, im, td, dm, K,
        hno, hU, hG, hr, hus, hgs, {==}, F1.nott(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), a1)),
        F1.andl(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), a1), hvp, hac, htr, htd, hk, hgi, hE, hF, hs, ihc)
      SIM_CONS(g, n, i, r, w, pre, cs, M.Va{xs, hl}, X0, rr, c0, us, gs, eu, eg, um, tn, TS{NS, dfs, ans, dp, dpp, im}, td, K,
        F1.andr(M.kfresh(r, n), M.kids_ok(r, ns), a2), F1.andl(M.kfresh(r, n), M.kids_ok(r, ns), a2), F1.andr(Maybe.is_none(&2, Nat, M.kfind(K, n)), F28.kabs(r, K), hab),
        hvp, hac, htr, hlt, ko, ihr)

# SIM: the extraction of the walk's entries below a directory (source
# kids ks at path pre, components cs; its image td in the target with
# kids K) builds a target tree related to the source by krel/kdp, with
# the memory, image, deferred and pair invariants kept (as root)
def SIM(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +rt: Nat, +pre: String, +cs: List<&2, String>, +As: M.Va, +X0: M.Xs,
    +rr: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +T: TS, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +hU: {Fs.users(w) == us : List<&2, Fs.Acct>}, +hG: {Fs.groups(w) == gs : List<&2, Fs.Acct>},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hks: {M.kids_ok(ks, Fs.nodes(w)) == True{} : Bool},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +htr: {F16.tres(cs, tN(T), c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(tN(T), td) == Fs.NDir{dm, K} : Fs.Node},
    +hab: {F28.kabs(ks, K) == True{} : Bool}, +hgi: {gi(F21A.va_hl(As), T, Fs.nodes(w), c0) == True{} : Bool},
    +hE: {F21A.hkt(F21A.va_hl(As), tI(T), tN(T)) == F21A.hks(F21A.va_hl(As), Fs.nodes(w), us, gs) : List<&2, Fs.EKind>},
    +hF: {F25.dfx(tD(T)) == F25.dfy(tP(T), tQ(T), Fs.nodes(w), us, gs) : List<&2, M.Df>},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(As)), X0), Fs.World{tN(T), rr, c0, us, gs, eu, eg, um, tn}, tD(T)))
    -> SO(f, ks, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, K):
  match f, ks:
    case 0n, Nil{}:
      SO_B(0n, Nil{}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, {==}, {==}, htd, hgi, hE, hF, hs)
    case 0n, Con{k, r}:
      SO_B(0n, Con{k, r}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, {==}, {==}, htd, hgi, hE, hF, hs)
    case 1n+g, Nil{}:
      SO_B(1n+g, Nil{}, w, pre, As, X0, rr, c0, us, gs, eu, eg, um, tn, T, td, dm, K, {==}, {==}, htd, hgi, hE, hF, hs)
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}:
      SIM.a(As, T, g, n, i, r, w, rt, pre, cs, X0, rr, c0, us, gs, eu, eg, um, tn, td, dm, K, hno, hU, hG, hr, hus, hgs, hks, hvp, hac, htr, htd, hab, hgi, hE, hF, hs,
        +As2 => +T2 => +td2 => +dm2 => +K2 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +h8 => +h9 => hs2 =>
          SIM(g, M.subkids(M.nget(Fs.nodes(w), i)), w, rt, String.append(String.append(pre, n), "/"), M.sapp(cs, [n]), As2, X0, rr, c0, us, gs, eu, eg, um, tn, T2, td2, dm2, K2,
            hno, hU, hG, hr, hus, hgs, h1, h2, h3, h4, h5, h6, h7, h8, h9, hs2),
        +As2 => +T2 => +td2 => +dm2 => +K2 => +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 => +h8 => +h9 => hs2 =>
          SIM(1n+g, r, w, rt, pre, cs, As2, X0, rr, c0, us, gs, eu, eg, um, tn, T2, td2, dm2, K2,
            hno, hU, hG, hr, hus, hgs, h1, h2, h3, h4, h5, h6, h7, h8, h9, hs2))
