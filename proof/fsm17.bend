# Ghost lists and frames for the simulation, all Data.
# The image list IM (source inode -> target inode, Ip{p: source, i:
# target}), appended at the end: a prefix keeps every lookup (ILOOK_PRE),
# a key not there is found after appending it (ILOOK_NEW).
# Non-directories never change: ndl (directories blanked) of the old list
# is a prefix of the new one's (NDF: ND_SET, ND_APP, NDF_TR, NDF_GET).
# Nodes in a slice [A, B) unchanged (sl: SL_LO, SL_HI, SL_APP, SL_GET).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# The image list
# --------------

def ilook(im: List<&2, F13.Ip>, +i: Nat) -> Maybe<&2, Nat>:
  match im:
    case Nil{}:
      None{}
    case Con{F13.Ip{s, +t}, r}:
      Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s, i), Some{t}, ilook(r, i))

def iapp(im: List<&2, F13.Ip>, +x: F13.Ip) -> List<&2, F13.Ip>:
  match im:
    case Nil{}:
      [x]
    case Con{h, t}:
      h <> iapp(t, x)

def ipe(x: F13.Ip, y: F13.Ip) -> Bool:
  match x, y:
    case F13.Ip{a, b}, F13.Ip{c, d}:
      Bool.and(Nat.is_eq(a, c), Nat.is_eq(b, d))

def ipre(a: List<&2, F13.Ip>, b: List<&2, F13.Ip>) -> Bool:
  match a, b:
    case Nil{}, y:
      True{}
    case Con{x, t}, Nil{}:
      False{}
    case Con{x, t}, Con{y, u}:
      Bool.and(ipe(x, y), ipre(t, u))

def IPE_R(x: F13.Ip) -> {ipe(x, x) == True{} : Bool}:
  match x:
    case F13.Ip{+a, +b}:
      F11.ANDT(Nat.is_eq(a, a), Nat.is_eq(b, b), F11.NEQ_R(a), F11.NEQ_R(b))

def IPRE_APP(a: List<&2, F13.Ip>, +x: F13.Ip) -> {ipre(a, iapp(a, x)) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      F11.ANDT(ipe(h, h), ipre(t, iapp(t, x)), IPE_R(h), IPRE_APP(t, x))

def IPRE_REFL(a: List<&2, F13.Ip>) -> {ipre(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      F11.ANDT(ipe(h, h), ipre(t, t), IPE_R(h), IPRE_REFL(t))

def IPE_TR(x: F13.Ip, y: F13.Ip, z: F13.Ip, +h1: {ipe(x, y) == True{} : Bool}, +h2: {ipe(y, z) == True{} : Bool}) -> {ipe(x, z) == True{} : Bool}:
  match x, y, z:
    case F13.Ip{+a, +b}, F13.Ip{+c, +d}, F13.Ip{+e, +f}:
      +eac = F11.NEQ_S(a, c, F1.andl(Nat.is_eq(a, c), Nat.is_eq(b, d), h1))
      +ebd = F11.NEQ_S(b, d, F1.andr(Nat.is_eq(a, c), Nat.is_eq(b, d), h1))
      Equal.trans(Bool, Bool.and(Nat.is_eq(a, e), Nat.is_eq(b, f)), Bool.and(Nat.is_eq(c, e), Nat.is_eq(d, f)), True{},
        Equal.trans(Bool, Bool.and(Nat.is_eq(a, e), Nat.is_eq(b, f)), Bool.and(Nat.is_eq(c, e), Nat.is_eq(b, f)), Bool.and(Nat.is_eq(c, e), Nat.is_eq(d, f)),
          Equal.cong(Nat, Bool, z => Bool.and(Nat.is_eq(z, e), Nat.is_eq(b, f)), a, c, eac),
          Equal.cong(Nat, Bool, z => Bool.and(Nat.is_eq(c, e), Nat.is_eq(z, f)), b, d, ebd)), h2)

def IPRE_TR(a: List<&2, F13.Ip>, b: List<&2, F13.Ip>, c: List<&2, F13.Ip>, +h1: {ipre(a, b) == True{} : Bool}, +h2: {ipre(b, c) == True{} : Bool}) -> {ipre(a, c) == True{} : Bool}:
  match a, b, c:
    case Nil{}, b, c:
      {==}
    case Con{x, t}, Nil{}, c:
      Arr.C1.Bool.clash.ft({ipre(Con{x, t}, c) == True{} : Bool}, h1)
    case Con{x, t}, Con{y, u}, Nil{}:
      Arr.C1.Bool.clash.ft({ipre(Con{x, t}, Nil{}) == True{} : Bool}, h2)
    case Con{+x, +t}, Con{+y, +u}, Con{+z, +v}:
      F11.ANDT(ipe(x, z), ipre(t, v),
        IPE_TR(x, y, z, F1.andl(ipe(x, y), ipre(t, u), h1), F1.andl(ipe(y, z), ipre(u, v), h2)),
        IPRE_TR(t, u, v, F1.andr(ipe(x, y), ipre(t, u), h1), F1.andr(ipe(y, z), ipre(u, v), h2)))

def ILP.c(c: Bool, +t: Nat, +r: List<&2, F13.Ip>, +r2: List<&2, F13.Ip>, +i: Nat, +j: Nat,
    +h: {Bool.pick(Maybe<&2, Nat>, c, Some{t}, ilook(r, i)) == Some{j} : Maybe<&2, Nat>},
    ih: @+hr: {ilook(r, i) == Some{j} : Maybe<&2, Nat>} -> {ilook(r2, i) == Some{j} : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{t}, ilook(r2, i)) == Some{j} : Maybe<&2, Nat>}:
  match c:
    case True{}:
      h
    case False{}:
      ih(h)

# ILOOK_PRE: a lookup in a prefix is the lookup in the whole
def ILOOK_PRE(a: List<&2, F13.Ip>, b: List<&2, F13.Ip>, +i: Nat, +j: Nat, +hp: {ipre(a, b) == True{} : Bool}, +h: {ilook(a, i) == Some{j} : Maybe<&2, Nat>}) -> {ilook(b, i) == Some{j} : Maybe<&2, Nat>}:
  match a, b:
    case Nil{}, b:
      F11.MCL({ilook(b, i) == Some{j} : Maybe<&2, Nat>}, j, h)
    case Con{x, t}, Nil{}:
      Arr.C1.Bool.clash.ft({ilook(Nil{}, i) == Some{j} : Maybe<&2, Nat>}, hp)
    case Con{F13.Ip{+s, +t}, +r}, Con{F13.Ip{+s2, +t2}, +r2}:
      +he = F1.andl(ipe(F13.Ip{s, t}, F13.Ip{s2, t2}), ipre(r, r2), hp)
      +es = F11.NEQ_S(s, s2, F1.andl(Nat.is_eq(s, s2), Nat.is_eq(t, t2), he))
      +et = F11.NEQ_S(t, t2, F1.andr(Nat.is_eq(s, s2), Nat.is_eq(t, t2), he))
      +hr = F1.andr(ipe(F13.Ip{s, t}, F13.Ip{s2, t2}), ipre(r, r2), hp)
      +g = ILP.c(Nat.is_eq(s, i), t, r, r2, i, j, h, +e => ILOOK_PRE(r, r2, i, j, hr, e))
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s2, i), Some{t2}, ilook(r2, i)), Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s, i), Some{t}, ilook(r2, i)), Some{j},
        Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s2, i), Some{t2}, ilook(r2, i)), Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s, i), Some{t2}, ilook(r2, i)), Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s, i), Some{t}, ilook(r2, i)),
          Equal.cong(Nat, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Nat.is_eq(z, i), Some{t2}, ilook(r2, i)), s2, s, Equal.sym(Nat, s, s2, es)),
          Equal.cong(Nat, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, Nat.is_eq(s, i), Some{z}, ilook(r2, i)), t2, t, Equal.sym(Nat, t, t2, et))), g)

def ILN.c(c: Bool, +t: Nat, +r: List<&2, F13.Ip>, +i: Nat, +L: Nat,
    +h: {Bool.pick(Maybe<&2, Nat>, c, Some{t}, ilook(r, i)) == None{} : Maybe<&2, Nat>},
    ih: @+hr: {ilook(r, i) == None{} : Maybe<&2, Nat>} -> {ilook(iapp(r, F13.Ip{i, L}), i) == Some{L} : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{t}, ilook(iapp(r, F13.Ip{i, L}), i)) == Some{L} : Maybe<&2, Nat>}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({Some{t} == Some{L} : Maybe<&2, Nat>}, Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), Some{t}, None{}, h))
    case False{}:
      ih(h)

# ILOOK_NEW: a key not there, appended, is found
def ILOOK_NEW(a: List<&2, F13.Ip>, +i: Nat, +L: Nat, +h: {ilook(a, i) == None{} : Maybe<&2, Nat>}) -> {ilook(iapp(a, F13.Ip{i, L}), i) == Some{L} : Maybe<&2, Nat>}:
  match a:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{L}, None{}), Nat.is_eq(i, i), True{}, F11.NEQ_R(i))
    case Con{F13.Ip{+s, +t}, +r}:
      ILN.c(Nat.is_eq(s, i), t, r, i, L, h, +e => ILOOK_NEW(r, i, L, e))

# Non-directories never change
# ----------------------------

def nd(n: Fs.Node) -> Fs.Node:
  match n:
    case Fs.NDir{m, ks}:
      Fs.NFree{}
    case o:
      o

def ndl(xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      nd(h) <> ndl(t)

def NDG(xs: List<&2, Fs.Node>, j: Nat) -> {M.nget(ndl(xs), j) == nd(M.nget(xs, j)) : Fs.Node}:
  match xs, j:
    case Nil{}, j:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+q:
      NDG(t, q)

def NDL_LEN(xs: List<&2, Fs.Node>) -> {M.nlen(ndl(xs)) == M.nlen(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(ndl(t)), M.nlen(t), NDL_LEN(t))

def NDX(x: Fs.Node, +hx: {M.is_dir(x) == True{} : Bool}) -> {nd(x) == Fs.NFree{} : Fs.Node}:
  match x:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({nd(Fs.NReg{m, d}) == Fs.NFree{} : Fs.Node}, hx)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({nd(Fs.NSym{m, t}) == Fs.NFree{} : Fs.Node}, hx)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({nd(Fs.NFifo{m}) == Fs.NFree{} : Fs.Node}, hx)
    case Fs.NDev{m, b, y, z}:
      Arr.C1.Bool.clash.ft({nd(Fs.NDev{m, b, y, z}) == Fs.NFree{} : Fs.Node}, hx)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({nd(Fs.NFree{}) == Fs.NFree{} : Fs.Node}, hx)

def ND_DIR(n: Fs.Node, +x: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}, +hx: {M.is_dir(x) == True{} : Bool}) -> {nd(x) == nd(n) : Fs.Node}:
  match n:
    case Fs.NDir{m, ks}:
      NDX(x, hx)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({nd(x) == nd(Fs.NReg{m, d}) : Fs.Node}, h)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({nd(x) == nd(Fs.NSym{m, t}) : Fs.Node}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({nd(x) == nd(Fs.NFifo{m}) : Fs.Node}, h)
    case Fs.NDev{m, b, y, z}:
      Arr.C1.Bool.clash.ft({nd(x) == nd(Fs.NDev{m, b, y, z}) : Fs.Node}, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({nd(x) == nd(Fs.NFree{}) : Fs.Node}, h)

# a directory replaced by a directory: ndl unchanged
def ND_SET(xs: List<&2, Fs.Node>, d: Nat, +x: Fs.Node, +h: {M.is_dir(M.nget(xs, d)) == True{} : Bool}, +hx: {M.is_dir(x) == True{} : Bool}) -> {ndl(M.nset(xs, d, x)) == ndl(xs) : List<&2, Fs.Node>}:
  match xs, d:
    case Nil{}, d:
      {==}
    case Con{+y, +t}, 0n:
      Equal.cong(Fs.Node, List<&2, Fs.Node>, z => z <> ndl(t), nd(x), nd(y), ND_DIR(y, x, h, hx))
    case Con{+y, +t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => nd(y) <> z, ndl(M.nset(t, q, x)), ndl(t), ND_SET(t, q, x, h, hx))

def ND_APP(xs: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>) -> {ndl(M.napp(xs, ys)) == M.napp(ndl(xs), ndl(ys)) : List<&2, Fs.Node>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => nd(y) <> z, ndl(M.napp(t, ys)), M.napp(ndl(t), ndl(ys)), ND_APP(t, ys))

def NT_ALL(xs: List<&2, Fs.Node>) -> {F14.ntake(M.nlen(xs), xs) == xs : List<&2, Fs.Node>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => y <> z, F14.ntake(M.nlen(t), t), t, NT_ALL(t))

# m <= n: the first m of the first n are the first m
def NT_TT(m: Nat, n: Nat, xs: List<&2, Fs.Node>, +h: {Nat.is_lt(n, m) == False{} : Bool}) -> {F14.ntake(m, F14.ntake(n, xs)) == F14.ntake(m, xs) : List<&2, Fs.Node>}:
  match m, n, xs:
    case 0n, n, xs:
      {==}
    case 1n+a, 0n, xs:
      Arr.C1.Bool.clash.tf({F14.ntake(1n+a, F14.ntake(0n, xs)) == F14.ntake(1n+a, xs) : List<&2, Fs.Node>}, h)
    case 1n+a, 1n+b, Nil{}:
      {==}
    case 1n+a, 1n+b, Con{+y, t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => y <> z, F14.ntake(a, F14.ntake(b, t)), F14.ntake(a, t), NT_TT(a, b, t, h))

# NDF(a, b): b keeps a's non-directories
def NDF(+a: List<&2, Fs.Node>, +b: List<&2, Fs.Node>) -> Type:
  {F14.ntake(M.nlen(a), ndl(b)) == ndl(a) : List<&2, Fs.Node>}

def NDF_REFL(+a: List<&2, Fs.Node>) -> NDF(a, a):
  Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(a), ndl(a)), F14.ntake(M.nlen(ndl(a)), ndl(a)), ndl(a),
    Equal.cong(Nat, List<&2, Fs.Node>, z => F14.ntake(z, ndl(a)), M.nlen(a), M.nlen(ndl(a)), Equal.sym(Nat, M.nlen(ndl(a)), M.nlen(a), NDL_LEN(a))), NT_ALL(ndl(a)))

def NDF_TR(+a: List<&2, Fs.Node>, +b: List<&2, Fs.Node>, +c: List<&2, Fs.Node>, +hl: {Nat.is_lt(M.nlen(b), M.nlen(a)) == False{} : Bool},
    +h1: {F14.ntake(M.nlen(a), ndl(b)) == ndl(a) : List<&2, Fs.Node>}, +h2: {F14.ntake(M.nlen(b), ndl(c)) == ndl(b) : List<&2, Fs.Node>})
    -> {F14.ntake(M.nlen(a), ndl(c)) == ndl(a) : List<&2, Fs.Node>}:
  Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(a), ndl(c)), F14.ntake(M.nlen(a), F14.ntake(M.nlen(b), ndl(c))), ndl(a),
    Equal.sym(List<&2, Fs.Node>, F14.ntake(M.nlen(a), F14.ntake(M.nlen(b), ndl(c))), F14.ntake(M.nlen(a), ndl(c)), NT_TT(M.nlen(a), M.nlen(b), ndl(c), hl)),
    Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(a), F14.ntake(M.nlen(b), ndl(c))), F14.ntake(M.nlen(a), ndl(b)), ndl(a),
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => F14.ntake(M.nlen(a), z), F14.ntake(M.nlen(b), ndl(c)), ndl(b), h2), h1))

# NDF_GET: below a's length, b's node blanked is a's
def NDF_GET(+a: List<&2, Fs.Node>, +b: List<&2, Fs.Node>, +j: Nat, +h: {F14.ntake(M.nlen(a), ndl(b)) == ndl(a) : List<&2, Fs.Node>}, +hj: {Nat.is_lt(j, M.nlen(a)) == True{} : Bool})
    -> {nd(M.nget(b, j)) == nd(M.nget(a, j)) : Fs.Node}:
  Equal.trans(Fs.Node, nd(M.nget(b, j)), M.nget(ndl(b), j), nd(M.nget(a, j)), Equal.sym(Fs.Node, M.nget(ndl(b), j), nd(M.nget(b, j)), NDG(b, j)),
    Equal.trans(Fs.Node, M.nget(ndl(b), j), M.nget(F14.ntake(M.nlen(a), ndl(b)), j), nd(M.nget(a, j)), Equal.sym(Fs.Node, M.nget(F14.ntake(M.nlen(a), ndl(b)), j), M.nget(ndl(b), j), F14.NTK(M.nlen(a), ndl(b), j, hj)),
      Equal.trans(Fs.Node, M.nget(F14.ntake(M.nlen(a), ndl(b)), j), M.nget(ndl(a), j), nd(M.nget(a, j)), Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, j), F14.ntake(M.nlen(a), ndl(b)), ndl(a), h), NDG(a, j))))

# Slices
# ------

def ndrop(A: Nat, xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match A, xs:
    case 0n, xs:
      xs
    case 1n+a, Nil{}:
      []
    case 1n+a, Con{h, t}:
      ndrop(a, t)

def sl(+A: Nat, +B: Nat, xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  ndrop(A, F14.ntake(B, xs))

# a change below A
def SL_LO(A: Nat, B: Nat, xs: List<&2, Fs.Node>, d: Nat, +x: Fs.Node, +h: {Nat.is_lt(d, A) == True{} : Bool}) -> {ndrop(A, F14.ntake(B, M.nset(xs, d, x))) == ndrop(A, F14.ntake(B, xs)) : List<&2, Fs.Node>}:
  match A, B, xs, d:
    case 0n, B, xs, d:
      Nt.clash.lt0({ndrop(0n, F14.ntake(B, M.nset(xs, d, x))) == ndrop(0n, F14.ntake(B, xs)) : List<&2, Fs.Node>}, d, h)
    case 1n+a, 0n, xs, d:
      {==}
    case 1n+a, 1n+b, Nil{}, d:
      {==}
    case 1n+a, 1n+b, Con{y, t}, 0n:
      {==}
    case 1n+a, 1n+b, Con{y, t}, 1n+q:
      SL_LO(a, b, t, q, x, h)

def SL_HI(+A: Nat, +B: Nat, +xs: List<&2, Fs.Node>, +d: Nat, +x: Fs.Node, +h: {Nat.is_lt(d, B) == False{} : Bool}) -> {sl(A, B, M.nset(xs, d, x)) == sl(A, B, xs) : List<&2, Fs.Node>}:
  Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => ndrop(A, z), F14.ntake(B, M.nset(xs, d, x)), F14.ntake(B, xs), F14.NT_SET(B, xs, d, x, h))

def SL_APP(+A: Nat, +B: Nat, +xs: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>, +h: {Nat.is_lt(M.nlen(xs), B) == False{} : Bool}) -> {sl(A, B, M.napp(xs, ys)) == sl(A, B, xs) : List<&2, Fs.Node>}:
  Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => ndrop(A, z), F14.ntake(B, M.napp(xs, ys)), F14.ntake(B, xs), F14.NT_APP(B, xs, ys, h))

# an empty slice has nothing in [A, B)
def SL_NIL(A: Nat, B: Nat, xs: List<&2, Fs.Node>, j: Nat, +h: {ndrop(A, F14.ntake(B, xs)) == [] : List<&2, Fs.Node>}, +ha: {Nat.is_lt(j, A) == False{} : Bool}, +hb: {Nat.is_lt(j, B) == True{} : Bool})
    -> {M.nget(xs, j) == Fs.NFree{} : Fs.Node}:
  match A, B, xs, j:
    case A, B, Nil{}, j:
      {==}
    case A, 0n, Con{y, t}, j:
      Nt.clash.lt0({M.nget(Con{y, t}, j) == Fs.NFree{} : Fs.Node}, j, hb)
    case 0n, 1n+b, Con{y, t}, j:
      Arr.C1.Bool.clash.ft({M.nget(Con{y, t}, j) == Fs.NFree{} : Fs.Node}, Equal.cong(List<&2, Fs.Node>, Bool, z => List.is_empty(&2, Fs.Node, z), y <> F14.ntake(b, t), [], h))
    case 1n+a, 1n+b, Con{y, t}, 0n:
      Arr.C1.Bool.clash.tf({M.nget(Con{y, t}, 0n) == Fs.NFree{} : Fs.Node}, ha)
    case 1n+a, 1n+b, Con{y, t}, 1n+q:
      SL_NIL(a, b, t, q, h, ha, hb)

def SLN0(A: Nat, B: Nat) -> {ndrop(A, F14.ntake(B, Nil{})) == [] : List<&2, Fs.Node>}:
  match A, B:
    case 0n, 0n:
      {==}
    case 0n, 1n+b:
      {==}
    case 1n+a, 0n:
      {==}
    case 1n+a, 1n+b:
      {==}

# SL_GET: equal slices, the same node in [A, B)
def SL_GET(A: Nat, B: Nat, xs: List<&2, Fs.Node>, ys: List<&2, Fs.Node>, j: Nat, +h: {ndrop(A, F14.ntake(B, xs)) == ndrop(A, F14.ntake(B, ys)) : List<&2, Fs.Node>},
    +ha: {Nat.is_lt(j, A) == False{} : Bool}, +hb: {Nat.is_lt(j, B) == True{} : Bool}) -> {M.nget(xs, j) == M.nget(ys, j) : Fs.Node}:
  match A, B, xs, ys, j:
    case +A, +B, Nil{}, +ys, +j:
      +e = Equal.trans(List<&2, Fs.Node>, ndrop(A, F14.ntake(B, ys)), ndrop(A, F14.ntake(B, Nil{})), [], Equal.sym(List<&2, Fs.Node>, ndrop(A, F14.ntake(B, Nil{})), ndrop(A, F14.ntake(B, ys)), h), SLN0(A, B))
      Equal.sym(Fs.Node, M.nget(ys, j), Fs.NFree{}, SL_NIL(A, B, ys, j, e, ha, hb))
    case +A, +B, Con{+x, +t}, Nil{}, +j:
      SL_NIL(A, B, Con{x, t}, j, Equal.trans(List<&2, Fs.Node>, ndrop(A, F14.ntake(B, Con{x, t})), ndrop(A, F14.ntake(B, Nil{})), [], h, SLN0(A, B)), ha, hb)
    case 0n, B, Con{+x, +t}, Con{+y, +u}, j:
      F14.NTG(Con{x, t}, Con{y, u}, j, B, h, hb)
    case 1n+a, 0n, Con{x, t}, Con{y, u}, j:
      Nt.clash.lt0({M.nget(Con{x, t}, j) == M.nget(Con{y, u}, j) : Fs.Node}, j, hb)
    case 1n+a, 1n+b, Con{x, t}, Con{y, u}, 0n:
      Arr.C1.Bool.clash.tf({M.nget(Con{x, t}, 0n) == M.nget(Con{y, u}, 0n) : Fs.Node}, ha)
    case 1n+a, 1n+b, Con{x, t}, Con{y, u}, 1n+q:
      SL_GET(a, b, t, u, q, h, ha, hb)
