# Byte order on names is total (SLE_TOT); ksort's result is sorted
# (SORTED_KSORT) and a sorted list is its own ksort (KSORT_ID): a
# directory whose names were added in sorted order is walked in that
# order.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

def U32_EQ_NLT(+x: U32, +y: U32, +h1: {U32.is_lt(x, y) == False{} : Bool}, +h2: {U32.is_lt(y, x) == False{} : Bool}) -> {x == y : U32}:
  Nt.uinj(x, y, Nt.antisym(U32.to_nat(x), U32.to_nat(y), Nt.u.nlt(x, y, h1), Nt.u.nlt(y, x, h2)))

def UEQ_RW(+x: U32, +y: U32, +e: {x == y : U32}) -> {U32.is_eq(x, y) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, y), U32.is_eq(x, x), True{}, Equal.cong(U32, Bool, z => U32.is_eq(x, z), y, x, Equal.sym(U32, x, y, e)), Nt.ueqr(x))

def AND_TT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

def F4AND(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.or(False{}, Bool.and(a, b)) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

def SLE_T2(c: Bool, +x: U32, +y: U32, +t1: String, +t2: String, +hc: {U32.is_lt(y, x) == c : Bool},
    +hl: {U32.is_lt(x, y) == False{} : Bool}, +hr: {Bool.and(U32.is_eq(x, y), M.sle(t1, t2)) == False{} : Bool},
    ih: @+e: {M.sle(t1, t2) == False{} : Bool} -> {M.sle(t2, t1) == True{} : Bool})
    -> {Bool.or(c, Bool.and(U32.is_eq(y, x), M.sle(t2, t1))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +e = U32_EQ_NLT(x, y, hl, hc)
      +exy = UEQ_RW(x, y, e)
      +eyx = UEQ_RW(y, x, Equal.sym(U32, x, y, e))
      +hs = Equal.trans(Bool, M.sle(t1, t2), Bool.and(True{}, M.sle(t1, t2)), False{}, {==},
        Equal.trans(Bool, Bool.and(True{}, M.sle(t1, t2)), Bool.and(U32.is_eq(x, y), M.sle(t1, t2)), False{},
          Equal.cong(Bool, Bool, b => Bool.and(b, M.sle(t1, t2)), True{}, U32.is_eq(x, y), Equal.sym(Bool, U32.is_eq(x, y), True{}, exy)), hr))
      F4AND(U32.is_eq(y, x), M.sle(t2, t1), eyx, ih(hs))


# SLE_TOT: names not in order are in the other order
def SLE_TOT(a: String, b: String, +h: {M.sle(a, b) == False{} : Bool}) -> {M.sle(b, a) == True{} : Bool}:
  match a, b:
    case SNil{}, y:
      Arr.C1.Bool.clash.tf({M.sle(y, SNil{}) == True{} : Bool}, h)
    case SCon{c, t}, SNil{}:
      {==}
    case SCon{Chr{+x}, +t1}, SCon{Chr{+y}, +t2}:
      +hl = Nt.ORL(U32.is_lt(x, y), Bool.and(U32.is_eq(x, y), M.sle(t1, t2)), h)
      +hr = Nt.ORR(U32.is_lt(x, y), Bool.and(U32.is_eq(x, y), M.sle(t1, t2)), h)
      SLE_T2(U32.is_lt(y, x), x, y, t1, t2, {==}, hl, hr, +e => SLE_TOT(t1, t2, e))

# Sorted name lists
# -----------------

# h <> t in order
def ks_hd(t: List<&2, Fs.Kid>, +h: Fs.Kid) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{+a, r}:
      Bool.and(M.sle(M.kname(h), M.kname(a)), ks_hd(r, a))

def ksorted(xs: List<&2, Fs.Kid>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      ks_hd(t, h)

def KS_TL(+k: Fs.Kid, t: List<&2, Fs.Kid>, +h: {ks_hd(t, k) == True{} : Bool}) -> {ksorted(t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      F1.andr(M.sle(M.kname(k), M.kname(a)), ks_hd(r, a), h)

def KINS_HD(+k: Fs.Kid, t: List<&2, Fs.Kid>, +h: {ks_hd(t, k) == True{} : Bool}) -> {M.kins(k, t) == k <> t : List<&2, Fs.Kid>}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      Equal.cong(Bool, List<&2, Fs.Kid>, b => Bool.pick(List<&2, Fs.Kid>, b, k <> (a <> r), a <> M.kins(k, r)), M.sle(M.kname(k), M.kname(a)), True{}, F1.andl(M.sle(M.kname(k), M.kname(a)), ks_hd(r, a), h))

# KSORT_ID: a sorted list is its own ksort
def KSORT_ID(xs: List<&2, Fs.Kid>, +h: {ksorted(xs) == True{} : Bool}) -> {M.ksort(xs) == xs : List<&2, Fs.Kid>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      Equal.trans(List<&2, Fs.Kid>, M.kins(k, M.ksort(t)), M.kins(k, t), k <> t,
        Equal.cong(List<&2, Fs.Kid>, List<&2, Fs.Kid>, z => M.kins(k, z), M.ksort(t), t, KSORT_ID(t, KS_TL(k, t, h))),
        KINS_HD(k, t, h))

def KG.c(c: Bool, +x: Fs.Kid, +k: Fs.Kid, +a: Fs.Kid, +r: List<&2, Fs.Kid>, +hc: {M.sle(M.kname(k), M.kname(a)) == c : Bool},
    +hx: {ks_hd(a <> r, x) == True{} : Bool}, +hxk: {M.sle(M.kname(x), M.kname(k)) == True{} : Bool},
    ih: @+h1: {ks_hd(r, a) == True{} : Bool} -> @+h2: {M.sle(M.kname(a), M.kname(k)) == True{} : Bool} -> {ks_hd(M.kins(k, r), a) == True{} : Bool})
    -> {ks_hd(Bool.pick(List<&2, Fs.Kid>, c, k <> (a <> r), a <> M.kins(k, r)), x) == True{} : Bool}:
  match c:
    case True{}:
      +har = F1.andr(M.sle(M.kname(x), M.kname(a)), ks_hd(r, a), hx)
      AND_TT(M.sle(M.kname(x), M.kname(k)), Bool.and(M.sle(M.kname(k), M.kname(a)), ks_hd(r, a)), hxk, AND_TT(M.sle(M.kname(k), M.kname(a)), ks_hd(r, a), hc, har))
    case False{}:
      +hxa = F1.andl(M.sle(M.kname(x), M.kname(a)), ks_hd(r, a), hx)
      +har = F1.andr(M.sle(M.kname(x), M.kname(a)), ks_hd(r, a), hx)
      AND_TT(M.sle(M.kname(x), M.kname(a)), ks_hd(M.kins(k, r), a), hxa, ih(har, SLE_TOT(M.kname(k), M.kname(a), hc)))

# an element at most k stays first when k is inserted
def KG(xs: List<&2, Fs.Kid>, +x: Fs.Kid, +k: Fs.Kid, +hx: {ks_hd(xs, x) == True{} : Bool}, +hxk: {M.sle(M.kname(x), M.kname(k)) == True{} : Bool}) -> {ks_hd(M.kins(k, xs), x) == True{} : Bool}:
  match xs:
    case Nil{}:
      AND_TT(M.sle(M.kname(x), M.kname(k)), True{}, hxk, {==})
    case Con{+a, +r}:
      KG.c(M.sle(M.kname(k), M.kname(a)), x, k, a, r, {==}, hx, hxk, +h1 => +h2 => KG(r, a, k, h1, h2))

def SK.c(c: Bool, +k: Fs.Kid, +a: Fs.Kid, +r: List<&2, Fs.Kid>, +hc: {M.sle(M.kname(k), M.kname(a)) == c : Bool}, +h: {ks_hd(r, a) == True{} : Bool})
    -> {ksorted(Bool.pick(List<&2, Fs.Kid>, c, k <> (a <> r), a <> M.kins(k, r))) == True{} : Bool}:
  match c:
    case True{}:
      AND_TT(M.sle(M.kname(k), M.kname(a)), ks_hd(r, a), hc, h)
    case False{}:
      KG(r, a, k, h, SLE_TOT(M.kname(k), M.kname(a), hc))

def SORTED_KINS(+k: Fs.Kid, xs: List<&2, Fs.Kid>, +h: {ksorted(xs) == True{} : Bool}) -> {ksorted(M.kins(k, xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      SK.c(M.sle(M.kname(k), M.kname(a)), k, a, r, {==}, h)

# SORTED_KSORT: ksort sorts
def SORTED_KSORT(xs: List<&2, Fs.Kid>) -> {ksorted(M.ksort(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      SORTED_KINS(h, M.ksort(t), SORTED_KSORT(t))
