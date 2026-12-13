# Create scan, SORT_EQ: the names tar c pushes for a directory (core's
# Hs.sort of readdir's names: a merge sort of fuel 40) are the model's walk
# order (fsm's ksort: an insertion sort by M.sle), for a directory of at
# most 2^40 names (small.bend's kb_node).
# Route: both results are sorted (srt, by M.sle) and hold each name as
# often as the input (cnt); a sorted list is fixed by its counts (UNIQ,
# M.sle is a total order: SLE_REFL, SLE_TR, SLE_ANTI, fsm9's SLE_TOT).
# Hs.slt is the strict order of M.sle (SLT_SLE). merge keeps counts
# (CNT_MERGE) and sortedness (MERGE_SRT, given its flag compares the heads);
# pairs too (PAIRS_*), and halves the runs (PB), so 40 passes leave one run
# of at most 2^40 (MS_*).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../hdr.bend as Hs
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm18.bend as F18
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Order facts on names
# --------------------

def ULT_IRR(+x: U32) -> {U32.is_lt(x, x) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, x), Nat.is_lt(U32.to_nat(x), U32.to_nat(x)), False{}, Arr.AR.u32.lt(x, x), Nt.le.nlt(U32.to_nat(x), U32.to_nat(x), Nt.le.refl(U32.to_nat(x))))

def ULT_ASYM(+x: U32, +y: U32, +h: {U32.is_lt(x, y) == True{} : Bool}) -> {U32.is_lt(y, x) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(y, x), Nat.is_lt(U32.to_nat(y), U32.to_nat(x)), False{}, Arr.AR.u32.lt(y, x), Nt.le.nlt(U32.to_nat(x), U32.to_nat(y), Nt.lt.succ(U32.to_nat(x), U32.to_nat(y), Nt.u.lt(x, y, h))))

def UEQ_SYM.c(c: Bool, +x: U32, +y: U32, +e: {U32.is_eq(y, x) == c : Bool}, +h: {U32.is_eq(x, y) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +eq = Nt.ueq(y, x, e)
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(x, y), False{}, Equal.sym(Bool, U32.is_eq(x, y), True{}, F9.UEQ_RW(x, y, Equal.sym(U32, y, x, eq))), h))

def UEQ_SYM(+x: U32, +y: U32, +h: {U32.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(y, x) == False{} : Bool}:
  UEQ_SYM.c(U32.is_eq(y, x), x, y, {==}, h)

def SLE_REFL(a: String) -> {M.sle(a, a) == True{} : Bool}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      F18.ORT2(U32.is_lt(x, x), Bool.and(U32.is_eq(x, x), M.sle(t, t)), F11.ANDT(U32.is_eq(x, x), M.sle(t, t), Nt.ueqr(x), SLE_REFL(t)))

# (fsm34's SLE_TR, copied: fsm34 is a heavy import)
def SLE_C(c1: Bool, c2: Bool, +x: U32, +y: U32, +z: U32, +t1: String, +t2: String, +t3: String,
    +hc1: {U32.is_lt(x, y) == c1 : Bool}, +hc2: {U32.is_lt(y, z) == c2 : Bool},
    +h1: {Bool.or(c1, Bool.and(U32.is_eq(x, y), M.sle(t1, t2))) == True{} : Bool},
    +h2: {Bool.or(c2, Bool.and(U32.is_eq(y, z), M.sle(t2, t3))) == True{} : Bool},
    ih: @+e1: {M.sle(t1, t2) == True{} : Bool} -> @+e2: {M.sle(t2, t3) == True{} : Bool} -> {M.sle(t1, t3) == True{} : Bool})
    -> {Bool.or(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3))) == True{} : Bool}:
  match c1, c2:
    case True{}, True{}:
      +X = U32.to_nat(x)
      +Y = U32.to_nat(y)
      +Z = U32.to_nat(z)
      +lxz = Equal.trans(Bool, U32.is_lt(x, z), Nat.is_lt(X, Z), True{}, Arr.AR.u32.lt(x, z), Nt.lelt(X, Y, Z, Nt.lt.le1(X, Y, Nt.u.lt(x, y, hc1)), Nt.u.lt(y, z, hc2)))
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), lxz)
    case True{}, False{}:
      +ez = Nt.ueq(y, z, F1.andl(U32.is_eq(y, z), M.sle(t2, t3), h2))
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), Equal.trans(Bool, U32.is_lt(x, z), U32.is_lt(x, y), True{}, Equal.cong(U32, Bool, v => U32.is_lt(x, v), z, y, Equal.sym(U32, y, z, ez)), hc1))
    case False{}, True{}:
      +ex = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), Equal.trans(Bool, U32.is_lt(x, z), U32.is_lt(y, z), True{}, Equal.cong(U32, Bool, v => U32.is_lt(v, z), x, y, ex), hc2))
    case False{}, False{}:
      +ex = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      +ez = Nt.ueq(y, z, F1.andl(U32.is_eq(y, z), M.sle(t2, t3), h2))
      +exz = Equal.trans(U32, x, y, z, ex, ez)
      F18.ORT2(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), F11.ANDT(U32.is_eq(x, z), M.sle(t1, t3),
        Equal.trans(Bool, U32.is_eq(x, z), U32.is_eq(z, z), True{}, Equal.cong(U32, Bool, v => U32.is_eq(v, z), x, z, exz), Nt.ueqr(z)),
        ih(F1.andr(U32.is_eq(x, y), M.sle(t1, t2), h1), F1.andr(U32.is_eq(y, z), M.sle(t2, t3), h2))))

def SLE_TR(a: String, b: String, c: String, +h1: {M.sle(a, b) == True{} : Bool}, +h2: {M.sle(b, c) == True{} : Bool}) -> {M.sle(a, c) == True{} : Bool}:
  match a, b, c:
    case SNil{}, b, c:
      {==}
    case SCon{h, t}, SNil{}, c:
      Arr.C1.Bool.clash.ft({M.sle(SCon{h, t}, c) == True{} : Bool}, h1)
    case SCon{h, t}, SCon{k, t2}, SNil{}:
      Arr.C1.Bool.clash.ft({M.sle(SCon{h, t}, SNil{}) == True{} : Bool}, h2)
    case SCon{Chr{+x}, +t1}, SCon{Chr{+y}, +t2}, SCon{Chr{+z}, +t3}:
      SLE_C(U32.is_lt(x, y), U32.is_lt(y, z), x, y, z, t1, t2, t3, {==}, {==}, h1, h2, +e1 => +e2 => SLE_TR(t1, t2, t3, e1, e2))

def SA.c(c1: Bool, c2: Bool, +x: U32, +y: U32, +t1: String, +t2: String,
    +hc1: {U32.is_lt(x, y) == c1 : Bool}, +hc2: {U32.is_lt(y, x) == c2 : Bool},
    +h1: {Bool.or(c1, Bool.and(U32.is_eq(x, y), M.sle(t1, t2))) == True{} : Bool},
    +h2: {Bool.or(c2, Bool.and(U32.is_eq(y, x), M.sle(t2, t1))) == True{} : Bool},
    ih: @+e1: {M.sle(t1, t2) == True{} : Bool} -> @+e2: {M.sle(t2, t1) == True{} : Bool} -> {t1 == t2 : String})
    -> {SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}:
  match c1, c2:
    case True{}, True{}:
      Arr.C1.Bool.clash.tf({SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, Equal.trans(Bool, True{}, U32.is_lt(y, x), False{}, Equal.sym(Bool, U32.is_lt(y, x), True{}, hc2), ULT_ASYM(x, y, hc1)))
    case True{}, False{}:
      +eyx = Nt.ueq(y, x, F1.andl(U32.is_eq(y, x), M.sle(t2, t1), h2))
      +lxx = Equal.trans(Bool, U32.is_lt(x, x), U32.is_lt(x, y), True{}, Equal.cong(U32, Bool, v => U32.is_lt(x, v), x, y, Equal.sym(U32, y, x, eyx)), hc1)
      Arr.C1.Bool.clash.tf({SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, Equal.trans(Bool, True{}, U32.is_lt(x, x), False{}, Equal.sym(Bool, U32.is_lt(x, x), True{}, lxx), ULT_IRR(x)))
    case False{}, True{}:
      +exy = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      +lyy = Equal.trans(Bool, U32.is_lt(y, y), U32.is_lt(y, x), True{}, Equal.cong(U32, Bool, v => U32.is_lt(y, v), y, x, Equal.sym(U32, x, y, exy)), hc2)
      Arr.C1.Bool.clash.tf({SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, Equal.trans(Bool, True{}, U32.is_lt(y, y), False{}, Equal.sym(Bool, U32.is_lt(y, y), True{}, lyy), ULT_IRR(y)))
    case False{}, False{}:
      +exy = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      +et = ih(F1.andr(U32.is_eq(x, y), M.sle(t1, t2), h1), F1.andr(U32.is_eq(y, x), M.sle(t2, t1), h2))
      %exy : {SCon{Chr{x}, t1} == SCon{Chr{_}, t2} : String}
      %et : {SCon{Chr{x}, t1} == SCon{Chr{x}, _} : String}
      {==}

# names in order both ways are the same name
def SLE_ANTI(a: String, b: String, +h1: {M.sle(a, b) == True{} : Bool}, +h2: {M.sle(b, a) == True{} : Bool}) -> {a == b : String}:
  match a, b:
    case SNil{}, SNil{}:
      {==}
    case SNil{}, SCon{Chr{+k}, +t}:
      Arr.C1.Bool.clash.ft({SNil{} == SCon{Chr{k}, t} : String}, h2)
    case SCon{Chr{+k}, +t}, SNil{}:
      Arr.C1.Bool.clash.ft({SCon{Chr{k}, t} == SNil{} : String}, h1)
    case SCon{Chr{+x}, +t1}, SCon{Chr{+y}, +t2}:
      SA.c(U32.is_lt(x, y), U32.is_lt(y, x), x, y, t1, t2, {==}, {==}, h1, h2, +e1 => +e2 => SLE_ANTI(t1, t2, e1, e2))

def SLT.ne(d: Bool, c: Bool, +x: U32, +y: U32, +hd: {U32.is_lt(y, x) == d : Bool}, +hc: {U32.is_lt(x, y) == c : Bool}, +he: {U32.is_eq(x, y) == False{} : Bool})
    -> {c == Bool.not(d) : Bool}:
  match d, c:
    case True{}, True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(y, x), False{}, Equal.sym(Bool, U32.is_lt(y, x), True{}, hd), ULT_ASYM(x, y, hc)))
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      +e = F9.U32_EQ_NLT(x, y, hc, hd)
      Arr.C1.Bool.clash.tf({False{} == True{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(x, y), False{}, Equal.sym(Bool, U32.is_eq(x, y), True{}, F9.UEQ_RW(x, y, e)), he))

def SLT.d(d: Bool, +x: U32, +y: U32, +he: {U32.is_eq(x, y) == False{} : Bool}, +hd: {U32.is_lt(y, x) == d : Bool})
    -> {U32.is_lt(x, y) == Bool.not(Bool.or(d, False{})) : Bool}:
  match d:
    case True{}:
      SLT.ne(True{}, U32.is_lt(x, y), x, y, hd, {==}, he)
    case False{}:
      SLT.ne(False{}, U32.is_lt(x, y), x, y, hd, {==}, he)

# core's strict order on names is M.sle's

def SLT.c(c: Bool, +x: U32, +y: U32, +s: String, +t: String, +hc: {U32.is_eq(x, y) == c : Bool},
    ih: {Hs.slt(s, t) == Bool.not(M.sle(t, s)) : Bool})
    -> {Hs.slt_go(SCon{Chr{x}, s}, SCon{Chr{y}, t}, c) == Bool.not(Bool.or(U32.is_lt(y, x), Bool.and(U32.is_eq(y, x), M.sle(t, s)))) : Bool}:
  match c:
    case True{}:
      +exy = Nt.ueq(x, y, hc)
      %Equal.sym(U32, x, y, exy) : {Hs.slt(s, t) == Bool.not(Bool.or(U32.is_lt(y, _), Bool.and(U32.is_eq(y, _), M.sle(t, s)))) : Bool}
      %Equal.sym(Bool, U32.is_lt(y, y), False{}, ULT_IRR(y)) : {Hs.slt(s, t) == Bool.not(Bool.or(_, Bool.and(U32.is_eq(y, y), M.sle(t, s)))) : Bool}
      %Equal.sym(Bool, U32.is_eq(y, y), True{}, Nt.ueqr(y)) : {Hs.slt(s, t) == Bool.not(Bool.or(False{}, Bool.and(_, M.sle(t, s)))) : Bool}
      ih
    case False{}:
      %Equal.sym(Bool, U32.is_eq(y, x), False{}, UEQ_SYM(x, y, hc)) : {U32.is_lt(x, y) == Bool.not(Bool.or(U32.is_lt(y, x), Bool.and(_, M.sle(t, s)))) : Bool}
      SLT.d(U32.is_lt(y, x), x, y, hc, {==})

def SLT_SLE(a: String, b: String) -> {Hs.slt(a, b) == Bool.not(M.sle(b, a)) : Bool}:
  match a, b:
    case SNil{}, SNil{}:
      {==}
    case SNil{}, SCon{Chr{+y}, +t}:
      {==}
    case SCon{Chr{+x}, +s}, SNil{}:
      {==}
    case SCon{Chr{+x}, +s}, SCon{Chr{+y}, +t}:
      SLT.c(U32.is_eq(x, y), x, y, s, t, {==}, SLT_SLE(s, t))

# Sorted lists and counts
# -----------------------

# x is below every name of xs
def lb(xs: List<&2, String>, +x: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+y, t}:
      Bool.and(M.sle(x, y), lb(t, x))

def srt(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(lb(t, h), srt(t))

# how often x is in xs
def cnt(xs: List<&2, String>, +x: String) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+y, +t}:
      Bool.pick(Nat, String.eq(y, x), 1n+cnt(t, x), cnt(t, x))

def LB_TR(xs: List<&2, String>, +a: String, +b: String, +h: {lb(xs, a) == True{} : Bool}, +hb: {M.sle(b, a) == True{} : Bool}) -> {lb(xs, b) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      F11.ANDT(M.sle(b, y), lb(t, b), SLE_TR(b, a, y, hb, F1.andl(M.sle(a, y), lb(t, a), h)), LB_TR(t, a, b, F1.andr(M.sle(a, y), lb(t, a), h), hb))

def CL.c(c: Bool, +y: String, +t: List<&2, String>, +z: String, +a: String, +k: Nat, +hc: {String.eq(y, a) == c : Bool},
    +hl: {Bool.and(M.sle(z, y), lb(t, z)) == True{} : Bool},
    +hk: {Bool.pick(Nat, c, 1n+cnt(t, a), cnt(t, a)) == 1n+k : Nat},
    ih: @+k2: Nat -> @+e: {cnt(t, a) == 1n+k2 : Nat} -> {M.sle(z, a) == True{} : Bool})
    -> {M.sle(z, a) == True{} : Bool}:
  match c:
    case True{}:
      +eya = F1.seqs(y, a, hc)
      %eya : {M.sle(z, _) == True{} : Bool}
      F1.andl(M.sle(z, y), lb(t, z), hl)
    case False{}:
      ih(k, hk)

# a name in a list with lower bound z is at least z
def CNT_LB(l: List<&2, String>, +z: String, +a: String, +k: Nat, +hl: {lb(l, z) == True{} : Bool}, +hk: {cnt(l, a) == 1n+k : Nat}) -> {M.sle(z, a) == True{} : Bool}:
  match l:
    case Nil{}:
      Nt.clash0({M.sle(z, a) == True{} : Bool}, k, hk)
    case Con{+y, +t}:
      CL.c(String.eq(y, a), y, t, z, a, k, {==}, hl, hk, +k2 => +e => CNT_LB(t, z, a, k2, F1.andr(M.sle(z, y), lb(t, z), hl), e))

# a list counts its own head
def CHEAD(+y: String, +t: List<&2, String>) -> {cnt(y <> t, y) == 1n+cnt(t, y) : Nat}:
  Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n+cnt(t, y), cnt(t, y)), String.eq(y, y), True{}, F1.seq(y))

# names of l, each found in W (by String.eq)
def mem(W: List<&2, String>, +x: String) -> Bool:
  match W:
    case Nil{}:
      False{}
    case Con{+y, +r}:
      Bool.or(String.eq(y, x), mem(r, x))

def sub(l: List<&2, String>, +W: List<&2, String>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+y, +r}:
      Bool.and(mem(W, y), sub(r, W))

# l1 and l2 count each name of W alike
def ceq(W: List<&2, String>, +l1: List<&2, String>, +l2: List<&2, String>) -> Bool:
  match W:
    case Nil{}:
      True{}
    case Con{+y, +r}:
      Bool.and(Nat.is_eq(cnt(l1, y), cnt(l2, y)), ceq(r, l1, l2))

def CA.c(c: Bool, +y: String, +r: List<&2, String>, +l1: List<&2, String>, +l2: List<&2, String>, +x: String, +e: {String.eq(y, x) == c : Bool},
    +hm: {Bool.or(c, mem(r, x)) == True{} : Bool}, +hc: {Bool.and(Nat.is_eq(cnt(l1, y), cnt(l2, y)), ceq(r, l1, l2)) == True{} : Bool},
    ih: @+h1: {mem(r, x) == True{} : Bool} -> @+h2: {ceq(r, l1, l2) == True{} : Bool} -> {cnt(l1, x) == cnt(l2, x) : Nat})
    -> {cnt(l1, x) == cnt(l2, x) : Nat}:
  match c:
    case True{}:
      +eyx = F1.seqs(y, x, e)
      %eyx : {cnt(l1, _) == cnt(l2, _) : Nat}
      Pk.eq.true(cnt(l1, y), cnt(l2, y), F1.andl(Nat.is_eq(cnt(l1, y), cnt(l2, y)), ceq(r, l1, l2), hc))
    case False{}:
      ih(hm, F1.andr(Nat.is_eq(cnt(l1, y), cnt(l2, y)), ceq(r, l1, l2), hc))

# a name of W is counted alike
def CEQ_AT(W: List<&2, String>, +l1: List<&2, String>, +l2: List<&2, String>, +x: String, +hm: {mem(W, x) == True{} : Bool}, +hc: {ceq(W, l1, l2) == True{} : Bool})
    -> {cnt(l1, x) == cnt(l2, x) : Nat}:
  match W:
    case Nil{}:
      Arr.C1.Bool.clash.ft({cnt(l1, x) == cnt(l2, x) : Nat}, hm)
    case Con{+y, +r}:
      CA.c(String.eq(y, x), y, r, l1, l2, x, {==}, hm, hc, +h1 => +h2 => CEQ_AT(r, l1, l2, x, h1, h2))

def CT.c(c: Bool, +S: Nat, +T: Nat) -> {Nat.is_eq(Bool.pick(Nat, c, 1n+S, S), Bool.pick(Nat, c, 1n+T, T)) == Nat.is_eq(S, T) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the same head off both lists: the tails count alike
def CEQ_TL(W: List<&2, String>, +a: String, +s: List<&2, String>, +t: List<&2, String>, +hc: {ceq(W, a <> s, a <> t) == True{} : Bool})
    -> {ceq(W, s, t) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      +h0 = F1.andl(Nat.is_eq(cnt(a <> s, y), cnt(a <> t, y)), ceq(r, a <> s, a <> t), hc)
      +h1 = Equal.trans(Bool, Nat.is_eq(cnt(s, y), cnt(t, y)), Nat.is_eq(cnt(a <> s, y), cnt(a <> t, y)), True{}, Equal.sym(Bool, Nat.is_eq(cnt(a <> s, y), cnt(a <> t, y)), Nat.is_eq(cnt(s, y), cnt(t, y)), CT.c(String.eq(a, y), cnt(s, y), cnt(t, y))), h0)
      F11.ANDT(Nat.is_eq(cnt(s, y), cnt(t, y)), ceq(r, s, t), h1, CEQ_TL(r, a, s, t, F1.andr(Nat.is_eq(cnt(a <> s, y), cnt(a <> t, y)), ceq(r, a <> s, a <> t), hc)))

# two sorted lists counting each name of W alike, all their names in W,
# are the same list
def UNIQ(l1: List<&2, String>, l2: List<&2, String>, +W: List<&2, String>, +h1: {srt(l1) == True{} : Bool}, +h2: {srt(l2) == True{} : Bool},
    +hw1: {sub(l1, W) == True{} : Bool}, +hw2: {sub(l2, W) == True{} : Bool}, +hc: {ceq(W, l1, l2) == True{} : Bool})
    -> {l1 == l2 : List<&2, String>}:
  match l1, l2:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{+b, +t}:
      +e = CEQ_AT(W, Nil{}, b <> t, b, F1.andl(mem(W, b), sub(t, W), hw2), hc)
      Nt.clash0({Nil{} == Con{b, t} : List<&2, String>}, cnt(t, b), Equal.trans(Nat, 0n, cnt(b <> t, b), 1n+cnt(t, b), e, CHEAD(b, t)))
    case Con{+a, +s}, Nil{}:
      +e = CEQ_AT(W, a <> s, Nil{}, a, F1.andl(mem(W, a), sub(s, W), hw1), hc)
      Nt.clash0({Con{a, s} == Nil{} : List<&2, String>}, cnt(s, a), Equal.trans(Nat, 0n, cnt(a <> s, a), 1n+cnt(s, a), Equal.sym(Nat, cnt(a <> s, a), 0n, e), CHEAD(a, s)))
    case Con{+a, +s}, Con{+b, +t}:
      +la = F1.andl(lb(s, a), srt(s), h1)
      +lb2 = F1.andl(lb(t, b), srt(t), h2)
      +ea = CEQ_AT(W, a <> s, b <> t, a, F1.andl(mem(W, a), sub(s, W), hw1), hc)
      +eb = CEQ_AT(W, a <> s, b <> t, b, F1.andl(mem(W, b), sub(t, W), hw2), hc)
      +ka = Equal.trans(Nat, cnt(b <> t, a), cnt(a <> s, a), 1n+cnt(s, a), Equal.sym(Nat, cnt(a <> s, a), cnt(b <> t, a), ea), CHEAD(a, s))
      +kb = Equal.trans(Nat, cnt(a <> s, b), cnt(b <> t, b), 1n+cnt(t, b), eb, CHEAD(b, t))
      +hba = CNT_LB(b <> t, b, a, cnt(s, a), F11.ANDT(M.sle(b, b), lb(t, b), SLE_REFL(b), lb2), ka)
      +hab = CNT_LB(a <> s, a, b, cnt(t, b), F11.ANDT(M.sle(a, a), lb(s, a), SLE_REFL(a), la), kb)
      +e = SLE_ANTI(a, b, hab, hba)
      +hc2 = Equal.trans(Bool, ceq(W, a <> s, a <> t), ceq(W, a <> s, b <> t), True{}, Equal.cong(String, Bool, z => ceq(W, a <> s, z <> t), a, b, e), hc)
      +et = UNIQ(s, t, W, F1.andr(lb(s, a), srt(s), h1), F1.andr(lb(t, b), srt(t), h2), F1.andr(mem(W, a), sub(s, W), hw1), F1.andr(mem(W, b), sub(t, W), hw2), CEQ_TL(W, a, s, t, hc2))
      %e : {Con{a, s} == Con{_, t} : List<&2, String>}
      %et : {Con{a, s} == Con{a, _} : List<&2, String>}
      {==}

def app(l: List<&2, String>, +m: List<&2, String>) -> List<&2, String>:
  match l:
    case Nil{}:
      m
    case Con{+y, +r}:
      y <> app(r, m)

def SUB_CONS(l: List<&2, String>, +W: List<&2, String>, +y: String, +h: {sub(l, W) == True{} : Bool}) -> {sub(l, y <> W) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      F11.ANDT(mem(y <> W, x), sub(r, y <> W), F18.ORT2(String.eq(y, x), mem(W, x), F1.andl(mem(W, x), sub(r, W), h)), SUB_CONS(r, W, y, F1.andr(mem(W, x), sub(r, W), h)))

def SUB_SELF(l: List<&2, String>) -> {sub(l, l) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      F11.ANDT(mem(y <> r, y), sub(r, y <> r), F18.ORT(String.eq(y, y), mem(r, y), F1.seq(y)), SUB_CONS(r, r, y, SUB_SELF(r)))

def SUB_APPL(l: List<&2, String>, +m: List<&2, String>) -> {sub(l, app(l, m)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      F11.ANDT(mem(y <> app(r, m), y), sub(r, y <> app(r, m)), F18.ORT(String.eq(y, y), mem(app(r, m), y), F1.seq(y)), SUB_CONS(r, app(r, m), y, SUB_APPL(r, m)))

def SUB_APPR(l: List<&2, String>, +m: List<&2, String>) -> {sub(m, app(l, m)) == True{} : Bool}:
  match l:
    case Nil{}:
      SUB_SELF(m)
    case Con{+y, +r}:
      SUB_CONS(m, app(r, m), y, SUB_APPR(r, m))

# Merge
# -----

# a lower bound of both lists bounds their merge (any flag)
def MERGE_LB(a: List<&2, String>, b: List<&2, String>, lt: Bool, +z: String, +ha: {lb(a, z) == True{} : Bool}, +hb: {lb(b, z) == True{} : Bool})
    -> {lb(Hs.merge(a, b, lt), z) == True{} : Bool}:
  match a, b, lt:
    case Nil{}, Nil{}, True{}:
      hb
    case Nil{}, Nil{}, False{}:
      hb
    case Nil{}, Con{+y, +t}, True{}:
      hb
    case Nil{}, Con{+y, +t}, False{}:
      hb
    case Con{+x, +s}, Nil{}, True{}:
      ha
    case Con{+x, +s}, Nil{}, False{}:
      ha
    case Con{+x, +s}, Con{+y, +t}, True{}:
      F11.ANDT(M.sle(z, y), lb(Hs.merge(x <> s, t, Hs.slt(Hs.hd(t), x)), z), F1.andl(M.sle(z, y), lb(t, z), hb),
        MERGE_LB(x <> s, t, Hs.slt(Hs.hd(t), x), z, ha, F1.andr(M.sle(z, y), lb(t, z), hb)))
    case Con{+x, +s}, Con{+y, +t}, False{}:
      F11.ANDT(M.sle(z, x), lb(Hs.merge(s, y <> t, Hs.slt(y, Hs.hd(s))), z), F1.andl(M.sle(z, x), lb(s, z), ha),
        MERGE_LB(s, y <> t, Hs.slt(y, Hs.hd(s)), z, F1.andr(M.sle(z, x), lb(s, z), ha), hb))

# the flag True: b's head first, so it is at most a's
def FL_T(+x: String, +y: String, +h: {Hs.slt(y, x) == True{} : Bool}) -> {M.sle(y, x) == True{} : Bool}:
  F9.SLE_TOT(x, y, Nt.not.t(M.sle(x, y), Equal.trans(Bool, True{}, Hs.slt(y, x), Bool.not(M.sle(x, y)), Equal.sym(Bool, Hs.slt(y, x), True{}, h), SLT_SLE(y, x))))

# the flag False: a's head first, at most b's
def FL_F(+x: String, +y: String, +h: {Hs.slt(y, x) == False{} : Bool}) -> {M.sle(x, y) == True{} : Bool}:
  Nt.not.f(M.sle(x, y), Equal.trans(Bool, False{}, Hs.slt(y, x), Bool.not(M.sle(x, y)), Equal.sym(Bool, Hs.slt(y, x), False{}, h), SLT_SLE(y, x)))

# two sorted lists merged, the flag comparing their heads: sorted
def MERGE_SRT(a: List<&2, String>, b: List<&2, String>, lt: Bool, +ha: {srt(a) == True{} : Bool}, +hb: {srt(b) == True{} : Bool},
    +hf: {Hs.slt(Hs.hd(b), Hs.hd(a)) == lt : Bool})
    -> {srt(Hs.merge(a, b, lt)) == True{} : Bool}:
  match a, b, lt:
    case Nil{}, Nil{}, True{}:
      hb
    case Nil{}, Nil{}, False{}:
      hb
    case Nil{}, Con{+y, +t}, True{}:
      hb
    case Nil{}, Con{+y, +t}, False{}:
      hb
    case Con{+x, +s}, Nil{}, True{}:
      ha
    case Con{+x, +s}, Nil{}, False{}:
      ha
    case Con{+x, +s}, Con{+y, +t}, True{}:
      +yx = FL_T(x, y, hf)
      +lsx = F1.andl(lb(s, x), srt(s), ha)
      +lty = F1.andl(lb(t, y), srt(t), hb)
      +lxs = F11.ANDT(M.sle(y, x), lb(s, y), yx, LB_TR(s, x, y, lsx, yx))
      +m = Hs.merge(x <> s, t, Hs.slt(Hs.hd(t), x))
      F11.ANDT(lb(m, y), srt(m), MERGE_LB(x <> s, t, Hs.slt(Hs.hd(t), x), y, lxs, lty),
        MERGE_SRT(x <> s, t, Hs.slt(Hs.hd(t), x), ha, F1.andr(lb(t, y), srt(t), hb), {==}))
    case Con{+x, +s}, Con{+y, +t}, False{}:
      +xy = FL_F(x, y, hf)
      +lsx = F1.andl(lb(s, x), srt(s), ha)
      +lty = F1.andl(lb(t, y), srt(t), hb)
      +lyt = F11.ANDT(M.sle(x, y), lb(t, x), xy, LB_TR(t, y, x, lty, xy))
      +m = Hs.merge(s, y <> t, Hs.slt(y, Hs.hd(s)))
      F11.ANDT(lb(m, x), srt(m), MERGE_LB(s, y <> t, Hs.slt(y, Hs.hd(s)), x, lsx, lyt),
        MERGE_SRT(s, y <> t, Hs.slt(y, Hs.hd(s)), F1.andr(lb(s, x), srt(s), ha), hb, {==}))

def CM.c(c: Bool, +A: Nat, +T: Nat) -> {Bool.pick(Nat, c, 1n+Nat.add(A, T), Nat.add(A, T)) == Nat.add(A, Bool.pick(Nat, c, 1n+T, T)) : Nat}:
  match c:
    case True{}:
      Equal.sym(Nat, Nat.add(A, 1n+T), 1n+Nat.add(A, T), Arr.C4.Nat.add_succ(A, T))
    case False{}:
      {==}

def CM2.c(c: Bool, +S: Nat, +B: Nat) -> {Bool.pick(Nat, c, 1n+Nat.add(S, B), Nat.add(S, B)) == Nat.add(Bool.pick(Nat, c, 1n+S, S), B) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# Runs, pairs, passes
# -------------------


# a merge counts what both lists count (any flag)
def CNT_MERGE(a: List<&2, String>, b: List<&2, String>, lt: Bool, +z: String)
    -> {cnt(Hs.merge(a, b, lt), z) == Nat.add(cnt(a, z), cnt(b, z)) : Nat}:
  match a, b, lt:
    case Nil{}, Nil{}, True{}:
      {==}
    case Nil{}, Nil{}, False{}:
      {==}
    case Nil{}, Con{+y, +t}, True{}:
      {==}
    case Nil{}, Con{+y, +t}, False{}:
      {==}
    case Con{+x, +s}, Nil{}, True{}:
      Equal.sym(Nat, Nat.add(cnt(x <> s, z), 0n), cnt(x <> s, z), Arr.C4.Nat.add_zero(cnt(x <> s, z)))
    case Con{+x, +s}, Nil{}, False{}:
      Equal.sym(Nat, Nat.add(cnt(x <> s, z), 0n), cnt(x <> s, z), Arr.C4.Nat.add_zero(cnt(x <> s, z)))
    case Con{+x, +s}, Con{+y, +t}, True{}:
      +A = cnt(x <> s, z)
      +ih = CNT_MERGE(x <> s, t, Hs.slt(Hs.hd(t), x), z)
      %Equal.sym(Nat, cnt(Hs.merge(x <> s, t, Hs.slt(Hs.hd(t), x)), z), Nat.add(A, cnt(t, z)), ih) : {Bool.pick(Nat, String.eq(y, z), 1n+_, _) == Nat.add(A, cnt(y <> t, z)) : Nat}
      CM.c(String.eq(y, z), A, cnt(t, z))
    case Con{+x, +s}, Con{+y, +t}, False{}:
      +ih = CNT_MERGE(s, y <> t, Hs.slt(y, Hs.hd(s)), z)
      %Equal.sym(Nat, cnt(Hs.merge(s, y <> t, Hs.slt(y, Hs.hd(s))), z), Nat.add(cnt(s, z), cnt(y <> t, z)), ih) : {Bool.pick(Nat, String.eq(x, z), 1n+_, _) == Nat.add(cnt(x <> s, z), cnt(y <> t, z)) : Nat}
      CM2.c(String.eq(x, z), cnt(s, z), cnt(y <> t, z))

def allsrt(rs: List<&2, List<&2, String>>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{a, t}:
      Bool.and(srt(a), allsrt(t))

def tcnt(rs: List<&2, List<&2, String>>, +x: String) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{a, t}:
      Nat.add(cnt(a, x), tcnt(t, x))

def PAIRS_SRT(rs: List<&2, List<&2, String>>, +h: {allsrt(rs) == True{} : Bool}) -> {allsrt(Hs.pairs(rs)) == True{} : Bool}:
  match rs:
    case Nil{}:
      h
    case Con{+a, Nil{}}:
      h
    case Con{+a, Con{+b, +t}}:
      +ha = F1.andl(srt(a), Bool.and(srt(b), allsrt(t)), h)
      +hr = F1.andr(srt(a), Bool.and(srt(b), allsrt(t)), h)
      +hb = F1.andl(srt(b), allsrt(t), hr)
      +ht = F1.andr(srt(b), allsrt(t), hr)
      F11.ANDT(srt(Hs.merge(a, b, Hs.slt(Hs.hd(b), Hs.hd(a)))), allsrt(Hs.pairs(t)), MERGE_SRT(a, b, Hs.slt(Hs.hd(b), Hs.hd(a)), ha, hb, {==}), PAIRS_SRT(t, ht))

def PAIRS_CNT(rs: List<&2, List<&2, String>>, +x: String) -> {tcnt(Hs.pairs(rs), x) == tcnt(rs, x) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+a, Nil{}}:
      {==}
    case Con{+a, Con{+b, +t}}:
      +m = Hs.merge(a, b, Hs.slt(Hs.hd(b), Hs.hd(a)))
      %Equal.sym(Nat, cnt(m, x), Nat.add(cnt(a, x), cnt(b, x)), CNT_MERGE(a, b, Hs.slt(Hs.hd(b), Hs.hd(a)), x)) : {Nat.add(_, tcnt(Hs.pairs(t), x)) == Nat.add(cnt(a, x), Nat.add(cnt(b, x), tcnt(t, x))) : Nat}
      %Equal.sym(Nat, tcnt(Hs.pairs(t), x), tcnt(t, x), PAIRS_CNT(t, x)) : {Nat.add(Nat.add(cnt(a, x), cnt(b, x)), _) == Nat.add(cnt(a, x), Nat.add(cnt(b, x), tcnt(t, x))) : Nat}
      Arr.C4.Nat.add_assoc(cnt(a, x), cnt(b, x), tcnt(t, x))

def rlen(rs: List<&2, List<&2, String>>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{a, t}:
      1n+rlen(t)

# at most 2B runs pair into at most B
def PB(rs: List<&2, List<&2, String>>, +B: Nat, +h: {Nat.is_lt(rlen(rs), 1n+Nat.double(B)) == True{} : Bool}) -> {Nat.is_lt(rlen(Hs.pairs(rs)), 1n+B) == True{} : Bool}:
  match rs, B:
    case Nil{}, B:
      {==}
    case Con{+a, Nil{}}, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(rlen(Hs.pairs(Con{a, Nil{}})), 1n) == True{} : Bool}, h)
    case Con{+a, Nil{}}, 1n+q:
      {==}
    case Con{+a, Con{+b, +t}}, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(rlen(Hs.pairs(Con{a, Con{b, t}})), 1n) == True{} : Bool}, h)
    case Con{+a, Con{+b, +t}}, 1n+q:
      PB(t, q, h)

# 2^p runs, sorted: p passes leave one sorted run holding them all
def MS_SRT(p: Nat, rs: List<&2, List<&2, String>>, +hb: {Nat.is_lt(rlen(rs), 1n+U64.up(p, 1n)) == True{} : Bool}, +h: {allsrt(rs) == True{} : Bool})
    -> {srt(Hs.msort_go(p, rs)) == True{} : Bool}:
  match p, rs:
    case p, Nil{}:
      {==}
    case p, Con{+a, Nil{}}:
      F1.andl(srt(a), True{}, h)
    case 0n, Con{+a, Con{+b, +t}}:
      Nt.clash.lt0({srt(Hs.msort_go(0n, Con{a, Con{b, t}})) == True{} : Bool}, rlen(t), hb)
    case 1n+(+q), Con{+a, Con{+b, +t}}:
      MS_SRT(q, Hs.pairs(Con{a, Con{b, t}}), PB(Con{a, Con{b, t}}, U64.up(q, 1n), hb), PAIRS_SRT(Con{a, Con{b, t}}, h))

def MS_CNT(p: Nat, rs: List<&2, List<&2, String>>, +x: String, +hb: {Nat.is_lt(rlen(rs), 1n+U64.up(p, 1n)) == True{} : Bool})
    -> {cnt(Hs.msort_go(p, rs), x) == tcnt(rs, x) : Nat}:
  match p, rs:
    case p, Nil{}:
      {==}
    case p, Con{+a, Nil{}}:
      Equal.sym(Nat, Nat.add(cnt(a, x), 0n), cnt(a, x), Arr.C4.Nat.add_zero(cnt(a, x)))
    case 0n, Con{+a, Con{+b, +t}}:
      Nt.clash.lt0({cnt(Hs.msort_go(0n, Con{a, Con{b, t}}), x) == tcnt(Con{a, Con{b, t}}, x) : Nat}, rlen(t), hb)
    case 1n+(+q), Con{+a, Con{+b, +t}}:
      Equal.trans(Nat, cnt(Hs.msort_go(q, Hs.pairs(Con{a, Con{b, t}})), x), tcnt(Hs.pairs(Con{a, Con{b, t}}), x), tcnt(Con{a, Con{b, t}}, x),
        MS_CNT(q, Hs.pairs(Con{a, Con{b, t}}), x, PB(Con{a, Con{b, t}}, U64.up(q, 1n), hb)), PAIRS_CNT(Con{a, Con{b, t}}, x))

def RUNS_SRT(xs: List<String>) -> {allsrt(Hs.runs(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RUNS_SRT(t)

def RC.c(c: Bool, +C: Nat) -> {Nat.add(Bool.pick(Nat, c, 1n, 0n), C) == Bool.pick(Nat, c, 1n+C, C) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def RUNS_CNT(l: List<&2, String>, +x: String) -> {tcnt(Hs.runs(Tar.strs(l)), x) == cnt(l, x) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %Equal.sym(Nat, tcnt(Hs.runs(Tar.strs(t)), x), cnt(t, x), RUNS_CNT(t, x)) : {Nat.add(Bool.pick(Nat, String.eq(h, x), 1n, 0n), _) == Bool.pick(Nat, String.eq(h, x), 1n+cnt(t, x), cnt(t, x)) : Nat}
      RC.c(String.eq(h, x), cnt(t, x))

def RUNS_LEN(ks: List<&2, Fs.Kid>) -> {rlen(Hs.runs(Tar.strs(M.knames(ks)))) == List.length(&2, Fs.Kid, ks) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, rlen(Hs.runs(Tar.strs(M.knames(t)))), List.length(&2, Fs.Kid, t), RUNS_LEN(t))

# The model's side: ksort's names, sorted, same counts
# ----------------------------------------------------

def KH(t: List<&2, Fs.Kid>, +n: String, +i: Nat, +h: {F9.ks_hd(t, Fs.Kid{n, i}) == True{} : Bool})
    -> {Bool.and(lb(M.knames(t), n), srt(M.knames(t))) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +j}, +r}:
      +e = F1.andl(M.sle(n, m), F9.ks_hd(r, Fs.Kid{m, j}), h)
      +ih = KH(r, m, j, F1.andr(M.sle(n, m), F9.ks_hd(r, Fs.Kid{m, j}), h))
      +lr = F1.andl(lb(M.knames(r), m), srt(M.knames(r)), ih)
      F11.ANDT(lb(m <> M.knames(r), n), srt(m <> M.knames(r)), F11.ANDT(M.sle(n, m), lb(M.knames(r), n), e, LB_TR(M.knames(r), m, n, lr, e)), ih)

def KSRT(xs: List<&2, Fs.Kid>, +h: {F9.ksorted(xs) == True{} : Bool}) -> {srt(M.knames(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      KH(t, n, i, h)

def SW.c(c1: Bool, c2: Bool, +T: Nat)
    -> {Bool.pick(Nat, c2, 1n+Bool.pick(Nat, c1, 1n+T, T), Bool.pick(Nat, c1, 1n+T, T)) == Bool.pick(Nat, c1, 1n+Bool.pick(Nat, c2, 1n+T, T), Bool.pick(Nat, c2, 1n+T, T)) : Nat}:
  match c1, c2:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

def KI.c(s: Bool, +n: String, +i: Nat, +m: String, +j: Nat, +t: List<&2, Fs.Kid>, +x: String,
    ih: {cnt(M.knames(M.kins(Fs.Kid{n, i}, t)), x) == cnt(n <> M.knames(t), x) : Nat})
    -> {cnt(M.knames(Bool.pick(List<&2, Fs.Kid>, s, Fs.Kid{n, i} <> (Fs.Kid{m, j} <> t), Fs.Kid{m, j} <> M.kins(Fs.Kid{n, i}, t))), x) == cnt(n <> (m <> M.knames(t)), x) : Nat}:
  match s:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat, cnt(M.knames(M.kins(Fs.Kid{n, i}, t)), x), cnt(n <> M.knames(t), x), ih) : {Bool.pick(Nat, String.eq(m, x), 1n+_, _) == cnt(n <> (m <> M.knames(t)), x) : Nat}
      SW.c(String.eq(n, x), String.eq(m, x), cnt(M.knames(t), x))

def CNT_KINS(+n: String, +i: Nat, xs: List<&2, Fs.Kid>, +x: String) -> {cnt(M.knames(M.kins(Fs.Kid{n, i}, xs)), x) == cnt(n <> M.knames(xs), x) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +j}, +t}:
      KI.c(M.sle(n, m), n, i, m, j, t, x, CNT_KINS(n, i, t, x))

def CNT_KSORT(xs: List<&2, Fs.Kid>, +x: String) -> {cnt(M.knames(M.ksort(xs)), x) == cnt(M.knames(xs), x) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      %Equal.sym(Nat, cnt(M.knames(M.kins(Fs.Kid{n, i}, M.ksort(t))), x), cnt(n <> M.knames(M.ksort(t)), x), CNT_KINS(n, i, M.ksort(t), x)) : {_ == cnt(n <> M.knames(t), x) : Nat}
      %Equal.sym(Nat, cnt(M.knames(M.ksort(t)), x), cnt(M.knames(t), x), CNT_KSORT(t, x)) : {Bool.pick(Nat, String.eq(n, x), 1n+_, _) == cnt(n <> M.knames(t), x) : Nat}
      {==}

def LE_LT1(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p, 1n+q:
      LE_LT1(p, q, h)

# the counts agree at every name x (a def: usable at each x)
def SCNT(+ks: List<&2, Fs.Kid>, +x: String, +h1: {Nat.is_lt(rlen(Hs.runs(Tar.strs(M.knames(ks)))), 1n+U64.up(40n, 1n)) == True{} : Bool})
    -> {cnt(Hs.sort(Tar.strs(M.knames(ks))), x) == cnt(M.knames(M.ksort(ks)), x) : Nat}:
  +rs = Hs.runs(Tar.strs(M.knames(ks)))
  Equal.trans(Nat, cnt(Hs.msort_go(40n, rs), x), tcnt(rs, x), cnt(M.knames(M.ksort(ks)), x), MS_CNT(40n, rs, x, h1),
    Equal.trans(Nat, tcnt(rs, x), cnt(M.knames(ks), x), cnt(M.knames(M.ksort(ks)), x), RUNS_CNT(M.knames(ks), x), Equal.sym(Nat, cnt(M.knames(M.ksort(ks)), x), cnt(M.knames(ks), x), CNT_KSORT(ks, x))))

def SCEQ(W: List<&2, String>, +ks: List<&2, Fs.Kid>, +h1: {Nat.is_lt(rlen(Hs.runs(Tar.strs(M.knames(ks)))), 1n+U64.up(40n, 1n)) == True{} : Bool})
    -> {ceq(W, Hs.sort(Tar.strs(M.knames(ks))), M.knames(M.ksort(ks))) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      +e = SCNT(ks, y, h1)
      %e : {Bool.and(Nat.is_eq(cnt(Hs.sort(Tar.strs(M.knames(ks))), y), _), ceq(r, Hs.sort(Tar.strs(M.knames(ks))), M.knames(M.ksort(ks)))) == True{} : Bool}
      F11.ANDT(Nat.is_eq(cnt(Hs.sort(Tar.strs(M.knames(ks))), y), cnt(Hs.sort(Tar.strs(M.knames(ks))), y)), ceq(r, Hs.sort(Tar.strs(M.knames(ks))), M.knames(M.ksort(ks))),
        Pk.eq.refl(cnt(Hs.sort(Tar.strs(M.knames(ks))), y)), SCEQ(r, ks, h1))

# SORT_EQ: a directory of at most B = 2^40 names: tar c's sorted names are
# the names of the model's ksort
def SORT_EQ(+ks: List<&2, Fs.Kid>, +B: Nat, +eB: {U64.up(40n, 1n) == B : Nat}, +hb: {Nat.is_le(List.length(&2, Fs.Kid, ks), B) == True{} : Bool})
    -> {Hs.sort(Tar.strs(M.knames(ks))) == M.knames(M.ksort(ks)) : List<&2, String>}:
  +rs = Hs.runs(Tar.strs(M.knames(ks)))
  +h1 = Equal.trans(Bool, Nat.is_lt(rlen(rs), 1n+U64.up(40n, 1n)), Nat.is_lt(List.length(&2, Fs.Kid, ks), 1n+B), True{},
    Equal.trans(Bool, Nat.is_lt(rlen(rs), 1n+U64.up(40n, 1n)), Nat.is_lt(List.length(&2, Fs.Kid, ks), 1n+U64.up(40n, 1n)), Nat.is_lt(List.length(&2, Fs.Kid, ks), 1n+B),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+U64.up(40n, 1n)), rlen(rs), List.length(&2, Fs.Kid, ks), RUNS_LEN(ks)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(List.length(&2, Fs.Kid, ks), 1n+z), U64.up(40n, 1n), B, eB)),
    LE_LT1(List.length(&2, Fs.Kid, ks), B, hb))
  +sa = MS_SRT(40n, rs, h1, RUNS_SRT(Tar.strs(M.knames(ks))))
  +sb = KSRT(M.ksort(ks), F9.SORTED_KSORT(ks))
  +L1 = Hs.sort(Tar.strs(M.knames(ks)))
  +L2 = M.knames(M.ksort(ks))
  UNIQ(L1, L2, app(L1, L2), sa, sb, SUB_APPL(L1, L2), SUB_APPR(L1, L2), SCEQ(app(L1, L2), ks, h1))
