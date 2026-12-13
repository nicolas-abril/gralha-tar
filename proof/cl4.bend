# bridge-cli, layer 4 (generic part): the word facts behind "a valid UTF-8
# name decoded and encoded again is itself" (hr). Words are split as
# By.cat(k, m, low, high): their values (TNA), division by 2^k as the high
# part and remainder as the low part (D6Q/D6R, D12Q, D18Q), disjoint ors
# (ORU6, ORU12), comparisons against 0 and all-ones on a word whose low
# bits are unknown (NLT0, GE0, LE1), u8c with known class flags (U8C2..4),
# u8d's accumulator (ACC), fits (FT, MONO), and dead u8_go runs (DEAD, OKT).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../hdr.bend as Hs
import ../../bend2-libs/ustar/ustar.bend as Us
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/proof-kit/bytes.bend as By
import ../../bend2-libs/proof-kit/bits.bend as Bits

# Comparisons with unknown low bits
# ---------------------------------

def FIN0(b: Bool, c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == False{} : Bool}:
  match b c:
    case x LT{}:
      Arr.C1.Bool.clash.tf({Cmp.is_lt(Word.cmp.fin(x, False{}, LT{})) == False{} : Bool}, h)
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case x GT{}:
      {==}

# a word compared with 0 is never below it
def NLT0(n: Nat, a: Word(n)) -> {Cmp.is_lt(Word.cmp(n, a, Word.zero(n))) == False{} : Bool}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{+b, +t}:
          FIN0(b, Word.cmp(p, t, Word.zero(p)), NLT0(p, t))

def GE0(+n: Nat, +a: Word(n)) -> {Cmp.is_ge(Word.cmp(n, a, Word.zero(n))) == True{} : Bool}:
  +c = Word.cmp(n, a, Word.zero(n))
  %Equal.sym(Bool, Cmp.is_ge(c), Bool.not(Cmp.is_lt(c)), Nt.cmp.ge(c)) : {_ == True{} : Bool}
  %Equal.sym(Bool, Cmp.is_lt(c), False{}, NLT0(n, a)) : {Bool.not(_) == True{} : Bool}
  {==}

def FIN1(b: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(b, True{}, c)) == True{} : Bool}:
  match b c:
    case x LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case x GT{}:
      Arr.C1.Bool.clash.ft({Cmp.is_le(Word.cmp.fin(x, True{}, GT{})) == True{} : Bool}, h)

# a word compared with all ones is never above it
def LE1(n: Nat, a: Word(n)) -> {Cmp.is_le(Word.cmp(n, a, By.ones(n))) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{+b, +t}:
          FIN1(b, Word.cmp(p, t, By.ones(p)), LE1(p, t))

# Values of split words
# ---------------------

def TNA(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) -> {Word.to_nat(Nat.add(n, m), By.cat(n, m, a, b)) == Nat.add(Word.to_nat(n, a), Arr.C4.Nat.up(n, Word.to_nat(m, b))) : Nat}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{False{}, +t}:
          +T = Word.to_nat(p, t)
          +U = Arr.C4.Nat.up(p, Word.to_nat(m, b))
          %Equal.sym(Nat, Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b)), Nat.add(T, U), TNA(p, m, t, b)) : {Nat.double(_) == Nat.add(Nat.double(T), Nat.double(U)) : Nat}
          Arr.C4.Nat.double_add(T, U)
        case WCon{True{}, +t}:
          +T = Word.to_nat(p, t)
          +U = Arr.C4.Nat.up(p, Word.to_nat(m, b))
          %Equal.sym(Nat, Word.to_nat(Nat.add(p, m), By.cat(p, m, t, b)), Nat.add(T, U), TNA(p, m, t, b)) : {1n+Nat.double(_) == 1n+Nat.add(Nat.double(T), Nat.double(U)) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z, Nat.double(Nat.add(T, U)), Nat.add(Nat.double(T), Nat.double(U)), Arr.C4.Nat.double_add(T, U))

# a word with a zero high part has its low part's value
def ZCAT(+n: Nat, +m: Nat, +a: Word(n)) -> {Word.to_nat(Nat.add(n, m), By.cat(n, m, a, Word.zero(m))) == Word.to_nat(n, a) : Nat}:
  +T = Word.to_nat(n, a)
  %Equal.sym(Nat, Word.to_nat(Nat.add(n, m), By.cat(n, m, a, Word.zero(m))), Nat.add(T, Arr.C4.Nat.up(n, Word.to_nat(m, Word.zero(m)))), TNA(n, m, a, Word.zero(m))) : {_ == T : Nat}
  %Equal.sym(Nat, Word.to_nat(m, Word.zero(m)), 0n, Arr.V.Val.zero(m)) : {Nat.add(T, Arr.C4.Nat.up(n, _)) == T : Nat}
  %Equal.sym(Nat, Arr.C4.Nat.up(n, 0n), 0n, Arr.V.Up.zero(n)) : {Nat.add(T, _) == T : Nat}
  Arr.C4.Nat.add_zero(T)

def MUL1(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.mul(p, 1n), p, MUL1(p))

# value(L ++ H) = value(H ++ 0) * 2^k + value(L ++ 0)
def DKE(+k: Nat, +m: Nat, +L: Word(k), +H: Word(m)) -> {Nat.add(Nat.mul(Word.to_nat(Nat.add(m, k), By.cat(m, k, H, Word.zero(k))), Arr.C4.Nat.up(k, 1n)), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))) == Word.to_nat(Nat.add(k, m), By.cat(k, m, L, H)) : Nat}:
  +N = Word.to_nat(m, H)
  +T = Word.to_nat(k, L)
  %Equal.sym(Nat, Word.to_nat(Nat.add(m, k), By.cat(m, k, H, Word.zero(k))), N, ZCAT(m, k, H)) : {Nat.add(Nat.mul(_, Arr.C4.Nat.up(k, 1n)), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))) == Word.to_nat(Nat.add(k, m), By.cat(k, m, L, H)) : Nat}
  %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m))), T, ZCAT(k, m, L)) : {Nat.add(Nat.mul(N, Arr.C4.Nat.up(k, 1n)), _) == Word.to_nat(Nat.add(k, m), By.cat(k, m, L, H)) : Nat}
  %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), By.cat(k, m, L, H)), Nat.add(T, Arr.C4.Nat.up(k, N)), TNA(k, m, L, H)) : {Nat.add(Nat.mul(N, Arr.C4.Nat.up(k, 1n)), T) == _ : Nat}
  %Equal.sym(Nat, Nat.mul(N, Arr.C4.Nat.up(k, 1n)), Arr.C4.Nat.up(k, Nat.mul(N, 1n)), Arr.V.Up.mul(k, N, 1n)) : {Nat.add(_, T) == Nat.add(T, Arr.C4.Nat.up(k, N)) : Nat}
  %Equal.sym(Nat, Nat.mul(N, 1n), N, MUL1(N)) : {Nat.add(Arr.C4.Nat.up(k, _), T) == Nat.add(T, Arr.C4.Nat.up(k, N)) : Nat}
  Arr.C4.Nat.add_comm(Arr.C4.Nat.up(k, N), T)

def DKL(+k: Nat, +m: Nat, +L: Word(k)) -> {Nat.is_lt(Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m))), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m))), Word.to_nat(k, L), ZCAT(k, m, L)) : {Nat.is_lt(_, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}
  Arr.V.Val.lt(k, L)

# Division with a known quotient and remainder
# --------------------------------------------

def NOBIG(-A: Type, +B: Nat, +X: Nat, +Y: Nat, +r: Nat, e: {r == Nat.add(Nat.add(B, X), Y) : Nat}, h: {Nat.is_lt(r, B) == True{} : Bool}) -> A:
  +e1 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), r, Nat.add(Nat.add(B, X), Y), e)
  +e2 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, B), Nat.add(Nat.add(B, X), Y), Nat.add(B, Nat.add(X, Y)), Arr.C4.Nat.add_assoc(B, X, Y))
  +e3 = Equal.trans(Bool, Nat.is_lt(r, B), Nat.is_lt(Nat.add(B, Nat.add(X, Y)), B), False{}, Equal.trans(Bool, Nat.is_lt(r, B), Nat.is_lt(Nat.add(Nat.add(B, X), Y), B), Nat.is_lt(Nat.add(B, Nat.add(X, Y)), B), e1, e2), DM.nlt_add(B, Nat.add(X, Y)))
  Arr.C1.Bool.clash.tf(A, Equal.trans(Bool, True{}, Nat.is_lt(r, B), False{}, Equal.sym(Bool, Nat.is_lt(r, B), True{}, h), e3))

def UNIQ(q1: Nat, q2: Nat, +B: Nat, +r1: Nat, +r2: Nat, h1: {Nat.is_lt(r1, B) == True{} : Bool}, h2: {Nat.is_lt(r2, B) == True{} : Bool}, e: {Nat.add(Nat.mul(q1, B), r1) == Nat.add(Nat.mul(q2, B), r2) : Nat}) -> {q1 == q2 : Nat}:
  match q1 q2:
    case 0n 0n:
      {==}
    case 0n 1n+(+p):
      NOBIG({0n == 1n+p : Nat}, B, Nat.mul(p, B), r2, r1, e, h1)
    case 1n+(+p) 0n:
      NOBIG({1n+p == 0n : Nat}, B, Nat.mul(p, B), r1, r2, Equal.sym(Nat, Nat.add(Nat.add(B, Nat.mul(p, B)), r1), r2, e), h2)
    case 1n+(+p1) 1n+(+p2):
      +X1 = Nat.add(Nat.mul(p1, B), r1)
      +X2 = Nat.add(Nat.mul(p2, B), r2)
      +e1 = Equal.trans(Nat, Nat.add(B, X1), Nat.add(Nat.add(B, Nat.mul(p1, B)), r1), Nat.add(B, X2), Equal.sym(Nat, Nat.add(Nat.add(B, Nat.mul(p1, B)), r1), Nat.add(B, X1), Arr.C4.Nat.add_assoc(B, Nat.mul(p1, B), r1)), Equal.trans(Nat, Nat.add(Nat.add(B, Nat.mul(p1, B)), r1), Nat.add(Nat.add(B, Nat.mul(p2, B)), r2), Nat.add(B, X2), e, Arr.C4.Nat.add_assoc(B, Nat.mul(p2, B), r2)))
      Equal.cong(Nat, Nat, z => 1n+z, p1, p2, UNIQ(p1, p2, B, r1, r2, h1, h2, Arr.V.Cancel(B, X1, X2, e1)))

def DQ(+x: U32, +B: U32, +Q: U32, +R: U32, +hb0: {Nat.is_lt(0n, U32.to_nat(B)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(B), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}, e: {Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(B)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, hr: {Nat.is_lt(U32.to_nat(R), U32.to_nat(B)) == True{} : Bool}) -> {U32.div(x, B) == Q : U32}:
  +qd = U32.to_nat(U32.div(x, B))
  +rd = U32.to_nat(U32.mod(x, B))
  +e1 = Nt.ud.eq(x, B, DM.div.ok(x, B, hb0, hb))
  +l1 = Nt.ud.lt(x, B, DM.div.ok(x, B, hb0, hb))
  +e2 = Equal.trans(Nat, Nat.add(Nat.mul(qd, U32.to_nat(B)), rd), U32.to_nat(x), Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(B)), U32.to_nat(R)), e1, Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(B)), U32.to_nat(R)), U32.to_nat(x), e))
  Nt.uinj(U32.div(x, B), Q, UNIQ(qd, U32.to_nat(Q), U32.to_nat(B), rd, U32.to_nat(R), l1, hr, e2))

def DR(+x: U32, +B: U32, +Q: U32, +R: U32, +hb0: {Nat.is_lt(0n, U32.to_nat(B)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(B), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}, +e: {Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(B)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, +hr: {Nat.is_lt(U32.to_nat(R), U32.to_nat(B)) == True{} : Bool}) -> {U32.mod(x, B) == R : U32}:
  +qd = U32.to_nat(U32.div(x, B))
  +rd = U32.to_nat(U32.mod(x, B))
  +Bn = U32.to_nat(B)
  +e1 = Nt.ud.eq(x, B, DM.div.ok(x, B, hb0, hb))
  +e2 = Equal.trans(Nat, Nat.add(Nat.mul(qd, Bn), rd), U32.to_nat(x), Nat.add(Nat.mul(U32.to_nat(Q), Bn), U32.to_nat(R)), e1, Equal.sym(Nat, Nat.add(Nat.mul(U32.to_nat(Q), Bn), U32.to_nat(R)), U32.to_nat(x), e))
  +eq = Equal.cong(U32, Nat, z => U32.to_nat(z), U32.div(x, B), Q, DQ(x, B, Q, R, hb0, hb, e, hr))
  +e3 = Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(Q), Bn), rd), Nat.add(Nat.mul(qd, Bn), rd), Nat.add(Nat.mul(U32.to_nat(Q), Bn), U32.to_nat(R)), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, Bn), rd), U32.to_nat(Q), qd, Equal.sym(Nat, qd, U32.to_nat(Q), eq)), e2)
  Nt.uinj(U32.mod(x, B), R, Arr.V.Cancel(Nat.mul(U32.to_nat(Q), Bn), rd, U32.to_nat(R), e3))

# by 2^d, d < 31, with no closed 2^d expanded
def PEB(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.pow(d)) == Arr.C4.Nat.up(d, 1n) : Nat}:
  Arr.AR.pow.val(d, Nt.lt.succ(d, 31n, hd))

def PH0(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(Arr.AR.A.pow(d))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, U32.to_nat(Arr.AR.A.pow(d))), Nat.is_lt(0n, Arr.C4.Nat.up(d, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(Arr.AR.A.pow(d)), Arr.C4.Nat.up(d, 1n), PEB(d, hd)), Arr.AR.p2.pos(d))

# the divisors 2^6, 2^12, 2^18 are at most 2^31 (closed: no unknown beside them)
def PH1_6() -> {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(Arr.AR.A.pow(6n), Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(Arr.AR.A.pow(6n), Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), U32.to_nat(Arr.AR.A.pow(31n))), Arr.AR.u32.lt(Arr.AR.A.pow(6n), Arr.AR.A.pow(31n))), {==})
  Arr.V.Lt.succ(U32.to_nat(Arr.AR.A.pow(6n)), Arr.AR.P2(31n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.pow(6n)), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

def PH1_12() -> {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(Arr.AR.A.pow(12n), Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(Arr.AR.A.pow(12n), Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), U32.to_nat(Arr.AR.A.pow(31n))), Arr.AR.u32.lt(Arr.AR.A.pow(12n), Arr.AR.A.pow(31n))), {==})
  Arr.V.Lt.succ(U32.to_nat(Arr.AR.A.pow(12n)), Arr.AR.P2(31n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.pow(12n)), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

def PH1_18() -> {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(Arr.AR.A.pow(18n), Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(Arr.AR.A.pow(18n), Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), U32.to_nat(Arr.AR.A.pow(31n))), Arr.AR.u32.lt(Arr.AR.A.pow(18n), Arr.AR.A.pow(31n))), {==})
  Arr.V.Lt.succ(U32.to_nat(Arr.AR.A.pow(18n)), Arr.AR.P2(31n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.pow(18n)), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

def PH2(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}, +x: U32, +Q: U32, +R: U32, +e: {Nat.add(Nat.mul(U32.to_nat(Q), Arr.C4.Nat.up(d, 1n)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, +hr: {Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(d, 1n)) == True{} : Bool}) -> {Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(Arr.AR.A.pow(d))), U32.to_nat(R)) == U32.to_nat(x) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(Q), U32.to_nat(Arr.AR.A.pow(d))), U32.to_nat(R)), Nat.add(Nat.mul(U32.to_nat(Q), Arr.C4.Nat.up(d, 1n)), U32.to_nat(R)), U32.to_nat(x), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(U32.to_nat(Q), z), U32.to_nat(R)), U32.to_nat(Arr.AR.A.pow(d)), Arr.C4.Nat.up(d, 1n), PEB(d, hd)), e)

def PH3(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}, +x: U32, +Q: U32, +R: U32, +e: {Nat.add(Nat.mul(U32.to_nat(Q), Arr.C4.Nat.up(d, 1n)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, +hr: {Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(d, 1n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(R), U32.to_nat(Arr.AR.A.pow(d))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(R), U32.to_nat(Arr.AR.A.pow(d))), Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(d, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(R), z), U32.to_nat(Arr.AR.A.pow(d)), Arr.C4.Nat.up(d, 1n), PEB(d, hd)), hr)

def PWQ(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}, +x: U32, +Q: U32, +R: U32, +e: {Nat.add(Nat.mul(U32.to_nat(Q), Arr.C4.Nat.up(d, 1n)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, +hr: {Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(d, 1n)) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(d)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {U32.div(x, Arr.AR.A.pow(d)) == Q : U32}:
  DQ(x, Arr.AR.A.pow(d), Q, R, PH0(d, hd), h1, PH2(d, hd, x, Q, R, e, hr), PH3(d, hd, x, Q, R, e, hr))

def PWR(+d: Nat, +hd: {Nat.is_lt(d, 31n) == True{} : Bool}, +x: U32, +Q: U32, +R: U32, +e: {Nat.add(Nat.mul(U32.to_nat(Q), Arr.C4.Nat.up(d, 1n)), U32.to_nat(R)) == U32.to_nat(x) : Nat}, +hr: {Nat.is_lt(U32.to_nat(R), Arr.C4.Nat.up(d, 1n)) == True{} : Bool}, +h1: {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(d)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {U32.mod(x, Arr.AR.A.pow(d)) == R : U32}:
  DR(x, Arr.AR.A.pow(d), Q, R, PH0(d, hd), h1, PH2(d, hd, x, Q, R, e, hr), PH3(d, hd, x, Q, R, e, hr))

# a word of any length as a word of r bits (zero-padded; the high bits
# dropped past r), so 2^k never appears closed in a type
def FIX(r: Nat, n: Nat, w: Word(n)) -> Word(r):
  match r n w:
    case 0n n w:
      WNil{}
    case 1n+s 0n WNil{}:
      WCon{False{}, FIX(s, 0n, WNil{})}
    case 1n+s 1n+p WCon{b, t}:
      WCon{b, FIX(s, p, t)}

def TNFIX(r: Nat, n: Nat, w: Word(n), h: {Nat.is_lt(n, 1n+r) == True{} : Bool}) -> {Word.to_nat(r, FIX(r, n, w)) == Word.to_nat(n, w) : Nat}:
  match r n w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+(+p) WCon{+b, +t}:
      Nt.clash.lt0({Word.to_nat(0n, FIX(0n, 1n+p, WCon{b, t})) == Word.to_nat(1n+p, WCon{b, t}) : Nat}, p, h)
    case 1n+(+s) 0n WNil{}:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(s, FIX(s, 0n, WNil{})), 0n, TNFIX(s, 0n, WNil{}, {==}))
    case 1n+(+s) 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(s, FIX(s, p, t)), Word.to_nat(p, t), TNFIX(s, p, t, h))
    case 1n+(+s) 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(s, FIX(s, p, t)), Word.to_nat(p, t), TNFIX(s, p, t, h))

def XW(+k: Nat, +m: Nat, +L: Word(k), +H: Word(m)) -> U32:
  U32{FIX(32n, Nat.add(k, m), By.cat(k, m, L, H))}

def QW(+k: Nat, +m: Nat, +H: Word(m)) -> U32:
  U32{FIX(32n, Nat.add(m, k), By.cat(m, k, H, Word.zero(k)))}

def RW(+k: Nat, +m: Nat, +L: Word(k)) -> U32:
  U32{FIX(32n, Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))}

def HMK(+k: Nat, +m: Nat, +hs: {Nat.is_lt(Nat.add(k, m), 33n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(m, k), 33n) == True{} : Bool}:
  %Arr.C4.Nat.add_comm(k, m) : {Nat.is_lt(_, 33n) == True{} : Bool}
  hs

def GE(+k: Nat, +m: Nat, +hs: {Nat.is_lt(Nat.add(k, m), 33n) == True{} : Bool}, +L: Word(k), +H: Word(m)) -> {Nat.add(Nat.mul(U32.to_nat(QW(k, m, H)), Arr.C4.Nat.up(k, 1n)), U32.to_nat(RW(k, m, L))) == U32.to_nat(XW(k, m, L, H)) : Nat}:
  %Equal.sym(Nat, Word.to_nat(32n, FIX(32n, Nat.add(m, k), By.cat(m, k, H, Word.zero(k)))), Word.to_nat(Nat.add(m, k), By.cat(m, k, H, Word.zero(k))), TNFIX(32n, Nat.add(m, k), By.cat(m, k, H, Word.zero(k)), HMK(k, m, hs))) : {Nat.add(Nat.mul(_, Arr.C4.Nat.up(k, 1n)), U32.to_nat(RW(k, m, L))) == U32.to_nat(XW(k, m, L, H)) : Nat}
  %Equal.sym(Nat, Word.to_nat(32n, FIX(32n, Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m))), TNFIX(32n, Nat.add(k, m), By.cat(k, m, L, Word.zero(m)), hs)) : {Nat.add(Nat.mul(Word.to_nat(Nat.add(m, k), By.cat(m, k, H, Word.zero(k))), Arr.C4.Nat.up(k, 1n)), _) == U32.to_nat(XW(k, m, L, H)) : Nat}
  %Equal.sym(Nat, Word.to_nat(32n, FIX(32n, Nat.add(k, m), By.cat(k, m, L, H))), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, H)), TNFIX(32n, Nat.add(k, m), By.cat(k, m, L, H), hs)) : {Nat.add(Nat.mul(Word.to_nat(Nat.add(m, k), By.cat(m, k, H, Word.zero(k))), Arr.C4.Nat.up(k, 1n)), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))) == _ : Nat}
  DKE(k, m, L, H)

def GL(+k: Nat, +m: Nat, +hs: {Nat.is_lt(Nat.add(k, m), 33n) == True{} : Bool}, +L: Word(k)) -> {Nat.is_lt(U32.to_nat(RW(k, m, L)), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, Word.to_nat(32n, FIX(32n, Nat.add(k, m), By.cat(k, m, L, Word.zero(m)))), Word.to_nat(Nat.add(k, m), By.cat(k, m, L, Word.zero(m))), TNFIX(32n, Nat.add(k, m), By.cat(k, m, L, Word.zero(m)), hs)) : {Nat.is_lt(_, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}
  DKL(k, m, L)

# x / 2^k and x % 2^k for x = L ++ H (k < 31, |L| + |H| <= 32)
def DQG(+k: Nat, +m: Nat, +hk: {Nat.is_lt(k, 31n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(k, m), 33n) == True{} : Bool}, +L: Word(k), +H: Word(m), +h1: {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(k)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {U32.div(XW(k, m, L, H), Arr.AR.A.pow(k)) == QW(k, m, H) : U32}:
  PWQ(k, hk, XW(k, m, L, H), QW(k, m, H), RW(k, m, L), GE(k, m, hs, L, H), GL(k, m, hs, L), h1)

def DRG(+k: Nat, +m: Nat, +hk: {Nat.is_lt(k, 31n) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(k, m), 33n) == True{} : Bool}, +L: Word(k), +H: Word(m), +h1: {Nat.is_lt(U32.to_nat(Arr.AR.A.pow(k)), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}) -> {U32.mod(XW(k, m, L, H), Arr.AR.A.pow(k)) == RW(k, m, L) : U32}:
  PWR(k, hk, XW(k, m, L, H), QW(k, m, H), RW(k, m, L), GE(k, m, hs, L, H), GL(k, m, hs, L), h1)

# Disjoint ors
# ------------

def ORP(k: Nat, +m: Nat, P: Word(k), +Y: Word(m)) -> {Word.or(Nat.add(k, m), By.cat(k, m, Word.zero(k), Y), By.cat(k, m, P, Word.zero(m))) == By.cat(k, m, P, Y) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      match P:
        case WNil{}:
          Bits.or_zero(m, Y)
    case 1n+(+p):
      match P:
        case WCon{+x, +t}:
          Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), w => WCon{x, w}, Word.or(Nat.add(p, m), By.cat(p, m, Word.zero(p), Y), By.cat(p, m, t, Word.zero(m))), By.cat(p, m, t, Y), ORP(p, m, t, Y))

def ORU6(+P: Word(6n), +Y: Word(26n)) -> {U32.or(U32{By.cat(6n, 26n, Word.zero(6n), Y)}, U32{By.cat(6n, 26n, P, Word.zero(26n))}) == U32{By.cat(6n, 26n, P, Y)} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, By.cat(6n, 26n, Word.zero(6n), Y), By.cat(6n, 26n, P, Word.zero(26n))), By.cat(6n, 26n, P, Y), ORP(6n, 26n, P, Y))

def ORU12(+P: Word(12n), +Y: Word(20n)) -> {U32.or(U32{By.cat(12n, 20n, Word.zero(12n), Y)}, U32{By.cat(12n, 20n, P, Word.zero(20n))}) == U32{By.cat(12n, 20n, P, Y)} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, By.cat(12n, 20n, Word.zero(12n), Y), By.cat(12n, 20n, P, Word.zero(20n))), By.cat(12n, 20n, P, Y), ORP(12n, 20n, P, Y))

# u8c with known flags
# --------------------

def U8C2(+cp: U32, +t: String, +h1: {U32.is_lt(cp, 128) == False{} : Bool}, +h2: {U32.is_lt(cp, 2048) == True{} : Bool}) -> {Hs.u8c(U32.is_lt(cp, 128), U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == SCon{Chr{(192 + cp / 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}} : String}:
  %Equal.sym(Bool, U32.is_lt(cp, 128), False{}, h1) : {Hs.u8c(_, U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == SCon{Chr{(192 + cp / 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}} : String}
  %Equal.sym(Bool, U32.is_lt(cp, 2048), True{}, h2) : {Hs.u8c(False{}, _, U32.is_lt(cp, 65536), cp, t) == SCon{Chr{(192 + cp / 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}} : String}
  {==}

def U8C3(+cp: U32, +t: String, +h1: {U32.is_lt(cp, 128) == False{} : Bool}, +h2: {U32.is_lt(cp, 2048) == False{} : Bool}, +h3: {U32.is_lt(cp, 65536) == True{} : Bool}) -> {Hs.u8c(U32.is_lt(cp, 128), U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == SCon{Chr{(224 + cp / 4096 : U32)}, SCon{Chr{(128 + cp / 64 % 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}}} : String}:
  +R = {SCon{Chr{(224 + cp / 4096 : U32)}, SCon{Chr{(128 + cp / 64 % 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}}} : String}
  %Equal.sym(Bool, U32.is_lt(cp, 128), False{}, h1) : {Hs.u8c(_, U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == R : String}
  %Equal.sym(Bool, U32.is_lt(cp, 2048), False{}, h2) : {Hs.u8c(False{}, _, U32.is_lt(cp, 65536), cp, t) == R : String}
  %Equal.sym(Bool, U32.is_lt(cp, 65536), True{}, h3) : {Hs.u8c(False{}, False{}, _, cp, t) == R : String}
  {==}

def U8C4(+cp: U32, +t: String, +h1: {U32.is_lt(cp, 128) == False{} : Bool}, +h2: {U32.is_lt(cp, 2048) == False{} : Bool}, +h3: {U32.is_lt(cp, 65536) == False{} : Bool}) -> {Hs.u8c(U32.is_lt(cp, 128), U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == SCon{Chr{(240 + cp / 262144 : U32)}, SCon{Chr{(128 + cp / 4096 % 64 : U32)}, SCon{Chr{(128 + cp / 64 % 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}}}} : String}:
  +R = {SCon{Chr{(240 + cp / 262144 : U32)}, SCon{Chr{(128 + cp / 4096 % 64 : U32)}, SCon{Chr{(128 + cp / 64 % 64 : U32)}, SCon{Chr{(128 + cp % 64 : U32)}, t}}}} : String}
  %Equal.sym(Bool, U32.is_lt(cp, 128), False{}, h1) : {Hs.u8c(_, U32.is_lt(cp, 2048), U32.is_lt(cp, 65536), cp, t) == R : String}
  %Equal.sym(Bool, U32.is_lt(cp, 2048), False{}, h2) : {Hs.u8c(False{}, _, U32.is_lt(cp, 65536), cp, t) == R : String}
  %Equal.sym(Bool, U32.is_lt(cp, 65536), False{}, h3) : {Hs.u8c(False{}, False{}, _, cp, t) == R : String}
  {==}

# The decoder's accumulator
# -------------------------

def ACC(f: Nat, s: String, +acc: String, two: Bool, three: Bool, four: Bool) -> {Tar.u8d(f, s, acc, two, three, four) == Us.srev(acc, Tar.u8d(f, s, "", two, three, four)) : String}:
  match f s two three four:
    case 0n z a b c:
      {==}
    case 1n+(+q) SNil{} a b c:
      {==}
    case 1n+(+q) SCon{Chr{+c}, +t} True{} b d:
      +r = Us.sdrop(1n, t)
      +cp = (((c .&. 31 : U32) << 6n : U32) .|. (Us.sat(t, 0n) .&. 63 : U32) : U32)
      +X = Tar.u8d(q, r, "", Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))
      Equal.trans(String, Tar.u8d(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Us.srev(acc, SCon{Chr{cp}, X}), Us.srev(acc, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))), ACC(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.cong(String, String, z => Us.srev(acc, z), SCon{Chr{cp}, X}, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.sym(String, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), SCon{Chr{cp}, X}, ACC(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)))))
    case 1n+(+q) SCon{Chr{+c}, +t} False{} True{} d:
      +r = Us.sdrop(2n, t)
      +cp = ((((c .&. 15 : U32) << 12n : U32) .|. ((Us.sat(t, 0n) .&. 63 : U32) << 6n : U32) : U32) .|. (Us.sat(t, 1n) .&. 63 : U32) : U32)
      +X = Tar.u8d(q, r, "", Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))
      Equal.trans(String, Tar.u8d(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Us.srev(acc, SCon{Chr{cp}, X}), Us.srev(acc, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))), ACC(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.cong(String, String, z => Us.srev(acc, z), SCon{Chr{cp}, X}, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.sym(String, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), SCon{Chr{cp}, X}, ACC(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)))))
    case 1n+(+q) SCon{Chr{+c}, +t} False{} False{} True{}:
      +r = Us.sdrop(3n, t)
      +cp = (((((c .&. 7 : U32) << 18n : U32) .|. ((Us.sat(t, 0n) .&. 63 : U32) << 12n : U32) : U32) .|. ((Us.sat(t, 1n) .&. 63 : U32) << 6n : U32) : U32) .|. (Us.sat(t, 2n) .&. 63 : U32) : U32)
      +X = Tar.u8d(q, r, "", Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))
      Equal.trans(String, Tar.u8d(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Us.srev(acc, SCon{Chr{cp}, X}), Us.srev(acc, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r))), ACC(q, r, SCon{Chr{cp}, acc}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.cong(String, String, z => Us.srev(acc, z), SCon{Chr{cp}, X}, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), Equal.sym(String, Tar.u8d(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)), SCon{Chr{cp}, X}, ACC(q, r, SCon{Chr{cp}, ""}, Tar.u8two(r), Tar.u8three(r), Tar.u8four(r)))))
    case 1n+(+q) SCon{Chr{+c}, +t} False{} False{} False{}:
      +X = Tar.u8d(q, t, "", Tar.u8two(t), Tar.u8three(t), Tar.u8four(t))
      Equal.trans(String, Tar.u8d(q, t, SCon{Chr{c}, acc}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t)), Us.srev(acc, SCon{Chr{c}, X}), Us.srev(acc, Tar.u8d(q, t, SCon{Chr{c}, ""}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t))), ACC(q, t, SCon{Chr{c}, acc}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t)), Equal.cong(String, String, z => Us.srev(acc, z), SCon{Chr{c}, X}, Tar.u8d(q, t, SCon{Chr{c}, ""}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t)), Equal.sym(String, Tar.u8d(q, t, SCon{Chr{c}, ""}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t)), SCon{Chr{c}, X}, ACC(q, t, SCon{Chr{c}, ""}, Tar.u8two(t), Tar.u8three(t), Tar.u8four(t)))))

# fits
# ----

def MONO(t: String, p: Nat, h: {Tar.fits(p, t) == True{} : Bool}) -> {Tar.fits(1n+p, t) == True{} : Bool}:
  match t p:
    case SNil{} j:
      {==}
    case SCon{x, u} 0n:
      Arr.C1.Bool.clash.ft({Tar.fits(1n, SCon{x, u}) == True{} : Bool}, h)
    case SCon{x, +u} 1n+(+j):
      MONO(u, j, h)

def FT(p: Nat, +x: Char, +t: String, h: {Tar.fits(p, SCon{x, t}) == True{} : Bool}) -> {Tar.fits(p, t) == True{} : Bool}:
  match p:
    case 0n:
      Arr.C1.Bool.clash.ft({Tar.fits(0n, t) == True{} : Bool}, h)
    case 1n+(+j):
      MONO(t, j, h)

# u8_go runs
# ----------

def U8F(t: String, +n: U32, +lo: U32, +hi: U32) -> {Hd.u8_go(t, n, lo, hi, False{}) == False{} : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{Chr{c}, u}:
      {==}

# a run already failed
def DEAD(+t: String, +n: U32, +lo: U32, +hi: U32, h: {Hd.u8_go(t, n, lo, hi, False{}) == True{} : Bool}) -> Empty:
  Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, Hd.u8_go(t, n, lo, hi, False{}), True{}, Equal.sym(Bool, Hd.u8_go(t, n, lo, hi, False{}), False{}, U8F(t, n, lo, hi)), h))

# a run alive with ok is alive with True
def OKT(+t: String, +n: U32, +lo: U32, +hi: U32, ok: Bool, h: {Hd.u8_go(t, n, lo, hi, ok) == True{} : Bool}) -> {Hd.u8_go(t, n, lo, hi, True{}) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      Empty.absurd({Hd.u8_go(t, n, lo, hi, True{}) == True{} : Bool}, DEAD(t, n, lo, hi, h))

