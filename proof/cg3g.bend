# tar_entries, create half, gzip (bridge-gzo 11), step 3g: the batch's
# array-level FRAME. A fill writes its sink only at or after its position:
# put_byte at p changes word q4(p) alone, so a write from position p keeps
# every word below q4(p). {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}: the words of tree t below n are
# t0's (both mirror the sink's array, Arr.AR.toArr). PBW / PSW: put_byte /
# put_str on a perfect tree with room, any chars (no bytes fact: the head's
# chars-are-bytes is the model's, see bridge-gzo 5), keep the words below
# q4(p). EXT: a packed batch whose words below 8192 (bytes below 32768) are
# the seeded dictionary's holds that dictionary at its bottom:
# acc == rev_onto(xs, rc) (F2 of bridge-gzo 10).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ./aw2.bend as AW2

# Helpers
# -------

def EQK(+a: U32, +r: List<&2, U32>, +b: U32, +q: List<&2, U32>, +ea: {a == b : U32}, +er: {r == q : List<&2, U32>}) -> {Con{a, r} == Con{b, q} : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Con{a, r}, Con{b, r}, Con{b, q}, Equal.cong(U32, List<&2, U32>, z => Con{z, r}, a, b, ea), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{b, z}, r, q, er))

# 1 + x at or past y, and not y: x at or past y
def GEN(+x: Nat, +y: Nat, +h: {Nat.is_lt(1n+x, y) == False{} : Bool}, +ne: {Nat.is_eq(1n+x, y) == False{} : Bool}) -> {Nat.is_lt(x, y) == False{} : Bool}:
  match x, y:
    case 0n, 0n:
      {==}
    case 0n, 1n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n) == False{} : Bool}, ne)
    case 0n, 2n+z:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 2n+z) == False{} : Bool}, h)
    case 1n+u, 0n:
      {==}
    case 1n+u, 1n+v:
      GEN(u, v, h, ne)


def EQC(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+v:
      {==}
    case 1n+u, 0n:
      {==}
    case 1n+u, 1n+v:
      EQC(u, v)

# The frame
# ---------

# the words of t below n, the last first (Data: a frame can be used many times)
def WL(+d: Nat, +t: Arr.D.BT, n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+k):
      Con{Arr.AR.A.at(d, t, k), WL(d, t, k)}

def WF(+d: Nat, +t: Arr.D.BT, +t0: Arr.D.BT, +n: Nat) -> Type:
  {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}

def WFR(+d: Nat, +t: Arr.D.BT, +n: Nat) -> {WL(d, t, n) == WL(d, t, n) : List<&2, U32>}:
  {==}

def TL0(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{h, t}:
      t

def HD0(l: List<&2, U32>) -> U32:
  match l:
    case Nil{}:
      0
    case Con{h, t}:
      h

# a frame read at a smaller bound (c: whether the bounds are equal)
def WFW(+d: Nat, +t: Arr.D.BT, +t0: Arr.D.BT, +n: Nat, m: Nat, c: Bool, +ec: {Nat.is_eq(n, m) == c : Bool}, +h: {WL(d, t, m) == WL(d, t0, m) : List<&2, U32>}, +hn: {Nat.is_lt(n, 1n+m) == True{} : Bool}) -> {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}:
  match m, c:
    case 0n, cc:
      Equal.trans(List<&2, U32>, WL(d, t, n), WL(d, t, 0n), WL(d, t0, n),
        Equal.cong(Nat, List<&2, U32>, z => WL(d, t, z), n, 0n, Arr.AR.lt1.k(n, hn)),
        Equal.trans(List<&2, U32>, WL(d, t, 0n), WL(d, t0, 0n), WL(d, t0, n), h, Equal.cong(Nat, List<&2, U32>, z => WL(d, t0, z), 0n, n, Equal.sym(Nat, n, 0n, Arr.AR.lt1.k(n, hn)))))
    case 1n+(+k), True{}:
      +e = Pk.eq.true(n, 1n+k, ec)
      Equal.trans(List<&2, U32>, WL(d, t, n), WL(d, t, 1n+k), WL(d, t0, n),
        Equal.cong(Nat, List<&2, U32>, z => WL(d, t, z), n, 1n+k, e),
        Equal.trans(List<&2, U32>, WL(d, t, 1n+k), WL(d, t0, 1n+k), WL(d, t0, n), h, Equal.cong(Nat, List<&2, U32>, z => WL(d, t0, z), 1n+k, n, Equal.sym(Nat, n, 1n+k, e))))
    case 1n+(+k), False{}:
      WFW(d, t, t0, n, k, Nat.is_eq(n, k), {==},
        Equal.cong(List<&2, U32>, List<&2, U32>, l => TL0(l), WL(d, t, 1n+k), WL(d, t0, 1n+k), h),
        Nt.ge.lt(k, n, GEN(k, n, Nt.le.flip(n, 1n+k, hn), Equal.trans(Bool, Nat.is_eq(1n+k, n), Nat.is_eq(n, 1n+k), False{}, EQC(1n+k, n), ec))))

def WFD(+d: Nat, +t: Arr.D.BT, +t0: Arr.D.BT, +n: Nat, +m: Nat, +h: {WL(d, t, m) == WL(d, t0, m) : List<&2, U32>}, +hn: {Nat.is_lt(n, 1n+m) == True{} : Bool}) -> {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}:
  WFW(d, t, t0, n, m, Nat.is_eq(n, m), {==}, h, hn)

# two frames compose below the smaller bound
def WFT(+d: Nat, +t: Arr.D.BT, +t1: Arr.D.BT, +t0: Arr.D.BT, +n: Nat, +m1: Nat, +m0: Nat, +h1: {WL(d, t, m1) == WL(d, t1, m1) : List<&2, U32>}, +h0: {WL(d, t1, m0) == WL(d, t0, m0) : List<&2, U32>},
    +hn1: {Nat.is_lt(n, 1n+m1) == True{} : Bool}, +hn0: {Nat.is_lt(n, 1n+m0) == True{} : Bool}) -> {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, WL(d, t, n), WL(d, t1, n), WL(d, t0, n), WFD(d, t, t1, n, m1, h1, hn1), WFD(d, t1, t0, n, m0, h0, hn0))

# a word written at q keeps the words below q
def WPUT(+d: Nat, +t: Arr.D.BT, +q: Nat, +v: U32, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hq: {Nat.is_lt(q, Arr.AR.P2(d)) == True{} : Bool},
    n: Nat, +hn: {Nat.is_lt(n, 1n+q) == True{} : Bool}) -> {WL(d, Arr.AR.A.put(d, t, q, v), n) == WL(d, t, n) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +hkq = Nt.lt.le(1n+k, k, q, Lk.lt.self(k), hn)
      EQK(Arr.AR.A.at(d, Arr.AR.A.put(d, t, q, v), k), WL(d, Arr.AR.A.put(d, t, q, v), k), Arr.AR.A.at(d, t, k), WL(d, t, k),
        Arr.AR.at.put.other(d, t, q, k, v, h, hq, Nt.lt.le(q, k, Arr.AR.P2(d), hkq, Nt.lt.succ(q, Arr.AR.P2(d), hq)), Lk.lt.ne(k, q, hkq)),
        WPUT(d, t, q, v, h, hq, k, Nt.lt.succ(k, q, hkq)))

# q4 grows with its argument
def Q4M(n: Nat) -> {Nat.is_lt(Pk.q4(n), 1n+Pk.q4(1n+n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n+x:
      Q4M(x)

# put_byte
# --------

def PB(+d: Nat, +t: Arr.D.BT, +p: U32, +c: U32) -> Arr.D.BT:
  Pk.M.put(d, t, U32.to_nat(p), c)

def PBR(+d: Nat, +t: Arr.D.BT, +p: U32, +c: U32, +C: U32) -> Type:
  Sigma<&1, &1, {Words.put_byte(Words.Sink{Arr.AR.toArr(t), C, p}, c) == Words.Sink{Arr.AR.toArr(PB(d, t, p, c)), C, (p + 1 : U32)} : Words.Sink}, _ =>
    Sigma<&1, &1, {Arr.AR.perf(d, PB(d, t, p, c)) == True{} : Bool}, _ => {WL(d, PB(d, t, p, c), Pk.q4(U32.to_nat(p))) == WL(d, t, Pk.q4(U32.to_nat(p))) : List<&2, U32>}>>

def PBW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +hB: {Nat.is_lt(Nat.add(16n, n), Lk.Bd(d)) == True{} : Bool}, +c: U32) -> PBR(d, t, p, c, U32.shln(1, d)):
  +k = U32.to_nat(p)
  +hn = Nt.lt.k(16n, n, Lk.Bd(d), hB)
  +hi = Lk.hi.of(d, p, n, hP, hn)
  +hq = Nt.lt.sub(Pk.q4(k), U32.to_nat(U32.shrn(p, 2n)), Arr.AR.P2(d), Equal.sym(Nat, U32.to_nat(U32.shrn(p, 2n)), Pk.q4(k), Pk.idx.q(p)), hi)
  +V = U32.or(Arr.AR.A.at(d, t, Pk.q4(k)), U32.shln(c, U32.to_nat(U32.shln(Pk.c4(Pk.r4(k)), 3n))))
  (Pk.put_byte.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, U32.shln(1, d), p, c, AW2.room.ok(d, hd, h2, p, n, hP, hB), hi),
   (Arr.AR.perf.put(d, t, Pk.q4(k), V, h),
    WPUT(d, t, Pk.q4(k), V, h, hq, Pk.q4(k), Nt.le.refl(Pk.q4(k)))))

# put_str
# -------

def PS(+s: String, +d: Nat, +t: Arr.D.BT, +p: U32) -> Arr.D.BT:
  match s:
    case SNil{}:
      t
    case SCon{Chr{+c}, +r}:
      PS(r, d, PB(d, t, p, c), (p + 1 : U32))

def PSR(+d: Nat, +t: Arr.D.BT, +s: String, +p: U32, +C: U32, +n: Nat) -> Type:
  Sigma<&1, &1, {Words.put_str(s, Words.Sink{Arr.AR.toArr(t), C, p}) == Words.Sink{Arr.AR.toArr(PS(s, d, t, p)), C, Lk.posn(BL.str_bytes(s), p)} : Words.Sink}, _ =>
    Sigma<&1, &1, {Arr.AR.perf(d, PS(s, d, t, p)) == True{} : Bool}, _ => {WL(d, PS(s, d, t, p), Pk.q4(n)) == WL(d, t, Pk.q4(n)) : List<&2, U32>}>>

# a + n under B when a + (n + x) is
def H1(+a: Nat, +n: Nat, +x: Nat, +B: Nat, +h: {Nat.is_lt(Nat.add(a, Nat.add(n, x)), B) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, n), B) == True{} : Bool}:
  Nt.le.lt(Nat.add(a, n), Nat.add(a, Nat.add(n, x)), B, Nt.add.le.r(a, n, Nat.add(n, x), Nt.le.addr(n, x)), h)

def PSK2(+d: Nat, +c: U32, +r: String, +t: Arr.D.BT, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat},
    +e1: {Words.put_byte(Words.Sink{Arr.AR.toArr(t), U32.shln(1, d), p}, c) == Words.Sink{Arr.AR.toArr(PB(d, t, p, c)), U32.shln(1, d), (p + 1 : U32)} : Words.Sink},
    +w1: {WL(d, PB(d, t, p, c), Pk.q4(U32.to_nat(p))) == WL(d, t, Pk.q4(U32.to_nat(p))) : List<&2, U32>}, r2: PSR(d, PB(d, t, p, c), r, (p + 1 : U32), U32.shln(1, d), 1n+n))
    -> PSR(d, t, SCon{Chr{c}, r}, p, U32.shln(1, d), n):
  match r2:
    case (+e2, (+pf2, +w2)):
      +C = U32.shln(1, d)
      +t1 = PB(d, t, p, c)
      (Equal.trans(Words.Sink, Words.put_str(r, Words.put_byte(Words.Sink{Arr.AR.toArr(t), C, p}, c)), Words.put_str(r, Words.Sink{Arr.AR.toArr(t1), C, (p + 1 : U32)}), Words.Sink{Arr.AR.toArr(PS(r, d, t1, (p + 1 : U32))), C, Lk.posn(BL.str_bytes(r), (p + 1 : U32))},
         Equal.cong(Words.Sink, Words.Sink, k => Words.put_str(r, k), Words.put_byte(Words.Sink{Arr.AR.toArr(t), C, p}, c), Words.Sink{Arr.AR.toArr(t1), C, (p + 1 : U32)}, e1), e2),
       (pf2,
        WFT(d, PS(r, d, t1, (p + 1 : U32)), t1, t, Pk.q4(n), Pk.q4(1n+n), Pk.q4(U32.to_nat(p)), w2, w1, Q4M(n),
          Nt.le.rw(Pk.q4(n), Pk.q4(U32.to_nat(p)), Pk.q4(U32.to_nat(p)), Equal.cong(Nat, Nat, z => Pk.q4(z), n, U32.to_nat(p), Equal.sym(Nat, U32.to_nat(p), n, hP)), Nt.le.refl(Pk.q4(U32.to_nat(p)))))))

def PSK(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +r: String, +t: Arr.D.BT,
    +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat},
    +hB: {Nat.is_lt(Nat.add(16n, Nat.add(n, 1n+Pk.lenn(BL.str_bytes(r)))), Lk.Bd(d)) == True{} : Bool},
    pb: PBR(d, t, p, c, U32.shln(1, d)), ih: @+t1: Arr.D.BT -> @+h1: {Arr.AR.perf(d, t1) == True{} : Bool} -> @+hP1: {U32.to_nat((p + 1 : U32)) == 1n+n : Nat} -> PSR(d, t1, r, (p + 1 : U32), U32.shln(1, d), 1n+n))
    -> PSR(d, t, SCon{Chr{c}, r}, p, U32.shln(1, d), n):
  match pb:
    case (+e1, (+pf1, +w1)):
      +lr = Pk.lenn(BL.str_bytes(r))
      +hB1 = Nt.lt.rw(Nat.add(16n, Nat.add(1n+n, lr)), Nat.add(16n, Nat.add(n, 1n+lr)), Lk.Bd(d),
        Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(1n+n, lr), Nat.add(n, 1n+lr), Equal.sym(Nat, Nat.add(n, 1n+lr), 1n+Nat.add(n, lr), Arr.C4.Nat.add_succ(n, lr))), hB)
      +hs = Lk.succ.ok(d, h2, p, n, hP, Nt.le.lt(1n+n, Nat.add(1n+n, lr), Lk.Bd(d), Nt.le.addr(1n+n, lr), Nt.lt.k(16n, Nat.add(1n+n, lr), Lk.Bd(d), hB1)))
      PSK2(d, c, r, t, p, n, hP, e1, w1, ih(PB(d, t, p, c), pf1, hs))

def PSW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +s: String, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool},
    +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat}, +hB: {Nat.is_lt(Nat.add(16n, Nat.add(n, Pk.lenn(BL.str_bytes(s)))), Lk.Bd(d)) == True{} : Bool})
    -> PSR(d, t, s, p, U32.shln(1, d), n):
  match s:
    case SNil{}:
      ({==}, (h, WFR(d, t, Pk.q4(n))))
    case SCon{Chr{+c}, +r}:
      +lr = Pk.lenn(BL.str_bytes(r))
      +hB0 = H1(16n, n, 1n+lr, Lk.Bd(d), hB)
      +hB1 = Nt.lt.rw(Nat.add(16n, Nat.add(1n+n, lr)), Nat.add(16n, Nat.add(n, 1n+lr)), Lk.Bd(d),
        Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(1n+n, lr), Nat.add(n, 1n+lr), Equal.sym(Nat, Nat.add(n, 1n+lr), 1n+Nat.add(n, lr), Arr.C4.Nat.add_succ(n, lr))), hB)
      PSK(d, hd, h2, c, r, t, p, n, hP, hB, PBW(d, hd, h2, t, h, p, n, hP, hB0, c),
        t1 => h1 => hP1 => PSW(d, hd, h2, r, t1, h1, (p + 1 : U32), 1n+n, hP1, hB1))

# Extensionality: a packed list read the same as rc below |rc|
# -------------------------------------------------------------

# the reads of a packed list below n, the last first
def SPL(+acc: List<&2, U32>, n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+(+k):
      Con{Pk.Sp(acc, k), SPL(acc, k)}

def SA(+acc: List<&2, U32>, +rc: List<&2, U32>, +n: Nat) -> Type:
  {SPL(acc, n) == SPL(rc, n) : List<&2, U32>}

def ANDL(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def ANDR(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def NZ(-A: Type, +n: Nat, e: {0n == 1n+n : Nat}) -> A:
  Arr.AR.nz.clash(A, n, e)

# Sp of Con{a, r} at j below |r| is r's
def SPT(+a: U32, +r: List<&2, U32>, +j: Nat, +hj: {Nat.is_lt(j, Pk.lenn(r)) == True{} : Bool}) -> {Pk.Sp(Con{a, r}, j) == Pk.Sp(r, j) : U32}:
  Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.and(a, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), False{}, Lk.lt.ne(j, Pk.lenn(r), hj))

# and at |r| its head
def SPH(+a: U32, +r: List<&2, U32>, +j: Nat, +e: {j == Pk.lenn(r) : Nat}) -> {Pk.Sp(Con{a, r}, j) == U32.and(a, 255) : U32}:
  Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.and(a, 255), Pk.Sp(r, j)), Nat.is_eq(j, Pk.lenn(r)), True{},
    Equal.trans(Bool, Nat.is_eq(j, Pk.lenn(r)), Nat.is_eq(Pk.lenn(r), Pk.lenn(r)), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, Pk.lenn(r)), j, Pk.lenn(r), e), Pk.eq.refl(Pk.lenn(r))))

# below |r| the reads of Con{a, r} are r's
def SPLT(+a: U32, +r: List<&2, U32>, m: Nat, +hm: {Nat.is_lt(m, 1n+Pk.lenn(r)) == True{} : Bool}) -> {SPL(Con{a, r}, m) == SPL(r, m) : List<&2, U32>}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +hk = Nt.lt.le(1n+k, k, Pk.lenn(r), Lk.lt.self(k), hm)
      EQK(Pk.Sp(Con{a, r}, k), SPL(Con{a, r}, k), Pk.Sp(r, k), SPL(r, k), SPT(a, r, k, hk), SPLT(a, r, k, Nt.lt.succ(k, Pk.lenn(r), hk)))

def EQL(acc: List<&2, U32>, rc: List<&2, U32>, +hl: {Pk.lenn(acc) == Pk.lenn(rc) : Nat}, +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hr: {BL.bytes_ok(rc) == True{} : Bool},
    +s: {SPL(acc, Pk.lenn(rc)) == SPL(rc, Pk.lenn(rc)) : List<&2, U32>}) -> {acc == rc : List<&2, U32>}:
  match acc, rc:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{+b, +q}:
      NZ({Nil{} == Con{b, q} : List<&2, U32>}, Pk.lenn(q), hl)
    case Con{+a, +r}, Nil{}:
      NZ({Con{a, r} == Nil{} : List<&2, U32>}, Pk.lenn(r), Equal.sym(Nat, 1n+Pk.lenn(r), 0n, hl))
    case Con{+a, +r}, Con{+b, +q}:
      +K = Pk.lenn(q)
      +hl2 = Equal.cong(Nat, Nat, z => Arr.V.Pred(z), 1n+Pk.lenn(r), 1n+K, hl)
      +sh = Equal.cong(List<&2, U32>, U32, l => HD0(l), SPL(Con{a, r}, 1n+K), SPL(Con{b, q}, 1n+K), s)
      +st = Equal.cong(List<&2, U32>, List<&2, U32>, l => TL0(l), SPL(Con{a, r}, 1n+K), SPL(Con{b, q}, 1n+K), s)
      +hh = Equal.trans(U32, U32.and(a, 255), Pk.Sp(Con{a, r}, K), U32.and(b, 255),
        Equal.sym(U32, Pk.Sp(Con{a, r}, K), U32.and(a, 255), SPH(a, r, K, Equal.sym(Nat, Pk.lenn(r), K, hl2))),
        Equal.trans(U32, Pk.Sp(Con{a, r}, K), Pk.Sp(Con{b, q}, K), U32.and(b, 255), sh, SPH(b, q, K, {==})))
      +ea = Equal.trans(U32, a, U32.and(a, 255), b, Equal.sym(U32, U32.and(a, 255), a, Nt.M255(a, ANDL(U32.is_lt(a, 256), BL.bytes_ok(r), ha))),
        Equal.trans(U32, U32.and(a, 255), U32.and(b, 255), b, hh, Nt.M255(b, ANDL(U32.is_lt(b, 256), BL.bytes_ok(q), hr))))
      +hKr = Nt.le.rw(K, Pk.lenn(r), Pk.lenn(r), Equal.sym(Nat, Pk.lenn(r), K, hl2), Nt.le.refl(Pk.lenn(r)))
      +s2 = Equal.trans(List<&2, U32>, SPL(r, K), SPL(Con{a, r}, K), SPL(q, K), Equal.sym(List<&2, U32>, SPL(Con{a, r}, K), SPL(r, K), SPLT(a, r, K, hKr)),
        Equal.trans(List<&2, U32>, SPL(Con{a, r}, K), SPL(Con{b, q}, K), SPL(q, K), st, SPLT(b, q, K, Nt.le.refl(K))))
      EQK(a, r, b, q, ea, EQL(r, q, hl2, ANDR(U32.is_lt(a, 256), BL.bytes_ok(r), ha), ANDR(U32.is_lt(b, 256), BL.bytes_ok(q), hr), s2))

def RAPP(acc: List<&2, U32>, -out: List<&2, U32>, -Y: List<&2, U32>) -> {Lk.rev_onto(List.append(&2, U32, acc, out), Y) == Lk.rev_onto(out, Lk.rev_onto(acc, Y)) : List<&2, U32>}:
  match acc:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RAPP(t, out, Con{h, Y})

def EXR(+acc: List<&2, U32>, +rc: List<&2, U32>) -> Type:
  Sigma<&1, &1, List<&2, U32>, xs => {acc == Lk.rev_onto(xs, rc) : List<&2, U32>}>

# the Con step: Con{b, rev_onto(xs, rc)} is rev_onto(xs ++ [b], rc)
def EXC(+b: U32, +r: List<&2, U32>, +rc: List<&2, U32>, x: EXR(r, rc)) -> EXR(Con{b, r}, rc):
  match x:
    case (+xs, +e):
      (List.append(&2, U32, xs, [b]),
       Equal.trans(List<&2, U32>, Con{b, r}, Con{b, Lk.rev_onto(xs, rc)}, Lk.rev_onto(List.append(&2, U32, xs, [b]), rc),
         Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{b, z}, r, Lk.rev_onto(xs, rc), e),
         Equal.sym(List<&2, U32>, Lk.rev_onto(List.append(&2, U32, xs, [b]), rc), Con{b, Lk.rev_onto(xs, rc)}, RAPP(xs, [b], rc))))

# c says whether the lengths are equal: equal -> EQL; else one more byte on top
def EXT(acc: List<&2, U32>, +rc: List<&2, U32>, c: Bool, +ec: {Nat.is_eq(Pk.lenn(acc), Pk.lenn(rc)) == c : Bool},
    +hk: {Nat.is_lt(Pk.lenn(acc), Pk.lenn(rc)) == False{} : Bool},
    +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hr: {BL.bytes_ok(rc) == True{} : Bool}, +s: {SPL(acc, Pk.lenn(rc)) == SPL(rc, Pk.lenn(rc)) : List<&2, U32>}) -> EXR(acc, rc):
  match acc, c:
    case Nil{}, True{}:
      ([], EQL(Nil{}, rc, Pk.eq.true(0n, Pk.lenn(rc), ec), ha, hr, s))
    case Con{+b, +r}, True{}:
      ([], EQL(Con{b, r}, rc, Pk.eq.true(1n+Pk.lenn(r), Pk.lenn(rc), ec), ha, hr, s))
    case Nil{}, False{}:
      +z = Arr.AR.lt1.k(Pk.lenn(rc), Nt.ge.lt(0n, Pk.lenn(rc), hk))
      Arr.C1.Bool.clash.tf(EXR(Nil{}, rc), Equal.trans(Bool, True{}, Nat.is_eq(0n, Pk.lenn(rc)), False{}, Equal.cong(Nat, Bool, w => Nat.is_eq(0n, w), 0n, Pk.lenn(rc), Equal.sym(Nat, Pk.lenn(rc), 0n, z)), ec))
    case Con{+b, r}, False{}:
      +hg = GEN(Pk.lenn(r), Pk.lenn(rc), hk, ec)
      EXC(b, r, rc, EXT(r, rc, Nat.is_eq(Pk.lenn(r), Pk.lenn(rc)), {==}, hg, ANDR(U32.is_lt(b, 256), BL.bytes_ok(r), ha), hr,
        Equal.trans(List<&2, U32>, SPL(r, Pk.lenn(rc)), SPL(Con{b, r}, Pk.lenn(rc)), SPL(rc, Pk.lenn(rc)),
          Equal.sym(List<&2, U32>, SPL(Con{b, r}, Pk.lenn(rc)), SPL(r, Pk.lenn(rc)), SPLT(b, r, Pk.lenn(rc), Nt.ge.lt(Pk.lenn(r), Pk.lenn(rc), hg))), s)))

# Words to bytes: a frame below n words fixes the bytes below 4 n
# ---------------------------------------------------------------

# byte r of word w (M.byte_at's reading)
def BY(+w: U32, +r: Nat) -> U32:
  U32.and(U32.shrn(w, U32.to_nat(U32.shln(Pk.c4(r), 3n))), 255)

# the bytes of a word list, the last first (each word's top byte first)
def WB(ws: List<&2, U32>) -> List<&2, U32>:
  match ws:
    case Nil{}:
      []
    case Con{+w, r}:
      Con{BY(w, 3n), Con{BY(w, 2n), Con{BY(w, 1n), Con{BY(w, 0n), WB(r)}}}}

# the bytes of t below m, the last first
def MBL(+d: Nat, +t: Arr.D.BT, m: Nat) -> List<&2, U32>:
  match m:
    case 0n:
      []
    case 1n+(+k):
      Con{Pk.M.byte(d, t, k), MBL(d, t, k)}

def MBY(+d: Nat, +t: Arr.D.BT, +k: Nat, +j: Nat, +r: Nat, +eq: {Pk.q4(j) == k : Nat}, +er: {Pk.r4(j) == r : Nat}) -> {BY(Arr.AR.A.at(d, t, k), r) == Pk.M.byte(d, t, j) : U32}:
  Equal.trans(U32, BY(Arr.AR.A.at(d, t, k), r), BY(Arr.AR.A.at(d, t, Pk.q4(j)), r), BY(Arr.AR.A.at(d, t, Pk.q4(j)), Pk.r4(j)),
    Equal.cong(Nat, U32, z => BY(Arr.AR.A.at(d, t, z), r), k, Pk.q4(j), Equal.sym(Nat, Pk.q4(j), k, eq)),
    Equal.cong(Nat, U32, z => BY(Arr.AR.A.at(d, t, Pk.q4(j)), z), r, Pk.r4(j), Equal.sym(Nat, Pk.r4(j), r, er)))

def WBM(+d: Nat, +t: Arr.D.BT, n: Nat) -> {WB(WL(d, t, n)) == MBL(d, t, Nat.double(Nat.double(n))) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      +X = Nat.double(Nat.double(k))
      +w = Arr.AR.A.at(d, t, k)
      EQK(BY(w, 3n), Con{BY(w, 2n), Con{BY(w, 1n), Con{BY(w, 0n), WB(WL(d, t, k))}}}, Pk.M.byte(d, t, 3n+X), Con{Pk.M.byte(d, t, 2n+X), Con{Pk.M.byte(d, t, 1n+X), Con{Pk.M.byte(d, t, X), MBL(d, t, X)}}},
        MBY(d, t, k, 3n+X, 3n, Pk.q4.c3(k), Pk.r4.c3(k)),
        EQK(BY(w, 2n), Con{BY(w, 1n), Con{BY(w, 0n), WB(WL(d, t, k))}}, Pk.M.byte(d, t, 2n+X), Con{Pk.M.byte(d, t, 1n+X), Con{Pk.M.byte(d, t, X), MBL(d, t, X)}},
          MBY(d, t, k, 2n+X, 2n, Pk.q4.c2(k), Pk.r4.c2(k)),
          EQK(BY(w, 1n), Con{BY(w, 0n), WB(WL(d, t, k))}, Pk.M.byte(d, t, 1n+X), Con{Pk.M.byte(d, t, X), MBL(d, t, X)},
            MBY(d, t, k, 1n+X, 1n, Pk.q4.c1(k), Pk.r4.c1(k)),
            EQK(BY(w, 0n), WB(WL(d, t, k)), Pk.M.byte(d, t, X), MBL(d, t, X),
              MBY(d, t, k, X, 0n, Pk.q4.c0(k), Pk.r4.c0(k)), WBM(d, t, k)))))

# a packed list's bytes below m are its reads
def MSP(+d: Nat, +acc: List<&2, U32>, m: Nat, +hm: {Nat.is_lt(m, 1n+Lk.Bd(d)) == True{} : Bool}, +hl: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(d)) == True{} : Bool})
    -> {MBL(d, Pk.packr(d, acc), m) == SPL(acc, m) : List<&2, U32>}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      +hk = Nt.lt.le(1n+k, k, Lk.Bd(d), Lk.lt.self(k), hm)
      EQK(Pk.M.byte(d, Pk.packr(d, acc), k), MBL(d, Pk.packr(d, acc), k), Pk.Sp(acc, k), SPL(acc, k),
        Pk.Read(d, acc, k, Pk.q4.lt(k, Arr.AR.P2(d), hk), hl), MSP(d, acc, k, Nt.lt.succ(k, Lk.Bd(d), hk), hl))

# F2: the words of packr(d, acc) below N are packr(d, rc)'s, 4 N = |rc| <= |acc|:
# acc holds rc at its bottom
def F2(+d: Nat, +acc: List<&2, U32>, +rc: List<&2, U32>, +N: Nat,
    +hw: {WL(d, Pk.packr(d, acc), N) == WL(d, Pk.packr(d, rc), N) : List<&2, U32>},
    +hN: {Nat.double(Nat.double(N)) == Pk.lenn(rc) : Nat}, +hk: {Nat.is_lt(Pk.lenn(acc), Pk.lenn(rc)) == False{} : Bool},
    +hla: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(d)) == True{} : Bool}, +hlr: {Nat.is_lt(Pk.lenn(rc), Lk.Bd(d)) == True{} : Bool},
    +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hr: {BL.bytes_ok(rc) == True{} : Bool}) -> EXR(acc, rc):
  +K = Pk.lenn(rc)
  +M = Nat.double(Nat.double(N))
  +pa = Pk.packr(d, acc)
  +pr = Pk.packr(d, rc)
  +hK = Nt.lt.succ(K, Lk.Bd(d), hlr)
  +m = Equal.trans(List<&2, U32>, MBL(d, pa, K), MBL(d, pa, M), MBL(d, pr, K),
    Equal.cong(Nat, List<&2, U32>, z => MBL(d, pa, z), K, M, Equal.sym(Nat, M, K, hN)),
    Equal.trans(List<&2, U32>, MBL(d, pa, M), WB(WL(d, pa, N)), MBL(d, pr, K), Equal.sym(List<&2, U32>, WB(WL(d, pa, N)), MBL(d, pa, M), WBM(d, pa, N)),
      Equal.trans(List<&2, U32>, WB(WL(d, pa, N)), WB(WL(d, pr, N)), MBL(d, pr, K), Equal.cong(List<&2, U32>, List<&2, U32>, l => WB(l), WL(d, pa, N), WL(d, pr, N), hw),
        Equal.trans(List<&2, U32>, WB(WL(d, pr, N)), MBL(d, pr, M), MBL(d, pr, K), WBM(d, pr, N), Equal.cong(Nat, List<&2, U32>, z => MBL(d, pr, z), M, K, hN)))))
  +s = Equal.trans(List<&2, U32>, SPL(acc, K), MBL(d, pa, K), SPL(rc, K), Equal.sym(List<&2, U32>, MBL(d, pa, K), SPL(acc, K), MSP(d, acc, K, hK, hla)),
    Equal.trans(List<&2, U32>, MBL(d, pa, K), MBL(d, pr, K), SPL(rc, K), m, MSP(d, rc, K, hK, hlr)))
  EXT(acc, rc, Nat.is_eq(Pk.lenn(acc), K), {==}, hk, ha, hr, s)

# The array mirror is injective: equal arrays have equal trees (the
# image's batch out shows its array; the twin's frame is on its tree)
# -------------------------------------------------------------------

def ISL(a: Array<U32>) -> Bool:
  match a:
    case ALeaf{x}:
      True{}
    case ANode{l, r}:
      False{}

def ALV(a: Array<U32>) -> U32:
  match a:
    case ALeaf{x}:
      x
    case ANode{l, r}:
      0

def ALL(a: Array<U32>) -> Array<U32>:
  match a:
    case ALeaf{x}:
      ALeaf{0}
    case ANode{l, r}:
      l

def ALR(a: Array<U32>) -> Array<U32>:
  match a:
    case ALeaf{x}:
      ALeaf{0}
    case ANode{l, r}:
      r

def TINJ(t1: Arr.D.BT, t2: Arr.D.BT, +e: {Arr.AR.toArr(t1) == Arr.AR.toArr(t2) : Array<U32>}) -> {t1 == t2 : Arr.D.BT}:
  match t1, t2:
    case Arr.BTL{+x}, Arr.BTL{+y}:
      Equal.cong(U32, Arr.D.BT, z => Arr.BTL{z}, x, y, Equal.cong(Array<U32>, U32, a => ALV(a), ALeaf{x}, ALeaf{y}, e))
    case Arr.BTL{+x}, Arr.BTN{+l, +r}:
      Arr.C1.Bool.clash.tf({Arr.BTL{x} == Arr.BTN{l, r} : Arr.D.BT}, Equal.cong(Array<U32>, Bool, a => ISL(a), ALeaf{x}, ANode{Arr.AR.toArr(l), Arr.AR.toArr(r)}, e))
    case Arr.BTN{+l, +r}, Arr.BTL{+x}:
      Arr.C1.Bool.clash.ft({Arr.BTN{l, r} == Arr.BTL{x} : Arr.D.BT}, Equal.cong(Array<U32>, Bool, a => ISL(a), ANode{Arr.AR.toArr(l), Arr.AR.toArr(r)}, ALeaf{x}, e))
    case Arr.BTN{+l1, +r1}, Arr.BTN{+l2, +r2}:
      +el = TINJ(l1, l2, Equal.cong(Array<U32>, Array<U32>, a => ALL(a), ANode{Arr.AR.toArr(l1), Arr.AR.toArr(r1)}, ANode{Arr.AR.toArr(l2), Arr.AR.toArr(r2)}, e))
      +er = TINJ(r1, r2, Equal.cong(Array<U32>, Array<U32>, a => ALR(a), ANode{Arr.AR.toArr(l1), Arr.AR.toArr(r1)}, ANode{Arr.AR.toArr(l2), Arr.AR.toArr(r2)}, e))
      Equal.trans(Arr.D.BT, Arr.BTN{l1, r1}, Arr.BTN{l2, r1}, Arr.BTN{l2, r2}, Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{z, r1}, l1, l2, el), Equal.cong(Arr.D.BT, Arr.D.BT, z => Arr.BTN{l2, z}, r1, r2, er))

# a frame moves along equal arrays
def WFA(+d: Nat, +t: Arr.D.BT, +t1: Arr.D.BT, +t0: Arr.D.BT, +n: Nat, +e: {Arr.AR.toArr(t) == Arr.AR.toArr(t1) : Array<U32>},
    +h: {WL(d, t1, n) == WL(d, t0, n) : List<&2, U32>}) -> {WL(d, t, n) == WL(d, t0, n) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, WL(d, t, n), WL(d, t1, n), WL(d, t0, n), Equal.cong(Arr.D.BT, List<&2, U32>, z => WL(d, z, n), t, t1, TINJ(t, t1, e)), h)
