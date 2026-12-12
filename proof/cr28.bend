# tar_dies phase 3: the fill's potential, part 1. fq(src, pos) = pos +
# 2 rem(src) (cr27's rem): a byte moved from the source to the batch
# lowers it by one. FR(cf, F0, f0, .., lo): what a fill's result keeps
# against the potential F0 and the fuel f0 it started from (CfNeed:
# strictly below F0; CfScan / CfFull: at most F0; positions <= L, the
# limit; fuel spent <= 2; CfFull's batch-end fact bend: done, full, a head
# that does not fit, or no fuel). MV1/MV1s/FQLE/FQLT: the Nat moves.
# FND: the data case of cf_go (one read of take >= 1 bytes) gives FR.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/proof/br3.bend as R3
import ../../bend2-libs/ustar/proof/bs9.bend as B9
import ../../bend2-libs/ustar/proof/bs10.bend as B10
import ./cr23.bend as C23
import ./cr27.bend as C27

# Potential and facts
# -------------------

def fq(src: Tar.Cs, +pos: U32) -> Nat:
  Nat.add(U32.to_nat(pos), Nat.double(C27.rem(src)))

# a source's own facts: a head's len is its string's, at most H; data not
# yet at its end
def sinv(src: Tar.Cs, +H: Nat) -> Bool:
  match src:
    case Tar.CsHead{+h, +len, fd, size, path}:
      Bool.and(Nat.is_eq(U32.to_nat(len), String.length(h)), Nat.is_lt(U32.to_nat(len), 1n+H))
    case Tar.CsData{fd, +size, +at, path}:
      Nat.is_lt(U64.to_nat(at), U64.to_nat(size))
    case _:
      True{}

# a head that does not fit before L
def hover(src: Tar.Cs, +P: Nat, +L: Nat) -> Bool:
  match src:
    case Tar.CsHead{h, +len, fd, size, path}:
      Nat.is_lt(L, Nat.add(P, U32.to_nat(len)))
    case _:
      False{}

# why a batch ended: the stream done, the batch full, a head over, no fuel
def bend(done: Bool, src: Tar.Cs, +P: Nat, +L: Nat, +f0: Nat) -> Bool:
  Bool.or(done, Bool.or(Nat.is_eq(P, L), Bool.or(hover(src, P, L), Nat.is_lt(f0, 2n))))

# the zero-block phase: once in it, a fill stays in it
def zim(src: Tar.Cs, +z0: Bool) -> Bool:
  match src:
    case Tar.CsZero{left}:
      True{}
    case Tar.CsDone{}:
      True{}
    case _:
      Bool.not(z0)

# a read's source after it: a pad, or data with more False
def rsh(+more: Bool, src: Tar.Cs) -> Bool:
  match src:
    case Tar.CsPad{left}:
      True{}
    case Tar.CsData{fd, size, at, path}:
      Bool.not(more)
    case _:
      False{}

# FR(cf, F0, f0, c, z0, L, H, lo): f0 the fill's starting fuel, c its
# data allowance (2 from a head, 1 from data, 0 else: a read's fuel is at
# least f0 - c), z0 whether it started in the zero blocks, lo a lower
# bound of its starting position (positions only grow)
def FR(cf: Tar.Cf, +F0: Nat, +f0: Nat, +c: Nat, +z0: Bool, +L: Nat, +H: Nat, +lo: Nat) -> Type:
  match cf:
    case Tar.CfNeed{+fuel, +more, s, fd, at, a, start, n, cap, +pos, path}:
      Sigma<&1, &1, {Nat.is_lt(fq(s, pos), F0) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pos), 1n+L) == True{} : Bool}, _ =>
      Sigma<&1, &1, {more == Nat.is_lt(U32.to_nat(pos), L) : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(f0, 1n+Nat.add(c, fuel)) == True{} : Bool}, _ =>
      Sigma<&1, &1, {sinv(s, H) == True{} : Bool}, _ =>
      Sigma<&1, &1, {rsh(more, s) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Bool.not(z0) == True{} : Bool}, _ =>
      {Nat.is_lt(lo, 1n+U32.to_nat(pos)) == True{} : Bool}>>>>>>>
    case Tar.CfScan{+fuel, ob}:
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(C27.spos(ob)), 1n+F0) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(C27.spos(ob)), L) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(f0, 3n+fuel) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Bool.not(z0) == True{} : Bool}, _ =>
      {Nat.is_lt(lo, 1n+U32.to_nat(C27.spos(ob))) == True{} : Bool}>>>>
    case Tar.CfFull{s, ob, done}:
      Sigma<&1, &1, {Nat.is_lt(fq(s, C27.spos(ob)), 1n+F0) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(C27.spos(ob)), 1n+L) == True{} : Bool}, _ =>
      Sigma<&1, &1, {sinv(s, H) == True{} : Bool}, _ =>
      Sigma<&1, &1, {bend(done, s, U32.to_nat(C27.spos(ob)), L, f0) == True{} : Bool}, _ =>
      Sigma<&1, &1, {zim(s, z0) == True{} : Bool}, _ =>
      {Nat.is_lt(lo, 1n+U32.to_nat(C27.spos(ob))) == True{} : Bool}>>>>>

# Nat moves
# ---------

def DLE(r: Nat) -> {Nat.is_lt(r, 1n+Nat.double(r)) == True{} : Bool}:
  match r:
    case 0n:
      {==}
    case 1n+(+q):
      Nt.le.trans(q, Nat.double(q), 1n+Nat.double(q), DLE(q), Nt.lt.le1(Nat.double(q), 1n+Nat.double(q), Nt.lt.self(Nat.double(q))))

def DLT(t: Nat, r: Nat, h: {Nat.is_lt(t, 1n+r) == True{} : Bool}, ht: {Nat.is_lt(0n, t) == True{} : Bool}) -> {Nat.is_lt(t, Nat.double(r)) == True{} : Bool}:
  match t, r:
    case 0n, +r:
      Nt.clash.ft({Nat.is_lt(0n, Nat.double(r)) == True{} : Bool}, ht)
    case 1n+t0, 0n:
      Nt.clash.ft({Nat.is_lt(1n+t0, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(t0, 0n), True{}, Equal.sym(Bool, Nat.is_lt(t0, 0n), False{}, Pk.lt0(t0)), h))
    case 1n+(+t0), 1n+(+r0):
      Nt.le.trans(t0, r0, Nat.double(r0), h, DLE(r0))

# r' + t <= r: 2r' + t <= 2r
def MV1(r1: Nat, +t: Nat, r: Nat, h: {Nat.is_lt(Nat.add(r1, t), 1n+r) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.double(r1), t), 1n+Nat.double(r)) == True{} : Bool}:
  match r1, r:
    case 0n, +r:
      Nt.le.trans(t, r, Nat.double(r), h, DLE(r))
    case 1n+a, 0n:
      Nt.clash.ft({Nat.is_lt(Nat.add(Nat.double(1n+a), t), 1n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(a, t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(a, t), 0n), False{}, Pk.lt0(Nat.add(a, t))), h))
    case 1n+a, 1n+b:
      MV1(a, t, b, h)

# and strictly when t >= 1
def MV1s(r1: Nat, +t: Nat, r: Nat, h: {Nat.is_lt(Nat.add(r1, t), 1n+r) == True{} : Bool}, +ht: {Nat.is_lt(0n, t) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.double(r1), t), Nat.double(r)) == True{} : Bool}:
  match r1, r:
    case 0n, +r:
      DLT(t, r, h, ht)
    case 1n+a, 0n:
      Nt.clash.ft({Nat.is_lt(Nat.add(Nat.double(1n+a), t), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(a, t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(a, t), 0n), False{}, Pk.lt0(Nat.add(a, t))), h))
    case 1n+a, 1n+b:
      MV1s(a, t, b, h, ht)

def FQE(+P: Nat, +t: Nat, +d: Nat) -> {Nat.add(Nat.add(P, t), d) == Nat.add(P, Nat.add(d, t)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(P, t), d), Nat.add(P, Nat.add(t, d)), Nat.add(P, Nat.add(d, t)), Arr.C4.Nat.add_assoc(P, t, d), Equal.cong(Nat, Nat, z => Nat.add(P, z), Nat.add(t, d), Nat.add(d, t), Nt.add.comm(t, d)))

# the potential after t bytes moved: (P + t) + 2r' <= P + 2r
def FQLE(+P: Nat, +t: Nat, +r1: Nat, +r: Nat, +h: {Nat.is_lt(Nat.add(r1, t), 1n+r) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(P, t), Nat.double(r1)), 1n+Nat.add(P, Nat.double(r))) == True{} : Bool}:
  Nt.le.rw(Nat.add(Nat.add(P, t), Nat.double(r1)), Nat.add(P, Nat.add(Nat.double(r1), t)), Nat.add(P, Nat.double(r)), FQE(P, t, Nat.double(r1)),
    C23.LEADD(P, Nat.add(Nat.double(r1), t), Nat.double(r), MV1(r1, t, r, h)))

def FQLT(+P: Nat, +t: Nat, +r1: Nat, +r: Nat, +h: {Nat.is_lt(Nat.add(r1, t), 1n+r) == True{} : Bool}, +ht: {Nat.is_lt(0n, t) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(P, t), Nat.double(r1)), Nat.add(P, Nat.double(r))) == True{} : Bool}:
  Nt.lt.rw(Nat.add(Nat.add(P, t), Nat.double(r1)), Nat.add(P, Nat.add(Nat.double(r1), t)), Nat.add(P, Nat.double(r)), FQE(P, t, Nat.double(r1)),
    Nt.lt.addl(P, Nat.add(Nat.double(r1), t), Nat.double(r), MV1s(r1, t, r, h, ht)))

# Nat facts
# ---------

def LTLE(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+p, 0n:
      Nt.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+p, 0n), True{}, {==}, h))
    case 1n+p, 1n+q:
      LTLE(p, q, h)

def LENE(a: Nat, b: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a, b:
    case 0n, 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h2))
    case 0n, 1n+q:
      {==}
    case 1n+p, 0n:
      Nt.clash.ft({Nat.is_lt(1n+p, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Pk.lt0(p)), h1))
    case 1n+p, 1n+q:
      LENE(p, q, h1, h2)

def MIN1(a: Nat, b: Nat, ha: {Nat.is_lt(0n, a) == True{} : Bool}, hb: {Nat.is_lt(0n, b) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.min(a, b)) == True{} : Bool}:
  match a, b:
    case 0n, b:
      Nt.clash.ft({Nat.is_lt(0n, Nat.min(0n, b)) == True{} : Bool}, ha)
    case 1n+p, 0n:
      Nt.clash.ft({Nat.is_lt(0n, Nat.min(1n+p, 0n)) == True{} : Bool}, hb)
    case 1n+p, 1n+q:
      {==}

def MINR(+a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      MINR(p, q)

# x - (a + t) + t == x - a when a + t <= x
def SUBT(x: Nat, a: Nat, +t: Nat, h: {Nat.is_lt(Nat.add(a, t), 1n+x) == True{} : Bool}) -> {Nat.add(Nat.sub(x, Nat.add(a, t)), t) == Nat.sub(x, a) : Nat}:
  match x, a:
    case +x, 0n:
      Equal.trans(Nat, Nat.add(Nat.sub(x, t), t), Nat.add(t, Nat.sub(x, t)), x, Nt.add.comm(Nat.sub(x, t), t), C23.ADDSUB(t, x, h))
    case 0n, 1n+p:
      Nt.clash.ft({Nat.add(Nat.sub(0n, Nat.add(1n+p, t)), t) == Nat.sub(0n, 1n+p) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.add(p, t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(p, t), 0n), False{}, Pk.lt0(Nat.add(p, t))), h))
    case 1n+(+q), 1n+(+p):
      SUBT(q, p, t, h)

def SUB0(x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

def SUBK(a: Nat, +t: Nat) -> {Nat.sub(Nat.add(a, t), a) == t : Nat}:
  match a:
    case 0n:
      SUB0(t)
    case 1n+p:
      SUBK(p, t)

def EQN(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a, b:
    case 0n, 0n:
      {==}
    case 0n, 1n+q:
      Nt.clash.ft({0n == 1n+q : Nat}, h)
    case 1n+p, 0n:
      Nt.clash.ft({1n+p == 0n : Nat}, h)
    case 1n+(+p), 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q, EQN(p, q, h))

def EQLE(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  Nt.le.rw(a, b, b, e, Nt.le.refl(b))

def EQR(x: Nat) -> {Nat.is_eq(x, x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      EQR(p)

# P + T < L: T < L - P
def LTSUB(P: Nat, +T: Nat, L: Nat, h: {Nat.is_lt(Nat.add(P, T), L) == True{} : Bool}) -> {Nat.is_lt(T, Nat.sub(L, P)) == True{} : Bool}:
  match P, L:
    case 0n, +L:
      %Equal.sym(Nat, Nat.sub(L, 0n), L, SUB0(L)) : {Nat.is_lt(T, _) == True{} : Bool}
      h
    case 1n+p, 0n:
      Nt.clash.ft({Nat.is_lt(T, Nat.sub(0n, 1n+p)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(1n+Nat.add(p, T), 0n), True{}, {==}, h))
    case 1n+p, 1n+l:
      LTSUB(p, T, l, h)

# min(a, b) < b: min(a, b) == a
def MINA(a: Nat, b: Nat, h: {Nat.is_lt(Nat.min(a, b), b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a, b:
    case 0n, +b:
      {==}
    case 1n+p, 0n:
      Nt.clash.ft({Nat.min(1n+p, 0n) == 1n+p : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(0n, 0n), True{}, {==}, h))
    case 1n+(+p), 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, q), p, MINA(p, q, h))

# data not at its end after the read: the batch is full (more False)
def RSHF(b: Bool, +P: Nat, +T: Nat, +L: Nat, +X: Nat, +A: Nat, +hb: {Nat.is_lt(Nat.add(P, T), L) == b : Bool}, +hc: {Nat.is_eq(Nat.add(A, T), X) == False{} : Bool},
    +eT: {T == Nat.min(Nat.sub(X, A), Nat.sub(L, P)) : Nat}, +hAX: {Nat.is_lt(A, 1n+X) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h1 = LTSUB(P, T, L, hb)
      +h2 = Nt.lt.rw(Nat.min(Nat.sub(X, A), Nat.sub(L, P)), T, Nat.sub(L, P), Equal.sym(Nat, T, Nat.min(Nat.sub(X, A), Nat.sub(L, P)), eT), h1)
      +eTA = Equal.trans(Nat, T, Nat.min(Nat.sub(X, A), Nat.sub(L, P)), Nat.sub(X, A), eT, MINA(Nat.sub(X, A), Nat.sub(L, P), h2))
      +eS = Equal.trans(Nat, Nat.add(A, T), Nat.add(A, Nat.sub(X, A)), X, Equal.cong(Nat, Nat, z => Nat.add(A, z), T, Nat.sub(X, A), eTA), C23.ADDSUB(A, X, hAX))
      Nt.clash.ft({Bool.not(True{}) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(Nat.add(A, T), X), True{}, Equal.sym(Bool, Nat.is_eq(Nat.add(A, T), X), False{}, hc),
        Equal.trans(Bool, Nat.is_eq(Nat.add(A, T), X), Nat.is_eq(X, X), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X), Nat.add(A, T), X, eS), EQR(X))))

def RSHD(cb: Bool, +fd: U32, +size: U64.U64, +na: U64.U64, +path: String, +np: U32, +limit: U32, +P: Nat, +T: Nat, +X: Nat, +A: Nat,
    +hc: {Nat.is_eq(Nat.add(A, T), X) == cb : Bool}, +enp: {U32.to_nat(np) == Nat.add(P, T) : Nat}, +eT: {T == Nat.min(Nat.sub(X, A), Nat.sub(U32.to_nat(limit), P)) : Nat}, +hAX: {Nat.is_lt(A, 1n+X) == True{} : Bool})
    -> {rsh(U32.is_lt(np, limit), Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})) == True{} : Bool}:
  match cb:
    case True{}:
      {==}
    case False{}:
      +e1 = Equal.trans(Bool, U32.is_lt(np, limit), Nat.is_lt(U32.to_nat(np), U32.to_nat(limit)), Nat.is_lt(Nat.add(P, T), U32.to_nat(limit)), R3.ULT(np, limit), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(limit)), U32.to_nat(np), Nat.add(P, T), enp))
      RSHF(U32.is_lt(np, limit), P, T, U32.to_nat(limit), X, A, Equal.sym(Bool, U32.is_lt(np, limit), Nat.is_lt(Nat.add(P, T), U32.to_nat(limit)), e1), hc, eT, hAX)

# The data case
# -------------

# the stream after the read: rem' + take == rem
def RMD(c: Bool, +fd: U32, +size: U64.U64, +na: U64.U64, +path: String, +A: Nat, +T: Nat,
    +hna: {U64.to_nat(na) == Nat.add(A, T) : Nat}, +hc: {Nat.is_eq(Nat.add(A, T), U64.to_nat(size)) == c : Bool}, +hx: {Nat.is_lt(Nat.add(A, T), 1n+U64.to_nat(size)) == True{} : Bool})
    -> {Nat.add(C27.rem(Bool.pick(Tar.Cs, c, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})), T) == Nat.add(Nat.sub(U64.to_nat(size), A), U32.to_nat(Ustar.padding(size))) : Nat}:
  match c:
    case True{}:
      +X = U64.to_nat(size)
      +Pd = U32.to_nat(Ustar.padding(size))
      +ex = EQN(Nat.add(A, T), X, hc)
      +es = Equal.trans(Nat, Nat.sub(X, A), Nat.sub(Nat.add(A, T), A), T, Equal.cong(Nat, Nat, z => Nat.sub(z, A), X, Nat.add(A, T), Equal.sym(Nat, Nat.add(A, T), X, ex)), SUBK(A, T))
      Equal.trans(Nat, Nat.add(Pd, T), Nat.add(T, Pd), Nat.add(Nat.sub(X, A), Pd), Nt.add.comm(Pd, T), Equal.cong(Nat, Nat, z => Nat.add(z, Pd), T, Nat.sub(X, A), Equal.sym(Nat, Nat.sub(X, A), T, es)))
    case False{}:
      +X = U64.to_nat(size)
      +Pd = U32.to_nat(Ustar.padding(size))
      +Y = Nat.sub(X, U64.to_nat(na))
      +ey = Equal.cong(Nat, Nat, z => Nat.sub(X, z), U64.to_nat(na), Nat.add(A, T), hna)
      +e1 = Arr.C4.Nat.add_assoc(Y, Pd, T)
      +e2 = Equal.cong(Nat, Nat, z => Nat.add(Y, z), Nat.add(Pd, T), Nat.add(T, Pd), Nt.add.comm(Pd, T))
      +e3 = Equal.sym(Nat, Nat.add(Nat.add(Y, T), Pd), Nat.add(Y, Nat.add(T, Pd)), Arr.C4.Nat.add_assoc(Y, T, Pd))
      +e4 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, T), Pd), Y, Nat.sub(X, Nat.add(A, T)), ey)
      +e5 = Equal.cong(Nat, Nat, z => Nat.add(z, Pd), Nat.add(Nat.sub(X, Nat.add(A, T)), T), Nat.sub(X, A), SUBT(X, A, T, hx))
      Equal.trans(Nat, Nat.add(Nat.add(Y, Pd), T), Nat.add(Y, Nat.add(Pd, T)), Nat.add(Nat.sub(X, A), Pd), e1,
        Equal.trans(Nat, Nat.add(Y, Nat.add(Pd, T)), Nat.add(Y, Nat.add(T, Pd)), Nat.add(Nat.sub(X, A), Pd), e2,
          Equal.trans(Nat, Nat.add(Y, Nat.add(T, Pd)), Nat.add(Nat.add(Y, T), Pd), Nat.add(Nat.sub(X, A), Pd), e3,
            Equal.trans(Nat, Nat.add(Nat.add(Y, T), Pd), Nat.add(Nat.add(Nat.sub(X, Nat.add(A, T)), T), Pd), Nat.add(Nat.sub(X, A), Pd), e4, e5))))

# the data source's fact after the read
def SID(c: Bool, +fd: U32, +size: U64.U64, +na: U64.U64, +path: String, +H: Nat, +N: Nat,
    +hna: {U64.to_nat(na) == N : Nat}, +hc: {Nat.is_eq(N, U64.to_nat(size)) == c : Bool}, +hx: {Nat.is_lt(N, 1n+U64.to_nat(size)) == True{} : Bool})
    -> {sinv(Bool.pick(Tar.Cs, c, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path}), H) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Nt.lt.rw(U64.to_nat(na), N, U64.to_nat(size), hna, LENE(N, U64.to_nat(size), hx, hc))

def SUBPOS(x: Nat, a: Nat, h: {Nat.is_lt(a, x) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(x, a)) == True{} : Bool}:
  match x, a:
    case 0n, a:
      Nt.clash.ft({Nat.is_lt(0n, Nat.sub(0n, a)) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Pk.lt0(a)), h))
    case 1n+q, 0n:
      {==}
    case 1n+q, 1n+p:
      SUBPOS(q, p, h)

# cf_go's data case: a read of take bytes, 1 <= take, the potential
# strictly lower
def FND(+p: Nat, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, -a: Array<U32>, +cap: U32, +pos: U32, +limit: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +H: Nat, +F0: Nat, +f0: Nat, +c: Nat, +z0: Bool, +hz: {Bool.not(z0) == True{} : Bool}, +lo: Nat, +hlo: {Nat.is_lt(lo, 1n+U32.to_nat(pos)) == True{} : Bool},
    +hF: {Nat.is_lt(fq(Tar.CsData{fd, size, at, path}, pos), 1n+F0) == True{} : Bool}, +hP: {Nat.is_lt(U32.to_nat(pos), U32.to_nat(limit)) == True{} : Bool},
    +hL: {Nat.is_lt(U32.to_nat(limit), U) == True{} : Bool}, +hs: {Nat.is_lt(U64.to_nat(at), U64.to_nat(size)) == True{} : Bool}, +hf: {Nat.is_lt(f0, 1n+Nat.add(c, p)) == True{} : Bool})
    -> FR(Tar.CfNeed{p, U32.is_lt((pos + U64.clamp(U64.sub(size, at), (limit - pos : U32)) : U32), limit),
          Bool.pick(Tar.Cs, U64.eq(U64.add_u32(at, U64.clamp(U64.sub(size, at), (limit - pos : U32))), size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, U64.add_u32(at, U64.clamp(U64.sub(size, at), (limit - pos : U32))), path}),
          fd, at, a, pos, U64.clamp(U64.sub(size, at), (limit - pos : U32)), cap, (pos + U64.clamp(U64.sub(size, at), (limit - pos : U32)) : U32), path}, F0, f0, c, z0, U32.to_nat(limit), H, lo):
  +X = U64.to_nat(size)
  +A = U64.to_nat(at)
  +P = U32.to_nat(pos)
  +L = U32.to_nat(limit)
  +Pd = U32.to_nat(Ustar.padding(size))
  +hAX = LTLE(A, X, hs)
  +hPL = LTLE(P, L, hP)
  +eD = UP.SUB(size, at, C23.NLT(A, X, hAX))
  +eR = B10.USUB(limit, pos, L, P, {==}, {==}, C23.NLT(P, L, hPL))
  +tk = U64.clamp(U64.sub(size, at), (limit - pos : U32))
  +T = U32.to_nat(tk)
  +eT = Equal.trans(Nat, T, Nat.min(U64.to_nat(U64.sub(size, at)), U32.to_nat((limit - pos : U32))), Nat.min(Nat.sub(X, A), Nat.sub(L, P)), C23.CLAMP(U64.sub(size, at), (limit - pos : U32)),
    Equal.trans(Nat, Nat.min(U64.to_nat(U64.sub(size, at)), U32.to_nat((limit - pos : U32))), Nat.min(Nat.sub(X, A), U32.to_nat((limit - pos : U32))), Nat.min(Nat.sub(X, A), Nat.sub(L, P)),
      Equal.cong(Nat, Nat, z => Nat.min(z, U32.to_nat((limit - pos : U32))), U64.to_nat(U64.sub(size, at)), Nat.sub(X, A), eD),
      Equal.cong(Nat, Nat, z => Nat.min(Nat.sub(X, A), z), U32.to_nat((limit - pos : U32)), Nat.sub(L, P), eR)))
  +hT1 = Nt.le.rw(T, Nat.min(Nat.sub(X, A), Nat.sub(L, P)), Nat.sub(X, A), eT, C23.MINL(Nat.sub(X, A), Nat.sub(L, P)))
  +hT2 = Nt.le.rw(T, Nat.min(Nat.sub(X, A), Nat.sub(L, P)), Nat.sub(L, P), eT, MINR(Nat.sub(X, A), Nat.sub(L, P)))
  +ht = Nt.lt.sub(0n, 0n, T, {==}, Nt.lt.sub2(0n, T, Nat.min(Nat.sub(X, A), Nat.sub(L, P)), eT, MIN1(Nat.sub(X, A), Nat.sub(L, P), SUBPOS(X, A, hs), SUBPOS(L, P, hP))))
  +hATX = Nt.le.rwb(Nat.add(A, T), Nat.add(A, Nat.sub(X, A)), X, C23.ADDSUB(A, X, hAX), C23.LEADD(A, T, Nat.sub(X, A), hT1))
  +hPTL = Nt.le.rwb(Nat.add(P, T), Nat.add(P, Nat.sub(L, P)), L, C23.ADDSUB(P, L, hPL), C23.LEADD(P, T, Nat.sub(L, P), hT2))
  +na = U64.add_u32(at, tk)
  +np = (pos + tk : U32)
  +ena = UP.ADDU32FIT(at, tk, Nt.le.lt(Nat.add(A, T), X, U64.up(64n, 1n), hATX, UP.VAL(size)))
  +enp = B9.UADD(pos, tk, P, T, {==}, {==}, U, eU, Nt.le.lt(Nat.add(P, T), L, U, hPTL, hL))
  +cb = U64.eq(na, size)
  +hc = Equal.trans(Bool, Nat.is_eq(Nat.add(A, T), X), Nat.is_eq(U64.to_nat(na), X), cb, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X), Nat.add(A, T), U64.to_nat(na), Equal.sym(Nat, U64.to_nat(na), Nat.add(A, T), ena)), Equal.sym(Bool, cb, Nat.is_eq(U64.to_nat(na), X), UP.EQ(na, size)))
  +er = RMD(cb, fd, size, na, path, A, T, ena, hc, hATX)
  +h1a = FQLT(P, T, C27.rem(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})), Nat.add(Nat.sub(X, A), Pd), EQLE(Nat.add(C27.rem(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})), T), Nat.add(Nat.sub(X, A), Pd), er), ht)
  +h1b = Nt.lt.rw(fq(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path}), np), Nat.add(Nat.add(P, T), Nat.double(C27.rem(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})))), Nat.add(P, Nat.double(Nat.add(Nat.sub(X, A), Pd))),
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(C27.rem(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path})))), U32.to_nat(np), Nat.add(P, T), enp), h1a)
  +h1 = Nt.lt.le(Nat.add(P, Nat.double(Nat.add(Nat.sub(X, A), Pd))), fq(Bool.pick(Tar.Cs, cb, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, na, path}), np), F0, h1b, hF)
  +h2 = Nt.le.rw(U32.to_nat(np), Nat.add(P, T), L, enp, hPTL)
  (h1, (h2, (R3.ULT(np, limit), (hf, (SID(cb, fd, size, na, path, H, Nat.add(A, T), ena, hc, hATX), (RSHD(cb, fd, size, na, path, np, limit, P, T, X, A, hc, enp, eT, hAX), (hz, Nt.le.trans(lo, P, U32.to_nat(np), hlo, Nt.le.rwr(U32.to_nat(np), Nat.add(P, T), P, enp, Nt.le.addr(P, T))))))))))
