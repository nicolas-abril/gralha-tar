# tar x of a gzip'd archive FILE (bridge-xfile 5), part 5: the start's
# facts for core's first window of k = clamp(sz, wcap()) bytes (x_size), so
# xf18 FQ0 applies at xf15 FIRST_Z's look.
#   KZI: k <= |z| (sz = |z|).  KK: k <= 2^20 - 16 (wcap is a parameter c with
#   c == 1048560 as a U32: no closed to_nat(wcap()) in a conversion).
#   KB: k = sz exactly, or k > 1056 (c > 1056).  MN: its Nat core.
#   FQ0A: FQ0 over any array equal to the packed first window (xf15's
#   toArr(t1(B, K)) is given to it by the caller's ea).
import Base
import ../core.bend as Tar
import ./xf5.bend as XF5
import ./xf18.bend as XF18
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ./xf2.bend as XF2

# Exported: the first window is at most the file
def KZI(+z: List<&2, U32>, +sz: U64.U64, +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat}, +c: U32)
    -> {Nat.is_lt(Pk.lenn(z), U32.to_nat(U64.clamp(sz, c))) == False{} : Bool}:
  +h = Nt.le.rwb(U32.to_nat(U64.clamp(sz, c)), U64.to_nat(sz), Pk.lenn(z), hS, XF5.CLS(sz, c))
  Nt.le.nlt(U32.to_nat(U64.clamp(sz, c)), Pk.lenn(z), h)

# Exported: the first window fits the reader's input window
def KK(+sz: U64.U64, +c: U32, +ec: {c == (1048576 - 16 : U32) : U32}) -> {U32.is_le(U64.clamp(sz, c), (1048576 - 16 : U32)) == True{} : Bool}:
  +h1 = Nt.le.nlt(U32.to_nat(U64.clamp(sz, c)), U32.to_nat(c), XF5.CLE(sz, c))
  +h2 = Equal.trans(Bool, U32.is_le(U64.clamp(sz, c), c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(U64.clamp(sz, c)))), True{}, Arr.BP.U.le(U64.clamp(sz, c), c),
    Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(U32.to_nat(c), U32.to_nat(U64.clamp(sz, c))), False{}, h1))
  Equal.trans(Bool, U32.is_le(U64.clamp(sz, c), (1048576 - 16 : U32)), U32.is_le(U64.clamp(sz, c), c), True{}, Equal.cong(U32, Bool, y => U32.is_le(U64.clamp(sz, c), y), (1048576 - 16 : U32), c, Equal.sym(U32, c, (1048576 - 16 : U32), ec)), h2)

def ORR(b: Bool, -y: Bool, +h: {y == True{} : Bool}) -> {Bool.or(b, y) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# min(S, C) is S, or above A (A < C)
def MN(S: Nat, C: Nat, A: Nat, +hA: {Nat.is_lt(A, C) == True{} : Bool}) -> {Bool.or(Nat.is_eq(Nat.min(S, C), S), Nat.is_lt(A, Nat.min(S, C))) == True{} : Bool}:
  match S, C, A:
    case 0n, C, A:
      {==}
    case 1n+s, 0n, A:
      Arr.C1.Bool.clash.ft({Bool.or(Nat.is_eq(Nat.min(1n+s, 0n), 1n+s), Nat.is_lt(A, Nat.min(1n+s, 0n))) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(A, 0n), True{}, Equal.sym(Bool, Nat.is_lt(A, 0n), False{}, Nt.lt0(A)), hA))
    case 1n+(+s), 1n+(+c), 0n:
      ORR(Nat.is_eq(Nat.min(1n+s, 1n+c), 1n+s), Nat.is_lt(0n, Nat.min(1n+s, 1n+c)), {==})
    case 1n+s, 1n+c, 1n+a:
      MN(s, c, a, hA)

# Exported: the first window is the whole file, or more than 1056 bytes
def KB(+sz: U64.U64, +c: U32, +hc: {Nat.is_lt(1056n, U32.to_nat(c)) == True{} : Bool})
    -> {Bool.or(U64.eq(U64.from_u32(U64.clamp(sz, c)), sz), Nat.is_lt(1056n, U32.to_nat(U64.clamp(sz, c)))) == True{} : Bool}:
  +S = U64.to_nat(sz)
  +C = U32.to_nat(c)
  +k = U64.clamp(sz, c)
  +eK = XF2.CLAMP(sz, c)
  +eq = Equal.trans(Bool, U64.eq(U64.from_u32(k), sz), Nat.is_eq(U32.to_nat(k), S), Nat.is_eq(Nat.min(S, C), S), UP.EQ(U64.from_u32(k), sz), Equal.cong(Nat, Bool, y => Nat.is_eq(y, S), U32.to_nat(k), Nat.min(S, C), eK))
  +el = Equal.cong(Nat, Bool, y => Nat.is_lt(1056n, y), U32.to_nat(k), Nat.min(S, C), eK)
  Equal.trans(Bool, Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))), Bool.or(Nat.is_eq(Nat.min(S, C), S), Nat.is_lt(1056n, Nat.min(S, C))), True{},
    Equal.trans(Bool, Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))), Bool.or(Nat.is_eq(Nat.min(S, C), S), Nat.is_lt(1056n, U32.to_nat(k))), Bool.or(Nat.is_eq(Nat.min(S, C), S), Nat.is_lt(1056n, Nat.min(S, C))),
      Equal.cong(Bool, Bool, b => Bool.or(b, Nat.is_lt(1056n, U32.to_nat(k))), U64.eq(U64.from_u32(k), sz), Nat.is_eq(Nat.min(S, C), S), eq),
      Equal.cong(Bool, Bool, b => Bool.or(Nat.is_eq(Nat.min(S, C), S), b), Nat.is_lt(1056n, U32.to_nat(k)), Nat.is_lt(1056n, Nat.min(S, C)), el)),
    MN(S, C, 1056n, hc))

# Exported: the file's start over the first window of k = clamp(sz, c)
# bytes held in any array a equal to them packed (ea)
def FQ0A(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +sz: U64.U64, +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +c: U32, +ec: {c == (1048576 - 16 : U32) : U32}, +hc: {Nat.is_lt(1056n, U32.to_nat(c)) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool},
    -a: Array<U32>, +ea: {Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(U64.clamp(sz, c))), Array.new(U32, 18n, 0), 0) == a : Array<U32>})
    -> XF18.FQ<z, out, Tar.gz_start(a, U64.clamp(sz, c), sz, 1048576)>:
  %ea : XF18.FQ<z, out, Tar.gz_start(_, U64.clamp(sz, c), sz, 1048576)>
  XF18.FQ0(z, out, gzv, U64.clamp(sz, c), sz, hS, KZI(z, sz, hS, c), KK(sz, c, ec), KB(sz, c, hc), ho)
