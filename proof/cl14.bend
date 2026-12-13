# bridge-cli L8's self-archive fact: in file mode tar c's sc holds the
# archive F's inode from_nat(L) (L = nlen of the original nodes: F's node
# index); a walked member's inode is from_nat(i) with i < L. Below 2^64
# (xsmall's nlen bound) they differ, so sc_self's U64.eq is False.
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./cl12.bend as C12

def LTU(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      LTU(p, q, h)

def SELF(+i: Nat, +L: Nat, +hi: {Nat.is_lt(i, L) == True{} : Bool}, +hL: {Nat.is_lt(L, U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.eq(U64.from_nat(i), U64.from_nat(L)) == False{} : Bool}:
  +hi64 = Nt.LTLE(i, L, U64.up(64n, 1n), hi, LTU(L, U64.up(64n, 1n), hL))
  Equal.trans(Bool, U64.eq(U64.from_nat(i), U64.from_nat(L)), Nat.is_eq(U64.to_nat(U64.from_nat(i)), U64.to_nat(U64.from_nat(L))), False{},
    UP.EQ(U64.from_nat(i), U64.from_nat(L)),
    Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.from_nat(i)), U64.to_nat(U64.from_nat(L))), Nat.is_eq(i, L), False{},
      Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.from_nat(i)), U64.to_nat(U64.from_nat(L))), Nat.is_eq(i, U64.to_nat(U64.from_nat(L))), Nat.is_eq(i, L),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, U64.to_nat(U64.from_nat(L))), U64.to_nat(U64.from_nat(i)), i, UP.FROMNAT(i, hi64)),
        Equal.cong(Nat, Bool, z => Nat.is_eq(i, z), U64.to_nat(U64.from_nat(L)), L, UP.FROMNAT(L, hL))),
      C12.LTNE2(i, L, hi)))
