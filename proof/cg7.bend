# tar_entries, create half, gzip run (bridge-gzo 10), step 7a: the seed's
# image facts at a non-final batch out. After the batch out the image is
# at SCPlain with output acc ++ vo (ce9 OFULL / ce6 BOUT: acc the batch's
# bytes, last first): rev_onto(acc ++ vo, cb(src, d)) == plain(ms, z).
# The gzip run carries the batch's last 32 KiB rc = rev_onto(carry(acc),
# []) (cc2 D1's form: cb_fin's carry_copy) into the next batch's sink, so
# the next image starts at vo' = drop(acc, 32768) ++ vo with its sink
# holding rc. SEEDHO / SEEDHB: cg5c PSEED's ho / hb at (rc, vo'); SRC1:
# PSEED's srcok at the seeded limit L1 from cr28 sinv (a head is at most
# HM = 266240 bytes, cr30 im at the seed's SCParts) and cg5d ROOM's
# L1 + HM < 2^32.
import Base
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/deflate/roundtrip.bend as R
import ./ce4.bend as CE4
import ./cr28.bend as C28
import ./cr30.bend as C30
import ./cg2.bend as CG2

# Lists
# -----

def APN(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, t, []), t, APN(t))

def RAPP(acc: List<&2, U32>, -out: List<&2, U32>, -Y: List<&2, U32>) -> {Lk.rev_onto(List.append(&2, U32, acc, out), Y) == Lk.rev_onto(out, Lk.rev_onto(acc, Y)) : List<&2, U32>}:
  match acc:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RAPP(t, out, Con{h, Y})

def RV(t: List<&2, U32>, -a: List<&2, U32>, -b: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(t, a), b) == Lk.rev_onto(a, List.append(&2, U32, t, b)) : List<&2, U32>}:
  match t:
    case Nil{}:
      {==}
    case Con{+h, r}:
      RV(r, Con{h, a}, b)

def RR0(+t: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(t, []), []) == t : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(t, []), []), List.append(&2, U32, t, []), t, RV(t, [], []), APN(t))

def TKD(acc: List<&2, U32>, n: Nat) -> {List.append(&2, U32, List.take(&2, U32, acc, n), List.drop(&2, U32, acc, n)) == acc : List<&2, U32>}:
  match acc, n:
    case Nil{}, k:
      {==}
    case Con{+h, t}, 0n:
      {==}
    case Con{+h, +t}, 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, List.take(&2, U32, t, p), List.drop(&2, U32, t, p)), t, TKD(t, p))

def ANDL(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case True{}:
      {==}

def ANDR(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)
    case True{}:
      h

def BYC(+b: U32, +t: List<&2, U32>, +hb: {U32.is_lt(b, 256) == True{} : Bool}, +bt: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(Con{b, t}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(b, 256), True{}, hb) : {Bool.and(_, BL.bytes_ok(t)) == True{} : Bool}
  bt

def BTK(acc: List<&2, U32>, n: Nat, +h: {BL.bytes_ok(acc) == True{} : Bool}) -> {BL.bytes_ok(List.take(&2, U32, acc, n)) == True{} : Bool}:
  match acc, n:
    case Nil{}, k:
      {==}
    case Con{+b, t}, 0n:
      {==}
    case Con{+b, +t}, 1n+(+p):
      BYC(b, List.take(&2, U32, t, p), ANDL(U32.is_lt(b, 256), BL.bytes_ok(t), h), BTK(t, p, ANDR(U32.is_lt(b, 256), BL.bytes_ok(t), h)))

def BRO(xs: List<&2, U32>, +y: List<&2, U32>, +hx: {BL.bytes_ok(xs) == True{} : Bool}, +hy: {BL.bytes_ok(y) == True{} : Bool}) -> {BL.bytes_ok(Lk.rev_onto(xs, y)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+b, +t}:
      BRO(t, Con{b, y}, ANDR(U32.is_lt(b, 256), BL.bytes_ok(t), hx), BYC(b, y, ANDL(U32.is_lt(b, 256), BL.bytes_ok(t), hx), hy))

# The carry
# ---------

# the next batch's dictionary (cc2 D1's form) is the batch's last 32 KiB
def RC(+acc: List<&2, U32>) -> {Lk.rev_onto(R.carry(acc), []) == List.take(&2, U32, acc, 32768n) : List<&2, U32>}:
  -LU = List<&2, U32>
  +T = {List.take(&2, U32, acc, 32768n) : List<&2, U32>}
  Equal.trans(LU, Lk.rev_onto(R.carry(acc), []), Lk.rev_onto(Lk.rev_onto(T, []), []), T,
    Equal.cong(LU, LU, y => Lk.rev_onto(y, []), R.carry(acc), Lk.rev_onto(T, []), CG2.CGT(32768n, acc, [])), RR0(T))

# the next image's output
def vn(acc: List<&2, U32>, +vo: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, List.drop(&2, U32, acc, 32768n), vo)

# the image's tie at the seed: acc ++ vo before, vn(acc, vo) and rc after
def SEEDHO(+acc: List<&2, U32>, +vo: List<&2, U32>, +X: List<&2, U32>, +P: List<&2, U32>,
    +ho: {Lk.rev_onto(List.append(&2, U32, acc, vo), X) == P : List<&2, U32>})
    -> {Lk.rev_onto(vn(acc, vo), Lk.rev_onto(Lk.rev_onto(R.carry(acc), []), X)) == P : List<&2, U32>}:
  -LU = List<&2, U32>
  +T = {List.take(&2, U32, acc, 32768n) : List<&2, U32>}
  +Dr = {List.drop(&2, U32, acc, 32768n) : List<&2, U32>}
  +e1 = Equal.cong(LU, LU, y => Lk.rev_onto(vn(acc, vo), Lk.rev_onto(y, X)), Lk.rev_onto(R.carry(acc), []), T, RC(acc))
  +e2 = RAPP(Dr, vo, Lk.rev_onto(T, X))
  +e3 = Equal.sym(LU, Lk.rev_onto(List.append(&2, U32, T, Dr), X), Lk.rev_onto(Dr, Lk.rev_onto(T, X)), RAPP(T, Dr, X))
  +e4 = Equal.cong(LU, LU, y => Lk.rev_onto(y, X), List.append(&2, U32, T, Dr), acc, TKD(acc, 32768n))
  +e5 = Equal.trans(LU, Lk.rev_onto(Dr, Lk.rev_onto(T, X)), Lk.rev_onto(List.append(&2, U32, T, Dr), X), Lk.rev_onto(acc, X), e3, e4)
  +e6 = Equal.cong(LU, LU, y => Lk.rev_onto(vo, y), Lk.rev_onto(Dr, Lk.rev_onto(T, X)), Lk.rev_onto(acc, X), e5)
  +e7 = Equal.trans(LU, Lk.rev_onto(vo, Lk.rev_onto(acc, X)), Lk.rev_onto(List.append(&2, U32, acc, vo), X), P,
    Equal.sym(LU, Lk.rev_onto(List.append(&2, U32, acc, vo), X), Lk.rev_onto(vo, Lk.rev_onto(acc, X)), RAPP(acc, vo, X)), ho)
  Equal.trans(LU, Lk.rev_onto(vn(acc, vo), Lk.rev_onto(Lk.rev_onto(R.carry(acc), []), X)), Lk.rev_onto(vn(acc, vo), Lk.rev_onto(T, X)), P, e1,
    Equal.trans(LU, Lk.rev_onto(vn(acc, vo), Lk.rev_onto(T, X)), Lk.rev_onto(vo, Lk.rev_onto(Dr, Lk.rev_onto(T, X))), P, e2,
      Equal.trans(LU, Lk.rev_onto(vo, Lk.rev_onto(Dr, Lk.rev_onto(T, X))), Lk.rev_onto(vo, Lk.rev_onto(acc, X)), P, e6, e7)))

# the seeded stream's bytes
def SEEDHB(+acc: List<&2, U32>, +X: List<&2, U32>, +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hx: {BL.bytes_ok(X) == True{} : Bool})
    -> {BL.bytes_ok(Lk.rev_onto(Lk.rev_onto(R.carry(acc), []), X)) == True{} : Bool}:
  -LU = List<&2, U32>
  -T = List.take(&2, U32, acc, 32768n)
  +ht = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(R.carry(acc), [])), BL.bytes_ok(T), True{},
    Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(R.carry(acc), []), T, RC(acc)), BTK(acc, 32768n, ha))
  BRO(Lk.rev_onto(R.carry(acc), []), X, ht, hx)

# The source at the seeded limit
# ------------------------------

def SRC1(s: Tar.Cs, +d: List<&2, U32>, +L: U32, +L1: U32, hs: CE4.srcok(s, d, L), +hv: {C28.sinv(s, C30.HM()) == True{} : Bool},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L1), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> CE4.srcok(s, d, L1):
  match s:
    case Tar.CsHead{+h, +len, +fd, +size, +path}:
      match hs:
        case (+x0, (+x1, (+x2, +x3))):
          +hl = Arr.BP.and.r(Nat.is_eq(U32.to_nat(len), String.length(h)), Nat.is_lt(U32.to_nat(len), 1n+C30.HM()), hv)
          (x0, (x1, (Nt.le.lt(Nat.add(U32.to_nat(L1), U32.to_nat(len)), Nat.add(U32.to_nat(L1), C30.HM()), Arr.C4.Nat.up(32n, 1n),
            Nt.add.le.r(U32.to_nat(L1), U32.to_nat(len), C30.HM(), hl), hLH), x3)))
    case Tar.CsData{+fd, +size, +at, +path}:
      hs
    case Tar.CsNext{}:
      Unit{}
    case Tar.CsPad{+left}:
      Unit{}
    case Tar.CsZero{+left}:
      Unit{}
    case Tar.CsDone{}:
      Unit{}

# The two 2^k (u64's and proof-kit's): one function, so U is either's
# ---------------------------------------------------------------------

def UPE(k: Nat, +v: Nat) -> {U64.up(k, v) == Arr.C4.Nat.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => Nat.double(x), U64.up(p, v), Arr.C4.Nat.up(p, v), UPE(p, v))

# cg5d's eU (proof-kit form) from QPZ / IMZ's (u64 form), at a variable U
def EU(+U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}) -> {Arr.C4.Nat.up(32n, 1n) == U : Nat}:
  Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, Equal.sym(Nat, U64.up(32n, 1n), Arr.C4.Nat.up(32n, 1n), UPE(32n, 1n)), eU)
