# tar_entries, create half: the fill's bytes (core's cf_go), pure, part 1.
# A batch's sink is snk(D, acc, p): the packed tree of the bytes so far
# (acc, last first, as aw/aw2's packr), capacity 2^D, position p = |acc|.
# cb(s, d) is what the stream position s still owes of the member in
# flight (d: its data): CsHead its head, then (size not zero) its data and
# padding; CsData the data from at, then the padding; CsPad/CsZero that
# many zeros; CsNext/CsDone nothing. The fill keeps rev_onto(acc, cb(s, d))
# (bytes out ++ bytes owed) fixed: ce5's CFG.
# This file: the definitions, list and Nat facts, and the arithmetic of a
# zeros step (CsPad / CsZero: take = min(left, limit - pos)):
#   PT: left - take, pos + take as Nats; take <= left; pos + take <= limit.
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# The views
# ---------

def snk(+D: Nat, +acc: List<&2, U32>, +p: U32) -> Words.Sink:
  Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), p}

# a member's data and padding, none when its size is zero
def dz(z: Bool, +size: U64.U64, +d: List<&2, U32>) -> List<&2, U32>:
  match z:
    case True{}:
      []
    case False{}:
      BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(size))))

def cb(s: Tar.Cs, +d: List<&2, U32>) -> List<&2, U32>:
  match s:
    case Tar.CsNext{}:
      []
    case Tar.CsHead{+h, len, fd, +size, path}:
      BL.app(BL.str_bytes(h), dz(U64.is_zero(size), size, d))
    case Tar.CsData{fd, +size, +at, path}:
      BL.app(List.drop(&2, U32, d, U64.to_nat(at)), BL.zeros(U32.to_nat(Ustar.padding(size))))
    case Tar.CsPad{+left}:
      BL.zeros(U32.to_nat(left))
    case Tar.CsZero{+left}:
      BL.zeros(U32.to_nat(left))
    case Tar.CsDone{}:
      []

# what a position needs: a head's length is its bytes' (chars that are
# bytes), limit + len fits a U32 (no wrap in pos + len); data of the
# header's size, at <= size
def srcok(s: Tar.Cs, +d: List<&2, U32>, +limit: U32) -> Type:
  match s:
    case Tar.CsHead{+h, +len, fd, +size, path}:
      Sigma<&1, &1, {U32.to_nat(len) == Pk.lenn(BL.str_bytes(h)) : Nat}, _ =>
      Sigma<&1, &1, {BL.bytes(BL.str_bytes(h)) == BL.str_bytes(h) : List<&2, U32>}, _ =>
      Sigma<&1, &1, {Nat.is_lt(Nat.add(U32.to_nat(limit), U32.to_nat(len)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ =>
      {Pk.lenn(d) == U64.to_nat(size) : Nat}>>>
    case Tar.CsData{fd, +size, +at, path}:
      Sigma<&1, &1, {Pk.lenn(d) == U64.to_nat(size) : Nat}, _ =>
      {Nat.is_lt(U64.to_nat(at), 1n+U64.to_nat(size)) == True{} : Bool}>
    case _:
      Unit

# Lists
# -----

def RR(xs: List<&2, U32>, +acc: List<&2, U32>, +out: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, acc), out) == Lk.rev_onto(acc, BL.app(xs, out)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RR(t, Con{h, acc}, out)

def LZ(k: Nat) -> {Pk.lenn(BL.zeros(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(BL.zeros(p)), p, LZ(p))

def ZS(T: Nat, +k: Nat) -> {BL.zeros(Nat.add(T, k)) == BL.app(BL.zeros(T), BL.zeros(k)) : List<&2, U32>}:
  match T:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{0, z}, BL.zeros(Nat.add(p, k)), BL.app(BL.zeros(p), BL.zeros(k)), ZS(p, k))

# Nats
# ----

def AS(P: Nat, Lim: Nat, h: {Nat.is_lt(P, 1n+Lim) == True{} : Bool}) -> {Nat.add(P, Nat.sub(Lim, P)) == Lim : Nat}:
  match P Lim:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Nt.lt0.no({Nat.add(1n+x, Nat.sub(0n, 1n+x)) == 0n : Nat}, x, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(x, Nat.sub(y, x)), y, AS(x, y, h))

# zeros(L) split at T <= L
def ZSP(+T: Nat, +L: Nat, +h: {Nat.is_lt(T, 1n+L) == True{} : Bool}) -> {BL.zeros(L) == BL.app(BL.zeros(T), BL.zeros(Nat.sub(L, T))) : List<&2, U32>}:
  %AS(T, L, h) : {BL.zeros(_) == BL.app(BL.zeros(T), BL.zeros(Nat.sub(L, T))) : List<&2, U32>}
  ZS(T, Nat.sub(L, T))

def ASL(P: Nat, Lim: Nat, +L: Nat, h: {Nat.is_lt(L, Nat.sub(Lim, P)) == True{} : Bool}, hp: {Nat.is_lt(P, 1n+Lim) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, L), Lim) == True{} : Bool}:
  match P Lim:
    case 0n 0n:
      h
    case 0n 1n+y:
      h
    case 1n+x 0n:
      Nt.lt0.no({Nat.is_lt(Nat.add(1n+x, L), 0n) == True{} : Bool}, x, hp)
    case 1n+x 1n+y:
      ASL(x, y, L, h, hp)

def LTT(a: Nat, b: Nat, +c: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n z:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, z) == True{} : Bool}, h1)
    case 0n 1n+y 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h2)
    case 0n 1n+y 1n+z:
      {==}
    case 1n+x 0n z:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+x, z) == True{} : Bool}, h1)
    case 1n+x 1n+y 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+x, 0n) == True{} : Bool}, h2)
    case 1n+x 1n+y 1n+z:
      LTT(x, y, z, h1, h2)

def LTS(a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  LTT(a, b, 1n+b, h, Nt.le.refl(b))

# a U32 that is_eq 0 is 0
def EQZN(N: Nat, h: {Cmp.is_eq(Nat.cmp(N, 0n)) == True{} : Bool}) -> {N == 0n : Nat}:
  match N:
    case 0n:
      {==}
    case 1n+k:
      Arr.C1.Bool.clash.ft({1n+k == 0n : Nat}, h)

def EQZ(+x: U32, +h: {U32.is_eq(x, 0) == True{} : Bool}) -> {U32.to_nat(x) == 0n : Nat}:
  +N = U32.to_nat(x)
  +h2 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(N, U32.to_nat(0))), Cmp.is_eq(U32.cmp(x, 0)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Nat.cmp(N, U32.to_nat(0)), U32.cmp(x, 0), Arr.BP.U.cmp(x, 0)), h)
  +h3 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(N, 0n)), Cmp.is_eq(Nat.cmp(N, U32.to_nat(0))), True{}, Equal.cong(Nat, Bool, z => Cmp.is_eq(Nat.cmp(N, z)), 0n, U32.to_nat(0), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero())), h2)
  EQZN(N, h3)

# A zeros step's take
# -------------------

def ptk(+ll: U32, +pp: U32, +limit: U32) -> U32:
  Tar.pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))

def PTF(+ll: U32, +pp: U32, +limit: U32, +k: U32) -> Type:
  Sigma<&1, &1, {U32.to_nat((ll - k : U32)) == Nat.sub(U32.to_nat(ll), U32.to_nat(k)) : Nat}, _ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(k), 1n+U32.to_nat(ll)) == True{} : Bool}, _ =>
  Sigma<&1, &1, {U32.to_nat((pp + k : U32)) == Nat.add(U32.to_nat(pp), U32.to_nat(k)) : Nat}, _ =>
  {Nat.is_lt(Nat.add(U32.to_nat(pp), U32.to_nat(k)), 1n+U32.to_nat(limit)) == True{} : Bool}>>>

def PTc(c: Bool, +ll: U32, +pp: U32, +limit: U32, +hc: {U32.is_lt(ll, (limit - pp : U32)) == c : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool})
    -> PTF(ll, pp, limit, Tar.pick(c, ll, (limit - pp : U32))):
  match c:
    case True{}:
      +R = (limit - pp : U32)
      +L = U32.to_nat(ll)
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(limit)
      +RN = U32.to_nat(R)
      +eR = Arr.BP.U.sub(limit, pp, Nt.le.flip(P, Lim, hl))
      +hLR = Equal.trans(Bool, Nat.is_lt(L, RN), U32.is_lt(ll, R), True{}, Equal.sym(Bool, U32.is_lt(ll, R), Nat.is_lt(L, RN), Arr.AR.u32.lt(ll, R)), hc)
      +hLs = Equal.trans(Bool, Nat.is_lt(L, Nat.sub(Lim, P)), Nat.is_lt(L, RN), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), Nat.sub(Lim, P), RN, Equal.sym(Nat, RN, Nat.sub(Lim, P), eR)), hLR)
      +hA = ASL(P, Lim, L, hLs, hl)
      (Arr.BP.U.sub(ll, ll, Pk.lt.irrefl(L)), (Nt.le.refl(L), (Arr.BP.U.add(pp, ll, LTT(Nat.add(P, L), Lim, Arr.C4.Nat.up(32n, 1n), hA, Nt.u.val(limit))), LTS(Nat.add(P, L), Lim, hA))))
    case False{}:
      +R = (limit - pp : U32)
      +L = U32.to_nat(ll)
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(limit)
      +RN = U32.to_nat(R)
      +eR = Arr.BP.U.sub(limit, pp, Nt.le.flip(P, Lim, hl))
      +hnl = Equal.trans(Bool, Nat.is_lt(L, RN), U32.is_lt(ll, R), False{}, Equal.sym(Bool, U32.is_lt(ll, R), Nat.is_lt(L, RN), Arr.AR.u32.lt(ll, R)), hc)
      +eA = Equal.trans(Nat, Nat.add(P, RN), Nat.add(P, Nat.sub(Lim, P)), Lim, Equal.cong(Nat, Nat, z => Nat.add(P, z), RN, Nat.sub(Lim, P), eR), AS(P, Lim, hl))
      +hu = Equal.trans(Bool, Nat.is_lt(Nat.add(P, RN), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Lim, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(P, RN), Lim, eA), Nt.u.val(limit))
      (Arr.BP.U.sub(ll, R, hnl), (Nt.nlt.le(RN, L, hnl), (Arr.BP.U.add(pp, R, hu), Nt.le.rw(Nat.add(P, RN), Lim, Lim, eA, Nt.le.refl(Lim)))))

def PT(+ll: U32, +pp: U32, +limit: U32, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}) -> PTF(ll, pp, limit, ptk(ll, pp, limit)):
  PTc(U32.is_lt(ll, (limit - pp : U32)), ll, pp, limit, {==}, hl)
