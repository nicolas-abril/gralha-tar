# tar_entries, create half, gzip (bridge-gzo 17), step 8g1: the batch end's
# small facts. The history, CRC and length after one more batch (HS, CRS,
# TTS), the non-final parts after one more (NPS), and the batch sizes at
# tar c's configuration (CKN: depth < 23, so a batch's bytes fit deflate's
# 2^24; the first batch's limit L0 is past 299008, so a non-final first
# batch holds at least the 32 KiB its successor's dictionary takes).
import Base
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ./cg1.bend as CG1
import ./cg2.bend as CG2
import ./ce19.bend as CE19
import ./cg8g0.bend as G0

# Batches
# -------

def HS(+bs: List<&2, List<&2, U32>>, +c: List<&2, U32>, +h: List<&2, U32>)
    -> {CG1.hist(CG1.snoc(bs, c), h) == Lk.rev_onto(c, CG1.hist(bs, h)) : List<&2, U32>}:
  match bs:
    case Nil{}:
      CG2.PB(c, h)
    case Con{+b, +t}:
      HS(t, c, R.push_bytes(b, h))

def CRS(+bs: List<&2, List<&2, U32>>, +c: U32, +xs: List<&2, U32>)
    -> {Crc32.list(G0.crcs(c, bs), xs) == G0.crcs(c, CG1.snoc(bs, xs)) : U32}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      CRS(t, Crc32.list(c, b), xs)

def TTS(+bs: List<&2, List<&2, U32>>, +t: U32, +xs: List<&2, U32>)
    -> {(G0.tots(t, bs) + U32.from_nat(Pk.lenn(xs)) : U32) == G0.tots(t, CG1.snoc(bs, xs)) : U32}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      TTS(r, (t + U32.from_nat(Pk.lenn(b)) : U32), xs)

def NPS(+level: U32, +bs: List<&2, List<&2, U32>>, +c: List<&2, U32>, +h: List<&2, U32>)
    -> {CG1.npl(level, CG1.snoc(bs, c), h) == Lk.lapp(CG1.npl(level, bs, h), CG1.bpb(level, CG1.hist(bs, h), c, False{})) : List<&2, U32>}:
  match bs:
    case Nil{}:
      Lk.lapp.nil(CG1.bpb(level, h, c, False{}))
    case Con{+b, +t}:
      -L = List<&2, U32>
      +h2 = R.push_bytes(b, h)
      +P = CG1.bpb(level, h, b, False{})
      +N = CG1.npl(level, t, h2)
      +F = CG1.bpb(level, CG1.hist(t, h2), c, False{})
      Equal.trans(L, Lk.lapp(P, CG1.npl(level, CG1.snoc(t, c), h2)), Lk.lapp(P, Lk.lapp(N, F)), Lk.lapp(Lk.lapp(P, N), F),
        Equal.cong(L, L, z => Lk.lapp(P, z), CG1.npl(level, CG1.snoc(t, c), h2), Lk.lapp(N, F), NPS(level, t, c, h2)),
        Equal.sym(L, Lk.lapp(Lk.lapp(P, N), F), Lk.lapp(P, Lk.lapp(N, F)), Lk.lapp.assoc(P, N, F)))

# Sizes at tar c's configuration
# ------------------------------

def ckn(+level: U32, +th: U32) -> Bool:
  Bool.and(U32.is_lt(Tar.cfg_depth(CE19.C0(level, th)), 23), Bool.not(U32.is_lt(CE19.L0(level, th), 299009)))

def TKN(+level: U32, +th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {ckn(level, k) == True{} : Bool}) -> {ckn(level, th) == True{} : Bool}:
  Equal.trans(Bool, ckn(level, th), ckn(level, k), True{}, Equal.cong(U32, Bool, t => ckn(level, t), th, k, Nt.uinj(th, k, e)), hk)

def LON(n: Nat, +level: U32, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {ckn(level, th) == True{} : Bool}:
  match n:
    case 0n:
      TKN(level, th, 0, e, {==})
    case 1n:
      TKN(level, th, 1, e, {==})
    case 2n:
      TKN(level, th, 2, e, {==})
    case 3n:
      TKN(level, th, 3, e, {==})
    case 4n:
      TKN(level, th, 4, e, {==})
    case 5n:
      TKN(level, th, 5, e, {==})
    case 6n:
      TKN(level, th, 6, e, {==})
    case 7n:
      TKN(level, th, 7, e, {==})
    case 8n:
      TKN(level, th, 8, e, {==})
    case 9n:
      TKN(level, th, 9, e, {==})
    case 10n:
      TKN(level, th, 10, e, {==})
    case 11n:
      TKN(level, th, 11, e, {==})
    case 12n:
      TKN(level, th, 12, e, {==})
    case 13n:
      TKN(level, th, 13, e, {==})
    case 14n:
      TKN(level, th, 14, e, {==})
    case 15n:
      TKN(level, th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({ckn(level, th) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def ckcn(+c: U32) -> Bool:
  Bool.and(U32.is_lt(Tar.batch_depth(c), 23), Bool.not(U32.is_lt((0 + (c * 253952 : U32) : U32), 299009)))

def HIN(+level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {ckn(level, th) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => ckcn(c), Tar.batch_chunk_budget(th), 60, CE19.B60(th, hb))
  Equal.trans(Bool, ckn(level, th), ckcn(60), True{}, e, {==})

def SPN(b: Bool, +level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {ckn(level, th) == True{} : Bool}:
  match b:
    case True{}:
      LON(U32.to_nat(th), level, th, {==}, hb)
    case False{}:
      HIN(level, th, hb)

def CKN(+level: U32, +th: U32) -> {ckn(level, th) == True{} : Bool}:
  SPN(Nat.is_lt(U32.to_nat(th), 16n), level, th, {==})

# Powers of two, monotone
# -----------------------

def DLE(x: Nat, y: Nat, +h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.double(x), 1n+Nat.double(y)) == True{} : Bool}:
  match x y:
    case 0n y:
      {==}
    case 1n+(+p) 0n:
      Nt.clash.lt0({Nat.is_lt(Nat.double(1n+p), 1n+Nat.double(0n)) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      DLE(p, q, h)

def P2LE(e: Nat, f: Nat, +h: {Nat.is_lt(e, 1n+f) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), 1n+Arr.AR.P2(f)) == True{} : Bool}:
  match e f:
    case 0n f:
      Arr.AR.p2.pos(f)
    case 1n+(+p) 0n:
      Nt.clash.lt0({Nat.is_lt(Arr.AR.P2(1n+p), 1n+Arr.AR.P2(0n)) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      DLE(Arr.AR.P2(p), Arr.AR.P2(q), P2LE(p, q, h))

# past 32 KiB: not empty
def NZ(x: Nat, +h: {Nat.is_lt(x, 32768n) == False{} : Bool}) -> {Nat.is_lt(0n, x) == True{} : Bool}:
  match x:
    case 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+p:
      {==}

# Batch sizes (bridge-gzo 25)
# ---------------------------

# one more batch of at least 183 bytes keeps bmin (TBE / TLE at fin False:
# GF's bmf False from GB's bmin)
def BMS(bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +h: {G0.bmin(bs) == True{} : Bool}, +hx: {Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool})
    -> {G0.bmin(CG1.snoc(bs, xs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      Arr.BP.and.mk(Nat.is_lt(182n, Pk.lenn(xs)), True{}, hx, {==})
    case Con{+b, +t}:
      Arr.BP.and.mk(Nat.is_lt(182n, Pk.lenn(b)), G0.bmin(CG1.snoc(t, xs)), Arr.BP.and.l(Nat.is_lt(182n, Pk.lenn(b)), G0.bmin(t), h),
        BMS(t, xs, Arr.BP.and.r(Nat.is_lt(182n, Pk.lenn(b)), G0.bmin(t), h), hx))

# the seeded batch's limit L1 is past 299191: a non-final seeded batch
# (past L1 - 266241, after its 32768-byte dictionary) holds at least 183
# new bytes (G0.bmin, bridge-gzo 25)
def ckn1(+level: U32, +th: U32) -> Bool:
  Bool.not(U32.is_lt(Tar.bx_limit(Tar.Bx{32768, 0, 0, U64.zero(), False{}, CE19.C0(level, th)}), 299192))

def TKN1(+level: U32, +th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {ckn1(level, k) == True{} : Bool}) -> {ckn1(level, th) == True{} : Bool}:
  Equal.trans(Bool, ckn1(level, th), ckn1(level, k), True{}, Equal.cong(U32, Bool, t => ckn1(level, t), th, k, Nt.uinj(th, k, e)), hk)

def LON1(n: Nat, +level: U32, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {ckn1(level, th) == True{} : Bool}:
  match n:
    case 0n:
      TKN1(level, th, 0, e, {==})
    case 1n:
      TKN1(level, th, 1, e, {==})
    case 2n:
      TKN1(level, th, 2, e, {==})
    case 3n:
      TKN1(level, th, 3, e, {==})
    case 4n:
      TKN1(level, th, 4, e, {==})
    case 5n:
      TKN1(level, th, 5, e, {==})
    case 6n:
      TKN1(level, th, 6, e, {==})
    case 7n:
      TKN1(level, th, 7, e, {==})
    case 8n:
      TKN1(level, th, 8, e, {==})
    case 9n:
      TKN1(level, th, 9, e, {==})
    case 10n:
      TKN1(level, th, 10, e, {==})
    case 11n:
      TKN1(level, th, 11, e, {==})
    case 12n:
      TKN1(level, th, 12, e, {==})
    case 13n:
      TKN1(level, th, 13, e, {==})
    case 14n:
      TKN1(level, th, 14, e, {==})
    case 15n:
      TKN1(level, th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({ckn1(level, th) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def ckc1(+c: U32) -> Bool:
  Bool.not(U32.is_lt((32768 + (c * 253952 : U32) : U32), 299192))

def HIN1(+level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {ckn1(level, th) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => ckc1(c), Tar.batch_chunk_budget(th), 60, CE19.B60(th, hb))
  Equal.trans(Bool, ckn1(level, th), ckc1(60), True{}, e, {==})

def SPN1(b: Bool, +level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {ckn1(level, th) == True{} : Bool}:
  match b:
    case True{}:
      LON1(U32.to_nat(th), level, th, {==}, hb)
    case False{}:
      HIN1(level, th, hb)

def CKN1(+level: U32, +th: U32) -> {ckn1(level, th) == True{} : Bool}:
  SPN1(Nat.is_lt(U32.to_nat(th), 16n), level, th, {==})
