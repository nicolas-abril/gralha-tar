# tar_entries, create half: the archive's length. TIE (ce9) keeps
# |tarb(ms)| <= tot; at the end tot = rtot(xs) with rfit(xs), so tot <=
# arch_cap (RF: every fitting entry's tot_next has room), and the end's
# zero count z is a U32 word's value (ce9 ZE), so |plain(ms, z)| <=
# arch_cap + 2^32 = to_nat of a U64 word: below 2^64 (ENDB; closed facts
# only on U64 words, no closed 2^k Nat). TGROW: the
# length fact grown by one member whose bytes fit in the member's cost
# (for TIE's growth at an emission, ke2).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./cr7.bend as C7
import ./ce13.bend as CE13

# Nat facts
# ---------

def LELT(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      match b:
        case 0n:
          Nt.clash.ft({Nat.is_lt(1n+p, 1n+0n) == True{} : Bool}, h)
        case 1n+q:
          LELT(p, q, h)

# Lengths
# -------

def LAPP(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(BL.app(xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(BL.app(t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), LAPP(t, ys))

def LZ(n: Nat) -> {Pk.lenn(BL.zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Pk.lenn(BL.zeros(p)), p, LZ(p))

def LPL(+ms: List<&2, CE1.Mm>, +z: Nat) -> {Pk.lenn(CE2.plain(ms, z)) == Nat.add(Pk.lenn(CE2.tarb(ms)), z) : Nat}:
  +A = Pk.lenn(CE2.tarb(ms))
  Equal.trans(Nat, Pk.lenn(BL.app(CE2.tarb(ms), BL.zeros(z))), Nat.add(A, Pk.lenn(BL.zeros(z))), Nat.add(A, z),
    LAPP(CE2.tarb(ms), BL.zeros(z)), Equal.cong(Nat, Nat, k => Nat.add(A, k), Pk.lenn(BL.zeros(z)), z, LZ(z)))

# tarb over mapp
def LTB(ms: List<&2, CE1.Mm>, +ys: List<&2, CE1.Mm>) -> {Pk.lenn(CE2.tarb(CE2.mapp(ms, ys))) == Nat.add(Pk.lenn(CE2.tarb(ms)), Pk.lenn(CE2.tarb(ys))) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      +M = Pk.lenn(CE2.mmb(m))
      +T = Pk.lenn(CE2.tarb(t))
      +Y = Pk.lenn(CE2.tarb(ys))
      +e1 = LAPP(CE2.mmb(m), CE2.tarb(CE2.mapp(t, ys)))
      +e2 = Equal.cong(Nat, Nat, k => Nat.add(M, k), Pk.lenn(CE2.tarb(CE2.mapp(t, ys))), Nat.add(T, Y), LTB(t, ys))
      +e3 = Equal.sym(Nat, Nat.add(Nat.add(M, T), Y), Nat.add(M, Nat.add(T, Y)), Arr.C4.Nat.add_assoc(M, T, Y))
      +e4 = Equal.cong(Nat, Nat, k => Nat.add(k, Y), Nat.add(M, T), Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Equal.sym(Nat, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Nat.add(M, T), LAPP(CE2.mmb(m), CE2.tarb(t))))
      Equal.trans(Nat, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(CE2.mapp(t, ys)))), Nat.add(M, Pk.lenn(CE2.tarb(CE2.mapp(t, ys)))), Nat.add(Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Y), e1,
        Equal.trans(Nat, Nat.add(M, Pk.lenn(CE2.tarb(CE2.mapp(t, ys)))), Nat.add(M, Nat.add(T, Y)), Nat.add(Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Y), e2,
          Equal.trans(Nat, Nat.add(M, Nat.add(T, Y)), Nat.add(Nat.add(M, T), Y), Nat.add(Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Y), e3, e4)))

# TIE's length fact grown by one member: |tarb(ms)| <= tot, |mmb(mm)| <=
# cost, tot + cost without wrap
def TGROW(+ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +tot: U64.U64, +cost: U64.U64,
    +hl: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +hm: {Nat.is_lt(Pk.lenn(CE2.mmb(mm)), 1n+U64.to_nat(cost)) == True{} : Bool},
    +ha: {U64.to_nat(U64.add(tot, cost)) == Nat.add(U64.to_nat(tot), U64.to_nat(cost)) : Nat})
    -> {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, [mm]))), 1n+U64.to_nat(U64.add(tot, cost))) == True{} : Bool}:
  +A = Pk.lenn(CE2.tarb(ms))
  +B = Pk.lenn(CE2.mmb(mm))
  +e2 = Equal.trans(Nat, Pk.lenn(BL.app(CE2.mmb(mm), [])), Nat.add(B, 0n), B, LAPP(CE2.mmb(mm), []), Arr.C4.Nat.add_zero(B))
  +e3 = Equal.trans(Nat, Pk.lenn(CE2.tarb(CE2.mapp(ms, [mm]))), Nat.add(A, Pk.lenn(CE2.tarb([mm]))), Nat.add(A, B), LTB(ms, [mm]),
    Equal.cong(Nat, Nat, k => Nat.add(A, k), Pk.lenn(CE2.tarb([mm])), B, e2))
  +h = Nt.add.le(A, B, U64.to_nat(tot), U64.to_nat(cost), hl, hm)
  Nt.le.rw(Pk.lenn(CE2.tarb(CE2.mapp(ms, [mm]))), Nat.add(A, B), U64.to_nat(U64.add(tot, cost)), e3,
    Nt.le.rwb(Nat.add(A, B), Nat.add(U64.to_nat(tot), U64.to_nat(cost)), U64.to_nat(U64.add(tot, cost)), Equal.sym(Nat, U64.to_nat(U64.add(tot, cost)), Nat.add(U64.to_nat(tot), U64.to_nat(cost)), ha), h))

# The bound tot <= arch_cap
# -------------------------
# (arch_cap is C with {arch_cap() == C}: a closed to_nat(arch_cap()) in a
# type gets expanded by the checker when types are compared)

def ROOMB(+t: U64.U64, +C: U64.U64, +eC: {Tar.arch_cap() == C : U64.U64}, +h: {Tar.room(t) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(t), 1n+U64.to_nat(C)) == True{} : Bool}:
  +hl = Arr.BP.and.l(U64.le(t, Tar.arch_cap()), U64.le(U64.add_u32(t, 1024), Tar.arch_cap()), h)
  +hC = Equal.trans(Bool, U64.le(t, C), U64.le(t, Tar.arch_cap()), True{}, Equal.cong(U64.U64, Bool, k => U64.le(t, k), C, Tar.arch_cap(), Equal.sym(U64.U64, Tar.arch_cap(), C, eC)), hl)
  LELT(U64.to_nat(t), U64.to_nat(C), Equal.trans(Bool, Nat.is_le(U64.to_nat(t), U64.to_nat(C)), U64.le(t, C), True{}, Equal.sym(Bool, U64.le(t, C), Nat.is_le(U64.to_nat(t), U64.to_nat(C)), UP.LE(t, C)), hC))

def XB(+x: Fs.Xe, +T: U64.U64, +C: U64.U64, +eC: {Tar.arch_cap() == C : U64.U64}, +h: {C7.xok(x, T) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(C7.xtot(x, T)), 1n+U64.to_nat(C)) == True{} : Bool}:
  match x:
    case Fs.Xe{Fs.Ent{+p, +k}, +u, +g}:
      +ph = Wo.e_path(p, k)
      +lk = Wo.e_link(k)
      +sz = Wo.e_size(k)
      +t2 = Tar.tot_next(T, sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(u), Hd.slen(g), sz))
      ROOMB(t2, C, eC, Arr.BP.and.r(Tar.str4_ok(ph, lk, u, g), Tar.room(t2), h))

def RF(xs: List<&2, Fs.Xe>, +C: U64.U64, +eC: {Tar.arch_cap() == C : U64.U64}, +h: {C7.rfit(xs) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(C7.rtot(xs)), 1n+U64.to_nat(C)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      XB(x, C7.rtot(t), C, eC, Arr.BP.and.r(C7.rfit(t), C7.xok(x, C7.rtot(t)), h))

# The end
# -------

# U64{1, 0} = 2^32 (ce13 ONE): a U32 word's value is below it
def FU(+v: U32) -> {U64.to_nat(U64.from_u32(v)) == U32.to_nat(v) : Nat}:
  {==}

def HF(+v: U32) -> {U64.lt(U64.from_u32(v), CE13.ONE()) == True{} : Bool}:
  {==}

def WLT(+v: U32) -> {Nat.is_lt(U32.to_nat(v), 1n+U64.to_nat(CE13.ONE())) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U64.to_nat(U64.from_u32(v)), U64.to_nat(CE13.ONE())), U64.lt(U64.from_u32(v), CE13.ONE()), True{},
    Equal.sym(Bool, U64.lt(U64.from_u32(v), CE13.ONE()), Nat.is_lt(U64.to_nat(U64.from_u32(v)), U64.to_nat(CE13.ONE())), UP.LT(U64.from_u32(v), CE13.ONE())), HF(v))
  Nt.le.rw(U32.to_nat(v), U64.to_nat(U64.from_u32(v)), U64.to_nat(CE13.ONE()), Equal.sym(Nat, U64.to_nat(U64.from_u32(v)), U32.to_nat(v), FU(v)),
    Nt.lt.le1(U64.to_nat(U64.from_u32(v)), U64.to_nat(CE13.ONE()), h))

def HCE() -> {U64.carry(Tar.arch_cap(), CE13.ONE()) == False{} : Bool}:
  {==}

def HC(+C: U64.U64, +eC: {Tar.arch_cap() == C : U64.U64}) -> {U64.carry(C, CE13.ONE()) == False{} : Bool}:
  Equal.trans(Bool, U64.carry(C, CE13.ONE()), U64.carry(Tar.arch_cap(), CE13.ONE()), False{},
    Equal.cong(U64.U64, Bool, k => U64.carry(k, CE13.ONE()), C, Tar.arch_cap(), Equal.sym(U64.U64, Tar.arch_cap(), C, eC)), HCE())

# |plain(ms, z)| <= to_nat(T) for the U64 word T = arch_cap + 2^32 (so
# < 2^64 by u64 VAL; no closed 2^64 in the types: the stock checker
# expands it when it normalizes them): |tarb(ms)| <= tot <= arch_cap, z
# a U32 word's value (call with C = Tar.arch_cap(), eC = {==})
def ENDB(+ms: List<&2, CE1.Mm>, +z: Nat, +xs: List<&2, Fs.Xe>, +tot: U64.U64, +zw: U32, +hw: {z == U32.to_nat(zw) : Nat},
    +hl: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +et: {tot == C7.rtot(xs) : U64.U64}, +fO: {C7.rfit(xs) == True{} : Bool}, +C: U64.U64, +eC: {Tar.arch_cap() == C : U64.U64})
    -> {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(U64.add(C, CE13.ONE()))) == True{} : Bool}:
  +N = U64.to_nat(C)
  +O = U64.to_nat(CE13.ONE())
  +A = Pk.lenn(CE2.tarb(ms))
  +hT = Nt.le.rw(U64.to_nat(tot), U64.to_nat(C7.rtot(xs)), N, Equal.cong(U64.U64, Nat, k => U64.to_nat(k), tot, C7.rtot(xs), et), RF(xs, C, eC, fO))
  +hA = Nt.le.trans(A, U64.to_nat(tot), N, hl, hT)
  +hZ = Nt.le.rw(z, U32.to_nat(zw), O, hw, WLT(zw))
  +hS = Nt.le.rwb(Nat.add(A, z), Nat.add(N, O), U64.to_nat(U64.add(C, CE13.ONE())), Equal.sym(Nat, U64.to_nat(U64.add(C, CE13.ONE())), Nat.add(N, O), UP.ADDNC(C, CE13.ONE(), HC(C, eC))), Nt.add.le(A, z, N, O, hA, hZ))
  Nt.le.rw(Pk.lenn(CE2.plain(ms, z)), Nat.add(A, z), U64.to_nat(U64.add(C, CE13.ONE())), LPL(ms, z), hS)
