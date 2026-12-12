# bridge XMETA, layer 5: the member header's fields when no pax record
# overrides them. A mode of 12 bits (mok's form, the model's meta_ok) is
# below 2^18 (MODE18: U32.and is at most its mask, ANDU); ids below 2^18
# read back (XID, XMODE); an mtime in [0, 8^11) reads back (XMT); a name
# or link that needs no record is at most 31 or 100 bytes of 1..255 and
# reads back (XUN, XLK: slen counts the bytes, SLW); a device field reads
# its number for a device, else 0 (XDV).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/px.bend as PX
import ./rx0.bend as RX0
import ./rx1.bend as R1
import ./rx3.bend as R3

# Bits
# ----

# a AND b is at most b
def ANDB(x: Bool, y: Bool, +p: Nat, +W: Word(p), +t: Word(p), +ih: {Nat.is_lt(Word.to_nat(p, W), 1n+Word.to_nat(p, t)) == True{} : Bool}) -> {Nat.is_lt(Word.to_nat(1n+p, WCon{Bool.and(x, y), W}), 1n+Word.to_nat(1n+p, WCon{y, t})) == True{} : Bool}:
  match x y:
    case True{} True{}:
      Nt.DM(Word.to_nat(p, W), Word.to_nat(p, t), ih)
    case True{} False{}:
      Nt.DM(Word.to_nat(p, W), Word.to_nat(p, t), ih)
    case False{} True{}:
      Nt.lt.succ(Nat.double(Word.to_nat(p, W)), 1n+Nat.double(Word.to_nat(p, t)), Nt.DM(Word.to_nat(p, W), Word.to_nat(p, t), ih))
    case False{} False{}:
      Nt.DM(Word.to_nat(p, W), Word.to_nat(p, t), ih)

def ANDLE(n: Nat, a: Word(n), b: Word(n)) -> {Nat.is_lt(Word.to_nat(n, Word.and(n, a, b)), 1n+Word.to_nat(n, b)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t}:
      ANDB(x, y, p, Word.and(p, s, t), t, ANDLE(p, s, t))

def ANDU(+i: U32, +m: U32) -> {Nat.is_lt(U32.to_nat(U32.and(i, m)), 1n+U32.to_nat(m)) == True{} : Bool}:
  match i m:
    case U32{+x} U32{+y}:
      ANDLE(32n, x, y)

# U32 order is transitive
def ULT(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  +n1 = Nt.u.lt(a, b, h1)
  +n2 = Nt.u.lt(b, c, h2)
  Equal.trans(Bool, U32.is_lt(a, c), Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{}, Arr.AR.u32.lt(a, c), Arr.BP.lt.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), n1, n2))

# not a <= b: b < a
def ULEF(+a: U32, +b: U32, +h: {U32.is_le(a, b) == False{} : Bool}) -> {U32.is_lt(b, a) == True{} : Bool}:
  +X = Nat.is_lt(U32.to_nat(b), U32.to_nat(a))
  +e = Equal.trans(Bool, False{}, U32.is_le(a, b), Bool.not(X), Equal.sym(Bool, U32.is_le(a, b), False{}, h), Arr.BP.U.le(a, b))
  Equal.trans(Bool, U32.is_lt(b, a), X, True{}, Arr.AR.u32.lt(b, a), Nt.not.f(X, e))

def M4096(+mode: U32) -> {U32.is_lt(U32.and(mode, 4095), 4096) == True{} : Bool}:
  +x = U32.and(mode, 4095)
  Equal.trans(Bool, U32.is_lt(x, 4096), Nat.is_lt(U32.to_nat(x), U32.to_nat(4096)), True{}, Arr.AR.u32.lt(x, 4096), ANDU(mode, 4095))

# a mode of 12 bits is below 2^18
def MODE18(+mode: U32, +h: {U32.is_eq(U32.and(mode, 4095), mode) == True{} : Bool}) -> {U32.is_lt(mode, 262144) == True{} : Bool}:
  +e = Nt.ueq(U32.and(mode, 4095), mode, h)
  %e : {U32.is_lt(_, 262144) == True{} : Bool}
  ULT(U32.and(mode, 4095), 4096, 262144, M4096(mode), {==})

# Byte counts
# -----------

# slen counts the bytes of a string below Bd(Dd)
def SLW(+s: String, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +h: {Nat.is_lt(String.length(s), Lk.Bd(Dd)) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, 0)) == String.length(s) : Nat}:
  +L = String.length(s)
  +ez = Arr.C4.Nat.add_zero(L)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), Lk.Bd(Dd)), Nat.is_lt(L, Lk.Bd(Dd)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(Dd)), Nat.add(L, 0n), L, ez), h)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(s, 0)), Nat.add(L, 0n), L, PX.SLNd(Dd, h2, s, 0, 0n, {==}, h1), ez)

# a short string is below Bd(16) = 2^18
def SHB(+s: String, +h: {RX0.short(s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), Lk.Bd(16n)) == True{} : Bool}:
  Arr.BP.lt.trans(String.length(s), 65537n, Lk.Bd(16n), h, {==})

def SLS(+s: String, +h: {RX0.short(s) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(s, 0)) == String.length(s) : Nat}:
  SLW(s, 16n, {==}, SHB(s, h))

# not k < slen(s), s short: |s| <= k
def NLK(+k: U32, +s: String, +hs: {RX0.short(s) == True{} : Bool}, +h: {U32.is_lt(k, Ustar.slen(s, 0)) == False{} : Bool}) -> {Nat.is_lt(String.length(s), 1n+U32.to_nat(k)) == True{} : Bool}:
  +L = String.length(s)
  +S = U32.to_nat(Ustar.slen(s, 0))
  +e0 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), S), U32.is_lt(k, Ustar.slen(s, 0)), False{}, Equal.sym(Bool, U32.is_lt(k, Ustar.slen(s, 0)), Nat.is_lt(U32.to_nat(k), S), Arr.AR.u32.lt(k, Ustar.slen(s, 0))), h)
  +e1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k), L), Nat.is_lt(U32.to_nat(k), S), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(k), z), L, S, Equal.sym(Nat, S, L, SLS(s, hs))), e0)
  Nt.nlt.le(L, U32.to_nat(k), e1)

# Fields
# ------

# an id below 2^18
def XID(+v: U32, +hv: {U32.is_lt(v, 262144) == True{} : Bool}) -> {U64.low(Tar.num(Hd.f_id(v))) == v : U32}:
  Equal.cong(U64.U64, U32, z => U64.low(z), Tar.num(Hd.f_id(v)), U64.from_u32(v), R1.FID6(v, hv))

# an id not past 2^18 - 1 (no record)
def XIDN(+v: U32, +h: {U32.is_le(262144, v) == False{} : Bool}) -> {U64.low(Tar.num(Hd.f_id(v))) == v : U32}:
  XID(v, ULEF(262144, v, h))

# the mode's bits
def XMODE(+mode: U32, +h: {U32.is_eq(U32.and(mode, 4095), mode) == True{} : Bool}) -> {(U64.low(Tar.num(Hd.f_id(mode))) .&. 4095 : U32) == (mode .&. 4095 : U32) : U32}:
  Equal.cong(U64.U64, U32, z => (U64.low(z) .&. 4095 : U32), Tar.num(Hd.f_id(mode)), U64.from_u32(mode), R1.FID6(mode, MODE18(mode, h)))

# mtime in [0, 8^11)
def XMT(+t: U64.U64, +h: {Hd.mt_out(t) == False{} : Bool}) -> {Tar.num(Hd.f_mtime(t)) == t : U64.U64}:
  R1.FMT(t, Nt.not.f(U32.is_lt(U64.high(t), 2), Equal.sym(Bool, Hd.mt_out(t), False{}, h)))

# a user or group name with no record
def XUN(+s: String, +ok: {M.str_ok(s) == True{} : Bool}, +hs: {RX0.short(s) == True{} : Bool}, +hn: {Hd.name_pax(s) == False{} : Bool}) -> {Tar.cstrf(Ustar.field(32, s)) == s : String}:
  +h31 = Nt.ORL(U32.is_lt(31, Ustar.slen(s, 0)), Hd.nonascii(s), hn)
  R3.CSF(32, s, ok, Nt.lt.succ(String.length(s), 1n+U32.to_nat(31), NLK(31, s, hs, h31)))

# the link field holds the link when it needs no record
def LKF(+k: U32, +l: String, +hn: {Hd.link_pax(l) == False{} : Bool}) -> {Hd.link_field(k, l) == l : String}:
  +h100 = Nt.ORL(U32.is_lt(100, Ustar.slen(l, 0)), Hd.nonascii(l), hn)
  %Equal.sym(Bool, U32.is_lt(100, Ustar.slen(l, 0)), False{}, h100) : {Bool.pick(String, _, Hd.pick_s(U32.is_eq(k, 49), "././@LongHardLink", "././@LongSymLink"), l) == l : String}
  {==}

def XLK(+k: U32, +l: String, +ok: {M.str_ok(l) == True{} : Bool}, +hs: {RX0.short(l) == True{} : Bool}, +hn: {Hd.link_pax(l) == False{} : Bool}) -> {Tar.cstrf(Ustar.field(100, Hd.link_field(k, l))) == l : String}:
  +h100 = Nt.ORL(U32.is_lt(100, Ustar.slen(l, 0)), Hd.nonascii(l), hn)
  %Equal.sym(String, Hd.link_field(k, l), l, LKF(k, l, hn)) : {Tar.cstrf(Ustar.field(100, _)) == l : String}
  R3.CSF(100, l, ok, NLK(100, l, hs, h100))

# a device number field with no record
def XDV(dv: Bool, +v: U32, +h: {Bool.and(dv, U32.is_le(262144, v)) == False{} : Bool}) -> {U64.low(Tar.num(Hd.pick_s(dv, Hd.f_id(v), Hd.zdev()))) == Hd.pick(dv, v, 0) : U32}:
  match dv:
    case True{}:
      XIDN(v, h)
    case False{}:
      {==}
