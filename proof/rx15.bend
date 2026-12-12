# bridge XMETA, layer 15 (S1 of the mt_* stream lemma): a pure model of
# tar x's streamed pax read over the header's data bytes, and the walk's
# three ways of taking bytes from a window as that model.
# mb(m, c): one data byte c read in any mode (a byte mode: core's
# mx_byte; MSkip / MVal: one byte of a skip, as mt_take's chunk would do
# it one byte at a time); mf(m, s): the bytes s read in order. MFA: mf
# over a ++ b is mf over a, then b, so any split of the data into chunks
# gives the same state. The window as bytes: bstr(T, k, t), k bytes of
# toArr(T) from t (sk1's BV). The walk's takes (core's mt_take):
#   TAKE_SKIP  MSkip: clamp(left, room) bytes skipped == mf over them;
#   TAKE_VAL   MVal: clamp(rl, room) >= 1 bytes skipped == mf over them;
#   TAKE_BYTES a byte mode: mx_scan == mf over the J = scn(..) bytes it
#              read, the window position tadd(t, J); J >= 1 (SCN1) and
#              J + scr(..) == K (SCNR), K = clamp(left, room).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/nat.bend as Nx
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/byte-words/words.bend as Words
import ./sk1.bend as SK1

# The model
# ---------

def mbm(md: Tar.Md, +m: Tar.Mx, +c: U32) -> Tar.Mx:
  match md:
    case Tar.MHead{}:
      Tar.mx_md(m, Tar.MHead{}, U64.sub_u32(Tar.mx_left(m), 1))
    case Tar.MSkip{}:
      Tar.mx_md(m, Tar.MSkip{}, U64.sub_u32(Tar.mx_left(m), 1))
    case Tar.MLen{}:
      Tar.mx_byte(m, c)
    case Tar.MKey{}:
      Tar.mx_byte(m, c)
    case Tar.MPath{}:
      Tar.mx_byte(m, c)
    case Tar.MSize{}:
      Tar.mx_byte(m, c)
    case Tar.MVal{}:
      Tar.mt_vadv(U64.is_zero(U64.sub_u32(Tar.mx_rl(m), 1)), m, U64.sub_u32(Tar.mx_left(m), 1), U64.sub_u32(Tar.mx_rl(m), 1))
    case Tar.MName{}:
      Tar.mx_byte(m, c)
    case Tar.MKeep{}:
      Tar.mx_byte(m, c)
    case Tar.MLink{}:
      Tar.mx_byte(m, c)

# one data byte read
def mb(+m: Tar.Mx, +c: U32) -> Tar.Mx:
  mbm(Tar.mx_md_of(m), m, c)

# the data bytes s read in order
def mfs(s: String, m: Tar.Mx) -> Tar.Mx:
  match s:
    case SNil{}:
      m
    case SCon{Chr{c}, t}:
      mfs(t, mb(m, c))

def mf(m: Tar.Mx, s: String) -> Tar.Mx:
  mfs(s, m)

# chunks: a ++ b read is a read, then b
def MFA(a: String, +b: String, +m: Tar.Mx) -> {mf(m, String.append(a, b)) == mf(mf(m, a), b) : Tar.Mx}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      MFA(t, b, mb(m, c))

# Window bytes
# ------------

# k bytes of toArr(T) from t
def bstr(+T: Arr.D.BT, k: Nat, +t: U32) -> String:
  match k:
    case 0n:
      ""
    case 1n+p:
      SCon{Chr{SK1.BV(T, t)}, bstr(T, p, (t + 1 : U32))}

# t moved on n bytes, one at a time
def tadds(n: Nat, +t: U32) -> U32:
  match n:
    case 0n:
      t
    case 1n+p:
      tadds(p, (t + 1 : U32))

def tadd(+t: U32, n: Nat) -> U32:
  tadds(n, t)

def BLEN(+T: Arr.D.BT, k: Nat, +t: U32) -> {String.length(bstr(T, k, t)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, String.length(bstr(T, p, (t + 1 : U32))), p, BLEN(T, p, (t + 1 : U32)))

# j + r bytes from t: j bytes, then r from tadd(t, j)
def BSPLIT(+T: Arr.D.BT, j: Nat, +r: Nat, +t: U32) -> {bstr(T, Nat.add(j, r), t) == String.append(bstr(T, j, t), bstr(T, r, tadd(t, j))) : String}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(String, String, z => SCon{Chr{SK1.BV(T, t)}, z}, bstr(T, Nat.add(p, r), (t + 1 : U32)), String.append(bstr(T, p, (t + 1 : U32)), bstr(T, r, tadd((t + 1 : U32), p))), BSPLIT(T, p, r, (t + 1 : U32)))

# Counts
# ------

# x - 1 for a U64 x = 1 + n
def D1(+x: U64.U64, +n: Nat, +h: {U64.to_nat(x) == 1n+n : Nat}) -> {U64.to_nat(U64.sub_u32(x, 1)) == n : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U64.to_nat(x), U32.to_nat(1)), Nat.is_lt(1n+n, U32.to_nat(1)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U64.to_nat(x), 1n+n, h), Pk.lt0(n))
  +es = Equal.trans(Nat, Nat.sub(U64.to_nat(x), U32.to_nat(1)), Nat.sub(1n+n, U32.to_nat(1)), n, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(1)), U64.to_nat(x), 1n+n, h), Lk.sub0(n))
  Equal.trans(Nat, U64.to_nat(U64.sub_u32(x, 1)), Nat.sub(U64.to_nat(x), U32.to_nat(1)), n, UP.SUBU32LE(x, 1, hl), es)

def ISZ(+h: U32, +l: U32) -> {U64.is_zero(U64.U64{h, l}) == Nat.is_eq(U64.to_nat(U64.U64{h, l}), 0n) : Bool}:
  Equal.trans(Bool, Bool.and(U32.is_zero(h), U32.is_zero(l)), Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Nat.is_eq(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), 0n),
    Equal.sym(Bool, Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Bool.and(Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(U32.cmp(l, 0))), Nx.LEXEQ(U32.cmp(h, 0), U32.cmp(l, 0))),
    Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(U64.U64{h, l}, U64.zero()), Nat.cmp(U64.to_nat(U64.U64{h, l}), U64.to_nat(U64.zero())), UP.CMP(U64.U64{h, l}, U64.zero())))

# a U64 of value 1 + n is not zero
def NZ(x: U64.U64, +n: Nat, +h: {U64.to_nat(x) == 1n+n : Nat}) -> {U64.is_zero(x) == False{} : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), False{}, ISZ(hi, lo), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U64.to_nat(U64.U64{hi, lo}), 1n+n, h))

# x - k for k <= x, as K + (x - k) == x
def SUBK(+x: U64.U64, +k: U32, +K: Nat, +hk: {U32.to_nat(k) == K : Nat}, +hle: {Nat.is_lt(U64.to_nat(x), K) == False{} : Bool}) -> {U64.to_nat(x) == Nat.add(K, U64.to_nat(U64.sub_u32(x, k))) : Nat}:
  +hl = Equal.trans(Bool, Nat.is_lt(U64.to_nat(x), U32.to_nat(k)), Nat.is_lt(U64.to_nat(x), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U64.to_nat(x), z), U32.to_nat(k), K, hk), hle)
  +es = Equal.trans(Nat, U64.to_nat(U64.sub_u32(x, k)), Nat.sub(U64.to_nat(x), U32.to_nat(k)), Nat.sub(U64.to_nat(x), K), UP.SUBU32LE(x, k, hl), Equal.cong(Nat, Nat, z => Nat.sub(U64.to_nat(x), z), U32.to_nat(k), K, hk))
  Equal.sym(Nat, Nat.add(K, U64.to_nat(U64.sub_u32(x, k))), U64.to_nat(x), Equal.trans(Nat, Nat.add(K, U64.to_nat(U64.sub_u32(x, k))), Nat.add(K, Nat.sub(U64.to_nat(x), K)), U64.to_nat(x), Equal.cong(Nat, Nat, z => Nat.add(K, z), U64.to_nat(U64.sub_u32(x, k)), Nat.sub(U64.to_nat(x), K), es), Arr.V.Sub.back(U64.to_nat(x), K, hle)))

# MSkip
# -----

# a skip of |s| bytes: only left changes
def SKP(s: String, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +h: {U64.to_nat(left) == Nat.add(String.length(s), U64.to_nat(L2)) : Nat}) -> {mf(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, s) == Tar.Mx{Tar.MSkip{}, L2, pad, rl, dg, key, path, pl, hp, size, hs, err, kv} : Tar.Mx}:
  match s:
    case SNil{}:
      Equal.cong(U64.U64, Tar.Mx, z => Tar.Mx{Tar.MSkip{}, z, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, left, L2, UP.INJ(left, L2, h))
    case SCon{Chr{+c}, +t}:
      SKP(t, U64.sub_u32(left, 1), pad, rl, dg, key, path, pl, hp, size, hs, err, kv, L2, D1(left, Nat.add(String.length(t), U64.to_nat(L2)), h))

def TAKE_SKIP(+T: Arr.D.BT, -src: Tar.Src, +t: U32, +room: U32, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +K: Nat, +hk: {U32.to_nat(U64.clamp(left, room)) == K : Nat}, +hle: {Nat.is_lt(U64.to_nat(left), K) == False{} : Bool}) -> {Tar.mt_take(Tar.MSkip{}, Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, K, t)), (t + U64.clamp(left, room) : U32)}, Arr.AR.toArr(T), src} : Tar.Act}:
  +k = U64.clamp(left, room)
  +e0 = SUBK(left, k, K, hk, hle)
  +e1 = Equal.trans(Nat, U64.to_nat(left), Nat.add(K, U64.to_nat(U64.sub_u32(left, k))), Nat.add(String.length(bstr(T, K, t)), U64.to_nat(U64.sub_u32(left, k))), e0, Equal.cong(Nat, Nat, z => Nat.add(z, U64.to_nat(U64.sub_u32(left, k))), K, String.length(bstr(T, K, t)), Equal.sym(Nat, String.length(bstr(T, K, t)), K, BLEN(T, K, t))))
  +sk = SKP(bstr(T, K, t), left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv, U64.sub_u32(left, k), e1)
  Equal.cong(Tar.Mx, Tar.Act, z => Tar.AcWin{Tar.WMeta{z, (t + k : U32)}, Arr.AR.toArr(T), src}, Tar.Mx{Tar.MSkip{}, U64.sub_u32(left, k), pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, mf(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, K, t)), Equal.sym(Tar.Mx, mf(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, K, t)), Tar.Mx{Tar.MSkip{}, U64.sub_u32(left, k), pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, sk))

# MVal
# ----

# where an MVal skip ends: the record's end (the next record's length),
# or still in the value
def vend(b: Bool, +pad: U32, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +R2: U64.U64) -> Tar.Mx:
  match b:
    case True{}:
      Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, kv}
    case False{}:
      Tar.Mx{Tar.MVal{}, L2, pad, R2, dg, key, path, pl, hp, size, hs, err, kv}

def VADV(b: Bool, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +R2: U64.U64) -> {Tar.mt_vadv(b, Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, L2, R2) == vend(b, pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2) : Tar.Mx}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a skip of 1 + |s| value bytes
def VLP(s: String, +c: U32, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +R2: U64.U64, +hl: {U64.to_nat(left) == 1n+Nat.add(String.length(s), U64.to_nat(L2)) : Nat}, +hr: {U64.to_nat(rl) == 1n+Nat.add(String.length(s), U64.to_nat(R2)) : Nat}) -> {mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, SCon{Chr{c}, s}) == vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2) : Tar.Mx}:
  match s:
    case SNil{}:
      +l1 = U64.sub_u32(left, 1)
      +r1 = U64.sub_u32(rl, 1)
      +el = D1(left, Nat.add(0n, U64.to_nat(L2)), hl)
      +er = D1(rl, Nat.add(0n, U64.to_nat(R2)), hr)
      +a = VADV(U64.is_zero(r1), left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv, l1, r1)
      +il = UP.INJ(l1, L2, el)
      +ir = UP.INJ(r1, R2, er)
      Equal.trans(Tar.Mx, Tar.mt_vadv(U64.is_zero(r1), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), vend(U64.is_zero(r1), pad, dg, key, path, pl, hp, size, hs, err, kv, l1, r1), vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2), a,
        Equal.trans(Tar.Mx, vend(U64.is_zero(r1), pad, dg, key, path, pl, hp, size, hs, err, kv, l1, r1), vend(U64.is_zero(r1), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, r1), vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2),
          Equal.cong(U64.U64, Tar.Mx, z => vend(U64.is_zero(r1), pad, dg, key, path, pl, hp, size, hs, err, kv, z, r1), l1, L2, il),
          Equal.cong(U64.U64, Tar.Mx, z => vend(U64.is_zero(z), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, z), r1, R2, ir)))
    case SCon{Chr{+c2}, +t}:
      +l1 = U64.sub_u32(left, 1)
      +r1 = U64.sub_u32(rl, 1)
      +el = D1(left, Nat.add(String.length(SCon{Chr{c2}, t}), U64.to_nat(L2)), hl)
      +er = D1(rl, Nat.add(String.length(SCon{Chr{c2}, t}), U64.to_nat(R2)), hr)
      +nz = NZ(r1, Nat.add(String.length(t), U64.to_nat(R2)), er)
      +ih = VLP(t, c2, l1, pad, r1, dg, key, path, pl, hp, size, hs, err, kv, L2, R2, el, er)
      +st = Equal.cong(Bool, Tar.Mx, z => mf(Tar.mt_vadv(z, Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), SCon{Chr{c2}, t}), U64.is_zero(r1), False{}, nz)
      Equal.trans(Tar.Mx, mf(Tar.mt_vadv(U64.is_zero(r1), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), SCon{Chr{c2}, t}), mf(Tar.Mx{Tar.MVal{}, l1, pad, r1, dg, key, path, pl, hp, size, hs, err, kv}, SCon{Chr{c2}, t}), vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2), st, ih)

def TAKE_VAL(+T: Arr.D.BT, -src: Tar.Src, +t: U32, +room: U32, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +p: Nat, +hk: {U32.to_nat(U64.clamp(rl, room)) == 1n+p : Nat}, +hlr: {Nat.is_lt(U64.to_nat(rl), 1n+p) == False{} : Bool}, +hll: {Nat.is_lt(U64.to_nat(left), 1n+p) == False{} : Bool}) -> {Tar.mt_take(Tar.MVal{}, Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, 1n+p, t)), (t + U64.clamp(rl, room) : U32)}, Arr.AR.toArr(T), src} : Tar.Act}:
  +k = U64.clamp(rl, room)
  +L2 = U64.sub_u32(left, k)
  +R2 = U64.sub_u32(rl, k)
  +bl = Equal.sym(Nat, String.length(bstr(T, p, (t + 1 : U32))), p, BLEN(T, p, (t + 1 : U32)))
  +el = Equal.trans(Nat, U64.to_nat(left), Nat.add(1n+p, U64.to_nat(L2)), 1n+Nat.add(String.length(bstr(T, p, (t + 1 : U32))), U64.to_nat(L2)), SUBK(left, k, 1n+p, hk, hll), Equal.cong(Nat, Nat, z => 1n+Nat.add(z, U64.to_nat(L2)), p, String.length(bstr(T, p, (t + 1 : U32))), bl))
  +er = Equal.trans(Nat, U64.to_nat(rl), Nat.add(1n+p, U64.to_nat(R2)), 1n+Nat.add(String.length(bstr(T, p, (t + 1 : U32))), U64.to_nat(R2)), SUBK(rl, k, 1n+p, hk, hlr), Equal.cong(Nat, Nat, z => 1n+Nat.add(z, U64.to_nat(R2)), p, String.length(bstr(T, p, (t + 1 : U32))), bl))
  +v = VLP(bstr(T, p, (t + 1 : U32)), SK1.BV(T, t), left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv, L2, R2, el, er)
  +a = VADV(U64.is_zero(R2), left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv, L2, R2)
  +e = Equal.trans(Tar.Mx, Tar.mt_vadv(U64.is_zero(R2), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, L2, R2), vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2), mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, 1n+p, t)), a, Equal.sym(Tar.Mx, mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, 1n+p, t)), vend(U64.is_zero(R2), pad, dg, key, path, pl, hp, size, hs, err, kv, L2, R2), v))
  Equal.cong(Tar.Mx, Tar.Act, z => Tar.AcWin{Tar.WMeta{z, (t + k : U32)}, Arr.AR.toArr(T), src}, Tar.mt_vadv(U64.is_zero(R2), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, L2, R2), mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, 1n+p, t)), e)

# Byte modes
# ----------

# whether a scan that goes on reads in a byte mode
def bm(g: Bool, +m: Tar.Mx) -> Bool:
  match g:
    case False{}:
      True{}
    case True{}:
      Tar.mx_bmode(Tar.mx_md_of(m), True{})

# in a byte mode, mb is mx_byte
def MBB(md: Tar.Md, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +c: U32, +h: {Tar.mx_bmode(md, True{}) == True{} : Bool}) -> {mb(Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) == Tar.mx_byte(Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) : Tar.Mx}:
  match md:
    case Tar.MHead{}:
      Arr.C1.Bool.clash.ft({mb(Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) == Tar.mx_byte(Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) : Tar.Mx}, h)
    case Tar.MSkip{}:
      Arr.C1.Bool.clash.ft({mb(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) == Tar.mx_byte(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) : Tar.Mx}, h)
    case Tar.MLen{}:
      {==}
    case Tar.MKey{}:
      {==}
    case Tar.MPath{}:
      {==}
    case Tar.MSize{}:
      {==}
    case Tar.MVal{}:
      Arr.C1.Bool.clash.ft({mb(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) == Tar.mx_byte(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, c) : Tar.Mx}, h)
    case Tar.MName{}:
      {==}
    case Tar.MKeep{}:
      {==}
    case Tar.MLink{}:
      {==}

def MBX(m: Tar.Mx, +c: U32, +h: {Tar.mx_bmode(Tar.mx_md_of(m), True{}) == True{} : Bool}) -> {mb(m, c) == Tar.mx_byte(m, c) : Tar.Mx}:
  match m:
    case Tar.Mx{md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +size, +hs, +err, +kv}:
      MBB(md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv, c, h)

# the scan's go flag after a byte is bm-good
def BMG(md: Tar.Md, b: Bool, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>) -> {bm(Tar.mx_bmode(md, b), Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}) == True{} : Bool}:
  match md:
    case Tar.MHead{}:
      {==}
    case Tar.MSkip{}:
      {==}
    case Tar.MLen{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MKey{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MPath{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MSize{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MVal{}:
      {==}
    case Tar.MName{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MKeep{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case Tar.MLink{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}

def BMX(m: Tar.Mx) -> {bm(Tar.mx_bytes(m), m) == True{} : Bool}:
  match m:
    case Tar.Mx{md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +size, +hs, +err, +kv}:
      BMG(md, Bool.and(Bool.not(U64.is_zero(left)), U32.is_eq(err, 0)), left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv)

# the scan over the window as a tree
def ssc(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> Tar.Ms & U32:
  match k:
    case 0n:
      (Tar.Ms{m, Arr.AR.toArr(T), g}, t)
    case 1n+p:
      match g:
        case False{}:
          (Tar.Ms{m, Arr.AR.toArr(T), False{}}, t)
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          ssc(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32))

def SCAN(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> {Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t) == ssc(k, m, g, T, t) : Tar.Ms & U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match g:
        case False{}:
          {==}
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          Equal.trans(Tar.Ms & U32, Tar.mx_scan(p, Tar.ms_byte(Words.byte_at(Arr.AR.toArr(T), t), m), (t + 1 : U32)), Tar.mx_scan(p, Tar.ms_byte((Arr.AR.toArr(T), SK1.BV(T, t)), m), (t + 1 : U32)), ssc(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32)),
            Equal.cong(Array<U32> & U32, Tar.Ms & U32, z => Tar.mx_scan(p, Tar.ms_byte(z, m), (t + 1 : U32)), Words.byte_at(Arr.AR.toArr(T), t), (Arr.AR.toArr(T), SK1.BV(T, t)), SK1.BA(T, t)),
            SCAN(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32)))

# bytes the scan reads, bytes of the k it leaves, its last go flag
def scn(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      match g:
        case False{}:
          0n
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          1n+scn(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32))

def scr(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      match g:
        case False{}:
          1n+p
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          scr(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32))

def sgo(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> Bool:
  match k:
    case 0n:
      g
    case 1n+p:
      match g:
        case False{}:
          False{}
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          sgo(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32))

def SCNR(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32) -> {Nat.add(scn(k, m, g, T, t), scr(k, m, g, T, t)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match g:
        case False{}:
          {==}
        case True{}:
          +m2 = Tar.mx_byte(m, SK1.BV(T, t))
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(scn(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32)), scr(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32))), p, SCNR(p, m2, Tar.mx_bytes(m2), T, (t + 1 : U32)))

# a scan that starts reads a byte
def SCN1(+p: Nat, +m: Tar.Mx, +T: Arr.D.BT, +t: U32) -> {scn(1n+p, m, True{}, T, t) == 1n+scn(p, Tar.mx_byte(m, SK1.BV(T, t)), Tar.mx_bytes(Tar.mx_byte(m, SK1.BV(T, t))), T, (t + 1 : U32)) : Nat}:
  {==}

# the scan is mf over the bytes it reads
def SSC(k: Nat, +m: Tar.Mx, g: Bool, +T: Arr.D.BT, +t: U32, +h: {bm(g, m) == True{} : Bool}) -> {ssc(k, m, g, T, t) == (Tar.Ms{mf(m, bstr(T, scn(k, m, g, T, t), t)), Arr.AR.toArr(T), sgo(k, m, g, T, t)}, tadd(t, scn(k, m, g, T, t))) : Tar.Ms & U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      match g:
        case False{}:
          {==}
        case True{}:
          +c = SK1.BV(T, t)
          +m2 = Tar.mx_byte(m, c)
          +g2 = Tar.mx_bytes(m2)
          +n = scn(p, m2, g2, T, (t + 1 : U32))
          +ih = SSC(p, m2, g2, T, (t + 1 : U32), BMX(m2))
          +eb = Equal.cong(Tar.Mx, Tar.Ms & U32, z => (Tar.Ms{mf(z, bstr(T, n, (t + 1 : U32))), Arr.AR.toArr(T), sgo(p, m2, g2, T, (t + 1 : U32))}, tadd((t + 1 : U32), n)), m2, mb(m, c), Equal.sym(Tar.Mx, mb(m, c), m2, MBX(m, c, h)))
          Equal.trans(Tar.Ms & U32, ssc(p, m2, g2, T, (t + 1 : U32)), (Tar.Ms{mf(m2, bstr(T, n, (t + 1 : U32))), Arr.AR.toArr(T), sgo(p, m2, g2, T, (t + 1 : U32))}, tadd((t + 1 : U32), n)), (Tar.Ms{mf(mb(m, c), bstr(T, n, (t + 1 : U32))), Arr.AR.toArr(T), sgo(p, m2, g2, T, (t + 1 : U32))}, tadd((t + 1 : U32), n)), ih, eb)

# the scan mt_take starts, as mf over the J bytes it reads
def TBW(+m: Tar.Mx, +T: Arr.D.BT, -src: Tar.Src, +t: U32, +K: Nat, +h: {bm(True{}, m) == True{} : Bool}) -> {Tar.mx_scanned(Tar.mx_scan(K, Tar.Ms{m, Arr.AR.toArr(T), True{}}, t), src) == Tar.AcWin{Tar.WMeta{mf(m, bstr(T, scn(K, m, True{}, T, t), t)), tadd(t, scn(K, m, True{}, T, t))}, Arr.AR.toArr(T), src} : Tar.Act}:
  +e = Equal.trans(Tar.Ms & U32, Tar.mx_scan(K, Tar.Ms{m, Arr.AR.toArr(T), True{}}, t), ssc(K, m, True{}, T, t), (Tar.Ms{mf(m, bstr(T, scn(K, m, True{}, T, t), t)), Arr.AR.toArr(T), sgo(K, m, True{}, T, t)}, tadd(t, scn(K, m, True{}, T, t))), SCAN(K, m, True{}, T, t), SSC(K, m, True{}, T, t, h))
  Equal.cong(Tar.Ms & U32, Tar.Act, z => Tar.mx_scanned(z, src), Tar.mx_scan(K, Tar.Ms{m, Arr.AR.toArr(T), True{}}, t), (Tar.Ms{mf(m, bstr(T, scn(K, m, True{}, T, t), t)), Arr.AR.toArr(T), sgo(K, m, True{}, T, t)}, tadd(t, scn(K, m, True{}, T, t))), e)

# mt_take in a byte mode: mf over the J bytes the scan reads
def TAKE_BYTES(md: Tar.Md, +T: Arr.D.BT, -src: Tar.Src, +t: U32, +room: U32, +left: U64.U64, +pad: U32, +rl: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +h: {Tar.mx_bmode(md, True{}) == True{} : Bool}) -> {Tar.mt_take(md, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t), t)), tadd(t, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t))}, Arr.AR.toArr(T), src} : Tar.Act}:
  match md:
    case Tar.MHead{}:
      Arr.C1.Bool.clash.ft({Tar.mt_take(Tar.MHead{}, Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t), t)), tadd(t, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t))}, Arr.AR.toArr(T), src} : Tar.Act}, h)
    case Tar.MSkip{}:
      Arr.C1.Bool.clash.ft({Tar.mt_take(Tar.MSkip{}, Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t), t)), tadd(t, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MSkip{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t))}, Arr.AR.toArr(T), src} : Tar.Act}, h)
    case Tar.MLen{}:
      TBW(Tar.Mx{Tar.MLen{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MKey{}:
      TBW(Tar.Mx{Tar.MKey{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MPath{}:
      TBW(Tar.Mx{Tar.MPath{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MSize{}:
      TBW(Tar.Mx{Tar.MSize{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MVal{}:
      Arr.C1.Bool.clash.ft({Tar.mt_take(Tar.MVal{}, Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, Arr.AR.toArr(T), src, t, room) == Tar.AcWin{Tar.WMeta{mf(Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, bstr(T, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t), t)), tadd(t, scn(U32.to_nat(U64.clamp(left, room)), Tar.Mx{Tar.MVal{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, True{}, T, t))}, Arr.AR.toArr(T), src} : Tar.Act}, h)
    case Tar.MName{}:
      TBW(Tar.Mx{Tar.MName{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MKeep{}:
      TBW(Tar.Mx{Tar.MKeep{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
    case Tar.MLink{}:
      TBW(Tar.Mx{Tar.MLink{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, T, src, t, U32.to_nat(U64.clamp(left, room)), h)
