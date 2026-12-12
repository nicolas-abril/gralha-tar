# bridge XMETA, layer 16 (S2 of the mt_* stream lemma, part 1): one pax
# record's key and value bytes read by rx15's model mf. U64 counters are
# targets L2/R2 given by their values (to_nat), so a lemma holds for any
# terms the walk computes.
#   KEYS  the key's bytes (no '='), in MKey: key collected as kacc(k, key)
#         (reversed, at most 16 bytes kept), r and left down by |k|;
#   EQB   the '=': mx_val decides the value's mode from the key;
#   KEEPV a kept value's bytes then its newline, in MKeep: the value
#         reversed onto the head Kv, the next record's length next (MLen).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./rx8.bend as R8
import ./rx15.bend as R15

# Bools
# -----

def AND1(a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def AND2(a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def NOTT(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# a U64 of value 0 is zero
def Z0(x: U64.U64, +h: {U64.to_nat(x) == 0n : Nat}) -> {U64.is_zero(x) == True{} : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), True{}, R15.ISZ(hi, lo), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U64.to_nat(U64.U64{hi, lo}), 0n, h))

# Key
# ---

# the key as MKey collects it: reversed, at most 16 bytes
def kacc(k: String, +key: String) -> String:
  match k:
    case SNil{}:
      key
    case SCon{Chr{c}, t}:
      kacc(t, Ustar.pick_s(U32.is_lt(Ustar.slen(key, 0), 16), SCon{Chr{c}, key}, key))

def KEYS(k: String, +T: String, +l: U64.U64, +pad: U32, +r: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +R2: U64.U64, +RR: Nat, +hn: {R8.noeq(k) == True{} : Bool}, +hl: {U64.to_nat(l) == Nat.add(String.length(k), U64.to_nat(L2)) : Nat}, +hr: {U64.to_nat(r) == Nat.add(String.length(k), 1n+RR) : Nat}, +hR: {U64.to_nat(R2) == 1n+RR : Nat}) -> {R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, String.append(k, T)) == R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, R2, dg, kacc(k, key), path, pl, hp, size, hs, err, kv}, T) : Tar.Mx}:
  match k:
    case SNil{}:
      +il = UP.INJ(l, L2, hl)
      +ir = UP.INJ(r, R2, Equal.trans(Nat, U64.to_nat(r), 1n+RR, U64.to_nat(R2), hr, Equal.sym(Nat, U64.to_nat(R2), 1n+RR, hR)))
      Equal.trans(Tar.Mx, R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, T), R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, T), R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, R2, dg, key, path, pl, hp, size, hs, err, kv}, T),
        Equal.cong(U64.U64, Tar.Mx, z => R15.mf(Tar.Mx{Tar.MKey{}, z, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, T), l, L2, il),
        Equal.cong(U64.U64, Tar.Mx, z => R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, z, dg, key, path, pl, hp, size, hs, err, kv}, T), r, R2, ir))
    case SCon{Chr{+c}, +t}:
      +l1 = U64.sub_u32(l, 1)
      +r1 = U64.sub_u32(r, 1)
      +hn1 = AND1(Bool.not(U32.is_eq(c, 61)), R8.noeq(t), hn)
      +hn2 = AND2(Bool.not(U32.is_eq(c, 61)), R8.noeq(t), hn)
      +e61 = NOTT(U32.is_eq(c, 61), hn1)
      +er = R15.D1(r, Nat.add(String.length(t), 1n+RR), hr)
      +nz = R15.NZ(r1, Nat.add(String.length(t), RR), Equal.trans(Nat, U64.to_nat(r1), Nat.add(String.length(t), 1n+RR), 1n+Nat.add(String.length(t), RR), er, Arr.C4.Nat.add_succ(String.length(t), RR)))
      +el = R15.D1(l, Nat.add(String.length(t), U64.to_nat(L2)), hl)
      +k2 = Ustar.pick_s(U32.is_lt(Ustar.slen(key, 0), 16), SCon{Chr{c}, key}, key)
      +s1 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_kb(z, U64.is_zero(r1), c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), U32.is_eq(c, 61), False{}, e61)
      +s2 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_kb(False{}, z, c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), U64.is_zero(r1), False{}, nz)
      +ih = KEYS(t, T, l1, pad, r1, dg, k2, path, pl, hp, size, hs, err, kv, L2, R2, RR, hn2, el, er, hR)
      Equal.trans(Tar.Mx, R15.mf(Tar.mx_kb(U32.is_eq(c, 61), U64.is_zero(r1), c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), R15.mf(Tar.mx_kb(False{}, U64.is_zero(r1), c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, R2, dg, kacc(t, k2), path, pl, hp, size, hs, err, kv}, T), s1,
        Equal.trans(Tar.Mx, R15.mf(Tar.mx_kb(False{}, U64.is_zero(r1), c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), R15.mf(Tar.mx_kb(False{}, False{}, c, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, l1, r1), String.append(t, T)), R15.mf(Tar.Mx{Tar.MKey{}, L2, pad, R2, dg, kacc(t, k2), path, pl, hp, size, hs, err, kv}, T), s2, ih))

# the '=': the value's mode from the key (r - 1 >= 1 bytes left: value, newline)
def EQB(+V: String, +l: U64.U64, +pad: U32, +r: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +RR: Nat, +hr: {U64.to_nat(r) == 2n+RR : Nat}) -> {R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}) == R15.mf(Tar.mx_val(String.eq(key, "htap"), String.eq(key, "ezis"), Bool.not(U32.is_eq(Tar.key_code(key), 0)), U64.lt(U64.from_u32(65537), U64.sub_u32(r, 1)), Tar.key_code(key), Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, U64.sub_u32(l, 1), U64.sub_u32(r, 1)), V) : Tar.Mx}:
  +r1 = U64.sub_u32(r, 1)
  +nz = R15.NZ(r1, RR, R15.D1(r, 1n+RR, hr))
  Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_eq(z, Tar.Mx{Tar.MKey{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, kv}, U64.sub_u32(l, 1), r1), V), U64.is_zero(r1), False{}, nz)

# Kept values
# -----------

# a kept value v and its newline cn: v reversed onto the head Kv
def KEEPV(v: String, +cn: U32, +T: String, +l: U64.U64, +pad: U32, +r: U64.U64, +dg: U32, +key: String, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +w: U32, +acc: String, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +hl: {U64.to_nat(l) == 1n+Nat.add(String.length(v), U64.to_nat(L2)) : Nat}, +hr: {U64.to_nat(r) == 1n+String.length(v) : Nat}) -> {R15.mf(Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, String.append(v, SCon{Chr{cn}, T})) == R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{w, Ustar.srev(v, acc)} <> kv}, T) : Tar.Mx}:
  match v:
    case SNil{}:
      +l1 = U64.sub_u32(l, 1)
      +r1 = U64.sub_u32(r, 1)
      +z = Z0(r1, R15.D1(r, 0n, hr))
      +il = UP.INJ(l1, L2, R15.D1(l, U64.to_nat(L2), hl))
      Equal.trans(Tar.Mx, R15.mf(Tar.mx_vb(U64.is_zero(r1), cn, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), T), R15.mf(Tar.mx_vb(True{}, cn, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), T), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, T),
        Equal.cong(Bool, Tar.Mx, q => R15.mf(Tar.mx_vb(q, cn, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), T), U64.is_zero(r1), True{}, z),
        Equal.cong(U64.U64, Tar.Mx, q => R15.mf(Tar.Mx{Tar.MLen{}, q, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, T), l1, L2, il))
    case SCon{Chr{+c}, +t}:
      +l1 = U64.sub_u32(l, 1)
      +r1 = U64.sub_u32(r, 1)
      +er = R15.D1(r, 1n+String.length(t), hr)
      +nz = R15.NZ(r1, String.length(t), er)
      +el = R15.D1(l, 1n+Nat.add(String.length(t), U64.to_nat(L2)), hl)
      +s1 = Equal.cong(Bool, Tar.Mx, q => R15.mf(Tar.mx_vb(q, c, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), String.append(t, SCon{Chr{cn}, T})), U64.is_zero(r1), False{}, nz)
      +ih = KEEPV(t, cn, T, l1, pad, r1, dg, key, path, pl, hp, size, hs, err, w, SCon{Chr{c}, acc}, kv, L2, el, er)
      Equal.trans(Tar.Mx, R15.mf(Tar.mx_vb(U64.is_zero(r1), c, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), String.append(t, SCon{Chr{cn}, T})), R15.mf(Tar.mx_vb(False{}, c, Tar.Mx{Tar.MKeep{}, l, pad, r, dg, key, path, pl, hp, size, hs, err, Tar.Kv{w, acc} <> kv}, l1, r1), String.append(t, SCon{Chr{cn}, T})), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{w, Ustar.srev(t, SCon{Chr{c}, acc})} <> kv}, T), s1, ih)
