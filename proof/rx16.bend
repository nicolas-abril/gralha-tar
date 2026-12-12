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
import ../../bend2-libs/proof-kit/packed.bend as Pk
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

# n bytes down, one at a time
def lsubn(+x: U64.U64, n: Nat) -> U64.U64:
  match n:
    case 0n:
      x
    case 1n+p:
      U64.sub_u32(lsubn(x, p), 1)

def LSUB(n: Nat, +x: U64.U64, +Y: Nat, +h: {U64.to_nat(x) == Nat.add(n, Y) : Nat}) -> {U64.to_nat(lsubn(x, n)) == Y : Nat}:
  match n:
    case 0n:
      h
    case 1n+(+p):
      R15.D1(lsubn(x, p), Y, LSUB(p, x, 1n+Y, Equal.trans(Nat, U64.to_nat(x), 1n+Nat.add(p, Y), Nat.add(p, 1n+Y), h, Equal.sym(Nat, Nat.add(p, 1n+Y), 1n+Nat.add(p, Y), Arr.C4.Nat.add_succ(p, Y)))))

# a < 1 + b when b < a fails the other way
def NL(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == False{} : Bool}:
  match a b:
    case 0n b:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+b) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(b, 0n), True{}, Equal.sym(Bool, Nat.is_lt(b, 0n), False{}, Pk.lt0(b)), h))
    case 1n+p 0n:
      Pk.lt0(p)
    case 1n+p 1n+q:
      NL(p, q, h)

# no value past 65536 bytes: r - 1 = |v| + 1 <= 65537 (the bound kept as the U64's value: no closed numeral is expanded)
def LONG(+A: U64.U64, +r1: U64.U64, +v: String, +h: {U64.to_nat(r1) == 1n+String.length(v) : Nat}, +hv: {Nat.is_lt(String.length(v), U64.to_nat(A)) == True{} : Bool}) -> {U64.lt(A, r1) == False{} : Bool}:
  Equal.trans(Bool, U64.lt(A, r1), Nat.is_lt(U64.to_nat(A), U64.to_nat(r1)), False{}, UP.LT(A, r1),
    Equal.trans(Bool, Nat.is_lt(U64.to_nat(A), U64.to_nat(r1)), Nat.is_lt(U64.to_nat(A), 1n+String.length(v)), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(U64.to_nat(A), z), U64.to_nat(r1), 1n+String.length(v), h),
      NL(U64.to_nat(A), String.length(v), hv)))

# a kept record's key, '=', value and newline, from MKey with no key yet
def RECK(+k: String, +v: String, +cn: U32, +T: String, +l: U64.U64, +pad: U32, +r: U64.U64, +dg: U32, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +K: String, +W: U32, +L2: U64.U64, +hn: {R8.noeq(k) == True{} : Bool}, +hK: {kacc(k, "") == K : String}, +hP: {String.eq(K, "htap") == False{} : Bool}, +hZ: {String.eq(K, "ezis") == False{} : Bool}, +hW: {Tar.key_code(K) == W : U32}, +hW0: {U32.is_eq(W, 0) == False{} : Bool}, +hv: {Nat.is_lt(String.length(v), U64.to_nat(U64.from_u32(65537))) == True{} : Bool}, +hl: {U64.to_nat(l) == Nat.add(String.length(k), 2n+Nat.add(String.length(v), U64.to_nat(L2))) : Nat}, +hr: {U64.to_nat(r) == Nat.add(String.length(k), 2n+String.length(v)) : Nat}) -> {R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, "", path, pl, hp, size, hs, err, kv}, String.append(k, SCon{Chr{61}, String.append(v, SCon{Chr{cn}, T})})) == R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T) : Tar.Mx}:
  +n = String.length(k)
  +L1 = lsubn(l, n)
  +R1 = lsubn(r, n)
  +V = String.append(v, SCon{Chr{cn}, T})
  +eL1 = LSUB(n, l, 2n+Nat.add(String.length(v), U64.to_nat(L2)), hl)
  +eR1 = LSUB(n, r, 2n+String.length(v), hr)
  +s1 = KEYS(k, SCon{Chr{61}, V}, l, pad, r, dg, "", path, pl, hp, size, hs, err, kv, L1, R1, 1n+String.length(v), hn, Equal.trans(Nat, U64.to_nat(l), Nat.add(n, 2n+Nat.add(String.length(v), U64.to_nat(L2))), Nat.add(n, U64.to_nat(L1)), hl, Equal.cong(Nat, Nat, z => Nat.add(n, z), 2n+Nat.add(String.length(v), U64.to_nat(L2)), U64.to_nat(L1), Equal.sym(Nat, U64.to_nat(L1), 2n+Nat.add(String.length(v), U64.to_nat(L2)), eL1))), hr, eR1)
  +s1k = Equal.cong(String, Tar.Mx, z => R15.mf(Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, z, path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}), kacc(k, ""), K, hK)
  +s2 = EQB(V, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv, String.length(v), eR1)
  +l1 = U64.sub_u32(L1, 1)
  +r1 = U64.sub_u32(R1, 1)
  +er1 = R15.D1(R1, 1n+String.length(v), eR1)
  +el1 = R15.D1(L1, 1n+Nat.add(String.length(v), U64.to_nat(L2)), eL1)
  +lg = LONG(U64.from_u32(65537), r1, v, er1, hv)
  +s3 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_val(z, String.eq(K, "ezis"), Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), String.eq(K, "htap"), False{}, hP)
  +s4 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_val(False{}, z, Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), String.eq(K, "ezis"), False{}, hZ)
  +s5 = Equal.cong(U32, Tar.Mx, z => R15.mf(Tar.mx_val(False{}, False{}, Bool.not(U32.is_eq(z, 0)), U64.lt(U64.from_u32(65537), r1), z, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), Tar.key_code(K), W, hW)
  +s6 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_val(False{}, False{}, Bool.not(z), U64.lt(U64.from_u32(65537), r1), W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), U32.is_eq(W, 0), False{}, hW0)
  +s7 = Equal.cong(Bool, Tar.Mx, z => R15.mf(Tar.mx_val(False{}, False{}, True{}, z, W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), U64.lt(U64.from_u32(65537), r1), False{}, lg)
  +s8 = KEEPV(v, cn, T, l1, pad, r1, dg, K, path, pl, hp, size, hs, err, W, "", kv, L2, el1, er1)
  Equal.trans(Tar.Mx, R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, "", path, pl, hp, size, hs, err, kv}, String.append(k, SCon{Chr{61}, V})), R15.mf(Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, kacc(k, ""), path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s1,
  Equal.trans(Tar.Mx, R15.mf(Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, kacc(k, ""), path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}), R15.mf(Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s1k,
  Equal.trans(Tar.Mx, R15.mf(Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, SCon{Chr{61}, V}), R15.mf(Tar.mx_val(String.eq(K, "htap"), String.eq(K, "ezis"), Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s2,
  Equal.trans(Tar.Mx, R15.mf(Tar.mx_val(String.eq(K, "htap"), String.eq(K, "ezis"), Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.mx_val(False{}, String.eq(K, "ezis"), Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s3,
  Equal.trans(Tar.Mx, R15.mf(Tar.mx_val(False{}, String.eq(K, "ezis"), Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.mx_val(False{}, False{}, Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s4,
  Equal.trans(Tar.Mx, R15.mf(Tar.mx_val(False{}, False{}, Bool.not(U32.is_eq(Tar.key_code(K), 0)), U64.lt(U64.from_u32(65537), r1), Tar.key_code(K), Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.mx_val(False{}, False{}, Bool.not(U32.is_eq(W, 0)), U64.lt(U64.from_u32(65537), r1), W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s5,
  Equal.trans(Tar.Mx, R15.mf(Tar.mx_val(False{}, False{}, Bool.not(U32.is_eq(W, 0)), U64.lt(U64.from_u32(65537), r1), W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.mx_val(False{}, False{}, True{}, U64.lt(U64.from_u32(65537), r1), W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s6,
  Equal.trans(Tar.Mx, R15.mf(Tar.mx_val(False{}, False{}, True{}, U64.lt(U64.from_u32(65537), r1), W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.mx_val(False{}, False{}, True{}, False{}, W, Tar.Mx{Tar.MKey{}, L1, pad, R1, dg, K, path, pl, hp, size, hs, err, kv}, l1, r1), V), R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{W, Ustar.srev(v, "")} <> kv}, T), s7, s8))))))))

# a kept key, instantiated: uname
def RECK_uname(+v: String, +cn: U32, +T: String, +l: U64.U64, +pad: U32, +r: U64.U64, +dg: U32, +path: String, +pl: U32, +hp: Bool, +size: U64.U64, +hs: Bool, +err: U32, +kv: List<&2, Tar.Kv>, +L2: U64.U64, +hv: {Nat.is_lt(String.length(v), U64.to_nat(U64.from_u32(65537))) == True{} : Bool}, +hl: {U64.to_nat(l) == Nat.add(String.length("uname"), 2n+Nat.add(String.length(v), U64.to_nat(L2))) : Nat}, +hr: {U64.to_nat(r) == Nat.add(String.length("uname"), 2n+String.length(v)) : Nat}) -> {R15.mf(Tar.Mx{Tar.MKey{}, l, pad, r, dg, "", path, pl, hp, size, hs, err, kv}, String.append("uname", SCon{Chr{61}, String.append(v, SCon{Chr{cn}, T})})) == R15.mf(Tar.Mx{Tar.MLen{}, L2, pad, U64.zero(), 0, "", path, pl, hp, size, hs, err, Tar.Kv{2, Ustar.srev(v, "")} <> kv}, T) : Tar.Mx}:
  RECK("uname", v, cn, T, l, pad, r, dg, path, pl, hp, size, hs, err, kv, "emanu", 2, L2, {==}, {==}, {==}, {==}, {==}, {==}, hv, hl, hr)
