# bridge XMETA, layer 11: the record values are not empty when their
# record is present (rx10's RAPPf hypotheses hne_*): a U32's decimal never
# is (DECNE); link/uname/gname need a pax record only when not empty (LNE,
# NNE); the mtime value starts with dec_s's sign or digits (DSNE).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/dg.bend as DGL
import ../../bend2-libs/ustar/proof/rx.bend as URX

def ANDF(c: Bool, +x: Bool, +h: {x == False{} : Bool}) -> {Bool.and(c, x) == False{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      {==}

def SEQ(s: String, +h: {String.eq(s, "") == True{} : Bool}) -> {s == "" : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      Arr.C1.Bool.clash.ft({SCon{Chr{c}, t} == "" : String}, h)

def DWNE(k: Nat, +v: U32, +tail: String, +h: {String.eq(tail, "") == False{} : Bool}) -> {String.eq(Ustar.decw(k, v, tail), "") == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      DWNE(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail}, {==})

def DECNE.m(+v: U32, nd: DGL.NDX<Ustar.ndigits(v), U32.to_nat(v)>) -> {String.eq(Ustar.dec(v, ""), "") == False{} : Bool}:
  match nd:
    case DGL.NDX{+R0, +hr, +h9, +hl, +hh}:
      +K = U32.to_nat(Ustar.ndigits(v))
      Equal.trans(Bool, String.eq(Ustar.decw(K, v, ""), ""), String.eq(Ustar.decw(1n+R0, v, ""), ""), False{}, Equal.cong(Nat, Bool, z => String.eq(Ustar.decw(z, v, ""), ""), K, 1n+R0, hr), DWNE(R0, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, ""}, {==}))

# a U32's decimal is not empty
def DECNE(+v: U32) -> {String.eq(Ustar.dec(v, ""), "") == False{} : Bool}:
  DECNE.m(v, DGL.ND(v))

def DNE(c: Bool, +v: U32) -> {Bool.and(c, String.eq(Ustar.dec(v, ""), "")) == False{} : Bool}:
  ANDF(c, String.eq(Ustar.dec(v, ""), ""), DECNE(v))

# a link in a record is not empty
def LNE(b: Bool, +l: String, +e: {String.eq(l, "") == b : Bool}) -> {Bool.and(Hd.link_pax(l), b) == False{} : Bool}:
  match b:
    case False{}:
      ANDF(Hd.link_pax(l), False{}, {==})
    case True{}:
      Equal.trans(Bool, Bool.and(Hd.link_pax(l), True{}), Bool.and(Hd.link_pax(""), True{}), False{}, Equal.cong(String, Bool, z => Bool.and(Hd.link_pax(z), True{}), l, "", SEQ(l, e)), {==})

# an owner name in a record is not empty
def NNE(b: Bool, +s: String, +e: {String.eq(s, "") == b : Bool}) -> {Bool.and(Hd.name_pax(s), b) == False{} : Bool}:
  match b:
    case False{}:
      ANDF(Hd.name_pax(s), False{}, {==})
    case True{}:
      Equal.trans(Bool, Bool.and(Hd.name_pax(s), True{}), Bool.and(Hd.name_pax(""), True{}), False{}, Equal.cong(String, Bool, z => Bool.and(Hd.name_pax(z), True{}), s, "", SEQ(s, e)), {==})

def APNE(X: String, +F: String, +h: {String.eq(X, "") == False{} : Bool}) -> {String.eq(String.append(X, F), "") == False{} : Bool}:
  match X:
    case SNil{}:
      Arr.C1.Bool.clash.tf({String.eq(String.append(SNil{}, F), "") == False{} : Bool}, h)
    case SCon{Chr{c}, t}:
      {==}

def DSB(b: Bool, +t: U64.U64, +F: String, +e: {U32.is_le(2147483648, U64.high(t)) == b : Bool}) -> {String.eq(String.append(Hd.dec_s(t), F), "") == False{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), True{}, e) : {String.eq(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), "") == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), False{}, e) : {String.eq(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), "") == False{} : Bool}
      APNE(Ustar.dec64(t), F, URX.D64NE(t))

# the mtime value is not empty
def DSNE(c: Bool, +t: U64.U64, +F: String) -> {Bool.and(c, String.eq(String.append(Hd.dec_s(t), F), "")) == False{} : Bool}:
  ANDF(c, String.eq(String.append(Hd.dec_s(t), F), ""), DSB(U32.is_le(2147483648, U64.high(t)), t, F, {==}))
