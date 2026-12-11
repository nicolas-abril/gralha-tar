# bridge XMETA, layer 1: the header's numeric fields read back. core's
# num reads an octal field into a U64 (oct_go: 8 acc + digit, as x8 then
# add_u32). Over a run of octal digits whose value stays below 2^64 it
# is SPEC's octn (OGA, OGN), so the writer's 6-digit ids (OCT6: values
# below 2^18; bigger ones go in pax records) and 11-digit times and
# sizes (DIG11: below 8^11) read back as written; zdev reads 0 (ZDEV).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/SPEC.bend as U
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/proof/tar2.bend as T2
import ../../bend2-libs/ustar/proof/sl.bend as SL
import ../../bend2-libs/ustar/proof/dig.bend as DG
import ../../bend2-libs/ustar/proof/dec.bend as DC

# 8 a as x8 builds it
# -------------------

def D8(a: Nat) -> {Nat.double(Nat.double(Nat.double(a))) == Nat.mul(a, 8n) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 8n+z, Nat.double(Nat.double(Nat.double(p))), Nat.mul(p, 8n), D8(p))

def M8(+a: Nat) -> {DC.s8(a) == Nat.mul(a, 8n) : Nat}:
  +e2 = Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Nt.dbl.add(a))
  +e4 = Equal.trans(Nat, DC.s4(a), Nat.add(Nat.double(a), Nat.double(a)), Nat.double(Nat.double(a)), Equal.cong(Nat, Nat, z => Nat.add(z, z), DC.s2(a), Nat.double(a), e2), Equal.sym(Nat, Nat.double(Nat.double(a)), Nat.add(Nat.double(a), Nat.double(a)), Nt.dbl.add(Nat.double(a))))
  +e8 = Equal.trans(Nat, DC.s8(a), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(a))), Equal.cong(Nat, Nat, z => Nat.add(z, z), DC.s4(a), Nat.double(Nat.double(a)), e4), Equal.sym(Nat, Nat.double(Nat.double(Nat.double(a))), Nat.add(Nat.double(Nat.double(a)), Nat.double(Nat.double(a))), Nt.dbl.add(Nat.double(Nat.double(a)))))
  Equal.trans(Nat, DC.s8(a), Nat.double(Nat.double(Nat.double(a))), Nat.mul(a, 8n), e8, D8(a))

# oct_go's step: 8 A + d below 2^64 is its value
def STEP8(+x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +c: U32, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(Nat.add(Nat.mul(A, 8n), U32.to_nat((c - 48 : U32))), W) == True{} : Bool}) -> {U64.to_nat(U64.add_u32(Tar.x8(x), (c - 48 : U32))) == Nat.add(Nat.mul(A, 8n), U32.to_nat((c - 48 : U32))) : Nat}:
  +D = U32.to_nat((c - 48 : U32))
  +em = Equal.cong(Nat, Nat, z => Nat.add(z, D), DC.s8(A), Nat.mul(A, 8n), M8(A))
  +h9 = Nt.lt.sub(Nat.add(DC.s8(A), D), Nat.add(Nat.mul(A, 8n), D), W, em, hb)
  +h8 = Arr.V.Lt.mono(DC.s8(A), D, W, h9)
  +h4 = Arr.V.Lt.mono(DC.s4(A), DC.s4(A), W, h8)
  +h2 = Arr.V.Lt.mono(DC.s2(A), DC.s2(A), W, h4)
  +e2 = DC.ADDF(x, x, A, A, ha, ha, W, hW, h2)
  +e4 = DC.ADDF(DC.u2(x), DC.u2(x), DC.s2(A), DC.s2(A), e2, e2, W, hW, h4)
  +e8 = DC.ADDF(DC.u4(x), DC.u4(x), DC.s4(A), DC.s4(A), e4, e4, W, hW, h8)
  +ef = Equal.cong(Nat, Nat, z => Nat.add(z, D), U64.to_nat(Tar.x8(x)), DC.s8(A), e8)
  +hf = DC.LTW(Nat.add(U64.to_nat(Tar.x8(x)), D), W, hW, Nt.lt.sub(Nat.add(U64.to_nat(Tar.x8(x)), D), Nat.add(DC.s8(A), D), W, ef, h9))
  Equal.trans(Nat, U64.to_nat(U64.add_u32(Tar.x8(x), (c - 48 : U32))), Nat.add(U64.to_nat(Tar.x8(x)), D), Nat.add(Nat.mul(A, 8n), D), UP.ADDU32FIT(Tar.x8(x), (c - 48 : U32), hf), Equal.trans(Nat, Nat.add(U64.to_nat(Tar.x8(x)), D), Nat.add(DC.s8(A), D), Nat.add(Nat.mul(A, 8n), D), ef, em))

# X <= 8 X
def LE8(X: Nat) -> {Nat.is_lt(X, 1n+Nat.mul(X, 8n)) == True{} : Bool}:
  match X:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(p, Nat.mul(p, 8n), 7n+Nat.mul(p, 8n), LE8(p), Nt.le.addl(7n, Nat.mul(p, 8n)))

# octn.go never goes below its acc
def OGM(t: List<&2, U32>, +X: Nat) -> {Nat.is_lt(X, 1n+U.octn.go(t, X)) == True{} : Bool}:
  match t:
    case Nil{}:
      Nt.lt.self(X)
    case Con{+d, +u}:
      +X1 = Nat.add(Nat.mul(X, 8n), U32.to_nat((d - 48 : U32)))
      Nt.le.trans(X, X1, U.octn.go(u, X1), Nt.le.trans(X, Nat.mul(X, 8n), X1, LE8(X), Nt.le.addr(Nat.mul(X, 8n), U32.to_nat((d - 48 : U32)))), OGM(u, X1))

# The digits
# ----------

def FROMA(+x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}) -> {x == U64.from_nat(A) : U64.U64}:
  Equal.trans(U64.U64, x, U64.from_nat(U64.to_nat(x)), U64.from_nat(A), Equal.sym(U64.U64, U64.from_nat(U64.to_nat(x)), x, UP.FROMTO(x)), Equal.cong(Nat, U64.U64, z => U64.from_nat(z), U64.to_nat(x), A, ha))

# oct_go through a run of octal digits (after the first: blank False)
def OGA(X: String, +Y: String, +x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +h: {T2.alld(X) == True{} : Bool}, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(U.octn.go(BL.str_bytes(X), A), W) == True{} : Bool}) -> {Tar.oct_go(String.append(X, Y), x, Tar.hoct(String.append(X, Y)), False{}) == Tar.oct_go(Y, U64.from_nat(U.octn.go(BL.str_bytes(X), A)), Tar.hoct(Y), False{}) : U64.U64}:
  match X:
    case SNil{}:
      Equal.cong(U64.U64, U64.U64, z => Tar.oct_go(Y, z, Tar.hoct(Y), False{}), x, U64.from_nat(A), FROMA(x, A, ha))
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(T2.dig(c), T2.alld(t), h)
      +h2 = Arr.BP.and.r(T2.dig(c), T2.alld(t), h)
      +A2 = Nat.add(Nat.mul(A, 8n), U32.to_nat((c - 48 : U32)))
      +hA = Nt.ltB(A2, U.octn.go(BL.str_bytes(t), A2), W, OGM(BL.str_bytes(t), A2), hb)
      %Equal.sym(Bool, T2.dig(c), True{}, h1) : {Tar.oct_go(SCon{Chr{c}, String.append(t, Y)}, x, _, False{}) == Tar.oct_go(Y, U64.from_nat(U.octn.go(BL.str_bytes(t), A2)), Tar.hoct(Y), False{}) : U64.U64}
      OGA(t, Y, U64.add_u32(Tar.x8(x), (c - 48 : U32)), A2, STEP8(x, A, ha, c, W, hW, hA), h2, W, hW, hb)

# ... from the field's start (any blank flag), the run not empty
def OGN(X: String, +Y: String, +x: U64.U64, +A: Nat, +ha: {U64.to_nat(x) == A : Nat}, +h: {T2.alld(X) == True{} : Bool}, +hne: {Nat.is_lt(0n, String.length(X)) == True{} : Bool}, +b: Bool, +W: Nat, +hW: {U64.up(64n, 1n) == W : Nat}, +hb: {Nat.is_lt(U.octn.go(BL.str_bytes(X), A), W) == True{} : Bool}) -> {Tar.oct_go(String.append(X, Y), x, Tar.hoct(String.append(X, Y)), b) == Tar.oct_go(Y, U64.from_nat(U.octn.go(BL.str_bytes(X), A)), Tar.hoct(Y), False{}) : U64.U64}:
  match X:
    case SNil{}:
      Nt.nolt0({Tar.oct_go(Y, x, Tar.hoct(Y), b) == Tar.oct_go(Y, U64.from_nat(A), Tar.hoct(Y), False{}) : U64.U64}, 0n, hne)
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(T2.dig(c), T2.alld(t), h)
      +h2 = Arr.BP.and.r(T2.dig(c), T2.alld(t), h)
      +A2 = Nat.add(Nat.mul(A, 8n), U32.to_nat((c - 48 : U32)))
      +hA = Nt.ltB(A2, U.octn.go(BL.str_bytes(t), A2), W, OGM(BL.str_bytes(t), A2), hb)
      %Equal.sym(Bool, T2.dig(c), True{}, h1) : {Tar.oct_go(SCon{Chr{c}, String.append(t, Y)}, x, _, b) == Tar.oct_go(Y, U64.from_nat(U.octn.go(BL.str_bytes(t), A2)), Tar.hoct(Y), False{}) : U64.U64}
      OGA(t, Y, U64.add_u32(Tar.x8(x), (c - 48 : U32)), A2, STEP8(x, A, ha, c, W, hW, hA), h2, W, hW, hb)

# an octal digit is below 128 (num reads the field as octal)
def NB(+c: U32, +h: {T2.dig(c) == True{} : Bool}) -> {U32.is_le(128, c) == False{} : Bool}:
  +hl = Arr.BP.and.r(U32.is_ge(c, 48), U32.is_le(c, 55), h)
  +hn = Nt.not.t(Nat.is_lt(55n, U32.to_nat(c)), Equal.trans(Bool, True{}, U32.is_le(c, 55), Bool.not(Nat.is_lt(55n, U32.to_nat(c))), Equal.sym(Bool, U32.is_le(c, 55), True{}, hl), Arr.BP.U.le(c, 55)))
  +h56 = Nt.nlt.le(U32.to_nat(c), 55n, hn)
  +h128 = Nt.lt.le2(U32.to_nat(c), 56n, 128n, h56, {==})
  Equal.trans(Bool, U32.is_le(128, c), Bool.not(Nat.is_lt(U32.to_nat(c), 128n)), False{}, Arr.BP.U.le(128, c), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), 128n), True{}, h128))

# ... so a field starting with a run of digits is read as octal
def HDN(X: String, +Y: String, +h: {T2.alld(X) == True{} : Bool}, +hne: {Nat.is_lt(0n, String.length(X)) == True{} : Bool}) -> {U32.is_le(128, Ustar.head(String.append(X, Y))) == False{} : Bool}:
  match X:
    case SNil{}:
      Nt.nolt0({U32.is_le(128, Ustar.head(Y)) == False{} : Bool}, 0n, hne)
    case SCon{Chr{+c}, +t}:
      NB(c, Arr.BP.and.l(T2.dig(c), T2.alld(t), h))

# a field: a run of octal digits X (value V below 2^64) then a
# terminator T: num reads V, then T (a non-digit stops it: TSP)
def NUMD(+X: String, +T: String, +V: Nat, +h: {T2.alld(X) == True{} : Bool}, +hne: {Nat.is_lt(0n, String.length(X)) == True{} : Bool}, +eV: {U.octn(BL.str_bytes(X)) == V : Nat}, +hV: {Nat.is_lt(V, U64.up(64n, 1n)) == True{} : Bool}) -> {Tar.num(String.append(X, T)) == Tar.oct_go(T, U64.from_nat(V), Tar.hoct(T), False{}) : U64.U64}:
  +s = String.append(X, T)
  %Equal.sym(Bool, U32.is_le(128, Ustar.head(s)), False{}, HDN(X, T, h, hne)) : {Tar.num_if(_, s) == Tar.oct_go(T, U64.from_nat(V), Tar.hoct(T), False{}) : U64.U64}
  +hb = Nt.lt.sub(U.octn.go(BL.str_bytes(X), 0n), V, U64.up(64n, 1n), eV, hV)
  +O = U.octn.go(BL.str_bytes(X), 0n)
  Equal.trans(U64.U64, Tar.oct_go(s, U64.zero(), Tar.hoct(s), Tar.hblank(s, False{})), Tar.oct_go(T, U64.from_nat(O), Tar.hoct(T), False{}), Tar.oct_go(T, U64.from_nat(V), Tar.hoct(T), False{}),
    OGN(X, T, U64.zero(), 0n, {==}, h, hne, Tar.hblank(s, False{}), U64.up(64n, 1n), {==}, hb),
    Equal.cong(Nat, U64.U64, z => Tar.oct_go(T, U64.from_nat(z), Tar.hoct(T), False{}), O, V, eV))

# the terminators stop the read (w a variable: from_nat is never unfolded)
def TSP0(+w: U64.U64) -> {Tar.oct_go(" \0", w, Tar.hoct(" \0"), False{}) == w : U64.U64}:
  {==}

def TSP(+w: U64.U64) -> {Tar.oct_go(" ", w, Tar.hoct(" "), False{}) == w : U64.U64}:
  {==}

# a string of length 1 + n is not empty
def NE(+X: String, +n: Nat, +e: {String.length(X) == 1n+n : Nat}) -> {Nat.is_lt(0n, String.length(X)) == True{} : Bool}:
  Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), String.length(X), 1n+n, e)

# v < 2^d as a Nat bound (d a variable: a concrete 2^d is never expanded)
def UPW(+d: Nat, +v: U32, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hv: {U32.is_lt(v, Arr.AR.A.pow(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(v), Arr.AR.P2(d)) == True{} : Bool}:
  %Arr.AR.pow.val(d, hd) : {Nat.is_lt(U32.to_nat(v), _) == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), U32.to_nat(Arr.AR.A.pow(d))), U32.is_lt(v, Arr.AR.A.pow(d)), True{}, Equal.sym(Bool, U32.is_lt(v, Arr.AR.A.pow(d)), Nat.is_lt(U32.to_nat(v), U32.to_nat(Arr.AR.A.pow(d))), Arr.AR.u32.lt(v, Arr.AR.A.pow(d))), hv)

# v < 8^k (the power kept symbolic)
def U8K(+k: Nat, +v: U32, +hk: {Nat.is_lt(T2.T3(k), 32n) == True{} : Bool}, +hv: {U32.is_lt(v, Arr.AR.A.pow(T2.T3(k))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(v), T2.E8(k)) == True{} : Bool}:
  UPW(T2.T3(k), v, hk, hv)

def FU32(+v: U32) -> {U64.to_nat(U64.from_u32(v)) == U32.to_nat(v) : Nat}:
  {==}

# an id below 2^18: 6 octal digits, a space and a NUL
def OCT6(+v: U32, +hv: {U32.is_lt(v, 262144) == True{} : Bool}) -> {Tar.num(Ustar.octal(6n, v, " \0")) == U64.from_u32(v) : U64.U64}:
  +X = Ustar.octal(6n, v, SNil{})
  +hv8 = U8K(6n, v, {==}, hv)
  %Equal.sym(String, Ustar.octal(6n, v, " \0"), String.append(X, " \0"), T2.OA(6n, v, " \0")) : {Tar.num(_) == U64.from_u32(v) : U64.U64}
  +V = U64.to_nat(U64.from_u32(v))
  +eV = Equal.trans(Nat, U.octn(BL.str_bytes(X)), U32.to_nat(v), V, SL.ONV(6n, v, hv8), Equal.sym(Nat, V, U32.to_nat(v), FU32(v)))
  +e = NUMD(X, " \0", V, T2.alld.oct(6n, v, SNil{}, {==}), NE(X, 5n, DG.OLEN(6n, v, SNil{})), eV, UP.VAL(U64.from_u32(v)))
  Equal.trans(U64.U64, Tar.num(String.append(X, " \0")), U64.from_nat(V), U64.from_u32(v), Equal.trans(U64.U64, Tar.num(String.append(X, " \0")), Tar.oct_go(" \0", U64.from_nat(V), Tar.hoct(" \0"), False{}), U64.from_nat(V), e, TSP0(U64.from_nat(V))), UP.FROMTO(U64.from_u32(v)))

# a time or size below 8^11: 11 octal digits and a space
def DIG11(v: U64.U64, +hv: {U32.is_lt(U64.high(v), 2) == True{} : Bool}) -> {Tar.num(Ustar.digs(11n, v, 8, " ")) == v : U64.U64}:
  match v:
    case U64.U64{+hi, +lo}:
      +w : U64.U64 = U64.U64{hi, lo}
      +X = Ustar.digs(11n, w, 8, SNil{})
      %Equal.sym(String, Ustar.digs(11n, w, 8, " "), String.append(X, " "), DG.DA(11n, w, 8, " ")) : {Tar.num(_) == w : U64.U64}
      +V = U64.to_nat(w)
      +e = NUMD(X, " ", V, DG.DALL(11n, w, SNil{}, {==}), NE(X, 10n, DG.DLEN(11n, w, 8, SNil{})), DG.DNV(11n, w, DG.SM1(hi, lo, hv)), UP.VAL(w))
      Equal.trans(U64.U64, Tar.num(String.append(X, " ")), U64.from_nat(V), w, Equal.trans(U64.U64, Tar.num(String.append(X, " ")), Tar.oct_go(" ", U64.from_nat(V), Tar.hoct(" "), False{}), U64.from_nat(V), e, TSP(U64.from_nat(V))), UP.FROMTO(w))

# a device field written for a non-device: 0
def ZDEV() -> {Tar.num(Hd.zdev()) == U64.zero() : U64.U64}:
  {==}

# the writer's id field for an id below 2^18
def FID6(+v: U32, +hv: {U32.is_lt(v, 262144) == True{} : Bool}) -> {Tar.num(Hd.f_id(v)) == U64.from_u32(v) : U64.U64}:
  %Equal.sym(Bool, U32.is_lt(v, 262144), True{}, hv) : {Tar.num(Bool.pick(String, _, Ustar.octal(6n, v, " \0"), Bool.pick(String, U32.is_lt(v, 2097152), Ustar.octal(7n, v, "\0"), Bool.pick(String, U32.is_lt(v, 16777216), Ustar.octal(8n, v, ""), SCon{Chr{128}, SCon{Chr{0}, SCon{Chr{0}, SCon{Chr{0}, Hd.be32(v, "")}}}})))) == U64.from_u32(v) : U64.U64}
  OCT6(v, hv)

# the writer's mtime field for a time in [0, 8^11)
def FMT(+v: U64.U64, +hv: {U32.is_lt(U64.high(v), 2) == True{} : Bool}) -> {Tar.num(Hd.f_mtime(v)) == v : U64.U64}:
  +h = U64.high(v)
  +s = Hd.pick(U32.is_le(2147483648, h), 255, 0)
  %Equal.sym(Bool, U32.is_lt(h, 2), True{}, hv) : {Tar.num(Bool.pick(String, _, Ustar.digs(11n, v, 8, " "), SCon{Chr{(s .|. 128 : U32)}, SCon{Chr{s}, SCon{Chr{s}, Hd.be32(h, Hd.be32(U64.low(v), " "))}}})) == v : U64.U64}
  DIG11(v, hv)
