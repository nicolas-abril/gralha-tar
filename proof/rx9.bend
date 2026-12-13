# bridge XMETA, layer 9: the record values read back. pdec reads a
# U32's decimal (PDEC); p_secs and p_ns read an mtime value dec_s(t) ++
# frac(ns) back as t (PSECS) and, for ns < 10^9, as ns (PNS): the sign,
# then dec64's digits stop at frac's '.' (or the end); frac's digits are
# ns's nine with the trailing zeros cut (FGS), padded back with zeros.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/ustar/proof/px.bend as PX
import ../../bend2-libs/ustar/proof/dg.bend as DGL
import ../../bend2-libs/ustar/proof/dig.bend as DGT
import ../../bend2-libs/ustar/proof/rx.bend as URX
import ./rx6.bend as R6
import ./rx7.bend as R7

# Digits
# ------

# unoctal_dec over all-digit X with its own flag
def UAD(+X: String, +acc: U32, +h: {PX.alld(X) == True{} : Bool}) -> {Ustar.unoctal_dec(X, acc, Ustar.head_digit_dec(X)) == PX.uall(X, acc) : U32}:
  +e1 = Equal.cong(String, U32, z => Ustar.unoctal_dec(z, acc, Ustar.head_digit_dec(z)), X, String.append(X, SNil{}), Equal.sym(String, String.append(X, SNil{}), X, T1.sapp.nil(X)))
  Equal.trans(U32, Ustar.unoctal_dec(X, acc, Ustar.head_digit_dec(X)), Ustar.unoctal_dec(String.append(X, SNil{}), acc, Ustar.head_digit_dec(String.append(X, SNil{}))), PX.uall(X, acc), e1, PX.UA(X, SNil{}, acc, h))

def PDEC.m(+v: U32, nd: DGL.NDX<Ustar.ndigits(v), U32.to_nat(v)>) -> {Tar.pdec(Ustar.dec(v, "")) == v : U32}:
  match nd:
    case DGL.NDX{+R0, +hr, +h9, +hl, +hh}:
      +K = U32.to_nat(Ustar.ndigits(v))
      +X = Ustar.decw(K, v, SNil{})
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), PX.E10(K)), Nat.is_lt(U32.to_nat(v), PX.E10(1n+R0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(v), PX.E10(z)), K, 1n+R0, hr), hh)
      Equal.trans(U32, Tar.pdec(X), PX.uall(X, 0), v, UAD(X, 0, PX.alld.w(K, v, SNil{}, {==})), Nt.uinj(PX.uall(X, 0), v, PX.UVAL(K, v, hv)))

# pdec reads dec back
def PDEC(+v: U32) -> {Tar.pdec(Ustar.dec(v, "")) == v : U32}:
  PDEC.m(v, DGL.ND(v))

def UF(F: String, +acc: U64.U64, +ov: Bool) -> {Ustar.undec(F, acc, ov, False{}) == (acc, ov) : U64.U64 & Bool}:
  match F:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      {==}

# undec stops where the digits stop
def UAP(X: String, +F: String, +acc: U64.U64, +ov: Bool, +hF: {Ustar.head_digit_dec(F) == False{} : Bool}, +b: Bool, +e: {Ustar.head_digit_dec(X) == b : Bool}) -> {Ustar.undec(String.append(X, F), acc, ov, Ustar.head_digit_dec(String.append(X, F))) == Ustar.undec(X, acc, ov, Ustar.head_digit_dec(X)) : U64.U64 & Bool}:
  match X:
    case SNil{}:
      %Equal.sym(Bool, Ustar.head_digit_dec(F), False{}, hF) : {Ustar.undec(F, acc, ov, _) == Ustar.undec(SNil{}, acc, ov, Ustar.head_digit_dec(SNil{})) : U64.U64 & Bool}
      UF(F, acc, ov)
    case SCon{Chr{+c}, +t}:
      match b:
        case False{}:
          %Equal.sym(Bool, PX.dg(c), False{}, e) : {Ustar.undec(SCon{Chr{c}, String.append(t, F)}, acc, ov, _) == Ustar.undec(SCon{Chr{c}, t}, acc, ov, _) : U64.U64 & Bool}
          {==}
        case True{}:
          %Equal.sym(Bool, PX.dg(c), True{}, e) : {Ustar.undec(SCon{Chr{c}, String.append(t, F)}, acc, ov, _) == Ustar.undec(SCon{Chr{c}, t}, acc, ov, _) : U64.U64 & Bool}
          +x2 = U64.add(acc, acc)
          +x4 = U64.add(x2, x2)
          +x8 = U64.add(x4, x4)
          +x10 = U64.add(x8, x2)
          +d = U64.from_u32((c - 48 : U32))
          UAP(t, F, U64.add(x10, d), (ov || U64.carry(acc, acc) || U64.carry(x2, x2) || U64.carry(x4, x4) || U64.carry(x8, x2) || U64.carry(x10, d)), hF, Ustar.head_digit_dec(t), {==})

# Negation twice
# --------------

def Z0n(T: Nat, +e: {Nat.is_lt(0n, T) == False{} : Bool}) -> {T == 0n : Nat}:
  match T:
    case 0n:
      {==}
    case 1n+p:
      Arr.C1.Bool.clash.tf({1n+p == 0n : Nat}, e)

def AZ(+X: Nat) -> {Nat.add(0n, X) == X : Nat}:
  {==}

def NPOS(N: Nat, +T: Nat, +W: Nat, +e: {Nat.add(N, T) == W : Nat}, +hT: {Nat.is_lt(T, W) == True{} : Bool}) -> {Nat.is_lt(0n, N) == True{} : Bool}:
  match N:
    case 0n:
      +c = Equal.cong(Nat, Bool, z => Nat.is_lt(T, z), Nat.add(0n, T), W, e)
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(T, Nat.add(0n, T)), True{}, Equal.sym(Bool, Nat.is_lt(T, Nat.add(0n, T)), False{}, R7.NLTI(T)), Equal.trans(Bool, Nat.is_lt(T, Nat.add(0n, T)), Nat.is_lt(T, W), True{}, c, hT)))
    case 1n+p:
      {==}

def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def ADDCL(c: Nat, +a: Nat, +b: Nat, +e: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      e
    case 1n+(+q):
      ADDCL(q, a, b, Equal.cong(Nat, Nat, z => pr(z), 1n+Nat.add(q, a), 1n+Nat.add(q, b), e))

def NEGc(+t: U64.U64, b: Bool, +e: {Nat.is_lt(0n, U64.to_nat(t)) == b : Bool}) -> {U64.to_nat(U64.sub(U64.zero(), U64.sub(U64.zero(), t))) == U64.to_nat(t) : Nat}:
  match b:
    case False{}:
      +Z = U64.zero()
      +n = U64.sub(Z, t)
      +N = U64.to_nat(n)
      +T = U64.to_nat(t)
      +Mv = U64.to_nat(U64.sub(Z, n))
      +s1 = UP.SUBB(Z, t)
      +s2 = UP.SUBB(Z, n)
      +q1 = Equal.trans(Bool, U64.lt(Z, t), Nat.is_lt(0n, T), b, UP.LT(Z, t), e)
      +eT = Z0n(T, e)
      +c1 = Equal.cong(Bool, Nat, z => Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(z))), U64.lt(Z, t), False{}, q1)
      +E1 = Equal.trans(Nat, Nat.add(N, T), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, t)))), 0n, s1, Equal.trans(Nat, Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, t)))), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(False{}))), 0n, c1, {==}))
      +eN0 = Equal.trans(Nat, N, Nat.add(N, 0n), 0n, Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N)), Equal.trans(Nat, Nat.add(N, 0n), Nat.add(N, T), 0n, Equal.cong(Nat, Nat, z => Nat.add(N, z), 0n, T, Equal.sym(Nat, T, 0n, eT)), E1))
      +q2 = Equal.trans(Bool, U64.lt(Z, n), Nat.is_lt(0n, N), False{}, UP.LT(Z, n), Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), N, 0n, eN0))
      +c2 = Equal.cong(Bool, Nat, z => Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(z))), U64.lt(Z, n), False{}, q2)
      +E2 = Equal.trans(Nat, Nat.add(Mv, N), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, n)))), 0n, s2, Equal.trans(Nat, Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, n)))), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(False{}))), 0n, c2, {==}))
      +eM0 = Equal.trans(Nat, Mv, Nat.add(Mv, 0n), 0n, Equal.sym(Nat, Nat.add(Mv, 0n), Mv, Arr.C4.Nat.add_zero(Mv)), Equal.trans(Nat, Nat.add(Mv, 0n), Nat.add(Mv, N), 0n, Equal.cong(Nat, Nat, z => Nat.add(Mv, z), 0n, N, Equal.sym(Nat, N, 0n, eN0)), E2))
      Equal.trans(Nat, Mv, 0n, T, eM0, Equal.sym(Nat, T, 0n, eT))
    case True{}:
      +Z = U64.zero()
      +n = U64.sub(Z, t)
      +N = U64.to_nat(n)
      +T = U64.to_nat(t)
      +Mv = U64.to_nat(U64.sub(Z, n))
      +s1 = UP.SUBB(Z, t)
      +s2 = UP.SUBB(Z, n)
      +q1 = Equal.trans(Bool, U64.lt(Z, t), Nat.is_lt(0n, T), b, UP.LT(Z, t), e)
      +W = U64.up(64n, U64.bit(True{}))
      +c1 = Equal.cong(Bool, Nat, z => Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(z))), U64.lt(Z, t), True{}, q1)
      +c0 = Equal.cong(Nat, Nat, z => Nat.add(z, W), U64.to_nat(Z), 0n, {==})
      +E1 = Equal.trans(Nat, Nat.add(N, T), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, t)))), W, s1, Equal.trans(Nat, Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, t)))), Nat.add(U64.to_nat(Z), W), W, c1, Equal.trans(Nat, Nat.add(U64.to_nat(Z), W), Nat.add(0n, W), W, c0, AZ(W))))
      +hTW = Equal.trans(Bool, Nat.is_lt(T, W), Nat.is_lt(T, U64.up(64n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(T, U64.up(64n, z)), U64.bit(True{}), 1n, {==}), UP.VAL(t))
      +hN = NPOS(N, T, W, E1, hTW)
      +q2 = Equal.trans(Bool, U64.lt(Z, n), Nat.is_lt(0n, N), True{}, UP.LT(Z, n), hN)
      +c2 = Equal.cong(Bool, Nat, z => Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(z))), U64.lt(Z, n), True{}, q2)
      +E2 = Equal.trans(Nat, Nat.add(Mv, N), Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, n)))), W, s2, Equal.trans(Nat, Nat.add(U64.to_nat(Z), U64.up(64n, U64.bit(U64.lt(Z, n)))), Nat.add(U64.to_nat(Z), W), W, c2, Equal.trans(Nat, Nat.add(U64.to_nat(Z), W), Nat.add(0n, W), W, c0, AZ(W))))
      +E3 = Equal.trans(Nat, Nat.add(N, Mv), Nat.add(Mv, N), Nat.add(N, T), Arr.C4.Nat.add_comm(N, Mv), Equal.trans(Nat, Nat.add(Mv, N), W, Nat.add(N, T), E2, Equal.sym(Nat, Nat.add(N, T), W, E1)))
      ADDCL(N, Mv, T, E3)

def NEG2(+t: U64.U64) -> {U64.sub(U64.zero(), U64.sub(U64.zero(), t)) == t : U64.U64}:
  UP.INJ(U64.sub(U64.zero(), U64.sub(U64.zero(), t)), t, NEGc(t, Nat.is_lt(0n, U64.to_nat(t)), {==}))

# The sign
# --------

def E45(b: Bool, +c: U32, +hd: {PX.dg(c) == True{} : Bool}, +e: {U32.is_eq(c, 45) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +h1 = Equal.cong(U32, Bool, z => PX.dg(z), c, 45, Nt.ueq(c, 45, e))
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, PX.dg(45), PX.dg(c), True{}, Equal.sym(Bool, PX.dg(c), PX.dg(45), h1), hd))

# digits first: no '-'
def HN45(X: String, +F: String, +hA: {PX.alld(X) == True{} : Bool}, +hne: {String.eq(X, SNil{}) == False{} : Bool}) -> {Ustar.head_is(String.append(X, F), 45) == False{} : Bool}:
  match X:
    case SNil{}:
      Arr.C1.Bool.clash.tf({Ustar.head_is(String.append(SNil{}, F), 45) == False{} : Bool}, hne)
    case SCon{Chr{+c}, +t}:
      +hd = Arr.BP.and.l(PX.dg(c), PX.alld(t), hA)
      Equal.trans(Bool, U32.is_eq(c, 45), U32.is_eq(c, 45), False{}, {==}, E45(U32.is_eq(c, 45), c, hd, {==}))

def HN64(+t: U64.U64, +F: String) -> {Ustar.head_is(String.append(Ustar.dec64(t), F), 45) == False{} : Bool}:
  HN45(Ustar.dec64(t), F, DGT.DSL(64n, False{}, t, SNil{}, {==}), URX.D64NE(t))

# the sign is the head '-'
def SGH(b: Bool, +t: U64.U64, +F: String, +e: {U32.is_le(2147483648, U64.high(t)) == b : Bool}) -> {Ustar.head_is(String.append(Hd.dec_s(t), F), 45) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), True{}, e) : {Ustar.head_is(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), 45) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), False{}, e) : {Ustar.head_is(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), 45) == False{} : Bool}
      HN64(t, F)

# past the sign: the digits, then F
def SGV(b: Bool, +t: U64.U64, +F: String, +e: {U32.is_le(2147483648, U64.high(t)) == b : Bool}) -> {Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(String.append(Hd.dec_s(t), F), 45), 1n, 0n), String.append(Hd.dec_s(t), F)) == String.append(Ustar.dec64(Bool.pick(U64.U64, b, U64.sub(U64.zero(), t), t)), F) : String}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), True{}, e) : {Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), 45), 1n, 0n), String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F)) == String.append(Ustar.dec64(U64.sub(U64.zero(), t)), F) : String}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), False{}, e) : {Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F), 45), 1n, 0n), String.append(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t)), F)) == String.append(Ustar.dec64(t), F) : String}
      %Equal.sym(Bool, Ustar.head_is(String.append(Ustar.dec64(t), F), 45), False{}, HN64(t, F)) : {Ustar.sdrop(Bool.pick(Nat, _, 1n, 0n), String.append(Ustar.dec64(t), F)) == String.append(Ustar.dec64(t), F) : String}
      {==}

def PFIN(b: Bool, +t: U64.U64) -> {Tar.p_neg(b, Bool.pick(U64.U64, b, U64.sub(U64.zero(), t), t)) == t : U64.U64}:
  match b:
    case True{}:
      NEG2(t)
    case False{}:
      {==}

# p_secs reads the seconds back, before a tail that is not a digit
def PSECS(+t: U64.U64, +F: String, +hF: {Ustar.head_digit_dec(F) == False{} : Bool}) -> {Tar.p_secs(String.append(Hd.dec_s(t), F)) == t : U64.U64}:
  +b = U32.is_le(2147483648, U64.high(t))
  +V0 = String.append(Hd.dec_s(t), F)
  +w = Bool.pick(U64.U64, b, U64.sub(U64.zero(), t), t)
  +D = Ustar.dec64(w)
  +v = Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(V0, 45), 1n, 0n), V0)
  +c1 = Equal.cong(String, U64.U64, y => Tar.p_neg(Ustar.head_is(V0, 45), Tar.fst64(Ustar.undec(y, U64.zero(), False{}, Ustar.head_digit_dec(y)))), v, String.append(D, F), SGV(b, t, F, {==}))
  +c2 = Equal.cong(Bool, U64.U64, x => Tar.p_neg(x, Tar.fst64(Ustar.undec(String.append(D, F), U64.zero(), False{}, Ustar.head_digit_dec(String.append(D, F))))), Ustar.head_is(V0, 45), b, SGH(b, t, F, {==}))
  +c3 = Equal.cong(U64.U64 & Bool, U64.U64, r => Tar.p_neg(b, Tar.fst64(r)), Ustar.undec(String.append(D, F), U64.zero(), False{}, Ustar.head_digit_dec(String.append(D, F))), Ustar.undec(D, U64.zero(), False{}, Ustar.head_digit_dec(D)), UAP(D, F, U64.zero(), False{}, hF, Ustar.head_digit_dec(D), {==}))
  +c4 = Equal.cong(U64.U64 & Bool, U64.U64, r => Tar.p_neg(b, Tar.fst64(r)), Ustar.undec(D, U64.zero(), False{}, Ustar.head_digit_dec(D)), (w, False{}), DGT.Ldec64_back(w))
  +A0 = Tar.p_neg(Ustar.head_is(V0, 45), Tar.fst64(Ustar.undec(v, U64.zero(), False{}, Ustar.head_digit_dec(v))))
  +A1 = Tar.p_neg(Ustar.head_is(V0, 45), Tar.fst64(Ustar.undec(String.append(D, F), U64.zero(), False{}, Ustar.head_digit_dec(String.append(D, F)))))
  +A2 = Tar.p_neg(b, Tar.fst64(Ustar.undec(String.append(D, F), U64.zero(), False{}, Ustar.head_digit_dec(String.append(D, F)))))
  +A3 = Tar.p_neg(b, Tar.fst64(Ustar.undec(D, U64.zero(), False{}, Ustar.head_digit_dec(D))))
  Equal.trans(U64.U64, A0, A1, t, c1, Equal.trans(U64.U64, A1, A2, t, c2, Equal.trans(U64.U64, A2, A3, t, c3, Equal.trans(U64.U64, A3, Tar.p_neg(b, w), t, c4, PFIN(b, t)))))

# Nanoseconds
# -----------

def SDF(F: String) -> {Ustar.sdrop_digits(F, False{}) == F : String}:
  match F:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      {==}

# frac_go without stripping is decw
def FGF(n: Nat, +v: U32, +T: String) -> {Hd.frac_go(n, v, False{}, T) == Ustar.decw(n, v, T) : String}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      FGF(p, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, T})

# the trailing zeros frac_go cuts
def strip0(n: Nat, +v: U32) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Bool.pick(Nat, U32.is_eq((v % 10 : U32), 0), 1n+strip0(p, (v / 10 : U32)), 0n)

def zs(k: Nat) -> String:
  match k:
    case 0n:
      SNil{}
    case 1n+q:
      SCon{Chr{48}, zs(q)}

def ZC(k: Nat) -> {String.append(zs(k), SCon{Chr{48}, SNil{}}) == SCon{Chr{48}, zs(k)} : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(String, String, z => SCon{Chr{48}, z}, String.append(zs(q), SCon{Chr{48}, SNil{}}), SCon{Chr{48}, zs(q)}, ZC(q))

def ZA(a: Nat, +b: Nat) -> {zs(Nat.add(a, b)) == String.append(zs(a), zs(b)) : String}:
  match a:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(String, String, z => SCon{Chr{48}, z}, zs(Nat.add(q, b)), String.append(zs(q), zs(b)), ZA(q, b))

# frac_go's digits with the cut zeros back are decw
def FGS(n: Nat, +v: U32, b: Bool, +e: {U32.is_eq((v % 10 : U32), 0) == b : Bool}) -> {String.append(Hd.frac_go(n, v, True{}, SNil{}), zs(strip0(n, v))) == Ustar.decw(n, v, SNil{}) : String}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match b:
        case True{}:
          +q = (v / 10 : U32)
          %Equal.sym(Bool, U32.is_eq((v % 10 : U32), 0), True{}, e) : {String.append(Hd.frac_go(p, q, _, Hd.frac_d(_, (v % 10 : U32), SNil{})), zs(Bool.pick(Nat, _, 1n+strip0(p, q), 0n))) == Ustar.decw(1n+p, v, SNil{}) : String}
          +F1 = Hd.frac_go(p, q, True{}, SNil{})
          +s1 = strip0(p, q)
          +D1 = Ustar.decw(p, q, SNil{})
          +c = (48 + v % 10 : U32)
          +e48 = Equal.cong(U32, U32, z => (48 + z : U32), (v % 10 : U32), 0, Nt.ueq((v % 10 : U32), 0, e))
          +a1 = Equal.cong(String, String, z => String.append(F1, z), SCon{Chr{48}, zs(s1)}, String.append(zs(s1), SCon{Chr{48}, SNil{}}), Equal.sym(String, String.append(zs(s1), SCon{Chr{48}, SNil{}}), SCon{Chr{48}, zs(s1)}, ZC(s1)))
          +a2 = Equal.sym(String, String.append(String.append(F1, zs(s1)), SCon{Chr{48}, SNil{}}), String.append(F1, String.append(zs(s1), SCon{Chr{48}, SNil{}})), T1.sapp.assoc(F1, zs(s1), SCon{Chr{48}, SNil{}}))
          +a3 = Equal.cong(String, String, z => String.append(z, SCon{Chr{48}, SNil{}}), String.append(F1, zs(s1)), D1, FGS(p, q, U32.is_eq((q % 10 : U32), 0), {==}))
          +a4 = Equal.cong(U32, String, z => String.append(D1, SCon{Chr{z}, SNil{}}), 48, c, Equal.sym(U32, c, 48, e48))
          +a5 = Equal.sym(String, Ustar.decw(p, q, SCon{Chr{c}, SNil{}}), String.append(D1, SCon{Chr{c}, SNil{}}), PX.WA(p, q, SCon{Chr{c}, SNil{}}))
          Equal.trans(String, String.append(F1, SCon{Chr{48}, zs(s1)}), String.append(F1, String.append(zs(s1), SCon{Chr{48}, SNil{}})), Ustar.decw(p, q, SCon{Chr{c}, SNil{}}), a1,
            Equal.trans(String, String.append(F1, String.append(zs(s1), SCon{Chr{48}, SNil{}})), String.append(String.append(F1, zs(s1)), SCon{Chr{48}, SNil{}}), Ustar.decw(p, q, SCon{Chr{c}, SNil{}}), a2,
              Equal.trans(String, String.append(String.append(F1, zs(s1)), SCon{Chr{48}, SNil{}}), String.append(D1, SCon{Chr{48}, SNil{}}), Ustar.decw(p, q, SCon{Chr{c}, SNil{}}), a3,
                Equal.trans(String, String.append(D1, SCon{Chr{48}, SNil{}}), String.append(D1, SCon{Chr{c}, SNil{}}), Ustar.decw(p, q, SCon{Chr{c}, SNil{}}), a4, a5))))
        case False{}:
          +q = (v / 10 : U32)
          %Equal.sym(Bool, U32.is_eq((v % 10 : U32), 0), False{}, e) : {String.append(Hd.frac_go(p, q, _, Hd.frac_d(_, (v % 10 : U32), SNil{})), zs(Bool.pick(Nat, _, 1n+strip0(p, q), 0n))) == Ustar.decw(1n+p, v, SNil{}) : String}
          Equal.trans(String, String.append(Hd.frac_go(p, q, False{}, SCon{Chr{(48 + v % 10 : U32)}, SNil{}}), SNil{}), Hd.frac_go(p, q, False{}, SCon{Chr{(48 + v % 10 : U32)}, SNil{}}), Ustar.decw(p, q, SCon{Chr{(48 + v % 10 : U32)}, SNil{}}), T1.sapp.nil(Hd.frac_go(p, q, False{}, SCon{Chr{(48 + v % 10 : U32)}, SNil{}})), FGF(p, q, SCon{Chr{(48 + v % 10 : U32)}, SNil{}}))

def S0LE(n: Nat, +v: U32, b: Bool, +e: {U32.is_eq((v % 10 : U32), 0) == b : Bool}) -> {Nat.is_lt(strip0(n, v), 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match b:
        case True{}:
          %Equal.sym(Bool, U32.is_eq((v % 10 : U32), 0), True{}, e) : {Nat.is_lt(Bool.pick(Nat, _, 1n+strip0(p, (v / 10 : U32)), 0n), 2n+p) == True{} : Bool}
          S0LE(p, (v / 10 : U32), U32.is_eq(((v / 10 : U32) % 10 : U32), 0), {==})
        case False{}:
          %Equal.sym(Bool, U32.is_eq((v % 10 : U32), 0), False{}, e) : {Nat.is_lt(Bool.pick(Nat, _, 1n+strip0(p, (v / 10 : U32)), 0n), 2n+p) == True{} : Bool}
          {==}

def ADDSUB(m: Nat, n: Nat, +h: {Nat.is_lt(m, 1n+n) == True{} : Bool}) -> {Nat.add(m, Nat.sub(n, m)) == n : Nat}:
  match m:
    case 0n:
      PX.sub0(n)
    case 1n+(+q):
      match n:
        case 0n:
          Arr.C1.Bool.clash.ft({Nat.add(1n+q, Nat.sub(0n, 1n+q)) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Arr.V.Lt.no0(q)), h))
        case 1n+(+k):
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.sub(k, q)), k, ADDSUB(q, k, h))

# decw's first character is a digit
def HDW(k: Nat, +v: U32, +tail: String) -> {Ustar.head_digit_dec(Ustar.decw(1n+k, v, tail)) == True{} : Bool}:
  match k:
    case 0n:
      PX.dg.dig(v)
    case 1n+(+q):
      HDW(q, (v / 10 : U32), SCon{Chr{(48 + v % 10 : U32)}, tail})

# a U32 below 10^9 as a Nat bound
def B9U(+ns: U32, +h: {U32.is_lt(ns, 1000000000) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(ns), PX.E10(9n)) == True{} : Bool}:
  +P1 = (1 * 10 : U32)
  +P2 = (P1 * 10 : U32)
  +P3 = (P2 * 10 : U32)
  +P4 = (P3 * 10 : U32)
  +P5 = (P4 * 10 : U32)
  +P6 = (P5 * 10 : U32)
  +P7 = (P6 * 10 : U32)
  +P8 = (P7 * 10 : U32)
  +P9 = (P8 * 10 : U32)
  +e1 = DGL.ND.hp(1, 0n, {==}, {==})
  +e2 = DGL.ND.hp(P1, 1n, e1, {==})
  +e3 = DGL.ND.hp(P2, 2n, e2, {==})
  +e4 = DGL.ND.hp(P3, 3n, e3, {==})
  +e5 = DGL.ND.hp(P4, 4n, e4, {==})
  +e6 = DGL.ND.hp(P5, 5n, e5, {==})
  +e7 = DGL.ND.hp(P6, 6n, e6, {==})
  +e8 = DGL.ND.hp(P7, 7n, e7, {==})
  +e9 = DGL.ND.hp(P8, 8n, e8, {==})
  +hl = Equal.trans(Bool, U32.is_lt(ns, P9), U32.is_lt(ns, 1000000000), True{}, Equal.cong(U32, Bool, z => U32.is_lt(ns, z), P9, 1000000000, {==}), h)
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(ns), U32.to_nat(P9)), U32.is_lt(ns, P9), True{}, Equal.sym(Bool, U32.is_lt(ns, P9), Nat.is_lt(U32.to_nat(ns), U32.to_nat(P9)), Arr.AR.u32.lt(ns, P9)), hl)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(ns), PX.E10(9n)), Nat.is_lt(U32.to_nat(ns), U32.to_nat(P9)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(ns), z), PX.E10(9n), U32.to_nat(P9), Equal.sym(Nat, U32.to_nat(P9), PX.E10(9n), e9)), hn)

# the nine digits read back
def PNS9(+ns: U32, +hv: {Nat.is_lt(U32.to_nat(ns), PX.E10(9n)) == True{} : Bool}) -> {Ustar.unoctal_dec(Ustar.stake(9n, String.append(Hd.frac_go(9n, ns, True{}, ""), "000000000")), 0, True{}) == ns : U32}:
  +S = Hd.frac_go(9n, ns, True{}, SNil{})
  +m = strip0(9n, ns)
  +r = Nat.sub(9n, m)
  +D = Ustar.decw(9n, ns, SNil{})
  +eA = ADDSUB(m, 9n, S0LE(9n, ns, U32.is_eq((ns % 10 : U32), 0), {==}))
  +ez = Equal.trans(String, "000000000", zs(9n), zs(Nat.add(m, r)), {==}, Equal.cong(Nat, String, k => zs(k), 9n, Nat.add(m, r), Equal.sym(Nat, Nat.add(m, r), 9n, eA)))
  +a1 = Equal.cong(String, String, z => String.append(S, z), "000000000", zs(Nat.add(m, r)), ez)
  +a2 = Equal.cong(String, String, z => String.append(S, z), zs(Nat.add(m, r)), String.append(zs(m), zs(r)), ZA(m, r))
  +a3 = Equal.sym(String, String.append(String.append(S, zs(m)), zs(r)), String.append(S, String.append(zs(m), zs(r))), T1.sapp.assoc(S, zs(m), zs(r)))
  +a4 = Equal.cong(String, String, z => String.append(z, zs(r)), String.append(S, zs(m)), D, FGS(9n, ns, U32.is_eq((ns % 10 : U32), 0), {==}))
  +E = Equal.trans(String, String.append(S, "000000000"), String.append(S, zs(Nat.add(m, r))), String.append(D, zs(r)), a1, Equal.trans(String, String.append(S, zs(Nat.add(m, r))), String.append(S, String.append(zs(m), zs(r))), String.append(D, zs(r)), a2, Equal.trans(String, String.append(S, String.append(zs(m), zs(r))), String.append(String.append(S, zs(m)), zs(r)), String.append(D, zs(r)), a3, a4)))
  +eD = PX.len.w(9n, ns, SNil{})
  +h9 = Equal.trans(Bool, Nat.is_lt(9n, 1n+String.length(D)), Nat.is_lt(9n, 1n+Nat.add(9n, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(9n, 1n+z), String.length(D), Nat.add(9n, 0n), eD), {==})
  +st1 = R6.STA(9n, D, zs(r), h9)
  +st2 = Equal.trans(String, Ustar.stake(9n, D), Ustar.stake(String.length(D), D), D, Equal.cong(Nat, String, z => Ustar.stake(z, D), 9n, String.length(D), Equal.sym(Nat, String.length(D), 9n, eD)), PX.STK(D))
  +st = Equal.trans(String, Ustar.stake(9n, String.append(S, "000000000")), Ustar.stake(9n, String.append(D, zs(r))), D, Equal.cong(String, String, z => Ustar.stake(9n, z), String.append(S, "000000000"), String.append(D, zs(r)), E), Equal.trans(String, Ustar.stake(9n, String.append(D, zs(r))), Ustar.stake(9n, D), D, st1, st2))
  +u1 = Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, True{}), Ustar.stake(9n, String.append(S, "000000000")), D, st)
  +u2 = Equal.cong(Bool, U32, z => Ustar.unoctal_dec(D, 0, z), True{}, Ustar.head_digit_dec(D), Equal.sym(Bool, Ustar.head_digit_dec(D), True{}, HDW(8n, ns, SNil{})))
  +u3 = UAD(D, 0, PX.alld.w(9n, ns, SNil{}, {==}))
  +u4 = Nt.uinj(PX.uall(D, 0), ns, PX.UVAL(9n, ns, hv))
  Equal.trans(U32, Ustar.unoctal_dec(Ustar.stake(9n, String.append(S, "000000000")), 0, True{}), Ustar.unoctal_dec(D, 0, True{}), ns, u1, Equal.trans(U32, Ustar.unoctal_dec(D, 0, True{}), Ustar.unoctal_dec(D, 0, Ustar.head_digit_dec(D)), ns, u2, Equal.trans(U32, Ustar.unoctal_dec(D, 0, Ustar.head_digit_dec(D)), PX.uall(D, 0), ns, u3, u4)))

def H2(+f: String) -> U32:
  Tar.pick(Ustar.head_is(f, 46), Ustar.unoctal_dec(Ustar.stake(9n, String.append(Ustar.sdrop_digits(Ustar.sdrop(1n, f), False{}), "000000000")), 0, True{}), 0)

# frac does not start with a digit
def FRB(c: Bool, +S: String) -> {Ustar.head_digit_dec(Bool.pick(String, c, "", String.append(".", S))) == False{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def PNF(c: Bool, +ns: U32, +e: {U32.is_eq(ns, 0) == c : Bool}, +hv: {Nat.is_lt(U32.to_nat(ns), PX.E10(9n)) == True{} : Bool}) -> {H2(Bool.pick(String, c, "", String.append(".", Hd.frac_go(9n, ns, True{}, "")))) == ns : U32}:
  match c:
    case True{}:
      Equal.trans(U32, H2(""), 0, ns, {==}, Equal.sym(U32, ns, 0, Nt.ueq(ns, 0, e)))
    case False{}:
      +S = Hd.frac_go(9n, ns, True{}, "")
      Equal.trans(U32, Ustar.unoctal_dec(Ustar.stake(9n, String.append(Ustar.sdrop_digits(S, False{}), "000000000")), 0, True{}), Ustar.unoctal_dec(Ustar.stake(9n, String.append(S, "000000000")), 0, True{}), ns, Equal.cong(String, U32, z => Ustar.unoctal_dec(Ustar.stake(9n, String.append(z, "000000000")), 0, True{}), Ustar.sdrop_digits(S, False{}), S, SDF(S)), PNS9(ns, hv))

# p_ns reads the nanoseconds back
def PNS(+t: U64.U64, +ns: U32, +hns: {U32.is_lt(ns, 1000000000) == True{} : Bool}) -> {Tar.p_ns(String.append(Hd.dec_s(t), Hd.frac(ns))) == ns : U32}:
  +F = Hd.frac(ns)
  +b = U32.is_le(2147483648, U64.high(t))
  +V0 = String.append(Hd.dec_s(t), F)
  +w = Bool.pick(U64.U64, b, U64.sub(U64.zero(), t), t)
  +D = Ustar.dec64(w)
  +DF = String.append(D, F)
  +v = Ustar.sdrop(Bool.pick(Nat, Ustar.head_is(V0, 45), 1n, 0n), V0)
  +hF = FRB(U32.is_eq(ns, 0), Hd.frac_go(9n, ns, True{}, ""))
  +c1 = Equal.cong(String, U32, y => H2(Ustar.sdrop_digits(y, Ustar.head_digit_dec(y))), v, DF, SGV(b, t, F, {==}))
  +c2 = Equal.cong(String, U32, f => H2(f), Ustar.sdrop_digits(DF, Ustar.head_digit_dec(DF)), Ustar.sdrop_digits(F, Ustar.head_digit_dec(F)), PX.SDD(D, F, DGT.DSL(64n, False{}, w, SNil{}, {==})))
  +c3 = Equal.cong(Bool, U32, x => H2(Ustar.sdrop_digits(F, x)), Ustar.head_digit_dec(F), False{}, hF)
  +c4 = Equal.cong(String, U32, f => H2(f), Ustar.sdrop_digits(F, False{}), F, SDF(F))
  +A0 = H2(Ustar.sdrop_digits(v, Ustar.head_digit_dec(v)))
  +A1 = H2(Ustar.sdrop_digits(DF, Ustar.head_digit_dec(DF)))
  +A2 = H2(Ustar.sdrop_digits(F, Ustar.head_digit_dec(F)))
  +A3 = H2(Ustar.sdrop_digits(F, False{}))
  Equal.trans(U32, A0, A1, ns, c1, Equal.trans(U32, A1, A2, ns, c2, Equal.trans(U32, A2, A3, ns, c3, Equal.trans(U32, A3, H2(F), ns, c4, PNF(U32.is_eq(ns, 0), ns, {==}, B9U(ns, hns))))))
