# bridge XMETA, layer 3: ustar.bend's field and core's cstrf. A field of
# n bytes (n below 2^32) has n bytes whatever its text (FLEN: the text
# cut or NUL-padded); a text shorter than n is followed by NULs (FSH),
# so cstrf reads back a text of bytes 1..255 (CSF).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/proof/tar1.bend as T1

# Nat
# ---

def AZ(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  Arr.C4.Nat.add_zero(a)

# min(N, L) <= N
def MINLE(N: Nat, L: Nat) -> {Nat.is_lt(Nat.min(N, L), 1n+N) == True{} : Bool}:
  match N L:
    case 0n _:
      {==}
    case 1n+np 0n:
      {==}
    case 1n+np 1n+lp:
      MINLE(np, lp)

# m <= N: m + (N - m) = N
def ASUB(m: Nat, N: Nat, h: {Nat.is_lt(m, 1n+N) == True{} : Bool}) -> {Nat.add(m, Nat.sub(N, m)) == N : Nat}:
  match m N:
    case 0n 0n:
      {==}
    case 0n 1n+np:
      {==}
    case 1n+mp 0n:
      Arr.C1.Bool.clash.ft({1n+Nat.add(mp, 0n) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(1n+mp, 1n), True{}, Equal.sym(Bool, Nat.is_lt(1n+mp, 1n), False{}, Nt.lt0(mp)), h))
    case 1n+(+mp) 1n+(+np):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(mp, Nat.sub(np, mp)), np, ASUB(mp, np, h))

# Lengths
# -------

def SRL(x: String, +acc: String) -> {String.length(Ustar.srev(x, acc)) == Nat.add(String.length(x), String.length(acc)) : Nat}:
  match x:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.trans(Nat, String.length(Ustar.srev(t, SCon{h, acc})), Nat.add(String.length(t), 1n+String.length(acc)), 1n+Nat.add(String.length(t), String.length(acc)), SRL(t, SCon{h, acc}), Arr.C4.Nat.add_succ(String.length(t), String.length(acc)))

def STRL(k: Nat, s: String, +acc: String) -> {String.length(Ustar.stake_rev(k, s, acc)) == Nat.add(Nat.min(k, String.length(s)), String.length(acc)) : Nat}:
  match k s:
    case 0n r:
      {==}
    case 1n+(+p) SNil{}:
      {==}
    case 1n+(+p) SCon{+h, +t}:
      Equal.trans(Nat, String.length(Ustar.stake_rev(p, t, SCon{h, acc})), Nat.add(Nat.min(p, String.length(t)), 1n+String.length(acc)), 1n+Nat.add(Nat.min(p, String.length(t)), String.length(acc)), STRL(p, t, SCon{h, acc}), Arr.C4.Nat.add_succ(Nat.min(p, String.length(t)), String.length(acc)))

# the first N bytes of s: min(N, |s|) of them
def STL(+N: Nat, +s: String) -> {String.length(Ustar.stake(N, s)) == Nat.min(N, String.length(s)) : Nat}:
  +R = Ustar.stake_rev(N, s, SNil{})
  +m = Nat.min(N, String.length(s))
  Equal.trans(Nat, String.length(Ustar.srev(R, SNil{})), Nat.add(String.length(R), 0n), m, SRL(R, SNil{}), Equal.trans(Nat, Nat.add(String.length(R), 0n), String.length(R), m, AZ(String.length(R)), Equal.trans(Nat, String.length(R), Nat.add(m, 0n), m, STRL(N, s, SNil{}), AZ(m))))

# scap counts min(k, |s|) onto acc (no wrap below 2^32)
def SCV(k: Nat, s: String, +acc: U32, +A: Nat, +ha: {U32.to_nat(acc) == A : Nat}, +W: Nat, +hW: {Arr.C4.Nat.up(32n, 1n) == W : Nat}, +hb: {Nat.is_lt(Nat.add(A, k), W) == True{} : Bool}) -> {U32.to_nat(Ustar.scap(k, s, acc)) == Nat.add(A, Nat.min(k, String.length(s))) : Nat}:
  match k s:
    case 0n r:
      Equal.trans(Nat, U32.to_nat(acc), A, Nat.add(A, 0n), ha, Equal.sym(Nat, Nat.add(A, 0n), A, AZ(A)))
    case 1n+(+p) SNil{}:
      Equal.trans(Nat, U32.to_nat(acc), A, Nat.add(A, 0n), ha, Equal.sym(Nat, Nat.add(A, 0n), A, AZ(A)))
    case 1n+(+p) SCon{h, +t}:
      +es = Arr.C4.Nat.add_succ(A, p)
      +hb2 = Nt.lt.sub(1n+Nat.add(A, p), Nat.add(A, 1n+p), W, Equal.sym(Nat, Nat.add(A, 1n+p), 1n+Nat.add(A, p), es), hb)
      +hbU = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(A, p), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+Nat.add(A, p), W), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Nat.add(A, p), z), Arr.C4.Nat.up(32n, 1n), W, hW), hb2)
      +h1 = Nt.ltB(1n+A, 1n+Nat.add(A, p), Arr.C4.Nat.up(32n, 1n), Nt.le.addr(A, p), hbU)
      +m = Nat.min(p, String.length(t))
      Equal.trans(Nat, U32.to_nat(Ustar.scap(p, t, (acc + 1 : U32))), 1n+Nat.add(A, m), Nat.add(A, 1n+m), SCV(p, t, (acc + 1 : U32), 1n+A, Nt.succ.gen(acc, A, ha, h1), W, hW, hb2), Equal.sym(Nat, Nat.add(A, 1n+m), 1n+Nat.add(A, m), Arr.C4.Nat.add_succ(A, m)))

# ustar.bend's pick, read as a Nat: the count when below n, else n
def PICKM(b: Bool, +c: U32, +n: U32, +m: Nat, +N: Nat, +eb: {U32.is_lt(c, n) == b : Bool}, +ec: {U32.to_nat(c) == m : Nat}, +hn: {U32.to_nat(n) == N : Nat}, +hm: {Nat.is_lt(m, 1n+N) == True{} : Bool}) -> {U32.to_nat(Ustar.pick(b, c, n)) == m : Nat}:
  match b:
    case True{}:
      ec
    case False{}:
      +e1 = Equal.trans(Bool, Nat.is_lt(m, N), U32.is_lt(c, n), False{}, Equal.sym(Bool, U32.is_lt(c, n), Nat.is_lt(m, N), Equal.trans(Bool, U32.is_lt(c, n), Nat.is_lt(U32.to_nat(c), U32.to_nat(n)), Nat.is_lt(m, N), Arr.AR.u32.lt(c, n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(n)), Nat.is_lt(m, U32.to_nat(n)), Nat.is_lt(m, N), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(n)), U32.to_nat(c), m, ec), Equal.cong(Nat, Bool, z => Nat.is_lt(m, z), U32.to_nat(n), N, hn)))), eb)
      +emN = Nt.antisym(m, N, e1, Nt.le.flip(m, N, hm))
      Equal.trans(Nat, U32.to_nat(n), N, m, hn, Equal.sym(Nat, m, N, emN))

# a field of n bytes has n bytes
def FLEN(+n: U32, +N: Nat, +hn: {U32.to_nat(n) == N : Nat}, +s: String, +hB: {Nat.is_lt(N, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {String.length(Ustar.field(n, s)) == N : Nat}:
  +L = String.length(s)
  +m = Nat.min(N, L)
  +c = Ustar.scap(N, s, 0)
  +pk = Ustar.pick(U32.is_lt(c, n), c, n)
  %Equal.sym(Nat, U32.to_nat(n), N, hn) : {String.length(String.append(Ustar.stake(_, s), Ustar.sfill(U32.to_nat((n - Ustar.pick(U32.is_lt(Ustar.scap(_, s, 0), n), Ustar.scap(_, s, 0), n) : U32)), 0, SNil{}))) == N : Nat}
  +hm = MINLE(N, L)
  +W = Arr.C4.Nat.up(32n, 1n)
  +hb0 = Equal.trans(Bool, Nat.is_lt(Nat.add(0n, N), W), Nat.is_lt(N, W), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, W), Nat.add(0n, N), N, {==}), hB)
  +ec = SCV(N, s, 0, 0n, {==}, W, {==}, hb0)
  +ep = PICKM(U32.is_lt(c, n), c, n, m, N, {==}, ec, hn, hm)
  +hnl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(pk)), Nat.is_lt(N, m), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(pk)), Nat.is_lt(N, U32.to_nat(pk)), Nat.is_lt(N, m), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(pk)), U32.to_nat(n), N, hn), Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(pk), m, ep)), Nt.le.flip(m, N, hm))
  +es = Equal.trans(Nat, U32.to_nat((n - pk : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(pk)), Nat.sub(N, m), Arr.BP.U.sub(n, pk, hnl), Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(pk)), Nat.sub(N, U32.to_nat(pk)), Nat.sub(N, m), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(pk)), U32.to_nat(n), N, hn), Equal.cong(Nat, Nat, z => Nat.sub(N, z), U32.to_nat(pk), m, ep)))
  +K = U32.to_nat((n - pk : U32))
  +ef = Equal.trans(Nat, String.length(Ustar.sfill(K, 0, SNil{})), Nat.add(K, 0n), Nat.sub(N, m), T1.sfill.len(K, 0, SNil{}), Equal.trans(Nat, Nat.add(K, 0n), K, Nat.sub(N, m), AZ(K), es))
  Equal.trans(Nat, String.length(String.append(Ustar.stake(N, s), Ustar.sfill(K, 0, SNil{}))), Nat.add(m, Nat.sub(N, m)), N,
    Equal.trans(Nat, String.length(String.append(Ustar.stake(N, s), Ustar.sfill(K, 0, SNil{}))), Nat.add(String.length(Ustar.stake(N, s)), String.length(Ustar.sfill(K, 0, SNil{}))), Nat.add(m, Nat.sub(N, m)), T1.slen.app(Ustar.stake(N, s), Ustar.sfill(K, 0, SNil{})),
      Equal.trans(Nat, Nat.add(String.length(Ustar.stake(N, s)), String.length(Ustar.sfill(K, 0, SNil{}))), Nat.add(m, String.length(Ustar.sfill(K, 0, SNil{}))), Nat.add(m, Nat.sub(N, m)), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Ustar.sfill(K, 0, SNil{}))), String.length(Ustar.stake(N, s)), m, STL(N, s)), Equal.cong(Nat, Nat, z => Nat.add(m, z), String.length(Ustar.sfill(K, 0, SNil{})), Nat.sub(N, m), ef))),
    ASUB(m, N, hm))

# 100, 32 below 2^32 (the power never expanded)
def B128(+x: Nat, +h: {Nat.is_lt(x, 129n) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.ltB(x, Arr.AR.P2(7n), Arr.C4.Nat.up(32n, 1n), h, Nt.p2up(7n, 32n, {==}))

def FL100(+s: String) -> {String.length(Ustar.field(100, s)) == 100n : Nat}:
  FLEN(100, 100n, {==}, s, B128(100n, {==}))

def FL32(+s: String) -> {String.length(Ustar.field(32, s)) == 32n : Nat}:
  FLEN(32, 32n, {==}, s, B128(32n, {==}))

# Short texts
# -----------

# a text of at most N bytes: the field is it, then NULs
def FKN(+n: U32, +s: String) -> Nat:
  +c = Ustar.scap(U32.to_nat(n), s, 0)
  U32.to_nat((n - Ustar.pick(U32.is_lt(c, n), c, n) : U32))

def FSH(+n: U32, +s: String, +hL: {Nat.is_lt(String.length(s), 1n+U32.to_nat(n)) == True{} : Bool}) -> {Ustar.field(n, s) == String.append(s, Ustar.sfill(FKN(n, s), 0, SNil{})) : String}:
  +N = U32.to_nat(n)
  +e1 = Equal.trans(String, Ustar.stake(N, s), Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), s, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, s, SNil{}), Ustar.srev(s, SNil{}), T1.sts(s, N, SNil{}, hL)), Equal.trans(String, Ustar.srev(Ustar.srev(s, SNil{}), SNil{}), String.append(s, SNil{}), s, T1.srr(s, SNil{}, SNil{}), T1.sapp.nil(s)))
  Equal.cong(String, String, z => String.append(z, Ustar.sfill(FKN(n, s), 0, SNil{})), Ustar.stake(N, s), s, e1)

# NULs start with a NUL (or are empty: head 0 too)
def SFH(k: Nat, +s: String, +h: {Ustar.head(s) == 0 : U32}) -> {Ustar.head(Ustar.sfill(k, 0, s)) == 0 : U32}:
  match k:
    case 0n:
      h
    case 1n+p:
      SFH(p, SCon{Chr{0}, s}, {==})

# a byte above 0 is not NUL
def NZc(b: Bool, +c: U32, +eb: {U32.is_eq(c, 0) == b : Bool}, +h: {U32.is_lt(0, c) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +e = Nt.ueq(c, 0, eb)
      +h0 = Equal.trans(Bool, U32.is_lt(0, 0), U32.is_lt(0, c), True{}, Equal.cong(U32, Bool, z => U32.is_lt(0, z), 0, c, Equal.sym(U32, c, 0, e)), h)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h0)

def NZ(+c: U32, +h: {U32.is_lt(0, c) == True{} : Bool}) -> {U32.is_eq(c, 0) == False{} : Bool}:
  NZc(U32.is_eq(c, 0), c, {==}, h)

# cstr at a NUL stops
def CST(Z: String, +acc: String) -> {Ustar.cstr(Z, acc, True{}) == Ustar.srev(acc, SNil{}) : String}:
  match Z:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

# cstr reads a text of bytes 1..255 up to a NUL (or the end)
def CSA(s: String, +Z: String, +acc: String, +hs: {M.str_ok(s) == True{} : Bool}, +hz: {Ustar.head(Z) == 0 : U32}) -> {Ustar.cstr(String.append(s, Z), acc, Ustar.head_is(String.append(s, Z), 0)) == Ustar.srev(acc, s) : String}:
  match s:
    case SNil{}:
      %Equal.sym(U32, Ustar.head(Z), 0, hz) : {Ustar.cstr(Z, acc, U32.is_eq(_, 0)) == Ustar.srev(acc, SNil{}) : String}
      CST(Z, acc)
    case SCon{Chr{+c}, +t}:
      +h1 = Arr.BP.and.l(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), M.str_ok(t), hs)
      +h2 = Arr.BP.and.r(Bool.and(U32.is_lt(0, c), U32.is_lt(c, 256)), M.str_ok(t), hs)
      +hc = Arr.BP.and.l(U32.is_lt(0, c), U32.is_lt(c, 256), h1)
      %Equal.sym(Bool, U32.is_eq(c, 0), False{}, NZ(c, hc)) : {Ustar.cstr(SCon{Chr{c}, String.append(t, Z)}, acc, _) == Ustar.srev(acc, SCon{Chr{c}, t}) : String}
      CSA(t, Z, SCon{Chr{c}, acc}, h2, hz)

# cstrf of a field holding a text of bytes 1..255, at most n of them: the text
def CSF(+n: U32, +s: String, +hs: {M.str_ok(s) == True{} : Bool}, +hL: {Nat.is_lt(String.length(s), 1n+U32.to_nat(n)) == True{} : Bool}) -> {Tar.cstrf(Ustar.field(n, s)) == s : String}:
  +Z = Ustar.sfill(FKN(n, s), 0, SNil{})
  %Equal.sym(String, Ustar.field(n, s), String.append(s, Z), FSH(n, s, hL)) : {Tar.cstrf(_) == s : String}
  CSA(s, Z, SNil{}, hs, SFH(FKN(n, s), SNil{}, {==}))
