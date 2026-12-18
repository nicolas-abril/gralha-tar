# bridge-create 12, cr26: a member's header is no longer than mcost's own
# claim. With path, link, uname and gname at most 65536 bytes each
# (pm_check's str4_ok), the header pm_emit builds is at most
#   4096 + |path| + |link| + |uname| + |gname|
# bytes, the U32 sum in mcost does not wrap (MC), and the header's slen is
# its length (HMAX, HMAXS from str4_ok; really 1940 + the four lengths:
# HB). S4OK: MC from str4_ok.
# Records: every pax record rec(k, v) is at most 13 + |k| + |v| bytes (a
# length field of at most 10 digits: REC1), so a record list is at most
# rc2 (RL2); the writer's 11 records add 405 bytes to the four strings
# (RB: U32 decimals below 11 bytes, the mtime value below 76, the size's
# below 65).
import Base
import ./rl43.bend as RL43
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/ustar/proof/dg.bend as DGL
import ../../bend2-libs/ustar/proof/head.bend as HDP
import ../../bend2-libs/ustar/proof/hx.bend as HX
import ../../bend2-libs/ustar/proof/bs9.bend as B9
import ../../bend2-libs/ustar/proof/br5.bend as BR5
import ../../bend2-libs/ustar/proof/bh2.bend as BH2
import ./rx5.bend as R5
import ./rx8.bend as R8
import ./rx10.bend as R10
import ./rx12.bend as R12

# Records
# -------

# 13 bytes past the key and value a record at most
def rc2(l: R8.RL) -> Nat:
  match l:
    case R8.RNil{}:
      0n
    case R8.RCon{c, k, v, t}:
      Nat.add(Nat.add(13n, Nat.add(String.length(k), String.length(v))), rc2(t))

def REC1.m(+k: String, +v: String, nd: DGL.NDX<Ustar.ndigits(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))), U32.to_nat(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32)))>) -> {Nat.is_lt(String.length(Hd.rec(k, v)), 1n+Nat.add(13n, Nat.add(String.length(k), String.length(v)))) == True{} : Bool}:
  match nd:
    case DGL.NDX{+R0, +hr, +h9, +hl, +hh}:
      +KV = Nat.add(String.length(k), String.length(v))
      +X = Nat.add(KV, 3n)
      +h1 = Nt.add.le.l(1n+R0, 10n, X, h9)
      +eX = Equal.cong(Nat, Nat, z => Nat.add(10n, z), X, Nat.add(3n, KV), Arr.C4.Nat.add_comm(KV, 3n))
      +h2 = Nt.le.rwb(Nat.add(1n+R0, X), Nat.add(10n, X), Nat.add(13n, KV), eX, h1)
      Nt.le.rw(String.length(Hd.rec(k, v)), Nat.add(1n+R0, X), Nat.add(13n, KV), R8.ELEN(k, v, R0, hr), h2)

def REC1(+k: String, +v: String) -> {Nat.is_lt(String.length(Hd.rec(k, v)), 1n+Nat.add(13n, Nat.add(String.length(k), String.length(v)))) == True{} : Bool}:
  REC1.m(k, v, DGL.ND(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))))

def RL2(l: R8.RL) -> {Nat.is_lt(String.length(R8.rcat(l)), 1n+rc2(l)) == True{} : Bool}:
  match l:
    case R8.RNil{}:
      {==}
    case R8.RCon{c, +k, +v, +t}:
      match c:
        case True{}:
          +C = Nat.add(13n, Nat.add(String.length(k), String.length(v)))
          +B = R8.rcat(t)
          +A = Hd.rec(k, v)
          Nt.le.rw(String.length(String.append(A, B)), Nat.add(String.length(A), String.length(B)), Nat.add(C, rc2(t)), T1.slen.app(A, B), Nt.add.le(String.length(A), String.length(B), C, rc2(t), REC1(k, v), RL2(t)))
        case False{}:
          +C = Nat.add(13n, Nat.add(String.length(k), String.length(v)))
          +B = R8.rcat(t)
          Nt.le.trans(String.length(B), rc2(t), Nat.add(C, rc2(t)), RL2(t), Nt.le.addl(C, rc2(t)))

# Value lengths
# -------------

def DSL2(b: Bool, +t: U64.U64, +e: {U32.is_le(2147483648, U64.high(t)) == b : Bool}) -> {Nat.is_lt(String.length(Hd.dec_s(t)), 66n) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), True{}, e) : {Nat.is_lt(String.length(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t))), 66n) == True{} : Bool}
      HDP.DLB(64n, False{}, U64.sub(U64.zero(), t), SNil{})
    case False{}:
      %Equal.sym(Bool, U32.is_le(2147483648, U64.high(t)), False{}, e) : {Nat.is_lt(String.length(Bool.pick(String, _, String.append("-", Ustar.dec64(U64.sub(U64.zero(), t))), Ustar.dec64(t))), 66n) == True{} : Bool}
      Nt.lt.succ(String.length(Ustar.dec64(t)), 65n, HDP.DLB(64n, False{}, t, SNil{}))

def MTV2(+t: U64.U64, +ns: U32) -> {Nat.is_lt(String.length(String.append(Hd.dec_s(t), Hd.frac(ns))), 76n) == True{} : Bool}:
  +D = Hd.dec_s(t)
  +F = Hd.frac(ns)
  Nt.lt.rw(String.length(String.append(D, F)), Nat.add(String.length(D), String.length(F)), 76n, T1.slen.app(D, F), Nt.lt.add2(String.length(D), 66n, String.length(F), 10n, DSL2(U32.is_le(2147483648, U64.high(t)), t, {==}), R12.FRL(U32.is_eq(ns, 0), ns, {==})))

# Arithmetic
# ----------

def SWK(+a: Nat, +K: Nat, +b: Nat) -> {Nat.add(a, Nat.add(K, b)) == Nat.add(K, Nat.add(a, b)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(K, b)), Nat.add(Nat.add(a, K), b), Nat.add(K, Nat.add(a, b)), Equal.sym(Nat, Nat.add(Nat.add(a, K), b), Nat.add(a, Nat.add(K, b)), Arr.C4.Nat.add_assoc(a, K, b)),
    Equal.trans(Nat, Nat.add(Nat.add(a, K), b), Nat.add(Nat.add(K, a), b), Nat.add(K, Nat.add(a, b)), Equal.cong(Nat, Nat, z => Nat.add(z, b), Nat.add(a, K), Nat.add(K, a), Arr.C4.Nat.add_comm(a, K)), Arr.C4.Nat.add_assoc(K, a, b)))

# the 11 records' bounds, summed
def ARB(+P: Nat, +L: Nat, +G: Nat, +U: Nat) -> {Nat.add(29n, Nat.add(Nat.add(17n, P), Nat.add(Nat.add(21n, L), Nat.add(26n, Nat.add(Nat.add(18n, G), Nat.add(26n, Nat.add(Nat.add(18n, U), Nat.add(38n, Nat.add(38n, Nat.add(93n, Nat.add(81n, 0n))))))))))) == Nat.add(405n, Nat.add(P, Nat.add(L, Nat.add(G, U)))) : Nat}:
  +GU = Nat.add(G, U)
  +LGU = Nat.add(L, GU)
  +A3 = Nat.add(G, Nat.add(44n, Nat.add(U, 250n)))
  +g3 = Equal.trans(Nat, A3, Nat.add(G, Nat.add(294n, U)), Nat.add(294n, GU), Equal.cong(Nat, Nat, z => Nat.add(G, Nat.add(44n, z)), Nat.add(U, 250n), Nat.add(250n, U), Arr.C4.Nat.add_comm(U, 250n)), SWK(G, 294n, U))
  +A2 = Nat.add(L, Nat.add(44n, A3))
  +g2 = Equal.trans(Nat, A2, Nat.add(L, Nat.add(338n, GU)), Nat.add(338n, LGU), Equal.cong(Nat, Nat, z => Nat.add(L, Nat.add(44n, z)), A3, Nat.add(294n, GU), g3), SWK(L, 338n, GU))
  +A1 = Nat.add(P, Nat.add(21n, A2))
  +g1 = Equal.trans(Nat, A1, Nat.add(P, Nat.add(359n, LGU)), Nat.add(359n, Nat.add(P, LGU)), Equal.cong(Nat, Nat, z => Nat.add(P, Nat.add(21n, z)), A2, Nat.add(338n, LGU), g2), SWK(P, 359n, LGU))
  Equal.cong(Nat, Nat, z => Nat.add(46n, z), A1, Nat.add(359n, Nat.add(P, LGU)), g1)

# the writer's records: 405 bytes past path, link, gname and uname
def RB(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32) -> {Nat.is_lt(rc2(R10.rl(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), 1n+Nat.add(405n, Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname)))))) == True{} : Bool}:
  +P = String.length(path)
  +L = String.length(link)
  +G = String.length(gname)
  +U = String.length(uname)
  +r1 = Nat.add(17n, P)
  +r2 = Nat.add(21n, L)
  +r3 = Nat.add(16n, String.length(Ustar.dec(gid, "")))
  +r4 = Nat.add(18n, G)
  +r5 = Nat.add(16n, String.length(Ustar.dec(uid, "")))
  +r6 = Nat.add(18n, U)
  +r7 = Nat.add(28n, String.length(Ustar.dec(maj, "")))
  +r8 = Nat.add(28n, String.length(Ustar.dec(min, "")))
  +r9 = Nat.add(18n, String.length(String.append(Hd.dec_s(mtime), Hd.frac(ns))))
  +r10 = Nat.add(17n, String.length(Ustar.dec64(size)))
  +b10 = Nat.add(81n, 0n)
  +b9 = Nat.add(93n, b10)
  +b8 = Nat.add(38n, b9)
  +b7 = Nat.add(38n, b8)
  +b6 = Nat.add(r6, b7)
  +b5 = Nat.add(26n, b6)
  +b4 = Nat.add(r4, b5)
  +b3 = Nat.add(26n, b4)
  +b2 = Nat.add(r2, b3)
  +b1 = Nat.add(r1, b2)
  +s10 = Nt.add.le(r10, 0n, 81n, 0n, HDP.DLB(64n, False{}, size, SNil{}), {==})
  +s9 = Nt.add.le(r9, Nat.add(r10, 0n), 93n, b10, MTV2(mtime, ns), s10)
  +s8 = Nt.add.le(r8, Nat.add(r9, Nat.add(r10, 0n)), 38n, b9, R12.DECL(min), s9)
  +s7 = Nt.add.le(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n))), 38n, b8, R12.DECL(maj), s8)
  +s6 = Nt.add.le(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n)))), r6, b7, Nt.le.refl(r6), s7)
  +s5 = Nt.add.le(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n))))), 26n, b6, R12.DECL(uid), s6)
  +s4 = Nt.add.le(r4, Nat.add(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n)))))), r4, b5, Nt.le.refl(r4), s5)
  +s3 = Nt.add.le(r3, Nat.add(r4, Nat.add(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n))))))), 26n, b4, R12.DECL(gid), s4)
  +s2 = Nt.add.le(r2, Nat.add(r3, Nat.add(r4, Nat.add(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n)))))))), r2, b3, Nt.le.refl(r2), s3)
  +s1 = Nt.add.le(r1, Nat.add(r2, Nat.add(r3, Nat.add(r4, Nat.add(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n))))))))), r1, b2, Nt.le.refl(r1), s2)
  +s0 = Nt.add.le(29n, Nat.add(r1, Nat.add(r2, Nat.add(r3, Nat.add(r4, Nat.add(r5, Nat.add(r6, Nat.add(r7, Nat.add(r8, Nat.add(r9, Nat.add(r10, 0n)))))))))), 29n, b1, {==}, s1)
  Nt.le.rwb(rc2(R10.rl(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Nat.add(29n, b1), Nat.add(405n, Nat.add(P, Nat.add(L, Nat.add(G, U)))), ARB(P, L, G, U), s0)

def RECS(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32) -> {Nat.is_lt(String.length(Hd.recs(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), 1n+Nat.add(405n, Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname)))))) == True{} : Bool}:
  +h : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +X = Nat.add(405n, Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname)))))
  Nt.le.rw(String.length(Hd.recs(h)), String.length(R8.rcat(R10.rl(h))), X, Equal.cong(String, Nat, z => String.length(z), Hd.recs(h), R8.rcat(R10.rl(h)), R10.RCAT(h)),
    Nt.le.trans(String.length(R8.rcat(R10.rl(h))), rc2(R10.rl(h)), X, RL2(R10.rl(h)), RB(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)))

# The header
# ----------

# the four strings together, each at most 65536 bytes
def S4(+p: String, +l: String, +g: String, +u: String, +hp: {Nat.is_lt(String.length(p), 65537n) == True{} : Bool}, +hl: {Nat.is_lt(String.length(l), 65537n) == True{} : Bool}, +hg: {Nat.is_lt(String.length(g), 65537n) == True{} : Bool}, +hu: {Nat.is_lt(String.length(u), 65537n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(String.length(p), Nat.add(String.length(l), Nat.add(String.length(g), String.length(u)))), 1n+Nat.add(65536n, Nat.add(65536n, Nat.add(65536n, 65536n)))) == True{} : Bool}:
  Nt.add.le(String.length(p), Nat.add(String.length(l), Nat.add(String.length(g), String.length(u))), 65536n, Nat.add(65536n, Nat.add(65536n, 65536n)), hp,
    Nt.add.le(String.length(l), Nat.add(String.length(g), String.length(u)), 65536n, Nat.add(65536n, 65536n), hl,
      Nt.add.le(String.length(g), String.length(u), 65536n, 65536n, hg, hu)))

# head_len's value: at most 1535 bytes past the records
def HLB(c: Bool, +n: U32, +A: Nat, +X: Nat, +hn: {U32.to_nat(n) == A : Nat}, +hA: {Nat.is_lt(A, 1n+X) == True{} : Bool}, +hX: {Nat.is_lt(X, Lk.Bd(17n)) == True{} : Bool}, +e: {U32.is_eq(n, 0) == c : Bool}) -> {Nat.is_lt(U32.to_nat(Hd.pick(U32.is_eq(n, 0), 512, (1024 + n + Ustar.pad32(n) : U32))), 1n+Nat.add(1535n, X)) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n, 0), True{}, e) : {Nat.is_lt(U32.to_nat(Hd.pick(_, 512, (1024 + n + Ustar.pad32(n) : U32))), 1n+Nat.add(1535n, X)) == True{} : Bool}
      Nt.le.trans(U32.to_nat(512), 1535n, Nat.add(1535n, X), {==}, Nt.le.addr(1535n, X))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n, 0), False{}, e) : {Nat.is_lt(U32.to_nat(Hd.pick(_, 512, (1024 + n + Ustar.pad32(n) : U32))), 1n+Nat.add(1535n, X)) == True{} : Bool}
      +Pd = U32.to_nat(Ustar.pad32(n))
      +U = Arr.C4.Nat.up(32n, 1n)
      +hA17 = Nt.le.lt(A, X, Lk.Bd(17n), hA, hX)
      +hPd = HX.PDL(n)
      +hS = BH2.SUMB(17n, A, Pd, BH2.B2K(2n), hA17, hPd)
      +hS32 = Arr.BP.lt.trans(Nat.add(Nat.add(1024n, A), Pd), Lk.Bd(18n), U, hS, Lk.Bd.lt(18n, {==}))
      +hI32 = Nt.ltB(Nat.add(1024n, A), Nat.add(Nat.add(1024n, A), Pd), U, Nt.le.addr(Nat.add(1024n, A), Pd), hS32)
      +u1 = B9.UADD(1024, n, 1024n, A, {==}, hn, U, {==}, hI32)
      +u2 = B9.UADD((1024 + n : U32), Ustar.pad32(n), Nat.add(1024n, A), Pd, u1, {==}, U, {==}, hS32)
      +hb = Nt.add.le(Nat.add(1024n, A), Pd, Nat.add(1024n, X), 511n, Nt.add.le.r(1024n, A, X, hA), hPd)
      +eb = Equal.cong(Nat, Nat, z => Nat.add(1024n, z), Nat.add(X, 511n), Nat.add(511n, X), Arr.C4.Nat.add_comm(X, 511n))
      Nt.le.rw(U32.to_nat((1024 + n + Ustar.pad32(n) : U32)), Nat.add(Nat.add(1024n, A), Pd), Nat.add(1535n, X), u2, Nt.le.rwb(Nat.add(Nat.add(1024n, A), Pd), Nat.add(Nat.add(1024n, X), 511n), Nat.add(1535n, X), eb, hb))

def L14(+s: String, +h: {Nat.is_lt(String.length(s), 65537n) == True{} : Bool}) -> {Nat.is_lt(String.length(s), 1n+Lk.Bd(14n)) == True{} : Bool}:
  Nt.lt.le(65537n, String.length(s), 1n+Lk.Bd(14n), h, {==})

# the header's slen: at most 1940 bytes past the four strings
def HB(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +hp: {Nat.is_lt(String.length(path), 65537n) == True{} : Bool}, +hl: {Nat.is_lt(String.length(link), 65537n) == True{} : Bool}, +hu: {Nat.is_lt(String.length(uname), 65537n) == True{} : Bool}, +hg: {Nat.is_lt(String.length(gname), 65537n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), 1n+Nat.add(1940n, Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname)))))) == True{} : Bool}:
  +h : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +S = Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname))))
  +K = Nat.add(65536n, Nat.add(65536n, Nat.add(65536n, 65536n)))
  +X = Nat.add(405n, S)
  +r = Hd.recs(h)
  +A = String.length(r)
  +hA = RECS(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
  +hXK = Nt.add.le.r(405n, S, K, S4(path, link, gname, uname, hp, hl, hg, hu))
  +hX = Nt.le.lt(X, Nat.add(405n, K), Lk.Bd(17n), hXK, {==})
  +hA17 = Nt.le.lt(A, X, Lk.Bd(17n), hA, hX)
  +hB = Arr.BP.lt.trans(A, Lk.Bd(17n), Lk.Bd(25n), hA17, RL43.BDM(17n, 25n, {==}))
  +hR = Arr.BP.lt.trans(A, Lk.Bd(25n), Arr.C4.Nat.up(32n, 1n), hB, Lk.Bd.lt(25n, {==}))
  +eH = BH2.HLENl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, BR5.Lens{L14(path, hp), L14(uname, hu), L14(gname, hg), L14(link, hl)}, hR, hB)
  +n = Hd.slen(r)
  +hn = R5.SLW(r, 17n, {==}, hA17)
  +hL = HLB(U32.is_eq(n, 0), n, A, X, hn, hA, hX, {==})
  +hH = Nt.le.rw(String.length(Hd.head(h)), U32.to_nat(Hd.head_len(h)), Nat.add(1535n, X), eH, hL)
  +hH17 = Nt.le.lt(String.length(Hd.head(h)), Nat.add(1535n, X), Lk.Bd(17n), hH, Nt.le.lt(Nat.add(1535n, X), Nat.add(1535n, Nat.add(405n, K)), Lk.Bd(17n), Nt.add.le.r(1535n, X, Nat.add(405n, K), hXK), {==}))
  Nt.le.rw(U32.to_nat(Hd.slen(Hd.head(h))), String.length(Hd.head(h)), Nat.add(1535n, X), R5.SLW(Hd.head(h), 17n, {==}, hH17), hH)

# mcost's U32 sum does not wrap
def MC(+p: String, +l: String, +u: String, +g: String, +hp: {Nat.is_lt(String.length(p), 65537n) == True{} : Bool}, +hl: {Nat.is_lt(String.length(l), 65537n) == True{} : Bool}, +hu: {Nat.is_lt(String.length(u), 65537n) == True{} : Bool}, +hg: {Nat.is_lt(String.length(g), 65537n) == True{} : Bool}) -> {U32.to_nat((4096 + Hd.slen(p) + Hd.slen(l) + Hd.slen(u) + Hd.slen(g) : U32)) == Nat.add(Nat.add(Nat.add(Nat.add(4096n, String.length(p)), String.length(l)), String.length(u)), String.length(g)) : Nat}:
  +P = String.length(p)
  +L = String.length(l)
  +V = String.length(u)
  +G = String.length(g)
  +U = Arr.C4.Nat.up(32n, 1n)
  +N1 = Nat.add(4096n, P)
  +N2 = Nat.add(N1, L)
  +N3 = Nat.add(N2, V)
  +N4 = Nat.add(N3, G)
  +K4 = Nat.add(Nat.add(Nat.add(Nat.add(4096n, 65536n), 65536n), 65536n), 65536n)
  +hK = Nt.add.le(N3, G, Nat.add(Nat.add(Nat.add(4096n, 65536n), 65536n), 65536n), 65536n, Nt.add.le(N2, V, Nat.add(Nat.add(4096n, 65536n), 65536n), 65536n, Nt.add.le(N1, L, Nat.add(4096n, 65536n), 65536n, Nt.add.le.r(4096n, P, 65536n, hp), hl), hu), hg)
  +h4 = Arr.BP.lt.trans(N4, Lk.Bd(17n), U, Nt.le.lt(N4, K4, Lk.Bd(17n), hK, {==}), Lk.Bd.lt(17n, {==}))
  +h3 = Nt.ltB(N3, N4, U, Nt.le.addr(N3, G), h4)
  +h2 = Nt.ltB(N2, N3, U, Nt.le.addr(N2, V), h3)
  +h1 = Nt.ltB(N1, N2, U, Nt.le.addr(N1, L), h2)
  +u1 = B9.UADD(4096, Hd.slen(p), 4096n, P, {==}, R5.SLS(p, hp), U, {==}, h1)
  +u2 = B9.UADD((4096 + Hd.slen(p) : U32), Hd.slen(l), N1, L, u1, R5.SLS(l, hl), U, {==}, h2)
  +u3 = B9.UADD((4096 + Hd.slen(p) + Hd.slen(l) : U32), Hd.slen(u), N2, V, u2, R5.SLS(u, hu), U, {==}, h3)
  B9.UADD((4096 + Hd.slen(p) + Hd.slen(l) + Hd.slen(u) : U32), Hd.slen(g), N3, G, u3, R5.SLS(g, hg), U, {==}, h4)

# the four lengths in mcost's order
def SO(+P: Nat, +L: Nat, +G: Nat, +U: Nat) -> {Nat.add(P, Nat.add(L, Nat.add(G, U))) == Nat.add(Nat.add(Nat.add(P, L), U), G) : Nat}:
  Equal.trans(Nat, Nat.add(P, Nat.add(L, Nat.add(G, U))), Nat.add(P, Nat.add(L, Nat.add(U, G))), Nat.add(Nat.add(Nat.add(P, L), U), G), Equal.cong(Nat, Nat, z => Nat.add(P, Nat.add(L, z)), Nat.add(G, U), Nat.add(U, G), Arr.C4.Nat.add_comm(G, U)),
    Equal.trans(Nat, Nat.add(P, Nat.add(L, Nat.add(U, G))), Nat.add(Nat.add(P, L), Nat.add(U, G)), Nat.add(Nat.add(Nat.add(P, L), U), G), Equal.sym(Nat, Nat.add(Nat.add(P, L), Nat.add(U, G)), Nat.add(P, Nat.add(L, Nat.add(U, G))), Arr.C4.Nat.add_assoc(P, L, Nat.add(U, G))),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.add(P, L), U), G), Nat.add(Nat.add(P, L), Nat.add(U, G)), Arr.C4.Nat.add_assoc(Nat.add(P, L), U, G))))

# Hmax: the header pm_emit puts in CsHead is at most mcost's 4096 + the
# four lengths
def HMAX(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +hp: {Nat.is_lt(String.length(path), 65537n) == True{} : Bool}, +hl: {Nat.is_lt(String.length(link), 65537n) == True{} : Bool}, +hu: {Nat.is_lt(String.length(uname), 65537n) == True{} : Bool}, +hg: {Nat.is_lt(String.length(gname), 65537n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), 1n+U32.to_nat((4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(uname) + Hd.slen(gname) : U32))) == True{} : Bool}:
  +P = String.length(path)
  +L = String.length(link)
  +G = String.length(gname)
  +U = String.length(uname)
  +S = Nat.add(P, Nat.add(L, Nat.add(G, U)))
  +S2 = Nat.add(Nat.add(Nat.add(P, L), U), G)
  +h1 = Nt.add.le.l(1940n, 4096n, S, {==})
  +h2 = Nt.le.rwb(Nat.add(1940n, S), Nat.add(4096n, S), Nat.add(4096n, S2), Equal.cong(Nat, Nat, z => Nat.add(4096n, z), S, S2, SO(P, L, G, U)), h1)
  +h3 = Nt.le.trans(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), Nat.add(1940n, S), Nat.add(4096n, S2), HB(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, hp, hl, hu, hg), h2)
  Nt.le.rwb(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), Nat.add(4096n, S2), U32.to_nat((4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(uname) + Hd.slen(gname) : U32)), Equal.sym(Nat, U32.to_nat((4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(uname) + Hd.slen(gname) : U32)), Nat.add(4096n, S2), MC(path, link, uname, gname, hp, hl, hu, hg)), h3)

# a string that fits n bytes has at most n
def FL(n: Nat, s: String, +h: {Tar.fits(n, s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), 1n+n) == True{} : Bool}:
  match n, s:
    case k, SNil{}:
      {==}
    case 0n, SCon{c, t}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(String.length(SCon{c, t}), 1n) == True{} : Bool}, h)
    case 1n+p, SCon{c, t}:
      FL(p, t, h)

# the same from pm_check's str4_ok
def HMAXS(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), 1n+U32.to_nat((4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(uname) + Hd.slen(gname) : U32))) == True{} : Bool}:
  +fp = Tar.fits(65536n, path)
  +fl = Tar.fits(65536n, link)
  +fu = Tar.fits(65536n, uname)
  +fg = Tar.fits(65536n, gname)
  +h3 = Arr.BP.and.l(Bool.and(Bool.and(fp, fl), fu), fg, h4)
  +h2 = Arr.BP.and.l(Bool.and(fp, fl), fu, h3)
  HMAX(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, FL(65536n, path, Arr.BP.and.l(fp, fl, h2)), FL(65536n, link, Arr.BP.and.r(fp, fl, h2)), FL(65536n, uname, Arr.BP.and.r(Bool.and(fp, fl), fu, h3)), FL(65536n, gname, Arr.BP.and.r(Bool.and(Bool.and(fp, fl), fu), fg, h4)))

# the four strings of a str4_ok are short (mcost's MC hypotheses)
def S4OK(+p: String, +l: String, +u: String, +g: String, +h4: {Tar.str4_ok(p, l, u, g) == True{} : Bool}) -> {U32.to_nat((4096 + Hd.slen(p) + Hd.slen(l) + Hd.slen(u) + Hd.slen(g) : U32)) == Nat.add(Nat.add(Nat.add(Nat.add(4096n, String.length(p)), String.length(l)), String.length(u)), String.length(g)) : Nat}:
  +fp = Tar.fits(65536n, p)
  +fl = Tar.fits(65536n, l)
  +fu = Tar.fits(65536n, u)
  +fg = Tar.fits(65536n, g)
  +h3 = Arr.BP.and.l(Bool.and(Bool.and(fp, fl), fu), fg, h4)
  +h2 = Arr.BP.and.l(Bool.and(fp, fl), fu, h3)
  MC(p, l, u, g, FL(65536n, p, Arr.BP.and.l(fp, fl, h2)), FL(65536n, l, Arr.BP.and.r(fp, fl, h2)), FL(65536n, u, Arr.BP.and.r(Bool.and(fp, fl), fu, h3)), FL(65536n, g, Arr.BP.and.r(Bool.and(Bool.and(fp, fl), fu), fg, h4)))
