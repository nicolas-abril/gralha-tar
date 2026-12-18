# tar_entries, create half, KEmit part 5 (bridge-emit): the member's own
# header facts from what the model and pm_check give. For a header
# h = Mh{path, kind, mode, .., uname, gname, link, ..} whose strings are
# M.str_ok (bytes 1..255), path non-empty, kind 48..54, mode of 12 bits
# (meta_ok's form), ns below 10^9, and pm_check's str4_ok (each string
# at most 65536 bytes):
#   HOK  libs h_okn(N, h), N = 1 + Bd(14)              (ke3's hok)
#   MOK  rx0's mok(h)                             (bridge-list's ms_ok, per member)
#   HL17 |head h| < Bd(17)                        (cr26 HB's bound on the string itself)
#   LH   to_nat(L) + |head h| < 2^32 from the fill's 16 + L < Bd(D), 2 + D < 32
#        (any D: no bound on the depth beyond the machine's)
#   HBC2/HSRC2: ke3's HBC/HSRC from those (no Dd/hHB left).
import Base
import ./rl43.bend as RL43
import ../core.bend as Tar
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/bh5.bend as BH5
import ../../bend2-libs/ustar/proof/br2.bend as BR2
import ../../bend2-libs/ustar/proof/bh2.bend as BH2
import ../../bend2-libs/ustar/proof/br5.bend as BR5
import ./rx0.bend as RX0
import ./rx5.bend as R5
import ./cr26.bend as C26
import ./ce4.bend as CE4

def AND2(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

# Strings
# -------

# the model's byte strings are the ones libs ustar takes
def STRN(s: String, +h: {M.str_ok(s) == True{} : Bool}) -> {T.nchars_ok(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +A = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      AND2(A, T.nchars_ok(t), Arr.BP.and.l(A, M.str_ok(t), h), STRN(t, Arr.BP.and.r(A, M.str_ok(t), h)))

# ... closed under append (a directory's path is p ++ "/")
def STRA(a: String, +b: String, +h: {M.str_ok(a) == True{} : Bool}, +hb: {M.str_ok(b) == True{} : Bool}) -> {M.str_ok(String.append(a, b)) == True{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{Chr{+x}, +t}:
      +A = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      AND2(A, M.str_ok(String.append(t, b)), Arr.BP.and.l(A, M.str_ok(t), h), STRA(t, b, Arr.BP.and.r(A, M.str_ok(t), h), hb))

def STR_SL() -> {M.str_ok("/") == True{} : Bool}:
  {==}

# a non-empty path has bytes
def NE(p: String, h: {String.is_empty(p) == False{} : Bool}) -> {Bool.not(List.is_empty(&2, U32, BL.str_bytes(p))) == True{} : Bool}:
  match p:
    case SNil{}:
      Arr.C1.Bool.clash.ft({Bool.not(List.is_empty(&2, U32, BL.str_bytes(SNil{}))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case SCon{c, t}:
      match c:
        case Chr{x}:
          {==}

# ... and so has a directory's, p ++ "/"
def NED(p: String) -> {Bool.not(List.is_empty(&2, U32, BL.str_bytes(String.append(p, "/")))) == True{} : Bool}:
  match p:
    case SNil{}:
      {==}
    case SCon{c, t}:
      match c:
        case Chr{x}:
          {==}

# a string of the header: bytes, and below N = 1 + Bd(14) = 65537 bytes
# (N a parameter: a closed 1 + Bd(14) as an argument is expanded)
def LN(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +s: String, +hf: {Tar.fits(65536n, s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), N) == True{} : Bool}:
  %eN : {Nat.is_lt(String.length(s), _) == True{} : Bool}
  C26.L14(s, C26.FL(65536n, s, hf))

def SOK(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +s: String, +hs: {M.str_ok(s) == True{} : Bool}, +hf: {Tar.fits(65536n, s) == True{} : Bool}) -> {T.s_okn(N, s) == True{} : Bool}:
  AND2(T.nchars_ok(s), Nat.is_lt(String.length(s), N), STRN(s, hs), LN(N, eN, s, hf))

# the mode's 12 bits
def ML(+mode: U32, +hm: {U32.is_eq(U32.and(mode, 4095), mode) == True{} : Bool}) -> {U32.is_lt(mode, 4096) == True{} : Bool}:
  +e = Nt.ueq(U32.and(mode, 4095), mode, hm)
  %e : {U32.is_lt(_, 4096) == True{} : Bool}
  R5.M4096(mode)

# str4_ok's four fits
def F4P(+a: String, +b: String, +c: String, +d: String, +h: {Tar.str4_ok(a, b, c, d) == True{} : Bool}) -> {Tar.fits(65536n, a) == True{} : Bool}:
  Arr.BP.and.l(Tar.fits(65536n, a), Tar.fits(65536n, b), Arr.BP.and.l(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c), Arr.BP.and.l(Bool.and(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c)), Tar.fits(65536n, d), h)))

def F4L(+a: String, +b: String, +c: String, +d: String, +h: {Tar.str4_ok(a, b, c, d) == True{} : Bool}) -> {Tar.fits(65536n, b) == True{} : Bool}:
  Arr.BP.and.r(Tar.fits(65536n, a), Tar.fits(65536n, b), Arr.BP.and.l(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c), Arr.BP.and.l(Bool.and(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c)), Tar.fits(65536n, d), h)))

def F4U(+a: String, +b: String, +c: String, +d: String, +h: {Tar.str4_ok(a, b, c, d) == True{} : Bool}) -> {Tar.fits(65536n, c) == True{} : Bool}:
  Arr.BP.and.r(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c), Arr.BP.and.l(Bool.and(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c)), Tar.fits(65536n, d), h))

def F4G(+a: String, +b: String, +c: String, +d: String, +h: {Tar.str4_ok(a, b, c, d) == True{} : Bool}) -> {Tar.fits(65536n, d) == True{} : Bool}:
  Arr.BP.and.r(Bool.and(Bool.and(Tar.fits(65536n, a), Tar.fits(65536n, b)), Tar.fits(65536n, c)), Tar.fits(65536n, d), h)

# Header facts
# ------------

# libs ustar's h_okn of the header pm_emit builds
def HOK(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +hk1: {U32.is_le(48, kind) == True{} : Bool}, +hk2: {U32.is_le(kind, 54) == True{} : Bool},
    +hne: {Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))) == True{} : Bool},
    +hsp: {M.str_ok(path) == True{} : Bool}, +hsl: {M.str_ok(link) == True{} : Bool}, +hsu: {M.str_ok(uname) == True{} : Bool}, +hsg: {M.str_ok(gname) == True{} : Bool},
    +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool},
    +hm: {U32.is_eq(U32.and(mode, 4095), mode) == True{} : Bool}, +hx: {U32.is_lt(ns, 1000000000) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat})
    -> {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}:
  +A2 = Bool.and(U32.is_le(48, kind), U32.is_le(kind, 54))
  +A3 = Bool.and(A2, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))))
  +A4 = Bool.and(A3, T.s_okn(N, path))
  +A5 = Bool.and(A4, T.s_okn(N, uname))
  +A6 = Bool.and(A5, T.s_okn(N, gname))
  +A7 = Bool.and(A6, T.s_okn(N, link))
  +A8 = Bool.and(A7, U32.is_lt(mode, 4096))
  +c2 = AND2(U32.is_le(48, kind), U32.is_le(kind, 54), hk1, hk2)
  +c3 = AND2(A2, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))), c2, hne)
  +c4 = AND2(A3, T.s_okn(N, path), c3, SOK(N, eN, path, hsp, F4P(path, link, uname, gname, h4)))
  +c5 = AND2(A4, T.s_okn(N, uname), c4, SOK(N, eN, uname, hsu, F4U(path, link, uname, gname, h4)))
  +c6 = AND2(A5, T.s_okn(N, gname), c5, SOK(N, eN, gname, hsg, F4G(path, link, uname, gname, h4)))
  +c7 = AND2(A6, T.s_okn(N, link), c6, SOK(N, eN, link, hsl, F4L(path, link, uname, gname, h4)))
  +c8 = AND2(A7, U32.is_lt(mode, 4096), c7, ML(mode, hm))
  AND2(A8, U32.is_lt(ns, 1000000000), c8, hx)

# rx0's mok of the header (what the read back takes per member)
def MOK(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +hsl: {M.str_ok(link) == True{} : Bool}, +hsu: {M.str_ok(uname) == True{} : Bool}, +hsg: {M.str_ok(gname) == True{} : Bool},
    +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool},
    +hm: {U32.is_eq(U32.and(mode, 4095), mode) == True{} : Bool}, +hx: {U32.is_lt(ns, 1000000000) == True{} : Bool})
    -> {RX0.mok(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}:
  +sp = C26.FL(65536n, path, F4P(path, link, uname, gname, h4))
  +sl = C26.FL(65536n, link, F4L(path, link, uname, gname, h4))
  +su = C26.FL(65536n, uname, F4U(path, link, uname, gname, h4))
  +sg = C26.FL(65536n, gname, F4G(path, link, uname, gname, h4))
  +a1 = AND2(M.str_ok(link), M.str_ok(uname), hsl, hsu)
  +a2 = AND2(M.str_ok(gname), U32.is_lt(ns, 1000000000), hsg, hx)
  +a3 = AND2(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000)), a1, a2)
  +b1 = AND2(RX0.short(path), RX0.short(link), sp, sl)
  +b2 = AND2(RX0.short(uname), RX0.short(gname), su, sg)
  +b3 = AND2(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)), b1, b2)
  +a4 = AND2(Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))), Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname))), a3, b3)
  AND2(Bool.and(Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))), Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)))), U32.is_eq(U32.and(mode, 4095), mode), a4, hm)

# the header's length below Bd(17) (cr26 HB's own bound, on the string)
def HL17(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool})
    -> {Nat.is_lt(String.length(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), Lk.Bd(17n)) == True{} : Bool}:
  +hp = C26.FL(65536n, path, F4P(path, link, uname, gname, h4))
  +hl = C26.FL(65536n, link, F4L(path, link, uname, gname, h4))
  +hu = C26.FL(65536n, uname, F4U(path, link, uname, gname, h4))
  +hg = C26.FL(65536n, gname, F4G(path, link, uname, gname, h4))
  +h : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
  +S = Nat.add(String.length(path), Nat.add(String.length(link), Nat.add(String.length(gname), String.length(uname))))
  +K = Nat.add(65536n, Nat.add(65536n, Nat.add(65536n, 65536n)))
  +X = Nat.add(405n, S)
  +r = Hd.recs(h)
  +A = String.length(r)
  +hA = C26.RECS(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
  +hXK = Nt.add.le.r(405n, S, K, C26.S4(path, link, gname, uname, hp, hl, hg, hu))
  +hX = Nt.le.lt(X, Nat.add(405n, K), Lk.Bd(17n), hXK, {==})
  +hA17 = Nt.le.lt(A, X, Lk.Bd(17n), hA, hX)
  +hB = Arr.BP.lt.trans(A, Lk.Bd(17n), Lk.Bd(25n), hA17, RL43.BDM(17n, 25n, {==}))
  +hR = Arr.BP.lt.trans(A, Lk.Bd(25n), Arr.C4.Nat.up(32n, 1n), hB, Lk.Bd.lt(25n, {==}))
  +eH = BH2.HLENl(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, BR5.Lens{C26.L14(path, hp), C26.L14(uname, hu), C26.L14(gname, hg), C26.L14(link, hl)}, hR, hB)
  +n = Hd.slen(r)
  +hn = R5.SLW(r, 17n, {==}, hA17)
  +hL = C26.HLB(U32.is_eq(n, 0), n, A, X, hn, hA, hX, {==})
  +hH = Nt.le.rw(String.length(Hd.head(h)), U32.to_nat(Hd.head_len(h)), Nat.add(1535n, X), eH, hL)
  Nt.le.lt(String.length(Hd.head(h)), Nat.add(1535n, X), Lk.Bd(17n), hH, Nt.le.lt(Nat.add(1535n, X), Nat.add(1535n, Nat.add(405n, K)), Lk.Bd(17n), Nt.add.le.r(1535n, X, Nat.add(405n, K), hXK), {==}))

# The fill's limit plus the head
# ------------------------------

# 2^e <= 2^f from e <= f
def P2LE(e: Nat, f: Nat, h: {Nat.is_lt(e, 1n+f) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(e), 1n+Arr.AR.P2(f)) == True{} : Bool}:
  match e f:
    case 0n +f:
      Arr.AR.p2.pos(f)
    case 1n+(+a) 0n:
      Nt.lt0.no({Nat.is_lt(Arr.AR.P2(1n+a), 1n+Arr.AR.P2(0n)) == True{} : Bool}, a, h)
    case 1n+(+a) 1n+(+b):
      Nt.DM(Arr.AR.P2(a), Arr.AR.P2(b), P2LE(a, b, h))

# Bd(a) <= Bd(b) from a <= b
def BLE(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Lk.Bd(a), 1n+Lk.Bd(b)) == True{} : Bool}:
  P2LE(2n+a, 2n+b, h)

# Bd(1 + d) <= 2^k from 2 + d < k (k a variable: no closed 2^k compared)
def BUk(+d: Nat, +k: Nat, h: {Nat.is_lt(2n+d, k) == True{} : Bool}) -> {Nat.is_lt(Lk.Bd(1n+d), 1n+Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  P2LE(3n+d, k, h)

# Bd(a) < Bd(b) from a < b
def BLT(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Lk.Bd(a), Lk.Bd(b)) == True{} : Bool}:
  Arr.AR.p2.lt(2n+a, 2n+b, h)

def LHc(c: Bool, +L: Nat, +n: Nat, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, L), Lk.Bd(D)) == True{} : Bool},
    +hn: {Nat.is_lt(n, Lk.Bd(17n)) == True{} : Bool}, +e: {Nat.is_lt(D, 17n) == c : Bool})
    -> {Nat.is_lt(Nat.add(L, n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  match c:
    case True{}:
      +hL = Nt.lt.addr(16n, L, Lk.Bd(D), hBL)
      +hDB = BLT(D, 17n, e)
      +hL17 = Arr.BP.lt.trans(L, Lk.Bd(D), Lk.Bd(17n), hL, hDB)
      +s = Nt.addlt(L, n, Lk.Bd(17n), Nt.lt.le1(L, Lk.Bd(17n), hL17), hn)
      +s2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, n), Lk.Bd(18n)), Nat.is_lt(Nat.add(L, n), Nat.double(Lk.Bd(17n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, n), z), Lk.Bd(18n), Nat.double(Lk.Bd(17n)), Equal.sym(Nat, Nat.double(Lk.Bd(17n)), Lk.Bd(18n), BH2.BDD(17n))), s)
      Arr.BP.lt.trans(Nat.add(L, n), Lk.Bd(18n), Arr.C4.Nat.up(32n, 1n), s2, Lk.Bd.lt(18n, {==}))
    case False{}:
      +hL = Nt.lt.addr(16n, L, Lk.Bd(D), hBL)
      +h17 = Nt.ge.lt(D, 17n, e)
      +hle = BLE(17n, D, h17)
      +hnD = Nt.lt.le2(n, Lk.Bd(17n), Lk.Bd(D), hn, hle)
      +s = Nt.addlt(L, n, Lk.Bd(D), Nt.lt.le1(L, Lk.Bd(D), hL), hnD)
      +s2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, n), Lk.Bd(1n+D)), Nat.is_lt(Nat.add(L, n), Nat.double(Lk.Bd(D))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, n), z), Lk.Bd(1n+D), Nat.double(Lk.Bd(D)), Equal.sym(Nat, Nat.double(Lk.Bd(D)), Lk.Bd(1n+D), BH2.BDD(D))), s)
      +hU = BUk(D, 32n, h2)
      Nt.lt.le2(Nat.add(L, n), Lk.Bd(1n+D), Arr.C4.Nat.up(32n, 1n), s2, hU)

def LH(+L: Nat, +n: Nat, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, L), Lk.Bd(D)) == True{} : Bool},
    +hn: {Nat.is_lt(n, Lk.Bd(17n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L, n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  LHc(Nat.is_lt(D, 17n), L, n, D, h2, hBL, hn, {==})

# ke3's HSRC with no Dd/hHB: the head below Bd(17) (HL17, from str4_ok)
# and the limit plus the head below 2^32 (LH, from the fill's 16 + L < Bd(D))
def HSRC2(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>, +L: U32, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool},
    +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool})
    -> CE4.srcok(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, d, L):
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  +hH = HL17(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, h4)
  +esl = BR2.SL(17n, {==}, H, hH)
  +hlen = Equal.trans(Nat, U32.to_nat(Hd.slen(H)), String.length(H), Pk.lenn(BL.str_bytes(H)), esl, Equal.sym(Nat, Pk.lenn(BL.str_bytes(H)), String.length(H), Lk.lenn.sb(H)))
  +hby = Lk.bytes.sb(H, BH5.HBYTES(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, hok))
  +hb1 = LH(U32.to_nat(L), String.length(H), D, h2, hBL, hH)
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(L), String.length(H)), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(L), z), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(Hd.slen(H)), String.length(H), esl), hb1)
  (hlen, (hby, (hb2, hdl)))
