# tar t (run_list), part 27: the fuel bound (ls24b LFT) on ls24b's member
# costs, with light imports: ls27 keeps its own copies of the cost terms
# (k5, pc, gbu, cu, cm, csl, bm, bmx, fs: the same text as rp6/rp7/ls8/ls24/
# ls24b/ls13's, with k5 one function); ls28 equates them with the originals.
#   U(k, v) = U64.up(k, v) (no closed 2^k is ever evaluated: every power stays
#   a U64.up term with a variable or is compared through UL/UPA/UPM).
#   PM    a mokm member's cost is at most U(15, |mmb m|):
#         head part 13 + k5(2 + 2|recs|) <= 29 + U(4, X)   (|recs| <= hl <= X)
#         gbu(B) <= U(13, X)          (2B <= 2 Bd(14) = U(8, U(9, 1)) <= U(8, X))
#         tail 2 + k5(2 + 2 size) <= 18 + U(4, X)   (size = |d| <= X)
#         with X = |mmb m| >= hl >= 512 (ustar bh2 HLEN, bm3 HL.h).
#   BMX   bmx(ms) <= Bd(14): parents of path/link, |comps s| <= 1 + |s|, ini
#         drops one, |s| <= Bd(14) (mok's short, cr26 L14).
#   FSB   fs(csl(ms, B), E) <= U(15, |tarb ms|) + E.
#   LF    fs(csl(ms, bmx ms), 8) < lw(xinner o, o): |tarb| <= |plain| <= T
#         <= to_nat(o) (o = u64_max, words below 4294967295: dm NLT), and
#         U(15, Y) <= U(20, Y) = Y U(20, 1) <= Y xinner(o) (rl29 XGE), 8 < xinner(o).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ./rx0.bend as RX0
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cgh.bend as CGH
import ./cr26.bend as C26
import ./ls18.bend as L18
import ./rl29.bend as RL29
import ./dm.bend as DM
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/ustar/proof/bh2.bend as BH2
import ../../bend2-libs/ustar/proof/bm3.bend as BM3
import ../../bend2-libs/ustar/proof/bs5.bend as B5
import ../../bend2-libs/ustar/proof/bs7.bend as B7
import ../../bend2-libs/ustar/proof/bs8.bend as B8
import ../../bend2-libs/ustar/proof/br8.bend as R8
import ../../bend2-libs/u64/u64.bend as U64

# The costs (copies)
# ------------------

def k5(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+q:
      5n+k5(q)

def pc(+h: Hd.Mh) -> Nat:
  6n+k5(2n+Nat.double(String.length(Hd.recs(h))))

def gbu(+B: Nat) -> Nat:
  Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(4n, Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(7n, 0n))))))

def cu(+L: Nat, +B: Nat, +size: U64.U64) -> Nat:
  Nat.add(Nat.add(4n, 3n+L), Nat.add(gbu(B), 2n+k5(Nat.add(2n, Nat.double(U64.to_nat(size))))))

def cm(m: CE1.Mm, +B: Nat) -> Nat:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          cu(pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), B, sz)

def csl(ms: List<&2, CE1.Mm>, +B: Nat) -> List<&2, Nat>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      Con{cm(m, B), csl(t, B)}

def bm(m: CE1.Mm) -> Nat:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          Nat.max(Tar.lnat(Tar.ini(Tar.comps(path))), Tar.lnat(Tar.ini(Tar.comps(link))))

def bmx(ms: List<&2, CE1.Mm>) -> Nat:
  match ms:
    case Nil{}:
      0n
    case Con{m, t}:
      Nat.max(bm(m), bmx(t))

def fs(cs: List<&2, Nat>, +E: Nat) -> Nat:
  match cs:
    case Nil{}:
      E
    case Con{c, r}:
      Nat.add(c, fs(r, E))

# Powers as U64.up
# ----------------

# v <= up(k, v)
def UL(k: Nat, +v: Nat) -> {Nat.is_lt(v, 1n+U64.up(k, v)) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(v)
    case 1n+(+p):
      Nt.le.trans(v, U64.up(p, v), Nat.double(U64.up(p, v)), UL(p, v), Nt.LE2(U64.up(p, v)))

def UPA(a: Nat, +b: Nat, +v: Nat) -> {U64.up(a, U64.up(b, v)) == U64.up(Nat.add(a, b), v) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, U64.up(b, v)), U64.up(Nat.add(p, b), v), UPA(p, b, v))

def UPM(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(U64.up(k, a), 1n+U64.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Nt.DM(U64.up(p, a), U64.up(p, b), UPM(p, a, b, h))

def DADD(x: Nat, +y: Nat) -> {Nat.double(Nat.add(x, y)) == Nat.add(Nat.double(x), Nat.double(y)) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 2n+z, Nat.double(Nat.add(p, y)), Nat.add(Nat.double(p), Nat.double(y)), DADD(p, y))

def UPADD(k: Nat, +a: Nat, +b: Nat) -> {U64.up(k, Nat.add(a, b)) == Nat.add(U64.up(k, a), U64.up(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.double(U64.up(p, Nat.add(a, b))), Nat.double(Nat.add(U64.up(p, a), U64.up(p, b))), Nat.add(Nat.double(U64.up(p, a)), Nat.double(U64.up(p, b))),
        Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, Nat.add(a, b)), Nat.add(U64.up(p, a), U64.up(p, b)), UPADD(p, a, b)),
        DADD(U64.up(p, a), U64.up(p, b)))

def U0(k: Nat) -> {U64.up(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), U64.up(p, 0n), 0n, U0(p))

# Y * up(k, 1) == up(k, Y)
def MULUP(Y: Nat, +k: Nat) -> {Nat.mul(Y, U64.up(k, 1n)) == U64.up(k, Y) : Nat}:
  match Y:
    case 0n:
      Equal.sym(Nat, U64.up(k, 0n), 0n, U0(k))
    case 1n+(+p):
      Equal.trans(Nat, Nat.add(U64.up(k, 1n), Nat.mul(p, U64.up(k, 1n))), Nat.add(U64.up(k, 1n), U64.up(k, p)), U64.up(k, 1n+p),
        Equal.cong(Nat, Nat, z => Nat.add(U64.up(k, 1n), z), Nat.mul(p, U64.up(k, 1n)), U64.up(k, p), MULUP(p, k)),
        Equal.sym(Nat, U64.up(k, Nat.add(1n, p)), Nat.add(U64.up(k, 1n), U64.up(k, p)), UPADD(k, 1n, p)))

def LIFTN(+x: Nat, +j: Nat, +k: Nat, +Y: Nat, +h: {Nat.is_lt(x, 1n+U64.up(k, Y)) == True{} : Bool}) -> {Nat.is_lt(x, 1n+U64.up(Nat.add(j, k), Y)) == True{} : Bool}:
  Nt.le.trans(x, U64.up(k, Y), U64.up(Nat.add(j, k), Y), h,
    Nt.le.rwb(U64.up(k, Y), U64.up(j, U64.up(k, Y)), U64.up(Nat.add(j, k), Y), UPA(j, k, Y), UL(j, U64.up(k, Y))))

def ADDU(+a: Nat, +b: Nat, +k: Nat, +Y: Nat, +ha: {Nat.is_lt(a, 1n+U64.up(k, Y)) == True{} : Bool}, +hb: {Nat.is_lt(b, 1n+U64.up(k, Y)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(a, b), 1n+U64.up(1n+k, Y)) == True{} : Bool}:
  Nt.le.rwb(Nat.add(a, b), Nat.add(U64.up(k, Y), U64.up(k, Y)), U64.up(1n+k, Y),
    Equal.sym(Nat, Nat.double(U64.up(k, Y)), Nat.add(U64.up(k, Y), U64.up(k, Y)), Nt.dbl.add(U64.up(k, Y))),
    Nt.add.le(a, b, U64.up(k, Y), U64.up(k, Y), ha, hb))

# c <= X, Y <= up(k, X) give c + Y <= up(1 + k, X)
def CU(+c: Nat, +Y: Nat, +k: Nat, +X: Nat, +hc: {Nat.is_lt(c, 1n+X) == True{} : Bool}, +hY: {Nat.is_lt(Y, 1n+U64.up(k, X)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(c, Y), 1n+U64.up(1n+k, X)) == True{} : Bool}:
  ADDU(c, Y, k, X, Nt.le.trans(c, X, U64.up(k, X), hc, UL(k, X)), hY)

# Bd(d) == up(d, 4) (d generic: no closed power is expanded)
def BD4G(d: Nat) -> {Lk.Bd(d) == U64.up(d, 4n) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Lk.Bd(p), U64.up(p, 4n), BD4G(p))

def BD4(+d: Nat, +a: Nat, +b: Nat, +h: {Nat.add(a, b) == d : Nat}) -> {Lk.Bd(d) == U64.up(Nat.add(a, b), 4n) : Nat}:
  Equal.trans(Nat, Lk.Bd(d), U64.up(d, 4n), U64.up(Nat.add(a, b), 4n), BD4G(d),
    Equal.cong(Nat, Nat, z => U64.up(z, 4n), d, Nat.add(a, b), Equal.sym(Nat, Nat.add(a, b), d, h)))

# up(j, v) <= up(k, v) for j <= k
def UK(j: Nat, k: Nat, +v: Nat, +h: {Nat.is_lt(j, 1n+k) == True{} : Bool}) -> {Nat.is_lt(U64.up(j, v), 1n+U64.up(k, v)) == True{} : Bool}:
  match j:
    case 0n:
      UL(k, v)
    case 1n+(+jp):
      match k:
        case 0n:
          Nt.lt0.no({Nat.is_lt(U64.up(1n+jp, v), 1n+U64.up(0n, v)) == True{} : Bool}, jp, h)
        case 1n+(+kp):
          Nt.DM(U64.up(jp, v), U64.up(kp, v), UK(jp, kp, v, h))

# k5(k) <= 8k
def K5U(k: Nat) -> {Nat.is_lt(k5(k), 1n+U64.up(3n, k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Nt.le.trans(k5(q), U64.up(3n, q), Nat.add(3n, U64.up(3n, q)), K5U(q), Nt.le.addl(3n, U64.up(3n, q)))

def ASSOC(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), ASSOC(p, b, c))

def ADDZ(x: Nat) -> {Nat.add(x, 0n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+(+r):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(r, 0n), r, ADDZ(r))

def LAPP(H: List<&2, U32>, +Q: List<&2, U32>) -> {Pk.lenn(BL.app(H, Q)) == Nat.add(Pk.lenn(H), Pk.lenn(Q)) : Nat}:
  match H:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(BL.app(t, Q)), Nat.add(Pk.lenn(t), Pk.lenn(Q)), LAPP(t, Q))

def LLN(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), LLN(t))

# Parent counts
# -------------

def PK(b: Bool, +w: String, +acc: List<&2, String>) -> {Nat.is_lt(Tar.lnat(Bool.pick(List<&2, String>, b, acc, w <> acc)), 2n+Tar.lnat(acc)) == True{} : Bool}:
  match b:
    case True{}:
      Nt.lt.succ(Tar.lnat(acc), 1n+Tar.lnat(acc), Nt.lt.self(Tar.lnat(acc)))
    case False{}:
      Nt.lt.self(1n+Tar.lnat(acc))

# |comps_go(s, cur, acc, sl)| <= 1 + |s| + |acc|
def CG(s: String, +cur: String, +acc: List<&2, String>, sl: Bool) -> {Nat.is_lt(Tar.lnat(Tar.comps_go(s, cur, acc, sl)), 2n+Nat.add(String.length(s), Tar.lnat(acc))) == True{} : Bool}:
  match s, sl:
    case SNil{}, b:
      PK(String.eq(Ustar.srev(cur, ""), "") || String.eq(Ustar.srev(cur, ""), "."), Ustar.srev(cur, ""), acc)
    case SCon{+h, +t}, True{}:
      +cp = Tar.cpush(cur, acc)
      +A = Nat.add(String.length(t), Tar.lnat(cp))
      +A2 = Nat.add(String.length(t), 1n+Tar.lnat(acc))
      +ih = CG(t, "", cp, Ustar.head_is(t, 47))
      +hA = Nt.add.le.r(String.length(t), Tar.lnat(cp), 1n+Tar.lnat(acc), PK(String.eq(Ustar.srev(cur, ""), "") || String.eq(Ustar.srev(cur, ""), "."), Ustar.srev(cur, ""), acc))
      +h2 = Nt.le.trans(Tar.lnat(Tar.comps_go(t, "", cp, Ustar.head_is(t, 47))), 1n+A, 1n+A2, ih, hA)
      Nt.le.rwb(Tar.lnat(Tar.comps_go(t, "", cp, Ustar.head_is(t, 47))), 1n+A2, 2n+Nat.add(String.length(t), Tar.lnat(acc)),
        Equal.cong(Nat, Nat, z => 1n+z, A2, 1n+Nat.add(String.length(t), Tar.lnat(acc)), Arr.C4.Nat.add_succ(String.length(t), Tar.lnat(acc))), h2)
    case SCon{+h, +t}, False{}:
      +ih = CG(t, SCon{h, cur}, acc, Ustar.head_is(t, 47))
      Nt.lt.succ(Tar.lnat(Tar.comps_go(t, SCon{h, cur}, acc, Ustar.head_is(t, 47))), 2n+Nat.add(String.length(t), Tar.lnat(acc)), ih)

def RVL(xs: List<&2, String>, +acc: List<&2, String>) -> {Tar.lnat(List.reverse.go(&2, String, xs, acc)) == Nat.add(Tar.lnat(xs), Tar.lnat(acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Tar.lnat(List.reverse.go(&2, String, t, h <> acc)), Nat.add(Tar.lnat(t), 1n+Tar.lnat(acc)), 1n+Nat.add(Tar.lnat(t), Tar.lnat(acc)),
        RVL(t, h <> acc), Arr.C4.Nat.add_succ(Tar.lnat(t), Tar.lnat(acc)))

def COMPS(+s: String) -> {Nat.is_lt(Tar.lnat(Tar.comps(s)), 2n+String.length(s)) == True{} : Bool}:
  +g = Tar.comps_go(s, "", [], Ustar.head_is(s, 47))
  +e = Equal.trans(Nat, Tar.lnat(List.reverse(&2, String, g)), Nat.add(Tar.lnat(g), 0n), Tar.lnat(g), RVL(g, []), ADDZ(Tar.lnat(g)))
  +h = CG(s, "", [], Ustar.head_is(s, 47))
  Nt.lt.rw(Tar.lnat(Tar.comps(s)), Tar.lnat(g), 2n+String.length(s), e,
    Nt.lt.sub2(Tar.lnat(g), 2n+String.length(s), 2n+Nat.add(String.length(s), 0n),
      Equal.cong(Nat, Nat, z => 2n+z, String.length(s), Nat.add(String.length(s), 0n), Equal.sym(Nat, Nat.add(String.length(s), 0n), String.length(s), ADDZ(String.length(s)))), h))

# ini drops one
def INI(xs: List<&2, String>, N: Nat, +h: {Nat.is_lt(Tar.lnat(xs), 2n+N) == True{} : Bool}) -> {Nat.is_lt(Tar.lnat(Tar.ini(xs)), 1n+N) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+x2, +t2}:
          match N:
            case 0n:
              Nt.lt0.no({Nat.is_lt(Tar.lnat(Tar.ini(Con{x, Con{x2, t2}})), 1n) == True{} : Bool}, Tar.lnat(t2), h)
            case 1n+(+n):
              INI(Con{x2, t2}, n, h)

def MXB(a: Nat, b: Nat, c: Nat, +ha: {Nat.is_lt(a, 1n+c) == True{} : Bool}, +hb: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(Nat.max(a, b), 1n+c) == True{} : Bool}:
  match a:
    case 0n:
      hb
    case 1n+(+ap):
      match b:
        case 0n:
          ha
        case 1n+(+bp):
          match c:
            case 0n:
              Nt.lt0.no({Nat.is_lt(Nat.max(1n+ap, 1n+bp), 1n) == True{} : Bool}, ap, ha)
            case 1n+(+cp):
              MXB(ap, bp, cp, ha, hb)

# a short name's parents: at most Bd(14)
def PSH(+s: String, +hs: {RX0.short(s) == True{} : Bool}) -> {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(s))), 1n+Lk.Bd(14n)) == True{} : Bool}:
  Nt.le.trans(Tar.lnat(Tar.ini(Tar.comps(s))), String.length(s), Lk.Bd(14n), INI(Tar.comps(s), String.length(s), COMPS(s)), C26.L14(s, hs))

def BM(m: CE1.Mm, +K: Nat, +eK: {Lk.Bd(14n) == K : Nat}, +hm: {CE21.mokm(m) == True{} : Bool}) -> {Nat.is_lt(bm(m), 1n+K) == True{} : Bool}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          +mk = L18.MMOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hm)
          +A1 = Bool.and(M.str_ok(link), M.str_ok(uname))
          +A2 = Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))
          +A3 = Bool.and(A1, A2)
          +B1 = Bool.and(RX0.short(path), RX0.short(link))
          +B2 = Bool.and(RX0.short(uname), RX0.short(gname))
          +B3 = Bool.and(B1, B2)
          +A4 = Bool.and(A3, B3)
          +a4 = Arr.BP.and.l(A4, U32.is_eq(U32.and(mode, 4095), mode), mk)
          +b3 = Arr.BP.and.r(A3, B3, a4)
          +b1 = Arr.BP.and.l(B1, B2, b3)
          +pa = Tar.lnat(Tar.ini(Tar.comps(path)))
          +la = Tar.lnat(Tar.ini(Tar.comps(link)))
          MXB(pa, la, K,
            Nt.le.rwb(pa, Lk.Bd(14n), K, eK, PSH(path, Arr.BP.and.l(RX0.short(path), RX0.short(link), b1))),
            Nt.le.rwb(la, Lk.Bd(14n), K, eK, PSH(link, Arr.BP.and.r(RX0.short(path), RX0.short(link), b1))))

def Z0(+X: Nat) -> {Nat.is_lt(0n, 1n+X) == True{} : Bool}:
  {==}

def BMX(ms: List<&2, CE1.Mm>, +K: Nat, +eK: {Lk.Bd(14n) == K : Nat}, +hms: {CE21.msok(ms) == True{} : Bool}) -> {Nat.is_lt(bmx(ms), 1n+K) == True{} : Bool}:
  match ms:
    case Nil{}:
      Z0(K)
    case Con{+m, +t}:
      MXB(bm(m), bmx(t), K, BM(m, K, eK, Arr.BP.and.l(CE21.mokm(m), CE21.msok(t), hms)), BMX(t, K, eK, Arr.BP.and.r(CE21.mokm(m), CE21.msok(t), hms)))

# The head's length
# -----------------

def HLR(c: Bool, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}) -> {Nat.is_lt(U32.to_nat(n), 1n+BM3.HLn(c, n)) == True{} : Bool}:
  match c:
    case True{}:
      Nt.le.rw(U32.to_nat(n), U32.to_nat(0), 512n, Equal.cong(U32, Nat, w => U32.to_nat(w), n, 0, Nt.ueq(n, 0, hc)), {==})
    case False{}:
      Nt.le.trans(U32.to_nat(n), Nat.add(1024n, U32.to_nat(n)), Nat.add(Nat.add(1024n, U32.to_nat(n)), U32.to_nat(Ustar.pad32(n))),
        Nt.le.addl(1024n, U32.to_nat(n)), Nt.le.addr(Nat.add(1024n, U32.to_nat(n)), U32.to_nat(Ustar.pad32(n))))

def HL5(c: Bool, +n: U32) -> {Nat.is_lt(512n, 1n+BM3.HLn(c, n)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Nt.le.trans(512n, Nat.add(1024n, U32.to_nat(n)), Nat.add(Nat.add(1024n, U32.to_nat(n)), U32.to_nat(Ustar.pad32(n))),
        Nt.le.trans(512n, 1024n, Nat.add(1024n, U32.to_nat(n)), {==}, Nt.le.addr(1024n, U32.to_nat(n))),
        Nt.le.addr(Nat.add(1024n, U32.to_nat(n)), U32.to_nat(Ustar.pad32(n))))

# A member's cost
# ---------------

def PM(m: CE1.Mm, +B: Nat, +hm: {CE21.mokm(m) == True{} : Bool}, +hB: {Nat.is_lt(B, 1n+U64.up(Nat.add(7n, 7n), 4n)) == True{} : Bool})
    -> {Nat.is_lt(cm(m, B), 1n+U64.up(15n, Pk.lenn(CE2.mmb(m)))) == True{} : Bool}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          +H : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
          +X = Pk.lenn(CE2.mmb(CE1.Mm{H, d}))
          +SB = BL.str_bytes(Hd.head(H))
          +ZS = BL.zeros(U32.to_nat(Ustar.padding(sz)))
          +hl = Pk.lenn(SB)
          +R = String.length(Hd.recs(H))
          +S = U64.to_nat(sz)
          # X = hl + (|d| + |zs|)
          +eX = Equal.trans(Nat, X, Nat.add(hl, Pk.lenn(BL.app(d, ZS))), Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))),
            LAPP(SB, BL.app(d, ZS)), Equal.cong(Nat, Nat, z => Nat.add(hl, z), Pk.lenn(BL.app(d, ZS)), Nat.add(Pk.lenn(d), Pk.lenn(ZS)), LAPP(d, ZS)))
          +hlX = Nt.le.rwb(hl, Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))), X, Equal.sym(Nat, X, Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))), eX),
            Nt.le.addr(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))))
          +dX = Nt.le.rwb(Pk.lenn(d), Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))), X, Equal.sym(Nat, X, Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))), eX),
            Nt.le.trans(Pk.lenn(d), Nat.add(Pk.lenn(d), Pk.lenn(ZS)), Nat.add(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS))), Nt.le.addr(Pk.lenn(d), Pk.lenn(ZS)), Nt.le.addl(hl, Nat.add(Pk.lenn(d), Pk.lenn(ZS)))))
          # S = |d|
          +eS = Equal.trans(Nat, S, List.length(&2, U32, d), Pk.lenn(d),
            Equal.sym(Nat, List.length(&2, U32, d), S, L18.MLEN(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hm)),
            Equal.sym(Nat, Pk.lenn(d), List.length(&2, U32, d), LLN(d)))
          +hS = Nt.le.rw(S, Pk.lenn(d), X, eS, dX)
          # hl = HLn(c, n), |recs| = n
          +N : Nat = 1n+Lk.Bd(14n)
          +ok = CGH.HOKM(N, {==}, H, d, hm)
          +r = Hd.recs(H)
          +n = Ustar.slen(r, 0)
          +c = U32.is_eq(n, 0)
          +eH = Equal.trans(Nat, hl, U32.to_nat(Hd.head_len(H)), BM3.HLn(c, n),
            Equal.trans(Nat, hl, String.length(Hd.head(H)), U32.to_nat(Hd.head_len(H)), Lk.lenn.sb(Hd.head(H)), BH2.HLEN(H, N, {==}, ok)),
            BM3.HL.h(H, N, {==}, ok))
          +U = Arr.C4.Nat.up(32n, 1n)
          +hR = Nt.lt.rw(B7.LEN(BL.str_bytes(r)), String.length(r), U, B5.SNL(r), R8.RLEN32(H, N, {==}, ok))
          +eA = Equal.trans(Nat, U32.to_nat(n), B7.LEN(BL.str_bytes(r)), String.length(r), B8.SLB(r, U, {==}, hR), B5.SNL(r))
          +hRH = Nt.le.rw(R, U32.to_nat(n), BM3.HLn(c, n), Equal.sym(Nat, U32.to_nat(n), R, eA), HLR(c, n, {==}))
          +hRX = Nt.le.trans(R, hl, X, Nt.le.rwb(R, BM3.HLn(c, n), hl, Equal.sym(Nat, hl, BM3.HLn(c, n), eH), hRH), hlX)
          +h512 = Nt.le.trans(512n, hl, X, Nt.le.rwb(512n, BM3.HLn(c, n), hl, Equal.sym(Nat, hl, BM3.HLn(c, n), eH), HL5(c, n)), hlX)
          +h29 = Nt.le.trans(29n, 512n, X, {==}, h512)
          +h18 = Nt.le.trans(18n, 512n, X, {==}, h512)
          +h7 = Nt.le.trans(Nat.add(7n, 0n), 512n, X, {==}, h512)
          +h4 = Nt.le.trans(4n, 512n, X, {==}, h512)
          # the head part: 13 + k5(2 + 2R) <= 29 + U(4, X) <= U(5, X)
          +K1 = k5(2n+Nat.double(R))
          +a1 = Nt.le.trans(K1, Nat.add(16n, U64.up(4n, R)), Nat.add(16n, U64.up(4n, X)), K5U(2n+Nat.double(R)), Nt.add.le.r(16n, U64.up(4n, R), U64.up(4n, X), UPM(4n, R, X, hRX)))
          +P1 = Nat.add(4n, 3n+pc(H))
          +p1 = Nt.le.trans(P1, Nat.add(13n, Nat.add(16n, U64.up(4n, X))), U64.up(5n, X),
            Nt.add.le.r(13n, K1, Nat.add(16n, U64.up(4n, X)), a1),
            CU(29n, U64.up(4n, X), 4n, X, h29, Nt.le.refl(U64.up(4n, X))))
          # the tail: 2 + k5(2 + 2S) <= 18 + U(4, X) <= U(5, X)
          +K3 = k5(Nat.add(2n, Nat.double(S)))
          +a3 = Nt.le.trans(K3, Nat.add(16n, U64.up(4n, S)), Nat.add(16n, U64.up(4n, X)), K5U(Nat.add(2n, Nat.double(S))), Nt.add.le.r(16n, U64.up(4n, S), U64.up(4n, X), UPM(4n, S, X, hS)))
          +P3 : Nat = 2n+K3
          +p3 = Nt.le.trans(P3, Nat.add(2n, Nat.add(16n, U64.up(4n, X))), U64.up(5n, X),
            Nt.add.le.r(2n, K3, Nat.add(16n, U64.up(4n, X)), a3),
            CU(18n, U64.up(4n, X), 4n, X, h18, Nt.le.refl(U64.up(4n, X))))
          # gbu(B) <= U(13, X), from 2B <= U(8, X)
          +dB = Nat.double(B)
          +h7X = Nt.le.trans(U64.up(7n, 4n), 512n, X, {==}, h512)
          +hBX = Nt.le.trans(B, U64.up(7n, U64.up(7n, 4n)), U64.up(7n, X),
            Nt.le.rwb(B, U64.up(Nat.add(7n, 7n), 4n), U64.up(7n, U64.up(7n, 4n)), Equal.sym(Nat, U64.up(7n, U64.up(7n, 4n)), U64.up(Nat.add(7n, 7n), 4n), UPA(7n, 7n, 4n)), hB),
            UPM(7n, U64.up(7n, 4n), X, h7X))
          +hdB = Nt.DM(B, U64.up(7n, X), hBX)
          +G1 = Nat.add(dB, Nat.add(7n, 0n))
          +g1 = ADDU(dB, Nat.add(7n, 0n), 8n, X, hdB, Nt.le.trans(Nat.add(7n, 0n), X, U64.up(8n, X), h7, UL(8n, X)))
          +G2 = Nat.add(dB, G1)
          +g2 = ADDU(dB, G1, 9n, X, LIFTN(dB, 1n, 8n, X, hdB), g1)
          +G3 = Nat.add(4n, G2)
          +g3 = ADDU(4n, G2, 10n, X, Nt.le.trans(4n, X, U64.up(10n, X), h4, UL(10n, X)), g2)
          +G4 = Nat.add(dB, G3)
          +g4 = ADDU(dB, G3, 11n, X, LIFTN(dB, 3n, 8n, X, hdB), g3)
          +g5 = ADDU(dB, G4, 12n, X, LIFTN(dB, 4n, 8n, X, hdB), g4)
          # cm = P1 + (gbu + P3) <= U(15, X)
          +q = ADDU(gbu(B), P3, 13n, X, g5, LIFTN(P3, 8n, 5n, X, p3))
          ADDU(P1, Nat.add(gbu(B), P3), 14n, X, LIFTN(P1, 9n, 5n, X, p1), q)

# fs(csl(ms, B), E) <= U(15, |tarb ms|) + E
def FSB(ms: List<&2, CE1.Mm>, +B: Nat, +E: Nat, +hms: {CE21.msok(ms) == True{} : Bool}, +hB: {Nat.is_lt(B, 1n+U64.up(Nat.add(7n, 7n), 4n)) == True{} : Bool})
    -> {Nat.is_lt(fs(csl(ms, B), E), 1n+Nat.add(U64.up(15n, Pk.lenn(CE2.tarb(ms))), E)) == True{} : Bool}:
  match ms:
    case Nil{}:
      Nt.le.refl(E)
    case Con{+m, +t}:
      +Xm = Pk.lenn(CE2.mmb(m))
      +Lt = Pk.lenn(CE2.tarb(t))
      +s1 = Nt.add.le(cm(m, B), fs(csl(t, B), E), U64.up(15n, Xm), Nat.add(U64.up(15n, Lt), E),
        PM(m, B, Arr.BP.and.l(CE21.mokm(m), CE21.msok(t), hms), hB),
        FSB(t, B, E, Arr.BP.and.r(CE21.mokm(m), CE21.msok(t), hms), hB))
      +eR = Equal.trans(Nat, Nat.add(U64.up(15n, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t)))), E), Nat.add(U64.up(15n, Nat.add(Xm, Lt)), E), Nat.add(U64.up(15n, Xm), Nat.add(U64.up(15n, Lt), E)),
        Equal.cong(Nat, Nat, z => Nat.add(U64.up(15n, z), E), Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Nat.add(Xm, Lt), LAPP(CE2.mmb(m), CE2.tarb(t))),
        Equal.trans(Nat, Nat.add(U64.up(15n, Nat.add(Xm, Lt)), E), Nat.add(Nat.add(U64.up(15n, Xm), U64.up(15n, Lt)), E), Nat.add(U64.up(15n, Xm), Nat.add(U64.up(15n, Lt), E)),
          Equal.cong(Nat, Nat, z => Nat.add(z, E), U64.up(15n, Nat.add(Xm, Lt)), Nat.add(U64.up(15n, Xm), U64.up(15n, Lt)), UPADD(15n, Xm, Lt)),
          ASSOC(U64.up(15n, Xm), U64.up(15n, Lt), E)))
      Nt.le.rwb(Nat.add(cm(m, B), fs(csl(t, B), E)), Nat.add(U64.up(15n, Xm), Nat.add(U64.up(15n, Lt), E)), Nat.add(U64.up(15n, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t)))), E),
        Equal.sym(Nat, Nat.add(U64.up(15n, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t)))), E), Nat.add(U64.up(15n, Xm), Nat.add(U64.up(15n, Lt), E)), eR), s1)

# The budget
# ----------

# a U64 whose words are both M (nothing above M) bounds every U64
def TLV(+th: U32, +tl: U32, +o: U64.U64, +M: U32, +ho: {o == U64.U64{M, M} : U64.U64},
    +h1: {U32.is_lt(M, th) == False{} : Bool}, +h2: {U32.is_lt(M, tl) == False{} : Bool})
    -> {Nat.is_lt(U64.to_nat(U64.U64{th, tl}), 1n+U64.to_nat(o)) == True{} : Bool}:
  +a = Nt.nlt.le(U32.to_nat(th), U32.to_nat(M), Nt.u.nlt(M, th, h1))
  +b = Nt.nlt.le(U32.to_nat(tl), U32.to_nat(M), Nt.u.nlt(M, tl, h2))
  +c = Nt.add.le(U64.up(32n, U32.to_nat(th)), U32.to_nat(tl), U64.up(32n, U32.to_nat(M)), U32.to_nat(M), UPM(32n, U32.to_nat(th), U32.to_nat(M), a), b)
  Nt.le.rwb(U64.to_nat(U64.U64{th, tl}), U64.to_nat(U64.U64{M, M}), U64.to_nat(o),
    Equal.cong(U64.U64, Nat, w => U64.to_nat(w), U64.U64{M, M}, o, Equal.sym(U64.U64, o, U64.U64{M, M}, ho)), c)

def TLE(T: U64.U64, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}) -> {Nat.is_lt(U64.to_nat(T), 1n+U64.to_nat(o)) == True{} : Bool}:
  match T:
    case U64.U64{+th, +tl}:
      TLV(th, tl, o, 4294967295, ho, DM.NLT(th), DM.NLT(tl))

# 8 < up(20, 1) (no closed 2^20: 8 < 16 = up(4, 1) <= up(20, 1) by UK)
def E8() -> {Nat.is_lt(8n, U64.up(20n, 1n)) == True{} : Bool}:
  Nt.lt.le(U64.up(4n, 1n), 8n, U64.up(20n, 1n), {==}, UK(4n, 20n, 1n, {==}))

def LF(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Nat.is_lt(fs(csl(ms, bmx(ms)), 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:
  +L = Pk.lenn(CE2.tarb(ms))
  +Y = U64.to_nat(o)
  +XI = Tar.xinner(o)
  +f1 = FSB(ms, bmx(ms), 8n, hms, BMX(ms, U64.up(Nat.add(7n, 7n), 4n), BD4(14n, 7n, 7n, {==}), hms))
  +hLP = Nt.le.rwb(L, Nat.add(L, Pk.lenn(BL.zeros(z))), Pk.lenn(CE2.plain(ms, z)), Equal.sym(Nat, Pk.lenn(CE2.plain(ms, z)), Nat.add(L, Pk.lenn(BL.zeros(z))), LAPP(CE2.tarb(ms), BL.zeros(z))),
    Nt.le.addr(L, Pk.lenn(BL.zeros(z))))
  +hLY = Nt.le.trans(L, U64.to_nat(T), Y, Nt.le.trans(L, Pk.lenn(CE2.plain(ms, z)), U64.to_nat(T), hLP, hT), TLE(T, o, ho))
  +hU = Nt.le.trans(U64.up(15n, L), U64.up(15n, Y), U64.up(20n, Y), UPM(15n, L, Y, hLY), LIFTN(U64.up(15n, Y), 5n, 15n, Y, Nt.le.refl(U64.up(15n, Y))))
  +hM = Nt.le.trans(U64.up(15n, L), U64.up(20n, Y), Nat.mul(Y, XI), hU,
    Nt.le.rw(U64.up(20n, Y), Nat.mul(Y, U64.up(20n, 1n)), Nat.mul(Y, XI), Equal.sym(Nat, Nat.mul(Y, U64.up(20n, 1n)), U64.up(20n, Y), MULUP(Y, 20n)),
      Nt.MR(Y, U64.up(20n, 1n), XI, RL29.XGE(o, 20n, {==}))))
  +h8 = Nt.lt.le(U64.up(20n, 1n), 8n, XI, E8(), RL29.XGE(o, 20n, {==}))
  +f4 = Nt.lt.add2(8n, XI, U64.up(15n, L), Nat.mul(Y, XI), h8, hM)
  Nt.le.lt(fs(csl(ms, bmx(ms)), 8n), Nat.add(U64.up(15n, L), 8n), RL29.lw(XI, o), f1,
    Nt.lt.sub(Nat.add(U64.up(15n, L), 8n), Nat.add(8n, U64.up(15n, L)), RL29.lw(XI, o), Nt.add.comm(U64.up(15n, L), 8n), f4))
