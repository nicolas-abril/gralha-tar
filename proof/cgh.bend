# tar_entries, create half, gzip (bridge-gzo): the header facts of a
# member that ce21's mokm accepts, from mokm's own conjuncts (no str4_ok:
# rx0 mok's short(..) bounds the four strings instead; ke5 HOK's argument
# with fits replaced by short). For bridge-gzo's bytes_ok(plain(ms, z))
# and bridge-list's LS_PLAIN.
#   HOKM  libs h_okn(N, h) of a mokm member Mm{h, d}, N = 1 + Bd(14)
#   HCM   chars_ok(head h)                      (libs bh5 HBYTES)
#   HBM   bytes_ok(str_bytes(head h))           (libs bh5 CB)
#   DBM   bytes_ok(d)
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/bh5.bend as BH5
import ./rx0.bend as RX0
import ./cr26.bend as C26
import ./ce1.bend as CE1
import ./ce21.bend as CE21
import ./ke5.bend as KE5

# a short string is below N = 1 + Bd(14) bytes
def LNS(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +s: String, +hh: {RX0.short(s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), N) == True{} : Bool}:
  %eN : {Nat.is_lt(String.length(s), _) == True{} : Bool}
  C26.L14(s, hh)

# a short string of bytes is libs' s_okn
def SOKS(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +s: String, +hs: {M.str_ok(s) == True{} : Bool}, +hh: {RX0.short(s) == True{} : Bool}) -> {T.s_okn(N, s) == True{} : Bool}:
  KE5.AND2(T.nchars_ok(s), Nat.is_lt(String.length(s), N), KE5.STRN(s, hs), LNS(N, eN, s, hh))

# a path with a component is not empty
def NEP(p: String, +h: {Bool.not(Tar.lnil(Tar.comps(p))) == True{} : Bool}) -> {Bool.not(List.is_empty(&2, U32, BL.str_bytes(p))) == True{} : Bool}:
  match p:
    case SNil{}:
      Arr.C1.Bool.clash.ft({Bool.not(List.is_empty(&2, U32, BL.str_bytes(SNil{}))) == True{} : Bool}, h)
    case SCon{c, t}:
      match c:
        case Chr{x}:
          {==}

def HOKM(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, h: Hd.Mh, +d: List<&2, U32>, +hm: {CE21.mokm(CE1.Mm{h, d}) == True{} : Bool}) -> {T.h_okn(N, h) == True{} : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +hh : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      # mokm's conjuncts
      +R6 = Bool.and(M.str_ok(path), BL.bytes_ok(d))
      +R5 = Bool.and(Bool.not(Tar.has_dd(Tar.comps(path))), R6)
      +R4 = Bool.and(Bool.not(Tar.lnil(Tar.comps(path))), R5)
      +R3 = Bool.and(CE21.kok(kind, size), R4)
      +R2 = Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), R3)
      +mk = Arr.BP.and.l(RX0.mok(hh), R2, hm)
      +r2 = Arr.BP.and.r(RX0.mok(hh), R2, hm)
      +r3 = Arr.BP.and.r(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), R3, r2)
      +kk = Arr.BP.and.l(CE21.kok(kind, size), R4, r3)
      +r4 = Arr.BP.and.r(CE21.kok(kind, size), R4, r3)
      +ne = Arr.BP.and.l(Bool.not(Tar.lnil(Tar.comps(path))), R5, r4)
      +r5 = Arr.BP.and.r(Bool.not(Tar.lnil(Tar.comps(path))), R5, r4)
      +r6 = Arr.BP.and.r(Bool.not(Tar.has_dd(Tar.comps(path))), R6, r5)
      +sp = Arr.BP.and.l(M.str_ok(path), BL.bytes_ok(d), r6)
      # kok
      +K2 = Bool.and(U32.is_le(48, kind), U32.is_le(kind, 54))
      +k2 = Arr.BP.and.l(K2, Bool.or(U32.is_eq(kind, 48), U64.is_zero(size)), kk)
      +k48 = Arr.BP.and.l(U32.is_le(48, kind), U32.is_le(kind, 54), k2)
      +k54 = Arr.BP.and.r(U32.is_le(48, kind), U32.is_le(kind, 54), k2)
      # rx0's mok
      +A1 = Bool.and(M.str_ok(link), M.str_ok(uname))
      +A2 = Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))
      +A3 = Bool.and(A1, A2)
      +B1 = Bool.and(RX0.short(path), RX0.short(link))
      +B2 = Bool.and(RX0.short(uname), RX0.short(gname))
      +B3 = Bool.and(B1, B2)
      +A4 = Bool.and(A3, B3)
      +a4 = Arr.BP.and.l(A4, U32.is_eq(U32.and(mode, 4095), mode), mk)
      +hmd = Arr.BP.and.r(A4, U32.is_eq(U32.and(mode, 4095), mode), mk)
      +a3 = Arr.BP.and.l(A3, B3, a4)
      +b3 = Arr.BP.and.r(A3, B3, a4)
      +a1 = Arr.BP.and.l(A1, A2, a3)
      +a2 = Arr.BP.and.r(A1, A2, a3)
      +b1 = Arr.BP.and.l(B1, B2, b3)
      +b2 = Arr.BP.and.r(B1, B2, b3)
      +hsl = Arr.BP.and.l(M.str_ok(link), M.str_ok(uname), a1)
      +hsu = Arr.BP.and.r(M.str_ok(link), M.str_ok(uname), a1)
      +hsg = Arr.BP.and.l(M.str_ok(gname), U32.is_lt(ns, 1000000000), a2)
      +hx = Arr.BP.and.r(M.str_ok(gname), U32.is_lt(ns, 1000000000), a2)
      +shp = Arr.BP.and.l(RX0.short(path), RX0.short(link), b1)
      +shl = Arr.BP.and.r(RX0.short(path), RX0.short(link), b1)
      +shu = Arr.BP.and.l(RX0.short(uname), RX0.short(gname), b2)
      +shg = Arr.BP.and.r(RX0.short(uname), RX0.short(gname), b2)
      # h_okn's conjuncts (ke5 HOK's chain)
      +C2 = Bool.and(U32.is_le(48, kind), U32.is_le(kind, 54))
      +C3 = Bool.and(C2, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))))
      +C4 = Bool.and(C3, T.s_okn(N, path))
      +C5 = Bool.and(C4, T.s_okn(N, uname))
      +C6 = Bool.and(C5, T.s_okn(N, gname))
      +C7 = Bool.and(C6, T.s_okn(N, link))
      +C8 = Bool.and(C7, U32.is_lt(mode, 4096))
      +c2 = KE5.AND2(U32.is_le(48, kind), U32.is_le(kind, 54), k48, k54)
      +c3 = KE5.AND2(C2, Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))), c2, NEP(path, ne))
      +c4 = KE5.AND2(C3, T.s_okn(N, path), c3, SOKS(N, eN, path, sp, shp))
      +c5 = KE5.AND2(C4, T.s_okn(N, uname), c4, SOKS(N, eN, uname, hsu, shu))
      +c6 = KE5.AND2(C5, T.s_okn(N, gname), c5, SOKS(N, eN, gname, hsg, shg))
      +c7 = KE5.AND2(C6, T.s_okn(N, link), c6, SOKS(N, eN, link, hsl, shl))
      +c8 = KE5.AND2(C7, U32.is_lt(mode, 4096), c7, KE5.ML(mode, hmd))
      KE5.AND2(C8, U32.is_lt(ns, 1000000000), c8, hx)

def HCM(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +h: Hd.Mh, +d: List<&2, U32>, +hm: {CE21.mokm(CE1.Mm{h, d}) == True{} : Bool}) -> {BL.chars_ok(Hd.head(h)) == True{} : Bool}:
  BH5.HBYTES(h, N, eN, HOKM(N, eN, h, d, hm))

def HBM(+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +h: Hd.Mh, +d: List<&2, U32>, +hm: {CE21.mokm(CE1.Mm{h, d}) == True{} : Bool}) -> {BL.bytes_ok(BL.str_bytes(Hd.head(h))) == True{} : Bool}:
  Equal.trans(Bool, BL.bytes_ok(BL.str_bytes(Hd.head(h))), BL.chars_ok(Hd.head(h)), True{}, Equal.sym(Bool, BL.chars_ok(Hd.head(h)), BL.bytes_ok(BL.str_bytes(Hd.head(h))), BH5.CB(Hd.head(h))), HCM(N, eN, h, d, hm))

def DBM(h: Hd.Mh, +d: List<&2, U32>, +hm: {CE21.mokm(CE1.Mm{h, d}) == True{} : Bool}) -> {BL.bytes_ok(d) == True{} : Bool}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +hh : Hd.Mh = Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}
      +R6 = Bool.and(M.str_ok(path), BL.bytes_ok(d))
      +R5 = Bool.and(Bool.not(Tar.has_dd(Tar.comps(path))), R6)
      +R4 = Bool.and(Bool.not(Tar.lnil(Tar.comps(path))), R5)
      +R3 = Bool.and(CE21.kok(kind, size), R4)
      +R2 = Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), R3)
      +r2 = Arr.BP.and.r(RX0.mok(hh), R2, hm)
      +r3 = Arr.BP.and.r(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), R3, r2)
      +r4 = Arr.BP.and.r(CE21.kok(kind, size), R4, r3)
      +r5 = Arr.BP.and.r(Bool.not(Tar.lnil(Tar.comps(path))), R5, r4)
      +r6 = Arr.BP.and.r(Bool.not(Tar.has_dd(Tar.comps(path))), R6, r5)
      Arr.BP.and.r(M.str_ok(path), BL.bytes_ok(d), r6)
