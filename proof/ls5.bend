# tar t (run_list), part 5: tar c's archive never starts with gzip's
# magic (NOMAG), the hypothesis ls2's FIRST takes (mgz(z) == False: in_peek
# would switch to the gzip reader on bytes 1f 8b whatever gz says).
#   MGN:  mg(x, y) == False for bytes x, y that are not 31, 139
#         (gzwf MB.go: the window's word test reads them).
#   NOMS: a string of two bytes or more not starting with the magic, then
#         anything: mgz(..) == False.
#   NOM1: the first member's head (ustar's head_magic, head_bytes,
#         head_len: bh7 HMAGIC, bh5 HBYTES, bh2 HLEN; bm3 HL.h: 512 or 1024 + .. bytes) for any
#         member h_okn accepts; NOM0: no member, 1024 + e zeros.
import Base
import ../core.bend as Tar
import ./ls2.bend as L2
import ./ce1.bend as C1
import ./ce2.bend as C2
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/bh2.bend as BH2
import ../../bend2-libs/ustar/proof/bh5.bend as BH5
import ../../bend2-libs/ustar/proof/bh7.bend as BH7
import ../../bend2-libs/ustar/proof/bm3.bend as BM3
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/gzip-frame/proof/gzwf.bend as GW
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

def BY2(+x: U32, +y: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}, +hy: {U32.is_lt(y, 256) == True{} : Bool}) -> {Sp.is_bytes([x, y]) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x, 256), True{}, hx) : {Bool.and(_, Bool.and(U32.is_lt(y, 256), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(y, 256), True{}, hy) : {Bool.and(True{}, Bool.and(_, True{})) == True{} : Bool}
  {==}

def MGN(+x: U32, +y: U32, +hx: {U32.is_lt(x, 256) == True{} : Bool}, +hy: {U32.is_lt(y, 256) == True{} : Bool}, +hm: {Bool.and(U32.is_eq(x, 31), U32.is_eq(y, 139)) == False{} : Bool}) -> {L2.mg(x, y) == False{} : Bool}:
  GW.MB.go(L2.mg(x, y), [x, y], BY2(x, y, hx, hy), hm, {==})

def NOMS(s: String, +Q: List<&2, U32>, +W: List<&2, U32>, +V: List<&2, U32>, +hl: {Nat.is_lt(1n, String.length(s)) == True{} : Bool}, +hc: {BL.chars_ok(s) == True{} : Bool}, +hs: {Ustar.starts_magic(s) == False{} : Bool})
    -> {L2.mgz(BL.app(BL.app(BL.app(BL.str_bytes(s), Q), W), V)) == False{} : Bool}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.ft({L2.mgz(BL.app(BL.app(BL.app(BL.str_bytes(SNil{}), Q), W), V)) == False{} : Bool}, hl)
    case SCon{c, t}:
      match c:
        case Chr{+a}:
          match t:
            case SNil{}:
              Arr.C1.Bool.clash.ft({L2.mgz(BL.app(BL.app(BL.app(BL.str_bytes(SCon{Chr{a}, SNil{}}), Q), W), V)) == False{} : Bool}, hl)
            case SCon{c2, +r}:
              match c2:
                case Chr{+b}:
                  +ha = Arr.BP.and.l(U32.is_lt(a, 256), BL.chars_ok(SCon{Chr{b}, r}), hc)
                  +hb = Arr.BP.and.l(U32.is_lt(b, 256), BL.chars_ok(r), Arr.BP.and.r(U32.is_lt(a, 256), BL.chars_ok(SCon{Chr{b}, r}), hc))
                  MGN(a, b, ha, hb, hs)

# two bytes or more: 512, or 1024 and more
def HL2(c: Bool, +n: U32) -> {Nat.is_lt(1n, BM3.HLn(c, n)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def NOMH(+h: Hd.Mh, +Q: List<&2, U32>, +W: List<&2, U32>, +V: List<&2, U32>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {L2.mgz(BL.app(BL.app(BL.app(BL.str_bytes(Hd.head(h)), Q), W), V)) == False{} : Bool}:
  +e1 = Equal.trans(Nat, String.length(Hd.head(h)), U32.to_nat(Hd.head_len(h)), BM3.HLn(U32.is_eq(Ustar.slen(Hd.recs(h), 0), 0), Ustar.slen(Hd.recs(h), 0)), BH2.HLEN(h, N, eN, ok), BM3.HL.h(h, N, eN, ok))
  +hl = Equal.trans(Bool, Nat.is_lt(1n, String.length(Hd.head(h))), Nat.is_lt(1n, BM3.HLn(U32.is_eq(Ustar.slen(Hd.recs(h), 0), 0), Ustar.slen(Hd.recs(h), 0))), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(1n, k), String.length(Hd.head(h)), BM3.HLn(U32.is_eq(Ustar.slen(Hd.recs(h), 0), 0), Ustar.slen(Hd.recs(h), 0)), e1), HL2(U32.is_eq(Ustar.slen(Hd.recs(h), 0), 0), Ustar.slen(Hd.recs(h), 0)))
  NOMS(Hd.head(h), Q, W, V, hl, BH5.HBYTES(h, N, eN, ok), BH7.HMAGIC(h, N, eN, ok))

# tar c's archive: its first member's head, or 1024 + e zeros
def NOM1(h: Hd.Mh, +d: List<&2, U32>, +t: List<&2, C1.Mm>, +z: Nat, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.h_okn(N, h) == True{} : Bool})
    -> {L2.mgz(C2.plain(Con{C1.Mm{h, d}, t}, z)) == False{} : Bool}:
  match h:
    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      NOMH(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(sz)))), C2.tarb(t), BL.zeros(z), N, eN, ok)

def NOM0(+e: Nat) -> {L2.mgz(C2.plain([], Nat.add(1024n, e))) == False{} : Bool}:
  {==}
