# px 4, layer pz5 (hand): the per-member side of the gzip streamed heads.
#   SPZT(h): xg26 PXZ(h, Q, 3 + RP7.pc(h), ks, ip, inp, z, D, out, th) for
#     every Q, source (ks, ip, inp, z, D) and world (out, th).
#   SPZH: SPZT(h) from the member facts as rp13 SPH_FINAL / PXH_FINAL take
#     them (the gzip twin of RP13.PXH_FINAL; proved in pz7/pz8).
#   NEK / OR5 / MHF / KBF: ls25's kind facts (copied: ls25 loads ~200 s).
#   PXMZ(sp, path.., d, hmk): a mokm member's SPZT, the facts as ls25 PXM
#     (cgh HOKM, ls18 MMOK, MHF, ls20 HPM, KBF, U = up(32, 1)).
import Base
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./rx0.bend as RX0
import ./ce1.bend as CE1
import ./ce21.bend as CE21
import ./cgh.bend as CGH
import ./ls18.bend as L18
import ./ls20.bend as L20
import ./rp7.bend as RP7
import ./xg26.bend as XG26
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# Exported: a member's streamed head over the gzip source, any Q / source / world
def SPZT(+h: Hd.Mh) -> Type:
  @+Q: List<&2, U32> -> @+ks: Bool -> @+ip: String -> @+inp: List<&2, U32> -> @+z: List<&2, U32> -> @+D: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 ->
  XG26.PXZ(h, Q, 3n+RP7.pc(h), ks, ip, inp, z, D, out, th)

# Exported: SPZT from the member facts (rp13 PXH_FINAL's)
def SPZH() -> Type:
  @+h: Hd.Mh -> @+N: Nat -> @+eN: {1n+Lk.Bd(14n) == N : Nat} -> @+ok: {UT.h_okn(N, h) == True{} : Bool} -> @+mok: {RX0.mok(h) == True{} : Bool} ->
  @+hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool} -> @+hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool} ->
  @+kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool} -> @+U: Nat -> @+eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat} ->
  SPZT(h)

# Kinds (ls25's)
# -----

def NEK(+k: U32, +c: U32, b: Bool, +hb: {U32.is_eq(k, c) == b : Bool}, +h2: {U32.is_le(k, 54) == True{} : Bool},
    +hc: {U32.is_le(c, 54) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +e = Nt.ueq(k, c, hb)
      +h3 = Equal.trans(Bool, U32.is_le(c, 54), U32.is_le(k, 54), True{}, Equal.cong(U32, Bool, y => U32.is_le(y, 54), c, k, Equal.sym(U32, k, c, e)), h2)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_le(c, 54), True{}, Equal.sym(Bool, U32.is_le(c, 54), False{}, hc), h3))
    case False{}:
      {==}

def OR5(a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, +ha: {a == False{} : Bool}, +hb: {b == False{} : Bool}, +hc: {c == False{} : Bool},
    +hd: {d == False{} : Bool}, +he: {e == False{} : Bool}) -> {(a || b || c || d || e) == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({(True{} || b || c || d || e) == False{} : Bool}, ha)
    case False{}:
      match b:
        case True{}:
          Arr.C1.Bool.clash.tf({(False{} || True{} || c || d || e) == False{} : Bool}, hb)
        case False{}:
          match c:
            case True{}:
              Arr.C1.Bool.clash.tf({(False{} || False{} || True{} || d || e) == False{} : Bool}, hc)
            case False{}:
              match d:
                case True{}:
                  Arr.C1.Bool.clash.tf({(False{} || False{} || False{} || True{} || e) == False{} : Bool}, hd)
                case False{}:
                  match e:
                    case True{}:
                      Arr.C1.Bool.clash.tf({(False{} || False{} || False{} || False{} || True{}) == False{} : Bool}, he)
                    case False{}:
                      {==}

def MHF(+k: U32, +h2: {U32.is_le(k, 54) == True{} : Bool}) -> {Tar.meta_kind(k) == False{} : Bool}:
  OR5(U32.is_eq(k, Ustar.more_kind()), U32.is_eq(k, 120), U32.is_eq(k, 103), U32.is_eq(k, 76), U32.is_eq(k, 75),
    NEK(k, Ustar.more_kind(), U32.is_eq(k, Ustar.more_kind()), {==}, h2, {==}),
    NEK(k, 120, U32.is_eq(k, 120), {==}, h2, {==}),
    NEK(k, 103, U32.is_eq(k, 103), {==}, h2, {==}),
    NEK(k, 76, U32.is_eq(k, 76), {==}, h2, {==}),
    NEK(k, 75, U32.is_eq(k, 75), {==}, h2, {==}))

def KBF(+k: U32, +h2: {U32.is_le(k, 54) == True{} : Bool}) -> {U32.is_eq(k, Ustar.bad_kind()) == False{} : Bool}:
  NEK(k, Ustar.bad_kind(), U32.is_eq(k, Ustar.bad_kind()), {==}, h2, {==})

# Exported: a mokm member's streamed head over the gzip source
def PXMZ(sp: SPZH(), +path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +hmk: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> SPZT(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}):
  +kk = L18.MKOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk)
  +k12 = F1.andl(Bool.and(U32.is_le(48, k), U32.is_le(k, 54)), Bool.or(U32.is_eq(k, 48), U64.is_zero(sz)), kk)
  +h2 = F1.andr(U32.is_le(48, k), U32.is_le(k, 54), k12)
  sp(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, 1n+Lk.Bd(14n), {==},
    CGH.HOKM(1n+Lk.Bd(14n), {==}, Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d, hmk),
    L18.MMOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk),
    MHF(k, h2),
    L20.HPM(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk),
    KBF(k, h2),
    Arr.C4.Nat.up(32n, 1n), {==})
