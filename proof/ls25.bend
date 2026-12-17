# tar t (run_list), part 25: ls24's px discharged from bridge-pax's
# RP13.PXH_FINAL (ls24b's PXL), so LS_PLAINF(xt, lf) : CL27.PLS(xt) has only the fuel premise.
#   NEK   k <= 54 and not c <= 54 (a closed word compare at the caller):
#         is_eq(k, c) is False (no Nat conversion of c: bad_kind and
#         more_kind are near 2^32).
#   MHF   meta_kind(k) == False from k <= 54 (more_kind, 120, 103, 76, 75).
#   KBF   is_eq(k, bad_kind) == False from k <= 54.
#   PXM   a mokm member's streamed head: PXH_FINAL with N/eN/ok = cgh HOKM,
#         mok = ls18 MMOK, hm = MHF, hl = ls20 HPM, kb = KBF, U = up(32, 1)
#         (k <= 54 from ls18 MKOK's kok).
#   PXLM  ls24b PXL(ms) from msok, member by member.
#   LS_PLAINF(xt, lf: ls24b LFT()) : CL27.PLS(xt) = ls24b LS_PLAINP(PXLM, lf).
import Base
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./ce1.bend as CE1
import ./ce21.bend as CE21
import ./cgh.bend as CGH
import ./cl27.bend as CL27
import ./ls15.bend as L15
import ./ls18.bend as L18
import ./ls20.bend as L20
import ./ls24b.bend as L24B
import ./rp7.bend as RP7
import ./rp13.bend as RP13
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

# Kinds
# -----

# k <= 54, not c <= 54: k /= c
def NEK(+k: U32, +c: U32, b: Bool, +hb: {U32.is_eq(k, c) == b : Bool}, +h2: {U32.is_le(k, 54) == True{} : Bool},
    +hc: {U32.is_le(c, 54) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +e = Nt.ueq(k, c, hb)
      +h3 = Equal.trans(Bool, U32.is_le(c, 54), U32.is_le(k, 54), True{}, Equal.cong(U32, Bool, y => U32.is_le(y, 54), c, k, Equal.sym(U32, k, c, e)), h2)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_le(c, 54), True{}, Equal.sym(Bool, U32.is_le(c, 54), False{}, hc), h3))
    case False{}:
      {==}

# five false disjuncts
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

# The streamed heads
# ------------------

def PXM(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +hmk: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> L15.PXH(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, 3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})):
  +kk = L18.MKOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk)
  +k12 = F1.andl(Bool.and(U32.is_le(48, k), U32.is_le(k, 54)), Bool.or(U32.is_eq(k, 48), U64.is_zero(sz)), kk)
  +h2 = F1.andr(U32.is_le(48, k), U32.is_le(k, 54), k12)
  RP13.PXH_FINAL(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, 1n+Lk.Bd(14n), {==},
    CGH.HOKM(1n+Lk.Bd(14n), {==}, Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d, hmk),
    L18.MMOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk),
    MHF(k, h2),
    L20.HPM(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hmk),
    KBF(k, h2),
    Arr.C4.Nat.up(32n, 1n), {==})

def PXLM(ms: List<&2, CE1.Mm>, +hms: {CE21.msok(ms) == True{} : Bool}) -> L24B.PXL(ms):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, +t}:
      match m:
        case CE1.Mm{h, +d}:
          match h:
            case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
              (PXM(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d,
                 F1.andl(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms)),
               PXLM(t, F1.andr(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms)))

# tar t over a plain archive, the fuel bound the only premise
def LS_PLAINF(+xt: U32, lf: L24B.LFT()) -> CL27.PLS(xt):
  L24B.LS_PLAINP(xt, ms => hms => PXLM(ms, hms), lf)
