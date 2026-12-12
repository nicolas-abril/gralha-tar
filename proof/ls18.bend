# tar t (run_list), part 18: a member's facts for the head read and the
# walk, from ce21 mokm (what CEN's msok carries per member).
#   A1..A7: the seven conjuncts of mokm (right-nested Bool.and).
#   MMOK (rx0 mok), MLEN (|d| == size), MKOK (kok), MLN / MHD (comps(path)
#   not nil, no ".."), MSP (str_ok path), MBY (bytes_ok d).
#   FIT: a string of at most n chars fits(n, _) (core str4_ok's parts);
#   NE (a path whose comps are not nil has bytes: ke5 HOK's hne).
#   (FIT at the literal 65536n and an slen bound via Bd(15) overflowed the
#   checker's stack: closed literals; HDM's hp needs another route.)
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ./rx0.bend as RX0
import ./ce1.bend as CE1
import ./ce21.bend as CE21
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# The conjuncts
# -------------

# Ai: the i-th conjunct (p1..pi matched in order, the rest erased)

def A1(p1: Bool, +p2: Bool, +p3: Bool, +p4: Bool, +p5: Bool, +p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p1 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, h)
    case True{}:
      {==}

def A2(p1: Bool, p2: Bool, +p3: Bool, +p4: Bool, +p5: Bool, +p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p2 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p2 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({False{} == True{} : Bool}, h)
        case True{}:
          {==}

def A3(p1: Bool, p2: Bool, p3: Bool, +p4: Bool, +p5: Bool, +p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p3 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p3 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({p3 == True{} : Bool}, h)
        case True{}:
          match p3:
            case False{}:
              Nt.clash.ft({False{} == True{} : Bool}, h)
            case True{}:
              {==}

def A4(p1: Bool, p2: Bool, p3: Bool, p4: Bool, +p5: Bool, +p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p4 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p4 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({p4 == True{} : Bool}, h)
        case True{}:
          match p3:
            case False{}:
              Nt.clash.ft({p4 == True{} : Bool}, h)
            case True{}:
              match p4:
                case False{}:
                  Nt.clash.ft({False{} == True{} : Bool}, h)
                case True{}:
                  {==}

def A5(p1: Bool, p2: Bool, p3: Bool, p4: Bool, p5: Bool, +p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p5 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p5 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({p5 == True{} : Bool}, h)
        case True{}:
          match p3:
            case False{}:
              Nt.clash.ft({p5 == True{} : Bool}, h)
            case True{}:
              match p4:
                case False{}:
                  Nt.clash.ft({p5 == True{} : Bool}, h)
                case True{}:
                  match p5:
                    case False{}:
                      Nt.clash.ft({False{} == True{} : Bool}, h)
                    case True{}:
                      {==}

def A6(p1: Bool, p2: Bool, p3: Bool, p4: Bool, p5: Bool, p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p6 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p6 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({p6 == True{} : Bool}, h)
        case True{}:
          match p3:
            case False{}:
              Nt.clash.ft({p6 == True{} : Bool}, h)
            case True{}:
              match p4:
                case False{}:
                  Nt.clash.ft({p6 == True{} : Bool}, h)
                case True{}:
                  match p5:
                    case False{}:
                      Nt.clash.ft({p6 == True{} : Bool}, h)
                    case True{}:
                      match p6:
                        case False{}:
                          Nt.clash.ft({False{} == True{} : Bool}, h)
                        case True{}:
                          {==}

def A7(p1: Bool, p2: Bool, p3: Bool, p4: Bool, p5: Bool, p6: Bool, +p7: Bool,
    +h: {Bool.and(p1, Bool.and(p2, Bool.and(p3, Bool.and(p4, Bool.and(p5, Bool.and(p6, p7)))))) == True{} : Bool}) -> {p7 == True{} : Bool}:
  match p1:
    case False{}:
      Nt.clash.ft({p7 == True{} : Bool}, h)
    case True{}:
      match p2:
        case False{}:
          Nt.clash.ft({p7 == True{} : Bool}, h)
        case True{}:
          match p3:
            case False{}:
              Nt.clash.ft({p7 == True{} : Bool}, h)
            case True{}:
              match p4:
                case False{}:
                  Nt.clash.ft({p7 == True{} : Bool}, h)
                case True{}:
                  match p5:
                    case False{}:
                      Nt.clash.ft({p7 == True{} : Bool}, h)
                    case True{}:
                      match p6:
                        case False{}:
                          Nt.clash.ft({p7 == True{} : Bool}, h)
                        case True{}:
                          h

# mokm's facts
# ------------

def LL(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), LL(t))

def MMOK(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}:
  A1(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)

def MLEN(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {List.length(&2, U32, d) == U64.to_nat(sz) : Nat}:
  +e = Pk.eq.true(Pk.lenn(d), U64.to_nat(sz), A2(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h))
  Equal.trans(Nat, List.length(&2, U32, d), Pk.lenn(d), U64.to_nat(sz), Equal.sym(Nat, Pk.lenn(d), List.length(&2, U32, d), LL(d)), e)

def MKOK(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {CE21.kok(k, sz) == True{} : Bool}:
  A3(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)

def MLN(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {Tar.lnil(Tar.comps(path)) == False{} : Bool}:
  Nt.not.t(Tar.lnil(Tar.comps(path)), Equal.sym(Bool, Bool.not(Tar.lnil(Tar.comps(path))), True{},
    A4(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)))

def MHD(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {Tar.has_dd(Tar.comps(path)) == False{} : Bool}:
  Nt.not.t(Tar.has_dd(Tar.comps(path)), Equal.sym(Bool, Bool.not(Tar.has_dd(Tar.comps(path))), True{},
    A5(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)))

def MSP(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {M.str_ok(path) == True{} : Bool}:
  A6(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)

def MBY(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {BL.bytes_ok(d) == True{} : Bool}:
  A7(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), CE21.kok(k, sz), Bool.not(Tar.lnil(Tar.comps(path))), Bool.not(Tar.has_dd(Tar.comps(path))), M.str_ok(path), BL.bytes_ok(d), h)

# Strings
# -------

# at most n chars: fits(n, s)
def FIT(n: Nat, s: String, +h: {Nat.is_lt(String.length(s), 1n+n) == True{} : Bool}) -> {Tar.fits(n, s) == True{} : Bool}:
  match n s:
    case k SNil{}:
      {==}
    case 0n SCon{c, t}:
      Nt.lt0.no({Tar.fits(0n, SCon{c, t}) == True{} : Bool}, String.length(t), h)
    case 1n+p SCon{c, t}:
      FIT(p, t, h)

# a path whose comps are not nil has bytes
def NE(path: String, +h: {Tar.lnil(Tar.comps(path)) == False{} : Bool}) -> {Bool.not(List.is_empty(&2, U32, BL.str_bytes(path))) == True{} : Bool}:
  match path:
    case SNil{}:
      Nt.clash.ft({Bool.not(List.is_empty(&2, U32, BL.str_bytes(SNil{}))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case SCon{ch, t}:
      match ch:
        case Chr{c}:
          {==}
