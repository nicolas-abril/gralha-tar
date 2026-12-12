# tar_entries, create half, KEmit part 3 (bridge-emit): the header facts
# KEMIT (ke2) takes, for any header h = Mh{path, kind, .., size, ..} and
# data d of the header's size. HCB: the stream's bytes from CsHead{head h,
# slen(head h), fd, size, path} are mmb(Mm{h, d}) (DZ: no data and no
# padding when size is zero). HBC: they are bytes (libs ustar bh5 HBYTES:
# head_bytes over h_okn). HSRC: ce4's srcok at the fill's limit L (slen is
# the head's length below Bd(Dd): libs br2 SL; the limit plus the head's
# length below Bd(Dd), a parameter bound, so no closed 2^k).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/nat.bend as Nx
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/bh5.bend as BH5
import ../../bend2-libs/ustar/proof/br2.bend as BR2
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./ce6.bend as CE6

# U64.is_zero is the value's test against 0 (libs u64 Laws.is_zero's proof)
def ISZ(x: U64.U64) -> {U64.is_zero(x) == Nat.is_eq(U64.to_nat(x), 0n) : Bool}:
  match x:
    case U64.U64{+h, +l}:
      Equal.trans(Bool, Bool.and(U32.is_zero(h), U32.is_zero(l)), Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Nat.is_eq(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), 0n),
        Equal.sym(Bool, Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Bool.and(Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(U32.cmp(l, 0))), Nx.LEXEQ(U32.cmp(h, 0), U32.cmp(l, 0))),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(U64.U64{h, l}, U64.zero()), Nat.cmp(U64.to_nat(U64.U64{h, l}), U64.to_nat(U64.zero())), UP.CMP(U64.U64{h, l}, U64.zero())))

# no data
def DZT(d: List<&2, U32>, +h0: {Pk.lenn(d) == 0n : Nat}) -> {[] == BL.app(d, []) : List<&2, U32>}:
  match d:
    case Nil{}:
      {==}
    case Con{b, t}:
      Nt.clash0({[] == BL.app(Con{b, t}, []) : List<&2, U32>}, Pk.lenn(t), Equal.sym(Nat, 1n+Pk.lenn(t), 0n, h0))

# a member's data and padding as cb's dz writes them
def DZ(z: Bool, +SZ: U64.U64, +d: List<&2, U32>, +hz: {U64.is_zero(SZ) == z : Bool}, +hdl: {Pk.lenn(d) == U64.to_nat(SZ) : Nat})
    -> {CE4.dz(z, SZ, d) == BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(SZ)))) : List<&2, U32>}:
  match z:
    case False{}:
      {==}
    case True{}:
      +e1 = Equal.trans(Bool, Nat.is_eq(U64.to_nat(SZ), 0n), U64.is_zero(SZ), True{}, Equal.sym(Bool, U64.is_zero(SZ), Nat.is_eq(U64.to_nat(SZ), 0n), ISZ(SZ)), hz)
      +e2 = CE5.NEQ(U64.to_nat(SZ), 0n, e1)
      +e3 = UP.INJ(SZ, U64.zero(), Equal.trans(Nat, U64.to_nat(SZ), 0n, U64.to_nat(U64.zero()), e2, Equal.sym(Nat, U64.to_nat(U64.zero()), 0n, CE5.Z64())))
      %Equal.sym(U64.U64, SZ, U64.zero(), e3) : {[] == BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(_)))) : List<&2, U32>}
      DZT(d, Equal.trans(Nat, Pk.lenn(d), U64.to_nat(SZ), 0n, hdl, e2))

# the stream's bytes of a member from its head are the member's
def HCB(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat})
    -> {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, d) == CE2.mmb(CE1.Mm{Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}) : List<&2, U32>}:
  +SB = BL.str_bytes(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))
  %Equal.sym(List<&2, U32>, CE4.dz(U64.is_zero(size), size, d), BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(size)))), DZ(U64.is_zero(size), size, d, {==}, hdl)) : {BL.app(SB, _) == BL.app(SB, BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(size))))) : List<&2, U32>}
  {==}

def BAPP(xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {BL.bytes_ok(xs) == True{} : Bool}, +hy: {BL.bytes_ok(ys) == True{} : Bool}) -> {BL.bytes_ok(BL.app(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+b, +t}:
      +hb = CE6.ANDL(U32.is_lt(b, 256), BL.bytes_ok(t), hx)
      +ht = CE6.ANDR(U32.is_lt(b, 256), BL.bytes_ok(t), hx)
      %Equal.sym(Bool, U32.is_lt(b, 256), True{}, hb) : {Bool.and(_, BL.bytes_ok(BL.app(t, ys))) == True{} : Bool}
      BAPP(t, ys, ht, hy)

# ... and they are bytes
def HBC(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat}, +hbd: {BL.bytes_ok(d) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool})
    -> {BL.bytes_ok(CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, d)) == True{} : Bool}:
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  %Equal.sym(List<&2, U32>, CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, d), CE2.mmb(CE1.Mm{Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), HCB(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, d, hdl)) : {BL.bytes_ok(_) == True{} : Bool}
  +hc = Equal.trans(Bool, BL.bytes_ok(BL.str_bytes(H)), BL.chars_ok(H), True{}, Equal.sym(Bool, BL.chars_ok(H), BL.bytes_ok(BL.str_bytes(H)), BH5.CB(H)), BH5.HBYTES(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, hok))
  BAPP(BL.str_bytes(H), BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(size)))), hc, BAPP(d, BL.zeros(U32.to_nat(Ustar.padding(size))), hbd, CE9.BZ(U32.to_nat(Ustar.padding(size)))))

# ... and ce4's srcok holds of the head at the fill's limit L
def HSRC(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>, +L: U32, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +hok: {T.h_okn(N, Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +Dd: Nat, +h2d: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool},
    +hHB: {Nat.is_lt(Nat.add(U32.to_nat(L), String.length(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), Lk.Bd(Dd)) == True{} : Bool})
    -> CE4.srcok(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, d, L):
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  +esl = BR2.SL(Dd, h2d, H, Nt.lt.k(U32.to_nat(L), String.length(H), Lk.Bd(Dd), hHB))
  +hlen = Equal.trans(Nat, U32.to_nat(Hd.slen(H)), String.length(H), Pk.lenn(BL.str_bytes(H)), esl, Equal.sym(Nat, Pk.lenn(BL.str_bytes(H)), String.length(H), Lk.lenn.sb(H)))
  +hby = Lk.bytes.sb(H, BH5.HBYTES(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, N, eN, hok))
  +hb1 = CE4.LTT(Nat.add(U32.to_nat(L), String.length(H)), Lk.Bd(Dd), Arr.C4.Nat.up(32n, 1n), hHB, Lk.Bd.lt(Dd, h2d))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(L), String.length(H)), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(L), z), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(Hd.slen(H)), String.length(H), esl), hb1)
  (hlen, (hby, (hb2, hdl)))
