# tar_entries, create half, gzip (bridge-gzo 12), step 3e: a member's head
# at its emission (core's cr_emit after pm_check's str4_ok, chk on) has
# cg3g2's head facts HO: |slen(head h)| = |head h| (BR2.SL, the head below
# Bd(17): ke5 HL17) and L + slen(head h) < 2^32 (ke5 LH, from the fill's
# 16 + L < Bd(D), 2 + D < 32). For the frame twin's cr_emit leaves (CFW's hs).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/br2.bend as BR2
import ./ke5.bend as KE5
import ./cg3g2.bend as CG3G2

def EQR(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      EQR(k)

def AND2(x: Bool, -y: Bool, +hx: {x == True{} : Bool}, +hy: {y == True{} : Bool}) -> {Bool.and(x, y) == True{} : Bool}:
  match x:
    case True{}:
      hy
    case False{}:
      hx

def HOE(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool}, +fd: U32,
    +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +L: U32, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat})
    -> {CG3G2.HO(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})), fd, size, path}, L, U) == True{} : Bool}:
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  +S = U32.to_nat(Hd.slen(H))
  +N = String.length(H)
  +hH = KE5.HL17(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, h4)
  +esl = BR2.SL(17n, {==}, H, hH)
  +ha = Equal.trans(Bool, Nat.is_eq(S, N), Nat.is_eq(N, N), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, N), S, N, esl), EQR(N))
  +hb1 = KE5.LH(U32.to_nat(L), N, D, h2, hBL, hH)
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(L), S), U), Nat.is_lt(Nat.add(U32.to_nat(L), N), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(L), S), U), Nat.is_lt(Nat.add(U32.to_nat(L), N), U), Nat.is_lt(Nat.add(U32.to_nat(L), N), Arr.C4.Nat.up(32n, 1n)),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(L), z), U), S, N, esl),
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(L), N), z), U, Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU))), hb1)
  AND2(Nat.is_eq(S, N), Nat.is_lt(Nat.add(U32.to_nat(L), S), U), ha, hb2)
