# tar t (run_list), part 20: ls19's two named premises discharged from mokm.
#   HPS   short(s) -> not 65536 < slen(s, 0)   (rl52 DIRECT / ls15 HDM's hp)
#         Literal-free: short -> |s| < 1 + Bd(14) (cr26 L14), Bd(14) == P2(16)
#         by a d-generic {==} (BDP), P2(16) == to_nat(65536) at U32 level
#         (65536 == A.pow(16) is a U32 computation, then libs pow.val), and
#         slen(s, 0) counts s (rx5 SLS).
#   SHP   short(path) from mokm; HPM = HPS o SHP.
#   MS48C wl19 MS48 (either source) with hok := cgh HOKM (bridge-gzo 2) and hp := HPM.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fst.bend as Ft
import ./rl40.bend as RL40
import ./rx0.bend as RX0
import ./rx5.bend as RX5
import ./cr26.bend as C26
import ./ce1.bend as CE1
import ./ce21.bend as CE21
import ./cgh.bend as CGH
import ./wr.bend as WR
import ./ls19.bend as L19
import ./wkr.bend as WKR
import ./wl19.bend as WL19
import ./rp7.bend as RP7
import ../fsm.bend as M
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

# Bd(d) is 2^(2 + d), for any d (no closed unrolling)
def BDP(+d: Nat) -> {Lk.Bd(d) == Arr.AR.P2(2n+d) : Nat}:
  {==}

# the word 65536's value is 2^16 (a U32 computation, then libs pow.val)
def P16() -> {U32.to_nat(65536) == Arr.AR.P2(16n) : Nat}:
  Equal.trans(Nat, U32.to_nat(65536), U32.to_nat(Arr.AR.A.pow(16n)), Arr.AR.P2(16n),
    Equal.cong(U32, Nat, z => U32.to_nat(z), 65536, Arr.AR.A.pow(16n), {==}), Arr.AR.pow.val(16n, {==}))

# a short string passes hd_name's 65536 check
def HPS(+s: String, +hs: {RX0.short(s) == True{} : Bool}) -> {U32.is_lt(65536, Ustar.slen(s, 0)) == False{} : Bool}:
  +L = String.length(s)
  +T = U32.to_nat(65536)
  +S = U32.to_nat(Ustar.slen(s, 0))
  +eT = Equal.trans(Nat, Lk.Bd(14n), Arr.AR.P2(16n), T, BDP(14n), Equal.sym(Nat, T, Arr.AR.P2(16n), P16()))
  +h2 = Equal.trans(Bool, Nat.is_lt(L, 1n+T), Nat.is_lt(L, 1n+Lk.Bd(14n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(L, 1n+z), T, Lk.Bd(14n), Equal.sym(Nat, Lk.Bd(14n), T, eT)), C26.L14(s, hs))
  +h3 = Nt.le.nlt(L, T, h2)
  +h4 = Equal.trans(Bool, Nat.is_lt(T, S), Nat.is_lt(T, L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(T, z), S, L, RX5.SLS(s, hs)), h3)
  Equal.trans(Bool, U32.is_lt(65536, Ustar.slen(s, 0)), Nat.is_lt(T, S), False{}, Arr.AR.u32.lt(65536, Ustar.slen(s, 0)), h4)

# short(path) from mokm (rx0 mok's conjunct)
def SHP(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +hm: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {RX0.short(path) == True{} : Bool}:
  +hh : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
  +R6 = Bool.and(M.str_ok(path), BL.bytes_ok(d))
  +R5 = Bool.and(Bool.not(Tar.has_dd(Tar.comps(path))), R6)
  +R4 = Bool.and(Bool.not(Tar.lnil(Tar.comps(path))), R5)
  +R3 = Bool.and(CE21.kok(k, sz), R4)
  +R2 = Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), R3)
  +mk = Arr.BP.and.l(RX0.mok(hh), R2, hm)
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
  Arr.BP.and.l(RX0.short(path), RX0.short(link), b1)

def HPM(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +hm: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}:
  HPS(path, SHP(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hm))

# wl19 MS48 with no named premises left but px (and the walk bound hiB), at either source rs
def MS48C(+rs: WR.Rs, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hmk: {CE21.mokm(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool},
    +hiB: {Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B) == True{} : Bool},
    +I: List<&2, U32>, +hI: {Nat.is_lt(List.length(&2, U32, I), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(I) == I : List<&2, U32>},
    +eR: {WKR.rab(rs, inp) == I : List<&2, U32>}, +eS: {WKR.rsl(rs, I) == List.length(&2, U32, I) : Nat},
    px: WKR.PXR(rs, Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, 3n+RP7.pc(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})))
    -> WR.MS(rs, CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}, t, z, L19.c48(RP7.pc(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), B, size), B, inp, out, th, tr, mss):
  WL19.MS48(rs, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, t, z, B, inp, out, th, tr, mss, hmk,
    1n+Lk.Bd(14n), {==}, CGH.HOKM(1n+Lk.Bd(14n), {==}, Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d, hmk),
    HPM(path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hmk),
    hiB, I, hI, h8, eR, eS, Arr.C4.Nat.up(32n, 1n), {==}, px)
