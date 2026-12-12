# bridge-pax, layer 13 (hand): the streamed pax head's exits with the
# record stream proved (bridge-paxrs' RP7.SPX at pc = RP7.pc(h); rp10/rp12
# take RP7.SPXT directly).
#   SPH_FINAL: rl54 SPH(h, Q, 3 + RP7.pc(h), inp, out, th)   (tar x, stdin, bridge-real rl57)
#   PXH_FINAL: ls15 PXH(h, 3 + RP7.pc(h))                     (tar t, stdin, bridge-list)

import Base
import ../core.bend as Tar
import ./rx0.bend as RX0
import ./rl40.bend as RL40
import ./rl54.bend as RL54
import ./ls15.bend as L15
import ./rp7.bend as RP7
import ./rp10.bend as RP10
import ./rp12.bend as RP12
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# tar x (stdin): rl54 SPH, bridge-real's rl57 hypothesis
def SPH_FINAL(+h: Hd.Mh, +Q: List<&2, U32>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool}, +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}, +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>})
    -> RL54.SPH(h, Q, 3n+RP7.pc(h), inp, out, th):
  RP10.SPHX(h, Q, N, eN, ok, mok, hm, hl, kb, U, eU, RP7.pc(h), inp, out, th, hI, h8, RP7.SPX(h, Q, N, eN, ok, mok, hm, hl, kb, U, eU))

# tar t (stdin): ls15 PXH
def PXH_FINAL(+h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool}, +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}, +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat})
    -> L15.PXH(h, 3n+RP7.pc(h)):
  RP12.PXHF(h, N, eN, ok, mok, hm, hl, kb, U, eU, RP7.pc(h), Q => RP7.SPX(h, Q, N, eN, ok, mok, hm, hl, kb, U, eU))
