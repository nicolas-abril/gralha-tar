# bridge-pax, layer 12 (hand): tar t's streamed pax head, bridge-list's
# ls15 PXH(h, 3 + pc), from rp10 SPC at the oracle OCY{k} (oqc(OCY{k}) is
# OqY{k} by conversion) and ps0, given the record stream RP7.SPXT(h, Q, pc) for
# every Q (RP7.SPX once it lands).
#   PXC: the stream S rewritten to head(h) ++ Q (hS) under the SJ binder.
#   PXHF: ls15 PXH(h, 3 + pc) from the member's facts and spx.

import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rx0.bend as RX0
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./rl51.bend as RL51
import ./ls12.bend as L12
import ./ls15.bend as L15
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./rp10.bend as RP10
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# the look's stream S is head(h) ++ Q: SPC under the SJ binder
def PXC(+h: Hd.Mh, +Q: List<&2, U32>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool}, +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}, +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +pc: Nat, spx: RP7.SPXT(h, Q, pc),
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +x: Tar.Xs, +k: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +S: List<&2, U32>, +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +rd: {RL48.hroom(t, n) == True{} : Bool}, +q: Nat, +eq: {U32.to_nat(t) == RL41.dd(q) : Nat}, +na: {U32.is_eq(n, Tar.wcap()) == True{} : Bool},
    +nf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))) == True{} : Bool},
    +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +hf: {Nat.is_lt(3n+pc, RL29.lw(1n+f, o)) == True{} : Bool})
    -> @j: RL48.SJ(T, t, n, base, False{}, inp, S) -> RL51.HX(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 3n+pc):
  +E = Equal.sym(List<&2, U32>, S, BL.app(BL.str_bytes(Hd.head(h)), Q), hS)
  %E : (@j: RL48.SJ(T, t, n, base, False{}, inp, _) -> RL51.HX(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 3n+pc))
  +F : {RP6.oqc(RP6.OCY{k}) == Tar.OqY{k} : Tar.Oq} = {==}
  %F : (@j: RL48.SJ(T, t, n, base, False{}, inp, BL.app(BL.str_bytes(Hd.head(h)), Q)) -> RL51.HX(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, _, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 3n+pc))
  j => RP10.SPC(h, Q, N, eN, ok, mok, hm, hl, kb, U, eU, pc, spx, f, o, T, t, n, base, x, RP6.OCY{k}, L12.ps0(), inp, out, th, tr, mss, log, hI, h8, j, rd, q, eq, na, nf, hon, hg, hf)

# ls15 PXH (tar t's streamed head read) at cost 3 + pc
def PXHF(+h: Hd.Mh, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool}, +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool}, +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +pc: Nat,
    spx: @+Q: List<&2, U32> -> RP7.SPXT(h, Q, pc))
    -> L15.PXH(h, 3n+pc):
  f => o => T => t => n => base => x => k => inp => out => th => tr => mss => log => hI => h8 => S => Q => j => rd => hS => q => eq => na => hnf => hon => hg => hf =>
    PXC(h, Q, N, eN, ok, mok, hm, hl, kb, U, eU, pc, spx(Q), f, o, T, t, n, base, x, k, inp, out, th, tr, mss, log, hI, h8, S, hS, rd, q, eq, na, hnf, hon, hg, hf, j)
