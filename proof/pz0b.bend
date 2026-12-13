# px 3 (types, for px 4): the gzip twin of rp6 RS, the streamed pax
# head's record stream walk over the gzip source CGz{gs, n, eof, ip}, ks
# generic (False: gzip'd standard input, True: a gzip'd archive file).
#   RSZT(k, ..): from a look at WMeta{mf(M0(l, pad), D1), t} over the
#     window (T, n, eof, gs) with the walk invariant GQ<ks, z, D, GWin{..},
#     b, c>, C steps (xg4 SE) reach the look at WMeta{xhead(h, pad), t2 +
#     pad} over (T2, n2, eof2, gs2) with GQ at (b2, c2), D's bytes from b2 +
#     t2 on are rest, t2 <= n2, 4 | b2, and the potential (c + c) + lw
#     (xg25 HXZ's / xg27 DLZ's) down by at most k5(k).
#   RSZS(): the walk's statement (rp6 RS's premises over GQ, xg27 DLZ's
#     source premises at any ks). Proved by PZ4.RSZ (px 3).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rx0.bend as RX0
import ./rx15.bend as R15
import ./rx23.bend as R23
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rp5.bend as RP5
import ./rp6.bend as RP6
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the walk's result
def RSZT(+k: Nat, +h: Hd.Mh, +l: U64.U64, +pad: U32, +ip: String, +x: Tar.Xs, +v: Bool, +oc: RP6.OC, +ps: M.Ps, +inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +rest: List<&2, U32>, +ks: Bool, +f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +D1: String, +D2: String) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 =>
  Sigma<&1, &1, U32, n2 => Sigma<&1, &1, Bool, eof2 => Sigma<&1, &1, Rr.Gs, gs2 => Sigma<&1, &1, U64.U64, b2 => Sigma<&1, &1, Nat, c2 =>
  Sigma<&1, &1, XG4.SE(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WMeta{R15.mf(RP5.M0(l, pad), D1), t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, ip}}, x, v), Tar.Mw{RP6.oqc(oc), ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WMeta{R23.xhead(h, pad), (t2 + pad : U32)}, Arr.AR.toArr(T2), Tar.CGz{gs2, n2, eof2, ip}}, x, v), Tar.Mw{RP6.oqc(oc), ps, inp, out, th, tr, ms, log})), _ =>
  Sigma<&1, &1, XG3.GQ<ks, z, D, Rr.GWin{Arr.AR.toArr(T2), n2, eof2, gs2}, b2, c2>, _ =>
  Sigma<&1, &1, {List.drop(&2, U32, D, Nat.add(U64.to_nat(b2), U32.to_nat(t2))) == rest : List<&2, U32>}, _ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n2), U32.to_nat(t2)) == False{} : Bool}, _ =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(b2) == RL41.dd(q) : Nat}>, _ =>
  {Nat.is_lt(Nat.add(Nat.add(c, c), RL29.lw(f, o)), 1n+Nat.add(RP6.k5(k), Nat.add(Nat.add(c2, c2), RL29.lw(f2, o2)))) == True{} : Bool}>>>>>>>>>>>>>>>

# the walk's statement: PZ4.RSZ : RSZS()
#   Bm = (lenn z + lenn D) + 2, A == (Bm + Bm) + (1 + Bm) (xg27 DLZ's);
#   measure nb(t < n) + 2 |D2| < k, fuel (2 + k5(k)) + A < (c + c) + lw(f, o).
#   Entry (rp7's): D1 = "", D2 = recs h, k = RP7.kk(h).
def RSZS() -> Type:
  @k: Nat -> @+h: Hd.Mh -> @+l: U64.U64 -> @+pad: U32 -> @+ip: String -> @+x: Tar.Xs -> @+v: Bool -> @+oc: RP6.OC -> @+ps: M.Ps -> @+inp: List<&2, U32> -> @+z: List<&2, U32> -> @+D: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> -> @+rest: List<&2, U32> -> @+ks: Bool -> @+A: Nat ->
  @+gzv: Gz.Gzip<z, D> -> @+hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool} -> @+hn: {String.eq(ip, "/dev/stdin") == Bool.not(ks) : Bool} -> @+hF: {XG6.fsrc(ks, ps, ip, inp) == Some{z} : Maybe<&2, List<&2, U32>>} -> @+hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool} ->
  @+eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) : Nat} ->
  @+U: Nat -> @+eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat} ->
  @+f: Nat -> @+o: U64.U64 -> @+t: U32 -> @+T: Arr.D.BT -> @+n: U32 -> @+eof: Bool -> @gs: Rr.Gs -> @+b: U64.U64 -> @+c: Nat -> @+D1: String -> @+D2: String ->
  @+ok: {RX0.mok(h) == True{} : Bool} -> @+hl: {U64.to_nat(l) == String.length(Hd.recs(h)) : Nat} ->
  @g: XG3.GQ<ks, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c> ->
  @+hS: {List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))) == List.append(&2, U32, BL.str_bytes(D2), rest) : List<&2, U32>} ->
  @+htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool} -> @+qb: Nat -> @+eb: {U64.to_nat(b) == RL41.dd(qb) : Nat} ->
  @+hs: {Hd.recs(h) == String.append(D1, D2) : String} ->
  @+hk: {Nat.is_lt(Nat.add(RP6.nb(U32.is_lt(t, n)), Nat.double(String.length(D2))), k) == True{} : Bool} ->
  @+hL: {Nat.is_lt(Nat.add(2n+RP6.k5(k), A), Nat.add(Nat.add(c, c), RL29.lw(f, o))) == True{} : Bool} ->
  RSZT(k, h, l, pad, ip, x, v, oc, ps, inp, z, D, out, th, tr, ms, log, rest, ks, f, o, t, T, n, eof, gs, b, c, D1, D2)
