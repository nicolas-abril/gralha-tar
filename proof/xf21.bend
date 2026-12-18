# tar x of a gzip'd archive FILE (bridge-xfile 6), part 6: the file source
# on the shared CGz walk's invariant (bridge-xgz 2's GQ<k, z, out, q, b, c>
# with k = True), and the gz start of tar x of a file.
#   FQB<z, out, q, b, c>: xf18 FQ with the base b and the moves c as
#     indices (= the fields of GQ<True, z, out, q, b, c>; FQBQ forgets them).
#   FQFB: a fill answered from the file keeps b and counts one move
#     (xf18 FQF with the indices kept).
#   FQ0B: core's gz_start over z's first k bytes, at b = 0, c = 0.
#   EA: xf15's first window toArr(t1(B, K)) is put_bytes(take(B, K),
#     new(18), 0) (gzr1 WBP, xf1 D0, xf5 WIN1).
#   HC: 1056 < c for c == wcap() (a U32 comparison, no closed to_nat).
#   XZ0: the start's request (xf15 FIRST_Z's AcRd) has FQB at b = 0, c = 0.
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./xf1.bend as XF1
import ./xf5.bend as XF5
import ./xf16.bend as XF16
import ./xf17.bend as XF17
import ./xf18.bend as XF18
import ./xf20.bend as XF20
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/gzip-frame/proof/gq7.bend as Gq7
import ../../bend2-libs/gzip-frame/proof/gdt.bend as Gt
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# tar's request q over a state with J at base b, moves c, and the file's size
type FQB<-z: List<&2, U32>, -out: List<&2, U32>, -q: Rr.Gq, -b: U64.U64, -c: Nat> is Type:
  FQB{v: Sc.Sv, j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), e: {q == GZR1.ga(v) : Rr.Gq}, hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}}

# Exported: forget the indices
def FQBQ(+z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, +b: U64.U64, +c: Nat, fb: FQB<z, out, q, b, c>) -> XF18.FQ<z, out, q>:
  match fb:
    case FQB{v, +j, +e, +hs}:
      XF18.FQ{v, b, c, j, e, hs}

def FQFB.k(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, -w1: Sc.Sv, w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, +e1: {w1 == v : Sc.Sv}, +e3: {w3 == v : Sc.Sv}, +e4: {w4 == v : Sc.Sv}, +e5: {w5 == v : Sc.Sv},
    +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -q: Rr.Gq,
    p: Pair({Sc.status(w1) == Rr.RIn{} : Rr.Rs}, {q == GZR1.ga(Sc.feed(w1, z, Rr.out_lim())) : Rr.Gq}))
    -> FQB<z, out, q, b, 1n+c>:
  match p:
    case (+hf1, +ea):
      +hf3 = Equal.trans(Rr.Rs, Sc.status(w3), Sc.status(w1), Rr.RIn{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w3, w1, XF18.EE(w3, w1, v, e3, e1)), hf1)
      +hv = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w4, w3, XF18.EE(w4, w3, v, e4, e3))
      +e14 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w1, w4, XF18.EE(w1, w4, v, e1, e4))
      +e54 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w5, w4, XF18.EE(w5, w4, v, e5, e4))
      +hs5 = XF17.GSF(w5, z, Rr.out_lim(), XF18.ST(v, w5, Equal.sym(Sc.Sv, w5, v, e5), Pk.lenn(z), hs))
      FQB{Sc.feed(w4, z, Rr.out_lim()), Gq7.JF2(R4.KOk{}, z, out, hz, Rr.out_lim(), {==}, Sc.feed(w4, z, Rr.out_lim()), w3, b, c, XF18.JT(v, w3, Equal.sym(Sc.Sv, w3, v, e3), z, out, b, c, j), hf3, hv),
        XF18.QT(q, Sc.feed(w1, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), ea, e14), XF18.ST(Sc.feed(w5, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), e54, Pk.lenn(z), hs5)}

def FQFB.c(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat},
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FQB<z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs), b, 1n+c>:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      +hs1 = XF18.ST(v, w1, Equal.sym(Sc.Sv, w1, v, e1), Pk.lenn(z), hs)
      FQFB.k(z, out, hz, v, w1, w3, w4, w5, e1, e3, e4, e5, b, c, j, hs, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs),
        XF17.AFF(w1, w2, XF18.EE(w2, w1, v, e2, e1), z, hs1, t, off, start, k, gs, hh1))

# Exported: a fill answered from the file (the model's QFill: xf19 FILLZ,
# then core's SOFeed) keeps the base and counts one move
def FQFB(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, +b: U64.U64, +c: Nat, fb: FQB<z, out, q, b, c>,
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FQB<z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs), b, 1n+c>:
  match fb:
    case FQB{v, +j, +e, +hs}:
      FQFB.c(z, out, hz, v, XF18.CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, t, off, start, k, gs, h)

# Exported: the start (xf18 FQ0 at b = 0, c = 0)
def FQ0B(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +k: U32, +sz: U64.U64,
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hk: {U32.is_le(k, (1048576 - 16 : U32)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> FQB<z, out, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576), U64.zero(), 0n>:
  +hC = Wt.BCN(1048576, 18n, {==}, {==})
  +hN = Gq2.H16(k, 1048576, 18n, hC, Gt.A4K(18n, {==}), hk, U32.to_nat(k), Nt.lt.self(U32.to_nat(k)))
  FQB{Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), sz, 1048576}},
    XF16.FJ0(R4.KOk{}, z, out, gzv, Rr.out_lim(), k, sz, 1048576, 18n, {==}, {==}, hC, hS, hzI, hN, hB, ho), XF16.GZS(z, k, sz, 1048576), hS}

# 1056 < c for c the window cap, by a U32 comparison
def HC(+c: U32, +ec: {c == (1048576 - 16 : U32) : U32}) -> {Nat.is_lt(1056n, U32.to_nat(c)) == True{} : Bool}:
  +h1 = Equal.cong(U32, Bool, y => U32.is_le(y, 1056), c, (1048576 - 16 : U32), ec)
  +h2 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(1056), U32.to_nat(c))), U32.is_le(c, 1056), False{}, Equal.sym(Bool, U32.is_le(c, 1056), Bool.not(Nat.is_lt(U32.to_nat(1056), U32.to_nat(c))), Arr.BP.U.le(c, 1056)), h1)
  Nt.not.f(Nat.is_lt(U32.to_nat(1056), U32.to_nat(c)), Equal.sym(Bool, Bool.not(Nat.is_lt(U32.to_nat(1056), U32.to_nat(c))), False{}, h2))

# Exported: xf15's first window array is the packed first k bytes
def EA(+B: List<&2, U32>)
    -> {Dr.put_bytes(List.take(&2, U32, B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))) : Array<U32>}:
  +K = U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))
  +bs = List.take(&2, U32, B, K)
  +e1 = Equal.sym(Array<U32>, Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), Dr.put_bytes(bs, Array.new(U32, 18n, 0), 0), GZR1.WBP(bs, Array.new(U32, 18n, 0), 0))
  +eD = Equal.trans(List<&2, U32>, List.drop(&2, U32, B, U64.to_nat(U64.zero())), List.drop(&2, U32, B, 0n), B, Equal.cong(Nat, List<&2, U32>, n => List.drop(&2, U32, B, n), U64.to_nat(U64.zero()), 0n, {==}), XF1.D0(B))
  +e2 = Equal.cong(List<&2, U32>, Array<U32>, y => Tar.wb_go(List.take(&2, U32, y, K), Array.new(U32, 18n, 0), 0), B, List.drop(&2, U32, B, U64.to_nat(U64.zero())), Equal.sym(List<&2, U32>, List.drop(&2, U32, B, U64.to_nat(U64.zero())), B, eD))
  Equal.trans(Array<U32>, Dr.put_bytes(bs, Array.new(U32, 18n, 0), 0), Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), Arr.AR.toArr(XF5.t1(B, K)), e1,
    Equal.trans(Array<U32>, Tar.wb_go(bs, Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(XF5.t1(B, K)), e2, XF5.WIN1(B, Tar.fsize(B))))

# Exported: the gzip'd file's first request (xf15 FIRST_Z's AcRd) over B
def XZ0(+B: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<B, out>, +hS: {U64.to_nat(Tar.fsize(B)) == Pk.lenn(B) : Nat},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> FQB<B, out, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), U64.zero(), 0n>:
  +sz = Tar.fsize(B)
  +c = Tar.wcap()
  +k = U64.clamp(sz, c)
  %EA(B) : FQB<B, out, Tar.gz_start(_, k, sz, 1048576), U64.zero(), 0n>
  FQ0B(B, out, gzv, k, sz, hS, XF20.KZI(B, sz, hS, c), XF20.KK(sz, c, {==}), XF20.KB(sz, c, HC(c, {==})), ho)
