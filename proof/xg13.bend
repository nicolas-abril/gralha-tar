# bridge-xgz 5, layer 13: GQ0I, the gzip'd standard input's start on the
# shared walk invariant xg3 GQ<False, z, D, q, 0, 0> (xf22 GQ0F's stdin
# twin). The first fill reads z's first k0 = wcap() bytes (Sc.fill), the
# reader starts over them as sched's Sc.start (gzr1 ST1/SQ: its request is
# GZR1.sq(z, a, k0) = core gz_start(a, got, pick(got < k0, got, u64_max),
# 1048576), what in_go(True, ..) asks at o = u64_max()), and gq2 JST gives
# gq2's J there at b = 0, c = 0. stdin's GQ has no size conjunct (szk False
# = Unit).
#   GQ0I(z, D, gzv, hz, ho, k0, ek: k0 == wcap(), a, ea: a == put_bytes(
#     Sc.fill(z, 0, k0), Array.new(U32, 18, 0), 0))
#     : XG3.GQ<False, z, D, GZR1.sq(z, a, k0), U64.zero(), 0n>
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./xg3.bend as XG3
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the gzip'd standard input's first request, on GQ
def GQ0I(+z: List<&2, U32>, +D: List<&2, U32>, +gzv: Gz.Gzip<z, D>,
    +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(D), U64.up(64n, 1n)) == True{} : Bool},
    +k0: U32, +ek: {k0 == Tar.wcap() : U32}, -a: Array<U32>,
    +ea: {a == Dr.put_bytes(Sc.fill(z, U64.zero(), k0), Array.new(U32, 18n, 0), 0) : Array<U32>})
    -> XG3.GQ<False{}, z, D, GZR1.sq(z, a, k0), U64.zero(), 0n>:
  +hk = Equal.trans(Bool, U32.is_le(k0, (1048576 - 16 : U32)), U32.is_le(Tar.wcap(), (1048576 - 16 : U32)), True{}, Equal.cong(U32, Bool, u => U32.is_le(u, (1048576 - 16 : U32)), k0, Tar.wcap(), ek), GZR1.WK())
  +hb = Equal.trans(Bool, U32.is_lt(1056, k0), U32.is_lt(1056, Tar.wcap()), True{}, Equal.cong(U32, Bool, u => U32.is_lt(1056, u), k0, Tar.wcap(), ek), GZR1.WB())
  +hC = Wt.BCN(1048576, 18n, {==}, {==})
  XG3.GQ{Sc.start(z, k0, 1048576, 18n, Rr.out_lim()),
    (18n, (1048576, ({==}, ({==}, (hC, Gq2.JST(R4.KOk{}, z, D, gzv, hz, Rr.out_lim(), k0, 1048576, 18n, {==}, {==}, hC, hk, hb, ho)))))),
    GZR1.SQ(z, a, k0, ea), Unit{}}
