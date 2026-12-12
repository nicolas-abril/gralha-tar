# tar x of a gzip'd archive FILE (bridge-xfile 6), part 7: the file's
# pieces on the shared walk invariant xg3 GQ<True, z, out, q, b, c>
# (bridge-xgz 2's interface; xf21 FQB is GQ<True, ..> field for field).
#   GQFF: a fill answered from the file (run level: xf19 FILLZ) keeps b,
#     counts one move.  GQ0F: core's gz_start over z's first k bytes at
#     b = 0, c = 0.  GQZ0: tar x of a file's first request (xf15 FIRST_Z's
#     AcRd over B = the file's bytes) at b = 0, c = 0.
import Base
import ../core.bend as Tar
import ./xf5.bend as XF5
import ./xf21.bend as XF21
import ./xg3.bend as XG3
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: FQB is GQ<True, ..>
def BQ(+z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, +b: U64.U64, +c: Nat, fb: XF21.FQB<z, out, q, b, c>) -> XG3.GQ<True{}, z, out, q, b, c>:
  match fb:
    case XF21.FQB{v, +j, +e, +hs}:
      XG3.GQ{v, j, e, hs}

def QB(+z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, +b: U64.U64, +c: Nat, g: XG3.GQ<True{}, z, out, q, b, c>) -> XF21.FQB<z, out, q, b, c>:
  match g:
    case XG3.GQ{v, +j, +e, hs}:
      XF21.FQB{v, j, e, hs}

# Exported: a fill answered from the file
def GQFF(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, +b: U64.U64, +c: Nat, g: XG3.GQ<True{}, z, out, q, b, c>,
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> XG3.GQ<True{}, z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs), b, 1n+c>:
  BQ(z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs), b, 1n+c, XF21.FQFB(z, out, hz, q, b, c, QB(z, out, q, b, c, g), t, off, start, k, gs, h))

# Exported: the start over z's first k bytes
def GQ0F(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +k: U32, +sz: U64.U64,
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hk: {U32.is_le(k, (1048576 - 16 : U32)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> XG3.GQ<True{}, z, out, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576), U64.zero(), 0n>:
  BQ(z, out, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576), U64.zero(), 0n, XF21.FQ0B(z, out, gzv, k, sz, hS, hzI, hk, hB, ho))

# Exported: tar x of a gzip'd file, its first request
def GQZ0(+B: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<B, out>, +hS: {U64.to_nat(Tar.fsize(B)) == Pk.lenn(B) : Nat},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> XG3.GQ<True{}, B, out, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), U64.zero(), 0n>:
  BQ(B, out, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), U64.zero(), 0n, XF21.XZ0(B, out, gzv, hS, ho))
