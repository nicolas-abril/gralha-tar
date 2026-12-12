# bridge-cli 9, item 5 (gz), redone in bridge-cli 11 for cl21's gzip flag G:
# at the tail pair of tar c to a file and tar c to the standard output
# (cl21 TG), gzip'd (G = True: both settings say gzip), both write the same
# 1024 zero bytes (core zeros pads only plain stdout), so the two fills are
# the same Cf (CZ) and the pair is related by RN (GZT, by cl21 N.cf_end:
# no tail pair under cf_end): the gz lockstep goes on past the tail point.
import Base
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ./cl21.bend as C21

# gzip'd, a file's zero fill is the standard output's
def CZ(+Fo: String, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +bx: Tar.Bx, +hne: {String.eq(Fo, "/dev/stdout") == False{} : Bool})
    -> {Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pbo(bx, Fo, True{})) == Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pb(bx, True{})) : Tar.Cf}:
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{+g, +v, +o, +l, +dp, +cp, +pl, +ch}:
          %Equal.sym(Bool, String.eq(Fo, "/dev/stdout"), False{}, hne) : {Tar.cf_go(fuel, True{}, Tar.CsZero{U32.add(1024, Tar.pick(Bool.and(Bool.and(_, False{}), Bool.not(Cmp.is_eq(U32.cmp(Ustar.divr(U64.add_u32(U64.add_u32(bb, U32.sub(pos, dd)), 1024), 10240), 0)))), U32.sub(10240, Ustar.divr(U64.add_u32(U64.add_u32(bb, U32.sub(pos, dd)), 1024), 10240)), 0))}, Words.Sink{Arr.AR.toArr(t), cap, pos}, U32.add(dd, pl)) == Tar.cf_go(fuel, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, U32.add(dd, pl)) : Tar.Cf}
          {==}

# the gz tail pair is RN-related (cl21 RGN)
def GZT(+D: U64.U64, +X: U64.U64, +Fo: String, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +hne: {String.eq(Fo, "/dev/stdout") == False{} : Bool})
    -> C21.RGN(C21.TG(fuel, t, cap, pos, C21.po(sc, D, X), C21.pbo(bx, Fo, True{})), C21.TG(fuel, t, cap, pos, C21.ps(sc), C21.pb(bx, True{})), D, X, Fo, True{}):
  %Equal.sym(Tar.Cf, Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pbo(bx, Fo, True{})), Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pb(bx, True{})), CZ(Fo, fuel, t, cap, pos, bx, hne)) : C21.RGN(Tar.cf_end(_, C21.po(sc, D, X), C21.pbo(bx, Fo, True{})), C21.TG(fuel, t, cap, pos, C21.ps(sc), C21.pb(bx, True{})), D, X, Fo, True{})
  C21.N.cf_end(D, X, Fo, True{}, Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pb(bx, True{})), sc, bx)
