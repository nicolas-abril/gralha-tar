# tar_entries, create half, gzip (bridge-gzo 13), step 8a: the batch out's
# JOIN of cg3f's frame with the lockstep's packed sink. At a batch out
# (cg3s TBS: the image's move is CG3.TBG(src, packr(D, acc), 2^D, pp, fin,
# sc, nb(bx))), the image's frame (cg3f FG) gives
#   (F2) the words of packr(D, acc) below w0 are T0's (toArr injective:
#        cg3g WFA), so with T0 = packr(D, rc), w0 = |rc|/4: acc extends rc
#        (cg3g F2 -> EXR(acc, rc));
#   (F1) bx is B up to the crc and the bad flag: NOC(nb bx) == NOC(b1)
#        with cg3f BXR(b1, B, L) (cg3u BXA).
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cg3.bend as CG3
import ./cg3g.bend as CG3G
import ./cg3u.bend as CG3U
import ./cg3f.bend as CG3F

def TBJT(+D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +B: Tar.Bx, +acc: List<&2, U32>, +bx: Tar.Bx) -> Type:
  Sigma<&1, &1, {CG3G.WL(D, Pk.packr(D, acc), w0) == CG3G.WL(D, T0, w0) : List<&2, U32>}, _ =>
  Sigma<&1, &1, Tar.Bx, b1 =>
  Sigma<&1, &1, {CG3U.NOC(CG3.nb(bx)) == CG3U.NOC(b1) : Tar.Bx}, _ =>
  CG3F.BXR(b1, B, L)>>>

def TBJ(+D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +B: Tar.Bx, +U: Nat, src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, fin: Bool, sc: Tar.Sc, +bx: Tar.Bx,
    h: CG3F.FG(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, CG3.nb(bx)), D, T0, w0, L, B, U))
    -> TBJT(D, T0, w0, L, B, acc, bx):
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{+g, +v, +o, +l, +dp, +cp, +pl, +ch}:
          match h:
            case (+t, (+ea, (+hp, (+hw, (+hq, (+hl, (+b1, (+eb, hr)))))))):
              (CG3G.WFA(D, Pk.packr(D, acc), t, T0, w0, ea, hw),
               (b1, (CG3U.BXA(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}}), b1,
                 Tar.bx_crc(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}})), Tar.bx_crc(b1), pp, eb), hr)))

def TBX2(+D: Nat, +rc: List<&2, U32>, +N: Nat, +L: U32, +B: Tar.Bx, +acc: List<&2, U32>, +bx: Tar.Bx, j: TBJT(D, Pk.packr(D, rc), N, L, B, acc, bx),
    +hN: {Nat.double(Nat.double(N)) == Pk.lenn(rc) : Nat}, +hk: {Nat.is_lt(Pk.lenn(acc), Pk.lenn(rc)) == False{} : Bool},
    +hla: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(D)) == True{} : Bool}, +hlr: {Nat.is_lt(Pk.lenn(rc), Lk.Bd(D)) == True{} : Bool},
    +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hr: {BL.bytes_ok(rc) == True{} : Bool})
    -> Sigma<&1, &1, CG3G.EXR(acc, rc), _ => TBJT(D, Pk.packr(D, rc), N, L, B, acc, bx)>:
  match j:
    case (+hw, rest):
      (CG3G.F2(D, acc, rc, N, hw, hN, hk, hla, hlr, ha, hr), (hw, rest))

# (F2) at a seeded batch: T0 = packr(D, rc), w0 = N with 4 N = |rc|
def TBX(+D: Nat, +rc: List<&2, U32>, +N: Nat, +L: U32, +B: Tar.Bx, +U: Nat, src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, fin: Bool, sc: Tar.Sc, +bx: Tar.Bx,
    h: CG3F.FG(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, CG3.nb(bx)), D, Pk.packr(D, rc), N, L, B, U),
    +hN: {Nat.double(Nat.double(N)) == Pk.lenn(rc) : Nat}, +hk: {Nat.is_lt(Pk.lenn(acc), Pk.lenn(rc)) == False{} : Bool},
    +hla: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(D)) == True{} : Bool}, +hlr: {Nat.is_lt(Pk.lenn(rc), Lk.Bd(D)) == True{} : Bool},
    +ha: {BL.bytes_ok(acc) == True{} : Bool}, +hr: {BL.bytes_ok(rc) == True{} : Bool})
    -> Sigma<&1, &1, CG3G.EXR(acc, rc), _ => TBJT(D, Pk.packr(D, rc), N, L, B, acc, bx)>:
  TBX2(D, rc, N, L, B, acc, bx, TBJ(D, Pk.packr(D, rc), N, L, B, U, src, acc, pp, fin, sc, bx, h), hN, hk, hla, hlr, ha, hr)
