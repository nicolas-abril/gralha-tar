# tar t (run_list), part 22: the plain archive's byte facts, for LS_PLAIN
# (ls1 LIST / ls2 FIRST) and bridge-ext's rl64 XBF.
#   M8B   bytes_ok(xs) -> m8(xs) == xs
#   TBO   msok(ms) -> bytes_ok(tarb ms)   (cgh HBM / DBM per member, ce9 BZ)
#   PBO   msok(ms) -> bytes_ok(plain(ms, z))
#   H8P   msok(ms) -> m8(plain(ms, z)) == plain(ms, z)
#   MGZ   msok(ms), z == 1024 + e -> not mgz(plain(ms, z))   (ls5 NOM1 with
#         cgh HOKM's h_okn for the first member; two zeros when there is
#         none; only 1 < z is used: MGZ3, no closed unrolling of zeros(1024))
#   XBYT  : RL64.XBYTES(ms, z);  XBFV(w, roots) : RL64.XBF(w, roots)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ./rl40.bend as RL40
import ./rl64.bend as RL64
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce9.bend as CE9
import ./ce21.bend as CE21
import ./ke3.bend as KE3
import ./cgh.bend as CGH
import ./ls2.bend as L2
import ./ls5.bend as L5
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd

def M8B(xs: List<&2, U32>, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {RL40.m8(xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h)
      +ht = Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h)
      Equal.trans(List<&2, U32>, Con{U32.and(x, 255), RL40.m8(t)}, Con{x, RL40.m8(t)}, Con{x, t},
        Equal.cong(U32, List<&2, U32>, y => Con{y, RL40.m8(t)}, U32.and(x, 255), x, Nt.M255(x, hx)),
        Equal.cong(List<&2, U32>, List<&2, U32>, y => Con{x, y}, RL40.m8(t), t, M8B(t, ht)))

def MBO(m: CE1.Mm, +hm: {CE21.mokm(m) == True{} : Bool}) -> {BL.bytes_ok(CE2.mmb(m)) == True{} : Bool}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          +hh : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
          KE3.BAPP(BL.str_bytes(Hd.head(hh)), BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(sz)))),
            CGH.HBM(1n+Lk.Bd(14n), {==}, hh, d, hm),
            KE3.BAPP(d, BL.zeros(U32.to_nat(Ustar.padding(sz))), CGH.DBM(hh, d, hm), CE9.BZ(U32.to_nat(Ustar.padding(sz)))))

def TBO(ms: List<&2, CE1.Mm>, +hok: {CE21.msok(ms) == True{} : Bool}) -> {BL.bytes_ok(CE2.tarb(ms)) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      +h1 = Arr.BP.and.l(CE21.mokm(m), CE21.msok(t), hok)
      +h2 = Arr.BP.and.r(CE21.mokm(m), CE21.msok(t), hok)
      KE3.BAPP(CE2.mmb(m), CE2.tarb(t), MBO(m, h1), TBO(t, h2))

def PBO(+ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}) -> {BL.bytes_ok(CE2.plain(ms, z)) == True{} : Bool}:
  KE3.BAPP(CE2.tarb(ms), BL.zeros(z), TBO(ms, hok), CE9.BZ(z))

def H8P(+ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}) -> {RL40.m8(CE2.plain(ms, z)) == CE2.plain(ms, z) : List<&2, U32>}:
  M8B(CE2.plain(ms, z), PBO(ms, z, hok))

def MGZ2(ms: List<&2, CE1.Mm>, +y: Nat, +hok: {CE21.msok(ms) == True{} : Bool}) -> {L2.mgz(CE2.plain(ms, 2n+y)) == False{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{m, +t}:
      match m:
        case CE1.Mm{+h, +d}:
          +h1 = Arr.BP.and.l(CE21.mokm(CE1.Mm{h, d}), CE21.msok(t), hok)
          L5.NOM1(h, d, t, 2n+y, 1n+Lk.Bd(14n), {==}, CGH.HOKM(1n+Lk.Bd(14n), {==}, h, d, h1))

# at least two zeros at the end
def MGZ3(z: Nat, +ms: List<&2, CE1.Mm>, +hok: {CE21.msok(ms) == True{} : Bool}, +hlt: {Nat.is_lt(1n, z) == True{} : Bool}) -> {L2.mgz(CE2.plain(ms, z)) == False{} : Bool}:
  match z:
    case 0n:
      Arr.C1.Bool.clash.ft({L2.mgz(CE2.plain(ms, 0n)) == False{} : Bool}, hlt)
    case 1n+p:
      match p:
        case 0n:
          Arr.C1.Bool.clash.ft({L2.mgz(CE2.plain(ms, 1n)) == False{} : Bool}, hlt)
        case 1n+y:
          MGZ2(ms, y, hok)

def MGZ(+ms: List<&2, CE1.Mm>, +z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +hok: {CE21.msok(ms) == True{} : Bool})
    -> {L2.mgz(CE2.plain(ms, z)) == False{} : Bool}:
  +hlt = Equal.trans(Bool, Nat.is_lt(1n, z), Nat.is_lt(1n, Nat.add(U32.to_nat(1024), e)), True{},
    Equal.cong(Nat, Bool, y => Nat.is_lt(1n, y), z, Nat.add(U32.to_nat(1024), e), hz), {==})
  MGZ3(z, ms, hok, hlt)

def XBYT(+ms: List<&2, CE1.Mm>, +z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +hok: {CE21.msok(ms) == True{} : Bool}) -> RL64.XBYTES(ms, z):
  (H8P(ms, z, hok), MGZ(ms, z, e, hz, hok))

# bridge-ext's XBF, as rl64 states it
def XBFV(+w: Fs.World, +roots: List<&2, String>) -> RL64.XBF(w, roots):
  ms => z => ok => er => T => hT => e => hz => XBYT(ms, z, e, hz, ok)
