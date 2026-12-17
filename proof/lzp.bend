# tar t -z of an archive FILE (x6): lz35 PXZA, the per-member streamed heads
# over the file's reader (ks True, afd()), pz8x REC33's twin (pz8x AP / SPH0
# are ks-generic: pz5 SPZT).
import Base
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./rp7.bend as RP7
import ./xg26.bend as XG26
import ./lz33.bend as LZ33
import ./lz35.bend as LZ35
import ./pz5.bend as PZ5
import ./pz8x.bend as PZ8X
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64

def REC33F(ms: List<&2, CE1.Mm>, +zz: Nat, +F: String, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +hms: {CE21.msok(ms) == True{} : Bool}) -> LZ33.PXZL(ms, zz, F, z, D, out, th):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, +t}:
      match m:
        case CE1.Mm{h, +d}:
          match h:
            case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
              (PZ8X.AP(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, PZ5.PXMZ(PZ8X.SPH0(), path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, F1.andl(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms)), BL.app(d, BL.app(BL.zeros(U32.to_nat(Ustar.padding(sz))), CE2.plain(t, zz))), True{}, Tar.afd(), z, z, D, out, th),
               REC33F(t, zz, F, z, D, out, th, F1.andr(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms)))

def PXZLF(+xt: U32) -> LZ35.PXZA(xt):
  ms => F => b => hms => REC33F(ms, 1024n, F, b, CE2.plain(ms, 1024n), [], xt, hms)
