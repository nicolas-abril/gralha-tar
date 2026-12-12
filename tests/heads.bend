# Prints, in hex, one line per case, the head tar c writes (hdr.bend's
# Hd.head: pax header, records, padding, ustar header) for entries with
# names that are not valid UTF-8 and edge cases of UTF-8; tests/hdrcharset.sh
# compares them with bsdtar's for the same entries.
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/hdr.bend as Hd

def b(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      SCon{Chr{h}, b(t)}

def hx(+c: U32) -> U32:
  Bool.pick(U32, U32.is_lt(c, 10), (48 + c : U32), (87 + c : U32))

def hex(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{c}, t}:
      +cc = c
      SCon{Chr{hx((cc >> 4n : U32))}, SCon{Chr{hx((cc .&. 15 : U32))}, hex(t)}}

# a regular file of size z, or a symlink to l
def ent(+p: String, +sym: Bool, +l: String, +un: String, +gn: String, +z: U32) -> Hd.Mh:
  Hd.Mh{p, Bool.pick(U32, sym, 50, 48), 420, 501, 20, U64.from_u32(z), U64.from_u32(1600000000), 0, un, gn, l, 0, 0}

def show(+m: Hd.Mh) -> IO(Unit):
  IO.print(hex(Hd.head(m)))

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- show(ent(b([31, 139, 122, 47, 102]), False{}, "", "u", "g", 2))
    Unit <- show(ent(b([99, 97, 102, 233]), False{}, "", "u", "g", 2))
    Unit <- show(ent("sym", True{}, b([116, 97, 114, 233]), "u", "g", 0))
    Unit <- show(ent("okname", False{}, "", b([117, 115, 233, 114]), "g", 2))
    Unit <- show(ent("okname", False{}, "", "u", b([103, 114, 233]), 2))
    Unit <- show(ent(b([99, 97, 102, 195, 169]), False{}, "", "u", "g", 2))
    Unit <- show(ent(b([99, 97, 102, 233]), True{}, b([116, 97, 114, 195, 169]), b([117, 115, 195, 169, 114]), "g", 0))
    Unit <- show(ent(b([97, 237, 160, 128]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 192, 128]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 244, 144, 128, 128]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 244, 143, 191, 191]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 226, 130]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 194, 128]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 224, 128, 128]), False{}, "", "u", "g", 0))
    Unit <- show(ent(b([97, 245, 128, 128, 128]), False{}, "", "u", "g", 0))
    show(ent(b([97, 128]), False{}, "", "u", "g", 0))
