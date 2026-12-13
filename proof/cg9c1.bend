# tar_entries, create half, gzip (bridge-gzo 34), step 9c1: CE_GZ closed.
# cg9c's CE_GZZ at the tree of closed scan steps ZSTP_MK(EMA_MK(), SR_MK())
# (ZTM is only applied, never unfolded: the tree has 2^64 leaves).
import Base
import ../core.bend as Tar
import ./ce24.bend as CE24
import ./cg8i0.bend as G0I
import ./cg8i7.bend as G8I7
import ./cg8i8.bend as G8I8
import ./cg8k9a.bend as G8K9A
import ./cg9c.bend as CG9C

# the scan step, closed
def ZSTP_C() -> G0I.ZSTPT():
  G8I7.ZSTP_MK(G8K9A.EMA_MK(), G8I8.SR_MK())

# one copy of it per leaf of cg9c's ZT(d)
def ZTM(+d: Nat) -> CG9C.ZT(d):
  match d:
    case 0n:
      ZSTP_C()
    case 1n+(+p):
      (ZTM(p), ZTM(p))

# CE_GZ: tar c -z's output is a gzip member of plain(ms, 1024)
def CE_GZ() -> CE24.CGZ():
  CG9C.CE_GZZ(ZTM(Tar.depth()))
