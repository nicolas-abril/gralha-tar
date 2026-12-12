# tar_entries, create half, gzip (bridge-gzo 34), step 9c: CE_GZ from the
# landed run-step lemmas, with ZSTPT (the scan step, cg8i7 ZSTP_MK(em, sr))
# still a parameter.
# ZSTPT is a Pi type, so a parameter of that type is linear: it cannot be
# used once per leaf of cg8h1's GC(depth()) tree. The parameter is therefore
# a tree ZT(depth()) of ZSTPT copies, the same shape as GC; once ZSTP_MK is
# closed, ZT is built by recursion from the closed def (cg9c1).
import Base
import ../core.bend as Tar
import ./ce24.bend as CE24
import ./cg8h.bend as CG8H
import ./cg8h1.bend as CG8H1
import ./cg8i0.bend as G0I
import ./cg8g2.bend as G2
import ./cg8g3.bend as CG8G3
import ./cg8g4.bend as CG8G4
import ./cg8g5d.bend as G5D
import ./cg8g5e1.bend as G5E1
import ./cg8i1.bend as G8I1
import ./cg8i3.bend as G8I3
import ./cg8j.bend as G8J
import ./cg9a.bend as CG9A
import ./cg9b1.bend as CG9B1

# d-deep tree of ZSTPT copies (GC(d)'s shape)
def ZT(+d: Nat) -> Type:
  match d:
    case 0n:
      G0I.ZSTPT()
    case 1n+(+p):
      Sigma<&1, &1, ZT(p), _ => ZT(p)>

# one run step's copies (cg8h Z8): everything closed but the scan step
def Z8B(zs: G0I.ZSTPT()) -> CG8H.Z8():
  (CG8G3.TBE_MK(), (CG8G4.TLE_MK(), (G5D.PNL_MK(G8I3.SEEDP_MK(), G5E1.ZPT_MK()), (G2.GZST_MK(), (zs, (G8I1.STARTP_MK(), G8J.EJZ_MK()))))))

# the run's copies along m_run's tree
def GCB(+d: Nat, zt: ZT(d)) -> CG8H1.GC(d):
  match d:
    case 0n:
      Z8B(zt)
    case 1n+(+p):
      match zt:
        case (z1, z2):
          (GCB(p, z1), GCB(p, z2))

# CE_GZ (CE24.CGZ), the scan steps as the one parameter
def CE_GZZ(zt: ZT(Tar.depth())) -> CE24.CGZ():
  w => roots0 => level => threads => ok => alive => sm =>
    CG9A.CE_GZQ(w, roots0, level, threads, ok, alive, sm, (GCB(Tar.depth(), zt), Unit{}), CG9B1.EC_MK())
